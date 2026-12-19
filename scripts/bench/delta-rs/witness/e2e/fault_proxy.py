#!/usr/bin/env python3
"""Fault-injecting HTTP proxy in front of an S3-compatible server (delta-rs witnesses D1/D2, end to end).

Every request is forwarded unchanged, the Host header included, so SigV4 signatures stay valid. One create-only
PUT (header `If-None-Match: *`) can be armed through the control endpoints:

  POST /__ctl/arm?key=<path suffix>&mode=<mode>
       after       forward the PUT; if the server accepted it (2xx), answer 503 instead
       after-hold  as `after`, but hold the 503 until /__ctl/release
       before      hold the PUT before forwarding it until /__ctl/release, then forward it unchanged
  POST /__ctl/release
  GET  /__ctl/state    idle | armed | landed (after-hold, holding) | held (before, holding) | done

`after` is what a client sees when a PUT was applied but its response was lost or turned into a 5xx: the client's
retry then meets its own object. `before` injects no fault; it only orders two writers.

Usage: fault_proxy.py <listen port> <upstream host:port>
"""

import http.client
import http.server
import sys
import threading
import urllib.parse

UPSTREAM_HOST, UPSTREAM_PORT = sys.argv[2].rsplit(":", 1)
UPSTREAM_PORT = int(UPSTREAM_PORT)
HOP = {"connection", "keep-alive", "transfer-encoding", "content-length", "proxy-connection", "te", "upgrade"}

lock = threading.Lock()
release = threading.Event()
state = {"key": None, "mode": None, "phase": "idle"}

UNAVAILABLE = (b'<?xml version="1.0" encoding="UTF-8"?>\n<Error><Code>ServiceUnavailable</Code>'
               b"<Message>injected by fault_proxy after the PUT was applied</Message></Error>")


def log(msg):
    print(f"  [proxy] {msg}", file=sys.stderr, flush=True)


class Handler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        pass

    def control(self):
        url = urllib.parse.urlsplit(self.path)
        q = dict(urllib.parse.parse_qsl(url.query))
        with lock:
            if url.path == "/__ctl/arm":
                release.clear()
                state.update(key=q["key"], mode=q.get("mode", "after"), phase="armed")
            elif url.path == "/__ctl/release":
                release.set()
            body = state["phase"].encode()
        self.reply(200, "OK", [("Content-Type", "text/plain")], body)

    def forward(self, body):
        conn = http.client.HTTPConnection(UPSTREAM_HOST, UPSTREAM_PORT, timeout=120)
        conn.request(self.command, self.path, body=body, headers=dict(self.headers.items()))
        resp = conn.getresponse()
        data = resp.read()
        headers = resp.getheaders()
        conn.close()
        return resp.status, resp.reason, headers, data

    def reply(self, status, reason, headers, data):
        self.send_response(status, reason)
        length = None
        for k, v in headers:
            if k.lower() == "content-length":
                length = v
            if k.lower() not in HOP and k.lower() not in ("server", "date"):
                self.send_header(k, v)
        if self.command == "HEAD" and length is not None:
            self.send_header("Content-Length", length)
        else:
            self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(data)

    def handle_any(self):
        if self.path.startswith("/__ctl/"):
            return self.control()
        n = int(self.headers.get("Content-Length") or 0)
        body = self.rfile.read(n) if n else None
        path = urllib.parse.urlsplit(self.path).path
        hit = None
        with lock:
            if (self.command == "PUT" and state["phase"] == "armed"
                    and self.headers.get("If-None-Match") == "*" and path.endswith(state["key"])):
                hit = state["mode"]
                state["phase"] = "held" if hit == "before" else "hit"
        if hit == "before":
            log(f"create-only PUT {path} held before it reaches the server")
            release.wait()
            with lock:
                state["phase"] = "done"
            return self.reply(*self.forward(body))
        status, reason, headers, data = self.forward(body)
        if hit and 200 <= status < 300:
            if hit == "after-hold":
                with lock:
                    state["phase"] = "landed"
                log(f"create-only PUT {path} applied ({status}); holding the answer")
                release.wait()
            with lock:
                state["phase"] = "done"
            log(f"create-only PUT {path} applied ({status}); answering 503")
            return self.reply(503, "Service Unavailable", [("Content-Type", "application/xml")], UNAVAILABLE)
        if hit:
            with lock:
                state["phase"] = "done"
            log(f"armed PUT {path} was not applied ({status}); passed through")
        return self.reply(status, reason, headers, data)

    do_GET = do_PUT = do_POST = do_DELETE = do_HEAD = handle_any


if __name__ == "__main__":
    server = http.server.ThreadingHTTPServer(("127.0.0.1", int(sys.argv[1])), Handler)
    server.daemon_threads = True
    log(f"listening on 127.0.0.1:{sys.argv[1]}, upstream {UPSTREAM_HOST}:{UPSTREAM_PORT}")
    server.serve_forever()
