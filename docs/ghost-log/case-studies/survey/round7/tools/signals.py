#!/usr/bin/env python3
"""Round 7: GitHub bug-potential signals for Rust distributed-system repositories.

For each repository: size and activity (stars, commits in the last 90 / 365 days, releases in the last
year), bug-labelled issues and PRs, issues whose title names a correctness or crash symptom (all time and
the last 365 days), and merged PRs in the last 365 days whose title says refactor / rewrite / redesign.
Keyword counts are title matches only: a lead for where to look, not a bug count.

Usage: python3 signals.py repos.txt out.json   (token from `gh auth token`)
"""
import json, re, subprocess, sys, time, datetime as dt
import requests

TOKEN = subprocess.check_output(["gh", "auth", "token"], text=True).strip()
S = requests.Session()
S.headers.update({"Authorization": f"Bearer {TOKEN}", "Accept": "application/vnd.github+json"})
NOW = dt.datetime.now(dt.timezone.utc)
D90 = (NOW - dt.timedelta(days=90)).strftime("%Y-%m-%dT%H:%M:%SZ")
D365 = (NOW - dt.timedelta(days=365)).strftime("%Y-%m-%d")
D365T = (NOW - dt.timedelta(days=365)).strftime("%Y-%m-%dT%H:%M:%SZ")

BUG_LABEL = re.compile(r"(^|[^a-z])(bug|defect|crash|panic|correctness|data.?loss|regression)", re.I)
NOT_BUG = re.compile(r"not.?a.?bug|invalid|wontfix|feature|enhancement", re.I)
CORRECT_A = 'inconsistent OR inconsistency OR "data loss" OR corrupt OR corruption'
CORRECT_B = '"split brain" OR stale OR linearizable OR lost OR duplicate'
CRASH = "panic OR panicked OR crash OR deadlock OR hang"
REFACTOR = "refactor OR rewrite OR redesign OR overhaul OR reimplement"

_last_search = [0.0]

def get(url, params=None, search=False):
    for attempt in range(8):
        if search:
            wait = 2.2 - (time.time() - _last_search[0])
            if wait > 0:
                time.sleep(wait)
            _last_search[0] = time.time()
        r = S.get(url, params=params, timeout=60)
        if r.status_code in (403, 429) or (r.status_code == 422 and "rate" in r.text.lower()):
            reset = int(r.headers.get("x-ratelimit-reset", time.time() + 60))
            time.sleep(max(5, min(120, reset - time.time() + 2)) if r.headers.get("x-ratelimit-remaining") == "0" else 20 * (attempt + 1))
            continue
        return r
    return r

def count_search(q):
    r = get("https://api.github.com/search/issues", {"q": q, "per_page": 1}, search=True)
    if r.status_code != 200:
        return None
    return r.json().get("total_count")

def count_commits(repo, since):
    r = get(f"https://api.github.com/repos/{repo}/commits", {"since": since, "per_page": 1})
    if r.status_code != 200:
        return None
    m = re.search(r'[?&]page=(\d+)>; rel="last"', r.headers.get("Link", ""))
    return int(m.group(1)) if m else len(r.json())

def releases_last_year(repo):
    r = get(f"https://api.github.com/repos/{repo}/releases", {"per_page": 100})
    if r.status_code != 200:
        return None
    return sum(1 for x in r.json() if (x.get("published_at") or "") >= D365T)

def bug_labels(repo):
    r = get(f"https://api.github.com/repos/{repo}/labels", {"per_page": 100})
    if r.status_code != 200:
        return []
    names = [l["name"] for l in r.json() if BUG_LABEL.search(l["name"]) and not NOT_BUG.search(l["name"])]
    return names[:4]

def one(repo):
    r = get(f"https://api.github.com/repos/{repo}")
    if r.status_code != 200:
        return {"repo": repo, "error": r.status_code}
    info = r.json()
    full = info["full_name"]
    out = {
        "repo": full, "stars": info["stargazers_count"], "created": info["created_at"][:10],
        "pushed": info["pushed_at"][:10], "archived": info["archived"], "open_issues": info["open_issues_count"],
        "commits_90d": count_commits(full, D90), "commits_365d": count_commits(full, D365T),
        "releases_365d": releases_last_year(full),
    }
    labels = bug_labels(full)
    out["bug_labels"] = {}
    for l in labels:
        out["bug_labels"][l] = {
            "all": count_search(f'repo:{full} label:"{l}"'),
            "365d": count_search(f'repo:{full} label:"{l}" created:>={D365}'),
        }
    base = f"repo:{full} is:issue in:title"
    for key, kw in (("correct_a", CORRECT_A), ("correct_b", CORRECT_B), ("crash", CRASH)):
        out[key] = count_search(f"{base} {kw}")
        out[key + "_365d"] = count_search(f"{base} created:>={D365} {kw}")
    out["refactor_prs_365d"] = count_search(f"repo:{full} is:pr is:merged in:title merged:>={D365} {REFACTOR}")
    return out

def main():
    repos = [l.split("#")[0].strip() for l in open(sys.argv[1]) if l.split("#")[0].strip()]
    path = sys.argv[2]
    try:
        done = {d["repo_in"]: d for d in json.load(open(path))}
    except Exception:
        done = {}
    for repo in repos:
        if repo in done and "error" not in done[repo]:
            continue
        d = one(repo)
        d["repo_in"] = repo
        done[repo] = d
        json.dump(list(done.values()), open(path, "w"), indent=1)
        print(repo, d.get("stars"), d.get("commits_365d"), d.get("crash"), flush=True)
    print("DONE", NOW.isoformat())

if __name__ == "__main__":
    main()
