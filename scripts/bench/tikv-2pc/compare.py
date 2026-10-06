#!/usr/bin/env python3
"""Compare ordered decoded effects, never port/native raw encoding equality.

Older captures omit decoded stages and metadata. For those only, decode the
pinned codec's *native* raw records. This small, fail-closed fixture decoder is
not a protocol implementation and does not manufacture any port raw bytes.
"""
import argparse
import difflib
import pathlib
import sys

PIN = 'a1fdd6a59bb9c8a282c15677e1894501a52425cf'
ACTIONS = '''primary secondary-long before-start unresolved commit-primary
secondary-still-locked known-commit-read-through commit-secondary duplicate-same
duplicate-different before-commit at-commit rollback-before-prewrite
prewrite-after-rollback commit-after-rollback min-commit min-future-read
min-expired min-valid neutral-lock neutral-pending neutral-commit
neutral-committed empty-value empty-commit empty-read max-short max-short-commit
max-short-read'''.split()
ADVERSARIAL_ACTIONS = '''receipt-old receipt-old-commit receipt-primary receipt-secondary
receipt-push receipt-primary-decided delayed-reply-after-commit wrong-snapshot-still-locked
wrong-snapshot-authentic-access receipt-secondary-decided abort-receipt-primary
abort-receipt-secondary abort-receipt-push abort-receipt-decided delayed-reply-after-abort
abort-receipt-secondary-clean gc-old-long gc-old-commit gc-delete gc-delete-commit
gc-live-neutral gc-target-collected gc-neutral-after-target-removal gc-missing-target-read
gc-active-old-long gc-active-old-commit gc-active-delete gc-active-delete-commit
gc-active-long gc-active-payload-preserved gc-active-commit gc-active-value-read
gc-cutoff-delete gc-cutoff-delete-commit gc-cutoff-first gc-cutoff-tombstone-read
gc-cutoff-second gc-cutoff-completed-read gc-eof-limit-delete gc-eof-limit-delete-commit
gc-eof-limit-complete gc-eof-limit-read retired-primary-rollback retired-primary-gc
retired-primary-late-prewrite retired-primary-late-commit retired-primary-visible'''.split()
KINDS = {ord('P'): 'Put', ord('D'): 'Delete', ord('L'): 'Lock', ord('R'): 'Rollback'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fields(line):
    return dict(word.split('=', 1) for word in line.split()[1:])


class Bytes:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, size):
        require(self.pos + size <= len(self.data), 'truncated native codec record')
        out = self.data[self.pos:self.pos + size]
        self.pos += size
        return out

    def byte(self):
        return self.take(1)[0]

    def uint(self):
        return int.from_bytes(self.take(8), 'big')

    def varuint(self):
        result = 0
        for shift in range(0, 70, 7):
            byte = self.byte()
            result |= (byte & 127) << shift
            if not byte & 128:
                require(result < 1 << 64, 'native varuint overflow')
                return result
        raise ValueError('unterminated native varuint')

    def remaining(self):
        return self.pos < len(self.data)


def native_key(encoded, cf):
    # Existing fixture keys are one ASCII byte, padded to one 8-byte group.
    # Timestamp suffix is unsigned big-endian, bitwise inverted.
    raw = bytes.fromhex(encoded)
    require(len(raw) == (9 if cf == 'lock' else 17), 'non-fixture native key length')
    require(raw[1:8] == bytes(7) and raw[8] == 0xf8, 'non-fixture memcomparable key')
    require(raw[0] in b'ehmprs', 'unknown native fixture key')
    return raw[:1].hex(), None if cf == 'lock' else ((1 << 64) - 1) ^ int.from_bytes(raw[9:], 'big')


def native_record(cf, encoded_key, encoded_value):
    key, ts = native_key(encoded_key, cf)
    if cf == 'default':
        return f'decoded-default raw-key={key} start={ts} value={encoded_value}'
    require(cf in ('lock', 'write'), f'unknown native CF {cf}')
    b = Bytes(bytes.fromhex(encoded_value))
    kind = KINDS[b.byte()]
    if cf == 'lock':
        # Compact bytes use signed zig-zag varint length, then unescaped bytes.
        length = b.varuint()
        require(length % 2 == 0, 'negative compact bytes length')
        primary = b.take(length // 2).hex()
    start = b.varuint()
    ttl = b.varuint() if cf == 'lock' and b.remaining() else 0
    short, size, minimum, change_ts, versions, source = 'none', 0, 0, 0, 0, 0
    overlap, fence = False, 'none'
    while b.remaining():
        tag = b.byte()
        if tag == ord('v'):
            short = b.take(b.byte()).hex()
        elif tag == ord('l'):
            change_ts, versions = b.uint(), b.varuint()
        elif tag == ord('s' if cf == 'lock' else 'S'):
            source = b.varuint()
        elif cf == 'lock' and tag == ord('t'):
            size = b.uint()
        elif cf == 'lock' and tag == ord('c'):
            minimum = b.uint()
        elif cf == 'lock' and tag in (ord('f'), ord('g')):
            require(b.uint() == 0, 'nonclassic lock metadata')
        elif cf == 'write' and tag == ord('R'):
            overlap = True
        elif cf == 'write' and tag == ord('F'):
            fence = str(b.uint())
        else:
            raise ValueError(f'unsupported native {cf} codec tag {tag:#x}')
    change = f'{change_ts}:{versions if change_ts else int(versions > 0)}'
    if cf == 'lock':
        return (f'decoded-lock raw-key={key} kind={kind} primary={primary} start={start}'
                f' ttl={ttl} min={minimum} size={size} short={short}'
                f' last-change={change} txn-source={source}')
    protected = kind == 'Rollback' and short == '70'
    return (f'decoded-write raw-key={key} commit={ts} kind={kind} start={start}'
            f' protected={str(protected).lower()} short={short} overlapped={str(overlap).lower()}'
            f' last-change={change} gc-fence={fence} txn-source={source}')


def normalize(path, native, actions):
    lines = pathlib.Path(path).read_text().splitlines()
    prefix = 'reference ' if native else 'port '
    headers = [i for i, line in enumerate(lines) if line.startswith(prefix)]
    require(len(headers) == 1, f'{path}: expected exactly one {prefix.strip()} header')
    header = fields(lines[headers[0]])
    require(header.get('pin') == PIN, f'{path}: wrong pin')
    if native:
        # BTreeEngine ignores prefix seeks and is not a trusted SI reference.
        require(header.get('engine') == 'upstream-rocksdb',
                f'{path}: native SI reference requires upstream RocksEngine')
        require(header.get('durability') == 'applied-engine'
                and header.get('bytes') == 'upstream-exact'
                and header.get('decoded') == 'projection',
                f'{path}: wrong native engine/codec contract')
    else:
        require(header.get('durability') == 'applied-memory',
                f'{path}: wrong port durability')
    lines = lines[headers[0] + 1:]
    legacy = native and not any(line.startswith('decoded-modify ') for line in lines)
    result = []
    pending_record = None
    for line in lines:
        if line.startswith('raw-'):
            require(native, f'{path}: port must not emit native raw bytes')
            if not legacy:
                require(line.startswith(('raw-record ', 'raw-modify ')), 'unknown raw record')
                continue
            f = fields(line)
            if line.startswith('raw-modify '):
                base = f"decoded-modify index={f['index']} op={f['op']} cf={f['cf']}"
                if f['op'] == 'put':
                    result.extend([base, native_record(f['cf'], f['key'], f['value'])])
                else:
                    require(f['op'] == 'delete', 'unknown native modification')
                    key, ts = native_key(f['key'], f['cf'])
                    result.append(base + f' raw-key={key}' + (f' ts={ts}' if ts is not None else ''))
            elif line.startswith('raw-record '):
                require(pending_record is None, 'native decoded record missing')
                pending_record = native_record(f['cf'], f['key'], f['value'])
                result.append(pending_record)
            else:
                raise ValueError('unknown raw trace record')
        elif legacy and line.startswith(('decoded-lock ', 'decoded-write ', 'decoded-default ')):
            require(pending_record is not None, 'native raw record missing')
            expected, observed = fields(pending_record), fields(line)
            require(all(expected.get(k) == v for k, v in observed.items()),
                    'native decoded fields disagree with native raw record')
            pending_record = None
        else:
            require(pending_record is None, 'native decoded record out of order')
            require(line.startswith(('action ', 'result ', 'authority ', 'staged ', 'state ',
                                     'cf ', 'apply ', 'decoded-')),
                    f'{path}: unexpected trace line {line!r}')
            result.append(line)
    require(pending_record is None, 'native decoded record missing at EOF')
    validate(result, str(path), actions)
    return result, legacy


def validate(lines, label, actions):
    """Reject empty, truncated, duplicated or structurally reordered captures."""
    pos = 0

    def take(prefix):
        nonlocal pos
        require(pos < len(lines) and lines[pos].startswith(prefix),
                f'{label}: expected {prefix!r} at semantic line {pos + 1}')
        line = lines[pos]
        pos += 1
        return line

    def state(phase):
        require(take('state ') == f'state {phase}', f'{label}: wrong state phase')
        for cf in ('default', 'lock', 'write'):
            line = take(f'cf {cf} count=')
            count = int(line.rsplit('=', 1)[1])
            require(count >= 0, 'negative CF count')
            for _ in range(count):
                take(f'decoded-{cf} ')

    for name in actions:
        action = take(f'action {name} ')
        take('result ')
        if ' si-read ' in action:
            if name == 'secondary-still-locked':
                require(take('authority ') == 'authority primary=70 start=10 commit=20 source=applied-write-cf',
                        'incorrect primary authority record')
            if name == 'known-commit-read-through':
                state('after-read-through-no-apply')
        else:
            count = int(take('staged count=').rsplit('=', 1)[1])
            require(count >= 0, 'negative staged count')
            for index in range(count):
                stage = fields(take(f'decoded-modify index={index} '))
                require(stage['cf'] in ('default', 'lock', 'write'), 'invalid stage CF')
                require(stage['op'] in ('put', 'delete'), 'invalid stage operation')
                if stage['op'] == 'put':
                    take(f"decoded-{stage['cf']} ")
            state('before-apply')
            require(take('apply ') in ('apply written', 'apply empty', 'apply discarded-error'), 'invalid apply result')
            state('after-apply')
    require(pos == len(lines), f'{label}: unexpected trailing semantic records')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('native', help='captured native reference stdout')
    parser.add_argument('port', help='captured executable port stdout')
    parser.add_argument('--decoded-dir', type=pathlib.Path, help='save canonical traces for inspection')
    parser.add_argument('--suite', choices=('classic', 'adversarial'), default='classic')
    args = parser.parse_args()
    actions = ADVERSARIAL_ACTIONS if args.suite == 'adversarial' else ACTIONS
    native, legacy = normalize(args.native, True, actions)
    port, _ = normalize(args.port, False, actions)
    if args.decoded_dir:
        args.decoded_dir.mkdir(parents=True, exist_ok=True)
        (args.decoded_dir / 'native.decoded').write_text('\n'.join(native) + '\n')
        (args.decoded_dir / 'port.decoded').write_text('\n'.join(port) + '\n')
    print('Comparison scope: exact decoded fields, replies, append order, before/after applied images and read-through no-apply; NOT raw-byte equality.')
    if legacy:
        print('Legacy native capture: missing stage/metadata projections decoded from its pinned native raw CF bytes (fixture codec only).')
    if native != port:
        sys.stderr.writelines(line + '\n' for line in difflib.unified_diff(
            native, port, fromfile='native decoded', tofile='port decoded', lineterm=''))
        print('FAIL: native/port semantic trace mismatch', file=sys.stderr)
        return 1
    print(f'PASS: {len(actions)} actions, {len(native)} ordered semantic lines identical; native raw bytes retained only in native capture.')
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError) as error:
        print(f'FAIL: {error}', file=sys.stderr)
        sys.exit(1)
