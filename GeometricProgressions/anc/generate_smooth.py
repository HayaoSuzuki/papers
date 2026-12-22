"""Generate a kernel-checkable packed branching proof for a finite prefix."""
from collections import defaultdict
from math import isqrt
from pathlib import Path


def vertices(p, t):
    def smooth(x):
        for q in range(2, p+1):
            while x % q == 0:
                x //= q
        return x == 1
    return [x for x in range(1,t+1) if smooth(x)]


def generate(p, t, m, pair_weight=8):
    vs = vertices(p,t)
    index = {v:i for i,v in enumerate(vs)}
    edges = {}
    for z in vs:
        for x in vs:
            if x >= z:
                break
            y = isqrt(x*z)
            if y*y == x*z:
                edges[sum(1 << index[u] for u in (x,y,z))] = x,y,z
    # Accumulate columns by byte. Updating a Python int for every visited
    # row would copy the entire prefix on each bit change.
    jumps = defaultdict(bytearray)
    yes = [bytearray() for _ in vs]
    no = [bytearray() for _ in vs]
    chosen = defaultdict(bytearray)

    def mark(column, row):
        offset = row >> 3
        if offset >= len(column):
            column.extend(bytes(offset + 1 - len(column)))
        column[offset] |= 1 << (row & 7)

    def number(column):
        return int.from_bytes(column, 'little')

    nodes = 0

    def visit(present, absent, forced_edges, constraints):
        nonlocal nodes
        row = nodes
        nodes += 1
        for word, output in ((present,yes),(absent,no)):
            while word:
                bit = word & -word
                mark(output[bit.bit_length()-1], row)
                word ^= bit

        forced = {}
        for e in constraints:
            a = e & ~present
            assert a
            if not a & (a-1):
                forced[a] = e
        forced_edges = forced_edges + list(forced.values())
        need = m - absent.bit_count()
        packed = list(forced_edges)
        if len(packed) < need:
            disabled = sum(forced)
            live = [e for e in constraints if not (e & disabled)]
            freq = defaultdict(int)
            for e in live:
                a = e & ~present
                weight = pair_weight if a.bit_count()==2 else 1
                while a:
                    bit = a & -a
                    freq[bit] += weight
                    a ^= bit
            def cost(e):
                a = e & ~present
                c = 0 if a.bit_count()==2 else 5000
                while a:
                    bit = a & -a
                    c += freq[bit]
                    a ^= bit
                return c,e & ~present
            used = 0
            for e in sorted(live,key=cost):
                a = e & ~present
                if not a & used:
                    packed.append(e)
                    used |= a
                    if len(packed)==need:
                        break

        if len(packed) >= need:
            for e in packed[:need]:
                mark(chosen[e], row)
        else:
            assert freq, (p,t,m,present,absent)
            branch = max(freq, key=freq.get)
            visit(present|branch, absent, forced_edges, live)
            mark(jumps[nodes-row], row)
            visit(present, absent|branch, forced_edges, [e for e in live if not e&branch])

    visit(0,0,[],list(edges))
    return (nodes, [(i, number(bits)) for i, bits in jumps.items()],
            list(zip(vs, map(number, yes), map(number, no))),
            [(*edges[e], number(bits)) for e, bits in chosen.items()])


def packed(n):
    if n < 1024:
        return str(n)
    def char(d):
        return chr(35+d+(d>=57))
    def length(x):
        return (length(x//24) if x>=24 else '')+char(64+x%24)
    chars = []
    run = 0
    digits = (n.bit_length()+5)//6
    raw = n.to_bytes((digits*6+7)//8 + 1, 'little')
    for x in range(digits-1,-1,-1):
        offset, shift = divmod(6*x, 8)
        digit = ((raw[offset] | raw[offset+1] << 8) >> shift) & 63
        if not digit:
            run += 1
        else:
            if run:
                chars.append(length(run))
                run = 0
            chars.append(char(digit))
    if run:
        chars.append(length(run))
    return 'packed% "'+''.join(chars)+'"'


def render(p,t,m,pair_weight=8):
    base = {3:6,5:30,7:210}[p]
    n,ds,vs,es=generate(p,t,m,pair_weight)
    def rows(data, cols):
        return '[\n    '+',\n    '.join('⟨'+', '.join(
            str(x) if i<cols or x<10 else packed(x) for i,x in enumerate(row)
        )+'⟩' for row in data)+']'
    print(f'p={p} t={t} omissions={m} nodes={n} edges={len(es)}', flush=True)
    return f"""set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem bound_{p}_{t} : Bound ({base}^16) {t} {m} :=
  checked (n := {n}) (ds := {rows(ds,1)}) (vs := {rows(vs,1)}) (es := {rows(es,3)})
    (by decide +kernel)
"""


# The checker certifies lower bounds at these arguments. No optimality is assumed.
# The first two rows and the first 26 entries of the last row use McNew's
# Table 1 and lists (3), (5). The rest extend the last row.
THRESHOLDS = {
    3: [4,9,16,18,32,36,64,81,96,128,144,192,243,256,288,384,486,512,576,729,
        864,972,1024,1296,1458,1728,1944,2048,2304,2592],
    5: [4,9,16,18,20,25,32,36,50,60,64,75,80,96,100,108,128,144,150,160,
        192,200,225,240,243,256,300,320,324,384],
    7: [4,9,16,18,20,25,28,32,36,49,50,60,64,72,75,81,96,98,100,108,112,126,
        128,144,147,150,160,175,192,196],
}


# Additional ranks are checked separately to preserve the original prefix
# certificates. A smaller weight for two live vertices reduces the tree size.
EXTRA = [
    (5, 400, 31, 2), (5, 432, 32, 2), (5, 480, 33, 2), (5, 500, 34, 3),
    (7, 200, 31, 2), (7, 225, 32, 2),
    (3, 3072, 31, 2), (3, 3888, 32, 2), (3, 4096, 33, 2), (3, 4608, 34, 2),
    (7, 240, 33, 2), (7, 245, 34, 2), (7, 252, 35, 3),
    (5, 512, 35, 3), (5, 576, 36, 3), (5, 625, 37, 2), (7, 256, 36, 3),
    (5, 648, 38, 3), (5, 729, 39, 3), (5, 768, 40, 3),
    (7, 294, 37, 3), (7, 315, 38, 3),
]


def extra_module(index):
    p, t, m, weight = EXTRA[index]
    previous = 'Packed' if index == 0 else extra_name(index - 1)
    return f"""module
public import ChapterOne.Smooth.{previous}

-- Generated by generate_smooth.py --extra. Checked by the Lean kernel.
public section
namespace MasterThesis.SmoothProof

{render(p, t, m, weight)}
end MasterThesis.SmoothProof
"""


def extra_name(index):
    p, t, _, _ = EXTRA[index]
    return f'Rank{p}At{t}'


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extra', action='store_true', help='build only the additional ranks')
    parser.add_argument('--check', action='store_true', help='compare the certificates with disk')
    args = parser.parse_args()

    def emit(path, text):
        if args.check:
            if path.read_text() != text:
                raise SystemExit(f"Certificate differs: {path}")
        else:
            path.write_text(text)

    directory = Path(__file__).parent / 'ChapterOne' / 'Smooth'
    if args.extra:
        for i in range(len(EXTRA)):
            emit(directory / (extra_name(i) + '.lean'), extra_module(i))
        return
    previous = 'Packed'
    for p,seq in THRESHOLDS.items():
        proofs = [render(p,t,m) for m,t in enumerate(seq,1)]
        name = f'Table{p}'
        start = f"""module
public import ChapterOne.Smooth.{previous}

-- Generated by generate_smooth.py. Every table entry is checked in the kernel.
public section
namespace MasterThesis.SmoothProof

@[expose] def steps{p} : List ℕ := {seq}

"""
        text = start + '\n'.join(proofs) + '\nend MasterThesis.SmoothProof\n'
        emit(directory / (name+'.lean'), text)
        previous = name


if __name__=='__main__':
    main()
