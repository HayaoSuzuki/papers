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


def generate(p, t, m):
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
    jumps = defaultdict(int)
    yes = [0]*len(vs)
    no = [0]*len(vs)
    chosen = defaultdict(int)
    nodes = 0

    def visit(present, absent, forced_edges, constraints):
        nonlocal nodes
        row = nodes
        nodes += 1
        mask = 1 << row
        for word, output in ((present,yes),(absent,no)):
            while word:
                bit = word & -word
                output[bit.bit_length()-1] |= mask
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
                weight = 8 if a.bit_count()==2 else 1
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
                chosen[e] |= mask
        else:
            assert freq, (p,t,m,present,absent)
            branch = max(freq, key=freq.get)
            visit(present|branch, absent, forced_edges, live)
            jumps[nodes-row] |= mask
            visit(present, absent|branch, forced_edges, [e for e in live if not e&branch])

    visit(0,0,[],list(edges))
    return nodes, list(jumps.items()), list(zip(vs,yes,no)), [(*edges[e],m) for e,m in chosen.items()]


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
    for x in range(digits-1,-1,-1):
        digit = (n>>(6*x))&63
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


def render(p,t,m):
    base = {3:6,5:30,7:210}[p]
    n,ds,vs,es=generate(p,t,m)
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


def main():
    directory = Path(__file__).parent / 'ChapterOne' / 'Smooth'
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
        (directory / (name+'.lean')).write_text(text)
        previous = name


if __name__=='__main__':
    main()
