"""Regenerate the five Lean refutations for projection triples.

Run in anc/ with Python 3 and Lean's CaDiCaL executable. A trace starts
with a table of atoms and a list of used clauses with the rule and its
arguments. The last section lists learned clauses and propagation hints.
The script only supplies proof search. StarReplay.lean builds ordinary
proof terms from the rule applications and the hints.
"""
from functools import cache
from itertools import combinations, product
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory


def cell(x):
    return 1 + sum(a * 8**i for i, a in enumerate(x))


def formula(case):
    star = case <= 3
    width = 2 if star else 3
    atoms = {}
    clauses = [None]
    rules = [None]

    def add(lits, *rule):
        clauses.append(lits)
        rules.append(rule)

    def new(*atom):
        v = 4097 + len(atoms)
        atoms[v] = atom
        return v

    @cache
    def tag(r, i, t):
        return new(r, i, t)

    for r in range(width):
        for i in range(4):
            add([tag(r, i, t) for t in range(8)], 0, r, i)
            for u, v in combinations(range(8), 2):
                add([-tag(r, i, u), -tag(r, i, v)], 1, r, i, u, v)
    if star:
        for i in range(4):
            for t in range(8):
                add([-tag(0, i, t), -tag(1, i, t)], 2, i, t)

    @cache
    def witnesses(w, j):
        # A star changes one of the three retained letters. A lift uses
        # the projection of one of its three full words.
        candidates = []
        for r in range(4 if star else 3):
            if star and r == j:
                continue

            def value(i, t):
                return tag(int(i == r) if star else r, i, t)

            v = new(*w, j, r)
            for i in range(4):
                if i != j and w[i] < 8:
                    add([-v, value(i, w[i])], 3, *w, j, r, i)
            moving = [i for i in range(4) if w[i] >= 8]
            for i, l in combinations(moving, 2):
                for t in range(8):
                    u = t ^ (w[i] != w[l])
                    add([-v, -value(i, t), value(l, u)], 4, *w, j, r, i, l, t, u)
                    add([-v, -value(l, u), value(i, t)], 4, *w, j, r, l, i, u, t)
            candidates.append(v)
        return candidates

    # 8 means t and 9 means t xor 1. A fixed entry is its own code.
    for w in product((9, 8, *range(8)), repeat=4):
        if next((a for a in w if a >= 8), None) != 8:
            continue
        points = {}
        for t in range(8):
            x = [a if a < 8 else t ^ (a == 9) for a in w]
            if len({v // 2 for v in x}) <= 2:
                points[t] = cell(x)
        if len(points) < 2:
            continue
        if len(points) == 8:
            add(list(points.values()), 5, *w)
        for j in range(4):
            if w[j] >= 8:
                continue
            candidates = witnesses(w[:j] + (0,) + w[j+1:], j)
            for x, y in combinations(points, 2):
                add([-points[x], -points[y], *candidates], 6, *w, j, x, y)

    for j in range(4):
        for u in range(8):
            for a in range(4):
                block = [cell(x[:j] + (u,) + x[j:])
                         for x in product([2*a, 2*a+1], repeat=3)]
                add(block + [tag(r, j, u) for r in range(width)], 7, j, u, a)

    if not star:
        d = case - 3
        add([cell((0, 0, 0, 0))], 10)
        add([cell(tuple(int(i < d) for i in range(4)))], 11)
        for j in range(d, 4):
            r = j - d
            for k in range(d, 4):
                if k != j:
                    add([tag(r, k, 0)], 12, j, k)
                else:
                    for v in range(0, 8, 2):
                        add([-tag(r, k, v)], 13, j, v)
            if d == 2:
                for v in range(8):
                    add([-tag(r, 0, v), tag(r, 1, v)], 14, j, v)
        if d == 2:
            # The unused marker and its opposite are not the signs of
            # either endpoint. If the last two signs agree, the first
            # two must therefore differ.
            for s in range(2):
                for b in range(2):
                    for m in range(s, 8, 2):
                        for t in range(s, 8, 2):
                            add([-tag(2, 2, m), -tag(2, 3, t)] +
                                [tag(2, j, v) for j in range(2) for v in range(b, 8, 2)],
                                15, m, t, b)
        return atoms, clauses, rules

    for i in range(4):
        for t in range(1, 8, 2):
            add([-tag(0, i, t)], 8, i, t)

    # The last clauses are the hypotheses of the normalized case.
    def given(r, i, t):
        add([tag(r, i, t)], 9, r, i, t)

    given(0, 0, 0)
    if case == 1:
        given(0, 1, 2)
    if case == 2:
        given(1, 0, 2)
    if case != 1:
        for i in range(4):
            given(0, i, 0)
    if case == 3:
        for i in range(4):
            given(1, i, 1)
    return atoms, clauses, rules


def build(case, exe, directory):
    atoms, clauses, rules = formula(case)
    cnf, proof = directory / "star.cnf", directory / "star.lrat"
    with cnf.open("w") as out:
        print("p cnf", max(atoms), len(clauses)-1, file=out)
        for row in clauses[1:]:
            print(*row, 0, file=out)
    seed = 5 if case == 5 else 0
    if run([exe, f"--seed={seed}", "-n", "-q", "--lrat", "--no-binary", cnf, proof]).returncode != 20:
        raise RuntimeError("expected a refutation")
    learned = {}
    for line in proof.read_text().splitlines():
        if " d " in line:
            continue
        index, *words = map(int, line.split())
        cut = words.index(0)
        learned[index] = (words[:cut], words[cut+1:-1])
    last = max(learned)
    assert not learned[last][0]
    active = {last}
    for index in reversed(learned):
        if index in active:
            active.update(learned[index][1])
    base = sorted(active - learned.keys())
    used = {abs(t) for i in active
            for t in (learned[i][0] if i in learned else clauses[i])}
    target = Path(__file__).resolve().parent / "MixedVanDerWaerden" / f"Star{case}.rup"
    with target.open("w") as out:
        for v in sorted(used & atoms.keys()):
            print(v, *atoms[v], file=out)
        print(file=out)
        ids = {}
        for n, i in enumerate(base, 1):
            ids[i] = -n
            lits = clauses[i]
            if rules[i][0] == 7:
                n_tags = 2 if case <= 3 else 3
                lits = lits[-n_tags:] + lits[:-n_tags]  # block_clause takes the tags first
            print(*rules[i], "|", *lits, file=out)
        print(file=out)
        count = 0
        for index, (lits, hints) in learned.items():
            if index in active:
                print(*lits, 0, *(ids[d] for d in hints), file=out)
                count += 1
                ids[index] = count


if __name__ == "__main__":
    cadical = Path(check_output(["lean", "--print-prefix"], text=True).strip()) / "bin" / "cadical"
    with TemporaryDirectory() as root:
        for case in range(1, 6):
            build(case, cadical, Path(root))
