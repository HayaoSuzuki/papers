"""Rebuild the two unit propagation traces used in FaceEight.lean.

Run from anc/ with Python 3 and the cadical executable supplied with Lean.
The traces only guide term construction. Lean checks the proof of each
learned clause against the geometric hypotheses.
"""
from itertools import combinations, product
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory


def vertex(x):
    return 1 + sum(a * 8**i for i, a in enumerate(x))


def rows():
    # t and t xor 1 traverse a reflection pair in opposite directions.
    for w in product(range(-2, 8), repeat=4):
        first = next((a for a in w if a < 0), 0)
        if first != -1 or max(w) < 0:
            continue
        code = sum(({-1: 8, -2: 9}.get(x, x)) * 10**i for i, x in enumerate(w))
        yield code, [vertex(tuple(v if v >= 0 else t if v == -1 else t ^ 1
                                  for v in w)) for t in range(8)]
    # Fix one coordinate, let each remaining coordinate use a common pair.
    for i in range(4):
        for t in range(8):
            for a in range(4):
                yield 10000 + 32*i + 4*t + a, [
                    vertex(x[:i] + (t,) + x[i:]) for x in product([2*a, 2*a+1], repeat=3)
                ]


def build(mask, cadical, directory):
    clauses = [None]
    blocks = []
    for code, points in rows():
        blocks.append(code)
        clauses.append(points)
        clauses.extend([-p, -q] for p, q in combinations(points, 2))
    units = len(clauses)
    clauses.append([vertex((0,)*4)])
    clauses.append([vertex(tuple(2 ^ ((mask >> i) & 1) for i in range(4)))])
    first = len(clauses)
    cnf, proof = directory / "face.cnf", directory / "face.lrat"
    with cnf.open("w") as out:
        print("p cnf", 4096, len(clauses)-1, file=out)
        for row in clauses[1:]:
            print(*row, 0, file=out)
    result = run([cadical, "-q", "--no-binary", "--lrat", cnf, proof])
    if result.returncode != 20:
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

    # Negative references are initial clauses. Pack the row and rule
    # (0 for existence, 1..28 for a pair) in a single integer.
    ids = {index: -1-(index-1)%29-29*blocks[(index-1)//29]
           for index in active if 1 <= index < units}
    ids.update({units+i: -300001-i for i in range(2)})
    # Each record contains the learned clause, a zero and its dependencies.
    target = Path(__file__).resolve().parent / "MixedVanDerWaerden" / f"Eight{mask}.rup"
    with target.open("w") as out:
        count = 0
        for index, (clause, deps) in learned.items():
            if index not in active:
                continue
            assert index >= first
            print(*clause, 0, *(ids[d] for d in deps), file=out)
            count += 1
            ids[index] = count


if __name__ == "__main__":
    exe = Path(check_output(["lean", "--print-prefix"], text=True).strip()) / "bin" / "cadical"
    with TemporaryDirectory() as root:
        for m in (1, 3):
            build(m, exe, Path(root))
