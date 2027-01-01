"""Cross-check the joint and single-diagonal enumerations."""
import csv
from pathlib import Path


def read_table(name):
    with Path(__file__).with_name(name).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    joint, forced = read_table("joint.csv"), read_table("forced.csv")
    assert len(joint) == len(forced) == 29
    keys = ("vertices", "cap", "states", "shared_reachable_pairs", "min1")
    old = ("N", "h", "states", "shared_reachable_pairs", "forced_pairs")
    fields = ["all_together"] + [f"min{k}" for k in range(1, 7)]
    for x, y in zip(joint, forced):
        assert all(int(x[i]) == int(y[j]) for i, j in zip(keys, old)), (x, y)
        assert sum(int(x[k]) for k in fields) == int(x["shared_reachable_pairs"])
    counts = [sum(int(x[k]) for x in joint) for k in fields]
    assert counts == [28482301, 3487, 2408, 1384, 268, 0, 0]
    print("PASS: all 29 graphs agree on shared pairs and individual obstructions.")
    print("Total", sum(counts), "all feasible", counts[0], "individual", counts[1],
          "joint only", sum(counts[2:]))


if __name__ == "__main__":
    main()
