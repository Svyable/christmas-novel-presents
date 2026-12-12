#!/usr/bin/env python3
"""Valuable tests: positive, falsifier, boundary. Guards survive python3 -O."""
import itertools, random

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

# Present 1 pair-swap
swap = lambda n: n + 1 if n % 2 == 0 else n - 1
for n in range(2000):
    check(swap(n) != n, "self gift")
    check(swap(swap(n)) == n, "involution")
    check(n + swap(n) == 4 * (n // 2) + 1, "pair sum")
check(swap(0) == 1 and swap(1) == 0, "boundary pair")

# Present 2 ribbon deficit
rng = random.Random(12)
for _ in range(2000):
    r = rng.randrange(0, 20)
    l = [rng.randrange(0, r + 1) if r else 0 for _ in range(rng.randrange(0, 12))]
    check(sum(l) <= len(l) * r, "ribbon bound")
    if len(l) * r < 50:
        check(sum(l) < 50, "deficit obstruction")
check(sum([6] * 4) == 24, "sharp boundary")
check(not (13 <= sum([3, 4, 5])), "falsifier cover")

# Present 3 ornament moment
def moment(os): return sum(p * w for p, w in os)
def weight(os): return sum(w for _, w in os)
for _ in range(2000):
    os = [(rng.randrange(-9, 10), rng.randrange(-5, 6)) for _ in range(rng.randrange(0, 8))]
    check(moment([(-p, w) for p, w in os]) == -moment(os), "mirror")
    t = rng.randrange(-7, 8)
    check(moment([(p + t, w) for p, w in os]) == moment(os) + t * weight(os), "shift price")
check(moment([(2, 3), (-1, 6)]) == 0, "balanced boundary")
check(moment([(2, 3)]) != 0, "single falsifier")

# Present 4 garland parity
def flip(n, b):
    for _ in range(n): b = not b
    return b
for k in range(500):
    check(flip(2 * k, True) is True, "even closes")
    check(flip(2 * k + 1, True) is False, "odd flips")
check(flip(25, True) is False and flip(26, True) is True, "boundary parity")

print("PASS christmas-novel-presents: positive/falsifier/boundary")
