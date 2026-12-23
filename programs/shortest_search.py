"""Exhaustive search for closed saddle connections at b_0 on P(n,1) up to a length bound (Section 9).

Usage:  python programs/shortest_search.py [--n N ...] [--L LENGTH] [--out FILE]

Without --n it runs n = 3, 5, 6, ..., 16 with the bounds L_n of Table 5 of the paper (40 for n = 3, 12
for 5 <= n <= 10, then 13, 14, 16, 17, 18, 19 for n = 11, ..., 16); --L overrides the bound for every n.
For each n it writes a block

    n=<n> L=<L_n> wedges=<count> exact_tests=<count> exact_zeros=<count> connections=<count>
    <length>  <faces crossed, from b_0 to b_0>

listing every oriented closed saddle connection at b_0 of length at most L_n (length to 9 decimals),
sorted by length and then by face list.  The output is the input of certify_shortest.py.

Method.  All edges have length 1 at h = 1, so every vertex of a development is an integer combination
of the unit vectors z^d, z = exp(i pi/(2n)), d mod 4n; positions are integer vectors over z^0..z^(2n-1)
(with z^(2n) = -1).  The search starts at the corner b_0 of each of the three faces that contain b_0,
with the open wedge of directions between the two edges at that corner, and follows the geodesics
face by face.  In the current face, the vertices strictly inside the wedge are the first vertices met
in their directions (the part of the wedge before this face contains no vertex); each of them is
recorded as a saddle connection if it is not farther than L, and is a closed one if it is b_0.  These
directions split the wedge into open sub-wedges; each sub-wedge leaves the face through one edge, and
it is followed into the adjacent face unless the whole exit edge is farther than L + 10^-6 from b_0.
Every orientation test (sign of Im(conj(a) b) for two positions a, b) is decided in floating point
with a rigorous error bound, and, when the bound does not decide, exactly: the zero test in Z[z] by
reduction modulo the cyclotomic polynomial Phi_{4n}, and the sign of a nonzero value by interval
arithmetic of increasing precision.  The distances used for the length bound are floating-point
values; the safety margin 10^-6 covers their rounding errors.
"""
import argparse
import math
import sys
import time
from functools import cmp_to_key, lru_cache

import mpmath

PAPER_BOUNDS = {3: 40, 5: 12, 6: 12, 7: 12, 8: 12, 9: 12, 10: 12, 11: 13, 12: 14, 13: 16, 14: 17,
                15: 18, 16: 19}
MARGIN = 1e-6      # safety margin of the length bound for discarding a wedge
HIT_SLACK = 1e-9   # a vertex at float distance <= L + HIT_SLACK is reported


@lru_cache(maxsize=None)
def cyclotomic(m):
    """Integer coefficients (lowest degree first) of Phi_m, by division of x^m - 1."""
    num = [-1] + [0] * (m - 1) + [1]
    for d in range(1, m):
        if m % d == 0:
            den = cyclotomic(d)
            dd = len(den) - 1
            quo = [0] * (len(num) - dd)
            for i in range(len(num) - 1, dd - 1, -1):
                quo[i - dd] = co = num[i]
                for j in range(dd + 1):
                    num[i - dd + j] -= co * den[j]
            num = quo
    return tuple(num)


class Prism:
    """Faces, adjacency and exact orientation tests for P(n,1)."""

    def __init__(self, n):
        self.n = n
        self.M = 4 * n
        # faces: 0 = B, 1 = T, 2 + j = S_j; vertices: b_j = j, t_j = n + j; counterclockwise from outside
        self.faces = [[(-k) % n for k in range(n)], [n + k for k in range(n)]]
        self.faces += [[j, (j + 1) % n, n + (j + 1) % n, n + j] for j in range(n)]
        self.turn = [4, 4] + [n] * n            # 2 pi/n and pi/2 in units of pi/(2n)
        edge_at = {}
        for f, V in enumerate(self.faces):
            for k in range(len(V)):
                edge_at[(V[k], V[(k + 1) % len(V)])] = (f, k)
        # across edge k of face f (V[k] -> V[k+1]) lies face g, where the edge is V'[k'] -> V'[k'+1] reversed
        self.adjacent = [[edge_at[(V[(k + 1) % len(V)], V[k])] for k in range(len(V))] for V in self.faces]
        with mpmath.workprec(100):               # cos, sin of k pi/(2n), correctly rounded to double
            self.cos = [float(mpmath.cos(mpmath.mpf(k) * mpmath.pi / (2 * n))) for k in range(2 * n)]
            self.sin = [float(mpmath.sin(mpmath.mpf(k) * mpmath.pi / (2 * n))) for k in range(2 * n)]
        self.phi = cyclotomic(self.M)
        self.exact_tests = self.exact_zeros = 0

    def name(self, f):
        return 'B' if f == 0 else 'T' if f == 1 else 'S%d' % (f - 2)

    # positions -----------------------------------------------------------
    def point(self, c):
        """(coefficients, x, y, error bound of x and y, l1 norm).  x = fsum of the correctly rounded
        products of exact integers with the correctly rounded cos values: |error| <= 3 * 2^-53 * l1."""
        l1 = float(sum(abs(v) for v in c))
        x = math.fsum(v * self.cos[k] for k, v in enumerate(c) if v)
        y = math.fsum(v * self.sin[k] for k, v in enumerate(c) if v)
        return (c, x, y, 4e-16 * l1, l1)

    def step(self, p, d):
        """p + z^d."""
        c = list(p[0])
        d %= self.M
        if d < 2 * self.n:
            c[d] += 1
        else:
            c[d - 2 * self.n] -= 1
        return self.point(tuple(c))

    def develop(self, g, k, P, d):
        """Positions of the vertices of face g when vertex k is at P and edge k has direction d."""
        V = self.faces[g]
        m = len(V)
        pos = [None] * m
        pos[k] = P
        for s in range(1, m):
            P = self.step(P, d + (s - 1) * self.turn[g])
            pos[(k + s) % m] = P
        return pos

    # orientation ---------------------------------------------------------
    def orient(self, a, b):
        """Sign of Im(conj(a) b), i.e. +1 if b lies to the left of a."""
        _, ax, ay, ea, la = a
        _, bx, by, eb, lb = b
        v = ax * by - ay * bx
        bound = 2 * (ea * lb + la * eb + ea * eb) + 5e-16 * (la + ea) * (lb + eb) + 1e-300
        if v > bound:
            return 1
        if v < -bound:
            return -1
        return self.exact_orient(a[0], b[0])

    def exact_orient(self, a, b):
        self.exact_tests += 1
        n, M = self.n, self.M
        w = {}                                   # conj(a) b = sum_e w_e z^e
        for j, aj in enumerate(a):
            if aj:
                for k, bk in enumerate(b):
                    if bk:
                        w[k - j] = w.get(k - j, 0) + aj * bk
        # Im(conj(a) b) = 0  iff  sum_e w_e (z^e - z^-e) = 0 in Z[z]: reduce modulo Phi_{4n}
        poly = [0] * M
        for e, c in w.items():
            poly[e % M] += c
            poly[(-e) % M] -= c
        deg = len(self.phi) - 1
        for i in range(M - 1, deg - 1, -1):
            co = poly[i]
            if co:
                for j in range(deg + 1):
                    poly[i - deg + j] -= co * self.phi[j]
        if not any(poly[:deg]):
            self.exact_zeros += 1
            return 0
        prec = 64
        while True:                              # nonzero: interval evaluation until the sign is decided
            mpmath.iv.prec = prec
            v = mpmath.iv.mpf(0)
            for e, c in w.items():
                if c:
                    v += c * mpmath.iv.sin(mpmath.iv.pi * e / (2 * n))
            if v.a > 0 or v.b < 0:
                return 1 if v.a > 0 else -1
            prec *= 2


def segment_distance(a, b):
    """Floating-point distance from the origin to the segment [a, b]."""
    dx, dy = b[1] - a[1], b[2] - a[2]
    t = -(a[1] * dx + a[2] * dy) / (dx * dx + dy * dy)
    t = min(1.0, max(0.0, t))
    return math.hypot(a[1] + t * dx, a[2] + t * dy)


def search(n, L):
    P = Prism(n)
    hits = []
    stats = {'wedges': 0}
    sys.setrecursionlimit(100000)

    def explore(path, f, pos, dirs, entry, lo, hi, initial):
        """Wedge (lo, hi) (open, counterclockwise from lo to hi) entering face f through edge `entry`;
        in the initial faces `entry` is the index of the corner b_0."""
        stats['wedges'] += 1
        V = P.faces[f]
        m = len(V)
        skip = {entry} if initial else {entry, (entry + 1) % m}
        inside = [i for i in range(m) if i not in skip
                  and P.orient(lo, pos[i]) > 0 and P.orient(pos[i], hi) > 0]
        # sort by direction (exact orientation tests: the wedge is narrower than pi, so this is a total
        # preorder); of collinear vertices only the nearest one is met
        inside.sort(key=cmp_to_key(lambda i, j: -P.orient(pos[i], pos[j])))
        blocks = []
        for i in inside:
            d = math.hypot(pos[i][1], pos[i][2])
            if blocks and P.orient(pos[blocks[-1][0]], pos[i]) == 0:
                if d < blocks[-1][1]:
                    blocks[-1] = (i, d)
                continue
            blocks.append((i, d))
        for i, d in blocks:
            if V[i] == 0 and d <= L + HIT_SLACK:
                hits.append((d, ','.join(P.name(g) for g in path)))
        bounds = [lo] + [pos[i] for i, _ in blocks] + [hi]
        for w in range(len(bounds) - 1):
            p, q = bounds[w], bounds[w + 1]
            r = P.point(tuple(x + y for x, y in zip(p[0], q[0])))   # a direction inside the sub-wedge
            exits = [i for i in range(m) if (initial or i != entry)
                     and P.orient(r, pos[i]) * P.orient(r, pos[(i + 1) % m]) < 0]
            assert len(exits) == 1, 'exit edge'
            ex = exits[0]
            a, b = pos[ex], pos[(ex + 1) % m]
            if segment_distance(a, b) > L + MARGIN:
                continue
            g, k = P.adjacent[f][ex]
            d = dirs[ex] + 2 * n                 # the edge is traversed in the opposite direction
            npos = P.develop(g, k, b, d)
            mg = len(P.faces[g])
            ndirs = [0] * mg
            for s in range(mg):
                ndirs[(k + s) % mg] = (d + s * P.turn[g]) % P.M
            explore(path + [g], g, npos, ndirs, k, p, q, False)

    origin = P.point(tuple([0] * (2 * n)))
    for f, V in enumerate(P.faces):
        if 0 in V:
            k = V.index(0)
            m = len(V)
            pos = P.develop(f, k, origin, 0)
            dirs = [0] * m
            for s in range(m):
                dirs[(k + s) % m] = (s * P.turn[f]) % P.M
            explore([f], f, pos, dirs, k, pos[(k + 1) % m], pos[(k - 1) % m], True)
    hits.sort(key=lambda t: (round(t[0], 9), t[1]))
    return hits, stats['wedges'], P.exact_tests, P.exact_zeros


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--n', type=int, nargs='+', default=sorted(PAPER_BOUNDS))
    ap.add_argument('--L', type=float, help='length bound for every n (default: L_n of the paper)')
    ap.add_argument('--out', help='output file (default: standard output)')
    args = ap.parse_args()
    out = open(args.out, 'w', newline='\n') if args.out else sys.stdout
    for n in args.n:
        if n < 3:
            ap.error('n must be at least 3')
        L = args.L if args.L is not None else PAPER_BOUNDS.get(n)
        if L is None:
            ap.error('no bound L_n in the paper for n = %d; give --L' % n)
        t0 = time.time()
        hits, wedges, exact, zeros = search(n, L)
        out.write('n=%d L=%g wedges=%d exact_tests=%d exact_zeros=%d connections=%d\n'
                  % (n, L, wedges, exact, zeros, len(hits)))
        for d, seq in hits:
            out.write('%.9f  %s\n' % (d, seq))
        out.flush()
        shortest = ('shortest %.6f' % hits[0][0]) if hits else 'none'
        print('n=%d L=%g: %d connections, %s (%.1f s)' % (n, L, len(hits), shortest, time.time() - t0),
              file=sys.stderr if out is sys.stdout else sys.stdout)
    if args.out:
        out.close()


if __name__ == '__main__':
    main()
