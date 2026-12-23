"""Verification of the chains of Proposition 5.3 (computer-assisted part of the proof).

Usage:  python programs/chains.py [N ...] [--data FILE]

Reads the chain data (default: chains.txt next to this program) and verifies the chain for each n given
(default: every n in the file, that is, odd 5 <= n <= 17 and even 6 <= n <= 58).  For each n:
  * the lines of n form a chain: h_{i-1} < h_i for every piece, and consecutive pieces share their
    breakpoint exactly (no gap, no overlap);
  * every Sigma_i is a face sequence with b_0 on its first and last face, and it works on P(n,h) for
    every h in [h_{i-1}, h_i], certified by prism.certify (exact development, exact zero test of the
    coefficients of the sign values, mpmath interval enclosures, parabola-vertex test or bisection);
  * h_0 < h_*(n) and h_k > H_n = (n-1) sin(2 pi/n), decided in interval arithmetic, where
    h_*(n) = 1/(2 sin(pi/(2n))) for odd n (Proposition 3.1) and h_*(n) = h_F(n) for even n (Theorem 3.4);
  * second check, for every piece G(a,c) or K(a,c), independent of the development: the two strict
    inequalities of Theorem 4.2 (for G) or Proposition 4.3 (for K) hold at every h in [h_{i-1}, h_i].
    Both are quadratic in h with coefficients in sigma = sin(2 pi/n), gamma = cos(2 pi/n), enclosed by
    mpmath intervals; positivity on the piece is proved from the values at h_{i-1} and h_i (and, for
    the convex one, the vertex of the parabola), or by bisection.  A piece that fails this check, or on
    which the two checks disagree, makes the chain fail.
Prints one line per n (k, the number of pieces that are not of type G or K, h_0, h_*, H_n, h_k), one
line per n with the number of G/K pieces certified by both checks, and a summary; exit status 0 if
every chain is verified, 1 otherwise.
"""
import argparse
import os
import sys
import time

import mpmath

import prism

IV = prism.IV


def h_star(n):
    """Interval enclosure of the end h_*(n) of the small-height family."""
    if n % 2:
        return 1 / (2 * IV.sin(IV.pi / (2 * n)))
    c = IV.cos(IV.pi / n)
    x8 = (IV.sqrt((1 + c ** 2) ** 2 + 12 * c ** 2) - (1 + c ** 2)) / (6 * c)
    return x8 / IV.sin(IV.pi / n)


def H_large(n):
    """Interval enclosure of H_n = (n-1) sin(2 pi/n) (Corollary 4.4)."""
    return (n - 1) * IV.sin(2 * IV.pi / n)


FAMILY_BISECTION_DEPTH = 50


def _positive_on(q, lo, hi):
    """True if q0 + q1 h + q2 h^2 (interval coefficients, q2 of known sign) is proved > 0 on [lo, hi]."""
    q0, q1, q2 = q
    L, H = IV.mpf(lo), IV.mpf(hi)

    def val(x):
        return q0 + x * (q1 + x * q2)
    if val(L).a > 0 and val(H).a > 0:
        if q2.b < 0:                            # concave: the minimum on [lo, hi] is at an end
            return True
        if q2.a > 0:                            # convex: look at the vertex of the parabola
            vertex = -q1 / (2 * q2)
            if vertex.b < L.a or vertex.a > H.b or (q0 - q1 * q1 / (4 * q2)).a > 0:
                return True
    stack = [(mpmath.mpf(lo), mpmath.mpf(hi), 0)]
    while stack:                                # bisection in interval arithmetic
        x, y, depth = stack.pop()
        v = val(IV.mpf([x, y]))
        if v.a > 0:
            continue
        if v.b <= 0 or depth >= FAMILY_BISECTION_DEPTH:
            return False
        mid = (x + y) / 2
        stack += [(x, mid, depth + 1), (mid, y, depth + 1)]
    return True


def family_check(n, name, lo, hi):
    """Second check of a piece name = 'G(a,c)' or 'K(a,c)' on [lo, hi], from the inequalities of
    Theorem 4.2 (G: 0 < Phi < h(1 - gamma) + sigma min(a,c)) or Proposition 4.3
    (K: h < Phi < h(2 - gamma) + a sigma), Phi = a c sigma - h^2 sigma - h gamma (a + c).
    Uses neither the development nor prism.certify.  Returns (ok, reason)."""
    a, c = (int(x) for x in name[2:-1].split(','))
    sg, gm = IV.sin(2 * IV.pi / n), IV.cos(2 * IV.pi / n)
    if name[0] == 'G':
        quads = (('Phi > 0', (a * c * sg, -gm * (a + c), -sg)),
                 ('Phi < h(1-gamma) + sigma min(a,c)', (sg * min(a, c) - a * c * sg, gm * (a + c) + 1 - gm, sg)))
    else:
        quads = (('Phi > h', (a * c * sg, -gm * (a + c) - 1, -sg)),
                 ('Phi < h(2-gamma) + a sigma', (a * sg - a * c * sg, gm * (a + c) + 2 - gm, sg)))
    for label, q in quads:
        if not _positive_on(q, lo, hi):
            return False, 'inequality %s not proved' % label
    return True, ''


def read_chains(path):
    """{n: [(h_lo_text, h_hi_text, sequence_text), ...]} in file order."""
    chains = {}
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if not line or line.startswith('#'):
                continue
            n, lo, hi, seq = line.split(None, 3)
            chains.setdefault(int(n), []).append((lo, hi, seq))
    return chains


def verify_chain(n, pieces):
    """Verify one chain.  Returns (ok, list of failure messages, summary dict)."""
    fails = []
    other = family = twice = 0
    for i, (lo_t, hi_t, seq) in enumerate(pieces, 1):
        lo, hi = float(lo_t), float(hi_t)
        if not lo < hi:
            fails.append('piece %d: h_%d = %s is not below h_%d = %s' % (i, i - 1, lo_t, i, hi_t))
            continue
        if i > 1 and lo != float(pieces[i - 2][1]):
            kind = 'gap' if lo > float(pieces[i - 2][1]) else 'overlap'
            fails.append('piece %d: %s between %s and %s' % (i, kind, pieces[i - 2][1], lo_t))
        try:
            faces = prism.parse_sequence(n, seq)
        except ValueError as exc:
            fails.append('piece %d: %s' % (i, exc))
            continue
        name = prism.family_member(n, faces)
        if name is None:
            other += 1
        ok, why = prism.certify(n, faces, lo, hi)
        if not ok:
            fails.append('piece %d %s on [%s, %s]: %s' % (i, seq, lo_t, hi_t, why))
        if name is not None:
            family += 1
            ok2, why2 = family_check(n, name, lo, hi)
            twice += ok and ok2
            if not ok2:
                fails.append('piece %d %s on [%s, %s]: %s (%s)' % (
                    i, seq, lo_t, hi_t, why2, 'Theorem 4.2' if name[0] == 'G' else 'Proposition 4.3'))
            if ok != ok2:
                fails.append('piece %d %s on [%s, %s]: development check %s, inequality check %s' % (
                    i, seq, lo_t, hi_t, 'passed' if ok else 'failed', 'passed' if ok2 else 'failed'))
    hs, Hn = h_star(n), H_large(n)
    h0, hk = float(pieces[0][0]), float(pieces[-1][1])
    if not (IV.mpf(h0) - hs).b < 0:
        fails.append('h_0 = %s is not below h_*(%d)' % (pieces[0][0], n))
    if not (IV.mpf(hk) - Hn).a > 0:
        fails.append('h_k = %s is not above H_%d' % (pieces[-1][1], n))
    info = dict(k=len(pieces), other=other, family=family, twice=twice, h0=h0, hk=hk,
                hstar=float(mpmath.mpf(hs.mid)), Hn=float(mpmath.mpf(Hn.mid)))
    return not fails, fails, info


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('n', nargs='*', type=int, help='values of n (default: all n in the data file)')
    ap.add_argument('--data', default=os.path.join(os.path.dirname(os.path.abspath(__file__)), 'chains.txt'))
    args = ap.parse_args()
    chains = read_chains(args.data)
    ns = args.n or sorted(chains, key=lambda n: (n % 2 == 0, n))
    total_k = total_other = total_family = total_twice = 0
    all_ok = True
    for n in ns:
        t0 = time.time()
        if n not in chains:
            print('n=%d: no chain in the data file' % n)
            all_ok = False
            continue
        ok, fails, info = verify_chain(n, chains[n])
        total_k += info['k']
        total_other += info['other']
        total_family += info['family']
        total_twice += info['twice']
        all_ok &= ok
        print('n=%-2d k=%-3d not G/K=%d  h_0=%.6f < h_*=%.6f  H_n=%.6f < h_k=%.6f  %s  (%.1f s)' % (
            n, info['k'], info['other'], info['h0'], info['hstar'], info['Hn'], info['hk'],
            'VERIFIED' if ok else 'FAILED', time.time() - t0))
        if info['k'] == 1:
            print('      single piece %s on [%s, %s]' % (chains[n][0][2], chains[n][0][0], chains[n][0][1]))
        print('      G/K pieces certified by both checks (development; Theorem 4.2 / Proposition 4.3): %d of %d'
              % (info['twice'], info['family']))
        for f in fails:
            print('      FAIL: ' + f)
        sys.stdout.flush()
    print('chains: %d, face sequences: %d, not of type G or K: %d' % (len(ns), total_k, total_other))
    print('pieces of type G or K: %d, certified by both checks: %d' % (total_family, total_twice))
    print('RESULT: ' + ('all chains verified' if all_ok else 'FAILED'))
    return 0 if all_ok else 1


if __name__ == '__main__':
    sys.exit(main())
