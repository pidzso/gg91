"""Controls for the developer (prism.py) and the chain verifier (chains.py).

Usage:  python programs/controls.py

Anchors: the developer reproduces facts proved by hand in the paper.
  1. Family O = B,S_m,T,S_0 (Proposition 3.1) for n = 5 and 7 works for h < 1/(2 sin(pi/(2n))) and not
     beyond: certified on [10^-3, (1 - 10^-9) h_*], and exact failure at the double just above
     (1 + 10^-9) h_*.
  2. G(2,2) = S_0,S_1,T,S_2,S_3 on the box P(4,h) (Proposition 7.1) works exactly on (1,2): exact
     failure at h = 1 and h = 2 and just outside, exact success at 3/2, certified on [1 + 2^-30, 2 - 2^-30].
  3. W_1 = S_0,S_1,S_2,T,S_0 on P(3,1) (Section 6) works, with |D|^2 = 12 + 3 sqrt 3 exactly;
     O = B,S_1,T,S_0 on P(3,1) fails, because its line passes through t_1 (an exact zero sign value).
  3b. Family F_m (Theorem 3.4) for n = 4, 6, 8, 10, 20, 58 works for h < h_F(n) and not beyond:
     certified on [10^-3, (1 - 10^-9) h_F(n)], and exact failure at the double just above
     (1 + 10^-9) h_F(n).
  3c. V_k = (S_0,S_1,S_2)^k,S_0,S_1,T,S_2 on P(3,h) (Proposition 6.1) for k = 0, 1, 2 works exactly on
     (alpha_k, beta_k): certified on [(1 + 10^-9) alpha_k, (1 - 10^-9) beta_k], and exact failure at the
     doubles just below (1 - 10^-9) alpha_k and just above (1 + 10^-9) beta_k.
Negative controls: the chain verifier rejects damaged chains.
  4. A piece extended beyond its range of validity (first piece down to h_0/2, last piece up to h_k + 1).
  5. A sequence with one wrong face (in an explicit sequence and in a written-out G(a,c)).
  6. A chain with a gap between two consecutive pieces, h_0 above h_*(n), and h_k below H_n.
  4c, 4d. The pieces of 4 (both of type K) are also rejected by the second check of chains.py, the
     inequalities of Proposition 4.3.
  7. The comparison of the two checks is enforced: with the second check replaced by one that accepts
     everything, the damaged chain of 4a is rejected with a disagreement; with one that rejects
     everything, the undamaged chain is rejected.
Each control prints PASS or FAIL; the last line is a summary, and the exit status is 0 if all pass.
"""
import os
import sys
from fractions import Fraction

import mpmath

import chains
import prism

RESULTS = []


def check(label, condition, detail=''):
    RESULTS.append(bool(condition))
    print('%s  %s%s' % ('PASS' if condition else 'FAIL', label, ('  [' + detail + ']') if detail else ''))


def anchors():
    for n in (5, 7):
        m = (n - 1) // 2
        O = prism.parse_sequence(n, 'B,S%d,T,S0' % m)
        hs = float(1 / (2 * mpmath.sin(mpmath.pi / (2 * n))))
        ok, why = prism.certify(n, O, 1e-3, hs * (1 - 1e-9))
        check('O works on [0.001, (1-1e-9) h_*] for n=%d (h_* = %.12f)' % (n, hs), ok, why)
        ok, why = prism.works_at(n, O, Fraction(hs * (1 + 1e-9)))
        check('O fails at (1+1e-9) h_* for n=%d' % n, not ok, why)
    G22 = prism.parse_sequence(4, 'G(2,2)')
    for h, expect in ((Fraction(1), False), (Fraction(2), False), (Fraction(3, 2), True),
                      (1 - Fraction(1, 2 ** 30), False), (2 + Fraction(1, 2 ** 30), False)):
        ok, why = prism.works_at(4, G22, h)
        check('G(2,2) on P(4,%s): works = %s' % (h, expect), ok == expect, why)
    ok, why = prism.certify(4, G22, 1 + 2.0 ** -30, 2 - 2.0 ** -30)
    check('G(2,2) certified on [1 + 2^-30, 2 - 2^-30]', ok, why)
    W1 = prism.parse_sequence(3, 'S0,S1,S2,T,S0')
    ok, why = prism.works_at(3, W1, 1)
    check('W_1 works on P(3,1)', ok, why)
    dev = prism.Development(3, W1)
    # sqrt 3 = 2 cos(pi/6) = z + z^-1 for z = exp(i pi/6)
    check('W_1 on P(3,1): |D|^2 = 12 + 3 sqrt 3 exactly', dev.length_squared_is(1, {0: 12, 1: 3, -1: 3}),
          '|D| = %s' % mpmath.nstr(dev.length(1), 12))
    ok, why = prism.works_at(3, prism.parse_sequence(3, 'B,S1,T,S0'), 1)
    check('O = B,S1,T,S0 fails on P(3,1) with an exact zero', not ok and 'signs' in why and ' 0' in why, why)
    with mpmath.workdps(40):
        for n in (4, 6, 8, 10, 20, 58):
            m = n // 2
            F = prism.parse_sequence(n, 'B,S%d,T,S%d,B,S%d,S%d,T,S0,B,S%d,T,S0' % (m - 1, n - 1, m, m - 1, m))
            c = mpmath.cos(mpmath.pi / n)
            x8 = (mpmath.sqrt((1 + c * c) ** 2 + 12 * c * c) - (1 + c * c)) / (6 * c)
            hF = float(x8 / mpmath.sin(mpmath.pi / n))
            ok, why = prism.certify(n, F, 1e-3, hF * (1 - 1e-9))
            check('F_%d works on [0.001, (1-1e-9) h_F] for n=%d (h_F = %.12f)' % (m, n, hF), ok, why)
            ok, why = prism.works_at(n, F, Fraction(hF * (1 + 1e-9)))
            check('F_%d fails at (1+1e-9) h_F for n=%d' % (m, n), not ok, why)
        for k in (0, 1, 2):
            V = prism.parse_sequence(3, 'S0,S1,S2,' * k + 'S0,S1,T,S2')
            r3 = mpmath.sqrt(3)
            al = float((r3 * k + mpmath.sqrt(3 * k * k + 12 * k + 4)) / 2)
            be = float((r3 * (k + 1) + mpmath.sqrt(3 * (k + 1) ** 2 + 12 * k + 8)) / 2)
            ok, why = prism.certify(3, V, al * (1 + 1e-9), be * (1 - 1e-9))
            check('V_%d works on [(1+1e-9) alpha_%d, (1-1e-9) beta_%d] = [%.9f, %.9f]' % (k, k, k, al, be),
                  ok, why)
            ok, why = prism.works_at(3, V, Fraction(al * (1 - 1e-9)))
            check('V_%d fails at (1-1e-9) alpha_%d' % (k, k), not ok, why)
            ok, why = prism.works_at(3, V, Fraction(be * (1 + 1e-9)))
            check('V_%d fails at (1+1e-9) beta_%d' % (k, k), not ok, why)


def rejects(label, n, pieces, reason):
    """The verifier must reject the chain, with a failure message containing `reason`."""
    ok, fails, _ = chains.verify_chain(n, pieces)
    hit = [f for f in fails if reason in f]
    check(label, not ok and hit, hit[0] if hit else '; '.join(fails) or 'accepted')


def negative_controls(data):
    ch = chains.read_chains(data)
    p6 = list(ch[6])
    ok, fails, _ = chains.verify_chain(6, p6)
    check('undamaged chain for n=6 is accepted', ok, '; '.join(fails))
    lo, hi, seq = p6[0]
    first_bad = [(repr(float(lo) / 2), hi, seq)] + p6[1:]
    rejects('4a: first piece %s extended down to h_0/2' % seq, 6, first_bad, 'condition (1)')
    rejects('4c: first piece %s extended down to h_0/2, rejected by the second check' % seq, 6, first_bad,
            'inequality')
    lo, hi, seq = p6[-1]
    last_bad = p6[:-1] + [(lo, repr(float(hi) + 1), seq)]
    rejects('4b: last piece %s extended up to h_k + 1' % seq, 6, last_bad, 'condition (1)')
    rejects('4d: last piece %s extended up to h_k + 1, rejected by the second check' % seq, 6, last_bad,
            'inequality')
    i = next(j for j, p in enumerate(p6) if not p[2].startswith(('G', 'K')))
    lo, hi, seq = p6[i]
    faces = seq.split(',')
    k = next(j for j, f in enumerate(faces) if f.startswith('S') and j > 0)
    faces[k] = 'S%d' % ((int(faces[k][1:]) + 1) % 6)
    bad = ','.join(faces)
    rejects('5a: wrong face in piece %d: %s instead of %s' % (i + 1, bad, seq), 6, p6[:i] + [(lo, hi, bad)] + p6[i + 1:], 'piece %d' % (i + 1))
    j = next(j for j, p in enumerate(p6) if p[2].startswith('G'))
    lo, hi, seq = p6[j]
    faces = prism.format_sequence(prism.parse_sequence(6, seq)).split(',')
    faces[-2] = 'S%d' % ((int(faces[-2][1:]) + 2) % 6)
    bad = ','.join(faces)
    rejects('5b: %s written out with a wrong face: %s' % (seq, bad), 6, p6[:j] + [(lo, hi, bad)] + p6[j + 1:], 'piece %d' % (j + 1))
    lo, hi, seq = p6[3]
    rejects('6a: gap of 1e-6 before piece 4', 6, p6[:3] + [(repr(float(lo) + 1e-6), hi, seq)] + p6[4:], 'gap')
    hs = float(chains.h_star(6).b)
    lo, hi, seq = p6[0]
    rejects('6b: h_0 moved above h_*(6)', 6, [(repr(hs * (1 + 1e-12)), hi, seq)] + p6[1:], 'h_0')
    Hn = float(chains.H_large(6).a)
    lo, hi, seq = p6[-1]
    rejects('6c: h_k moved below H_6', 6, p6[:-1] + [(lo, repr(Hn * (1 - 1e-12)), seq)], 'h_k')
    real = chains.family_check
    try:
        chains.family_check = lambda n, name, lo, hi: (True, '')
        rejects('7a: second check replaced by one that accepts everything: disagreement on 4a reported', 6,
                first_bad, 'inequality check passed')
        chains.family_check = lambda n, name, lo, hi: (False, 'rejected')
        rejects('7b: second check replaced by one that rejects everything: undamaged chain rejected', 6,
                p6, 'inequality check failed')
    finally:
        chains.family_check = real


def main():
    data = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'chains.txt')
    anchors()
    negative_controls(data)
    print('RESULT: %d of %d controls passed' % (sum(RESULTS), len(RESULTS)))
    return 0 if all(RESULTS) else 1


if __name__ == '__main__':
    sys.exit(main())
