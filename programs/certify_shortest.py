"""Independent certification of the output of shortest_search.py, and comparison with Section 9.

Usage:  python programs/certify_shortest.py [FILE]      (default: shortest_connections.txt next to this program)

For every connection listed in FILE the face list is developed exactly by prism.py, which shares no
code with the search, and Lemma 2.1 is checked exactly at h = 1 (exact zero test of every sign value,
interval arithmetic for the sign of the nonzero ones); |D| is computed and compared with the listed
length.  Then, for each n, the shortest certified length and the face lists that realise it are
compared with Table 5 of the paper (length rounded to six decimals, the listed face sequence, the bound
L_n); for n = 3, 6, 8, 12 the exact value of |D|^2 given in the paper is checked exactly, and for odd n >= 5
the length is compared with the closed form of Proposition 3.1.  For n = 3 the connections of length at
most 10 are counted and compared with Computational result 9.1.
Exit status 0 if every connection is certified and every comparison agrees, 1 otherwise.
"""
import argparse
import os
import sys

import mpmath

import prism

mpmath.mp.prec = 100

# Table 5 of the paper: n -> (length to six decimals, face sequence listed, L_n)
PAPER = {
    3: ('4.146824', 'S0,S1,S2,T,S0', 40),
    5: ('4.921924', 'B,S2,T,S0', 12),
    6: ('5.988022', 'B,S2,T,S4,S5', 12),
    7: ('6.297220', 'B,S3,T,S0', 12),
    8: ('7.981133', 'B,S1,S2,T,S4,S5,B', 12),
    9: ('7.618655', 'B,S4,T,S0', 12),
    10: ('9.809873', 'B,S2,S3,T,S6,B', 12),
    11: ('8.919096', 'B,S5,T,S0', 13),
    12: ('12.207920', 'K(3,8)', 14),
    13: ('10.209488', 'B,S6,T,S0', 16),
    14: ('13.110258', 'B,S3,S4,T,S8,S9,B', 17),
    15: ('11.494393', 'B,S7,T,S0', 18),
    16: ('14.852140', 'B,S4,S5,T,S10,B', 19),
}
# exact squared lengths stated in the paper: n -> (a, b, k) meaning a + b sqrt(k), with
# sqrt(k) = 2 cos(pi/m) = z^(2n/m) + z^(-2n/m) for z = exp(i pi/(2n)) (k = 3: m = 6; k = 2: m = 4)
EXACT = {3: (12, 3, 3), 6: (22, 8, 3), 8: (34, 21, 2), 12: (104, 26, 3)}


def read_results(path):
    blocks = {}
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            if line.startswith('n='):
                head = dict(item.split('=') for item in line.split())
                n = int(head['n'])
                blocks[n] = {'L': float(head['L']), 'count': int(head['connections']), 'hits': []}
            else:
                length, seq = line.split()
                blocks[n]['hits'].append((float(length), seq))
    return blocks


def mirror(n, seq):
    """Image under the reflection of the prism fixing b_0 (b_j -> b_{-j}, so S_j -> S_{-1-j})."""
    return ','.join(f if f in ('B', 'T') else 'S%d' % ((-1 - int(f[1:])) % n) for f in seq.split(','))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('file', nargs='?',
                    default=os.path.join(os.path.dirname(os.path.abspath(__file__)), 'shortest_connections.txt'))
    args = ap.parse_args()
    blocks = read_results(args.file)
    problems = []
    for n in sorted(blocks):
        blk = blocks[n]
        certified = []
        if len(blk['hits']) != blk['count']:
            problems.append('n=%d: header says %d connections, %d listed' % (n, blk['count'], len(blk['hits'])))
        for length, seq in blk['hits']:
            faces = prism.parse_sequence(n, seq)
            ok, why = prism.works_at(n, faces, 1)
            if not ok:
                problems.append('n=%d %s: not certified: %s' % (n, seq, why))
                continue
            exact_length = prism.Development(n, faces).length(1)
            if abs(exact_length - length) > 1e-8:
                problems.append('n=%d %s: listed length %.9f, developed length %s'
                                % (n, seq, length, mpmath.nstr(exact_length, 12)))
                continue
            certified.append((exact_length, seq))
        line = 'n=%-2d L=%g: %d connections listed, %d certified' % (n, blk['L'], len(blk['hits']), len(certified))
        if not certified:
            print(line + '; none of length <= L')
            continue
        best = min(c[0] for c in certified)
        shortest = sorted(seq for l, seq in certified if abs(l - best) < 1e-8)
        print(line + '; shortest %s, realised by %d oriented connections: %s'
              % (mpmath.nstr(best, 10), len(shortest), ' | '.join(shortest)))
        if n in PAPER:
            p_len, p_seq, p_L = PAPER[n]
            p_faces = prism.parse_sequence(n, p_seq)
            checks = [('length rounded to 6 decimals = %s' % p_len, mpmath.nstr(best, len(p_len) - 1, strip_zeros=False) == p_len),
                      ('paper sequence %s among the shortest' % p_seq, prism.format_sequence(p_faces) in shortest),
                      ('bound L_n = %d and shortest < L_n' % p_L, blk['L'] == p_L and best < p_L)]
            if n in EXACT:
                a, b, k = EXACT[n]
                e = 2 * n // {3: 6, 2: 4}[k]
                exact_ok = prism.Development(n, p_faces).length_squared_is(1, {0: a, e: b, -e: b})
                checks.append(('|D|^2 = %d + %d sqrt %d exactly' % (a, b, k), exact_ok))
            if n % 2 and n >= 5:
                th = mpmath.pi / n
                closed = mpmath.sqrt(mpmath.sin(th) ** 2 + (1 + mpmath.cos(th) + mpmath.cot(th / 2)) ** 2)
                checks.append(('length = closed form of Proposition 3.1', abs(closed - best) < mpmath.mpf(10) ** -25))
            trunc = mpmath.floor(best * 10 ** 6) / 10 ** 6
            print('      truncated to 6 decimals: %s' % mpmath.nstr(trunc, len(p_len) - 1, strip_zeros=False))
            for label, ok in checks:
                print('      %s: %s' % (label, 'OK' if ok else 'MISMATCH'))
                if not ok:
                    problems.append('n=%d: %s' % (n, label))
        if n == 3:
            upto10 = [(l, s) for l, s in certified if l <= 10]
            lengths = sorted({mpmath.nstr(l, 7) for l, _ in upto10})
            print('      length <= 10: %d oriented connections, lengths %s' % (len(upto10), ', '.join(
                '%s (%d)' % (x, sum(1 for l, _ in upto10 if mpmath.nstr(l, 7) == x)) for x in lengths)))
            ref = 'B,S1,S0,T,S1,S2,S0,S1,S2'
            rev = ','.join(reversed(ref.split(',')))
            images = {ref, rev, mirror(3, ref), mirror(3, rev)}
            second = {s for l, s in upto10 if l > 5}
            ok = len(upto10) == 8 and second == images
            print('      the 4 longer ones are %s and its images under the reflection fixing b_0 and reversal: %s'
                  % (ref, 'OK' if ok else 'MISMATCH'))
            if not ok:
                problems.append('n=3: connections of length <= 10 differ from Computational result 9.1')
    for p in problems:
        print('PROBLEM: ' + p)
    print('RESULT: ' + ('every connection certified, all comparisons agree' if not problems else '%d problems' % len(problems)))
    return 0 if not problems else 1


if __name__ == '__main__':
    sys.exit(main())
