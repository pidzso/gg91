"""Exact developments of face sequences on the right prism P(n,h) and the criterion of Lemma 2.1.

Faces and orientation (Section 2 of the paper), seen from outside the prism:
    B   : b_0, b_{n-1}, ..., b_1          (counterclockwise boundary)
    T   : t_0, t_1, ..., t_{n-1}
    S_j : b_j, b_{j+1}, t_{j+1}, t_j      (rectangle with bottom edge b_j b_{j+1})
Along the boundary of a polygon the direction turns left by 2 pi/n at a corner of an n-gon and by pi/2
at a corner of a rectangle.  Directions are integers modulo 4n in units of pi/(2n), so the first face
is placed with its first edge in direction 0 and every edge of the development is z^d (unit edges) or
h z^d (vertical rectangle edges), z = exp(i pi/(2n)).

Exact arithmetic.  A vertex position is p + h q with p, q in Z[z], stored as integer vectors of length 2n
(coefficients of z^0, ..., z^(2n-1); z^(2n) = -1 is used to fold exponents).  These vectors are not
unique, because 1, z, ..., z^(2n-1) are linearly dependent when phi(4n) < 2n; two elements are equal
if and only if their difference is divisible by the cyclotomic polynomial Phi_{4n}, the minimal
polynomial of z, and every equality and zero test below is done by this exact reduction.

Sign values.  With D = E - A and an endpoint v of a glued edge, Delta(D, v - A) = Im(conj(D) (v - A))
is a0 + a1 h + a2 h^2 with real coefficients a_k in (1/2) Z[z], since sin(l pi/(2n)) = (z^l - z^(-l))/(2i)
and i = z^n.  For x = sum x_j z^j and y = sum y_k z^k,
Im(conj(x) y) = sum_{j,k} x_j y_k sin((k - j) pi/(2n)), so each a_k is stored as an integer vector
c_l, l = -(2n-1), ..., 2n-1, meaning sum_l c_l sin(l pi/(2n)).

Certification on an interval [lo, hi] of heights (Section 5): a coefficient that is zero is recognized
exactly (reduction modulo Phi_{4n}); every other coefficient is enclosed in an interval with the
interval arithmetic of mpmath.  The sign of a0 + a1 h + a2 h^2 on [lo, hi] is then proved constant from
its values at lo and hi and the position of the vertex of the parabola, or, if that does not decide,
by bisection of [lo, hi] in interval arithmetic.  lo and hi are double-precision numbers, which are
exact rationals and exact mpmath numbers.
"""
from fractions import Fraction
from functools import lru_cache

import mpmath
import numpy as np

IV = mpmath.iv
IV.prec = 128          # working precision of the interval enclosures (bits)
BISECTION_DEPTH = 50   # maximal depth of the bisection fallback


# ---------------------------------------------------------------- cyclotomic reduction

@lru_cache(maxsize=None)
def cyclotomic(m):
    """Integer coefficients (lowest degree first) of the cyclotomic polynomial Phi_m."""
    num = [-1] + [0] * (m - 1) + [1]                      # x^m - 1
    for d in range(1, m):
        if m % d == 0:
            den = cyclotomic(d)                            # monic divisor
            dd = len(den) - 1
            quo = [0] * (len(num) - dd)
            for i in range(len(num) - 1, dd - 1, -1):
                co = num[i]
                quo[i - dd] = co
                if co:
                    for j in range(dd + 1):
                        num[i - dd + j] -= co * den[j]
            assert not any(num[:dd]), 'inexact division'
            num = quo
    return tuple(num)


@lru_cache(maxsize=None)
def power_remainders(n):
    """R[e] = coefficients of x^e mod Phi_{4n}, for e = 0, ..., 4n - 1 (Python integers)."""
    phi = cyclotomic(4 * n)
    deg = len(phi) - 1
    rows = []
    r = [1] + [0] * (deg - 1)
    for _ in range(4 * n):
        rows.append(tuple(r))
        top = r[-1]                                        # multiply by x and reduce
        r = [0] + r[:-1]
        if top:
            r = [r[i] - top * phi[i] for i in range(deg)]
    return rows


@lru_cache(maxsize=None)
def _reduction_matrices(n):
    """Integer matrices mapping the two vector forms to remainders modulo Phi_{4n}.

    POS: row k is z^k (k < 2n), for position vectors.
    IM:  row l + 2n - 1 is z^l - z^(-l), for sine vectors: sum_l c_l sin(l pi/2n) is zero
         if and only if sum_l c_l (z^l - z^(-l)) = 2i Im(sum_l c_l z^l) is zero."""
    R = power_remainders(n)
    M = 4 * n
    pos = np.array([R[k] for k in range(2 * n)], dtype=np.int64)
    im = np.array([[a - b for a, b in zip(R[l % M], R[(-l) % M])]
                   for l in range(-(2 * n - 1), 2 * n)], dtype=np.int64)
    return pos, im


def element_is_zero(n, coeffs):
    """Exact test whether sum_e coeffs[e] z^e = 0, for a dict {integer exponent: integer}."""
    R = power_remainders(n)
    deg = len(R[0])
    acc = [0] * deg
    for e, c in coeffs.items():
        if c:
            row = R[e % (4 * n)]
            for i in range(deg):
                acc[i] += c * row[i]
    return not any(acc)


def sine_vector_is_zero(n, c):
    """Exact test whether sum_l c_l sin(l pi/(2n)) = 0; c indexed by l + 2n - 1 (Python integers)."""
    d = {}
    for idx, cl in enumerate(c):
        if cl:
            l = idx - (2 * n - 1)
            d[l] = d.get(l, 0) + int(cl)
            d[-l] = d.get(-l, 0) - int(cl)
    return element_is_zero(n, d)


# ---------------------------------------------------------------- faces and sequences

def face_name(f):
    return f[0] if f[0] != 'S' else 'S%d' % f[1]


def format_sequence(faces):
    return ','.join(face_name(f) for f in faces)


def G_sequence(n, a, c):
    """G(a,c) = S_0, ..., S_{a-1}, T, S_a, ..., S_{a+c-1}  (a, c >= 1, a + c = 0 mod n)."""
    if not (a >= 1 and c >= 1 and (a + c) % n == 0):
        raise ValueError('G(%d,%d) is not defined for n = %d' % (a, c, n))
    return [('S', j % n) for j in range(a)] + [('T',)] + [('S', j % n) for j in range(a, a + c)]


def K_sequence(n, a, c):
    """K(a,c) = B, S_1, ..., S_a, T, S_{a+1}, ..., S_{a+c}  (1 <= a <= c, a + c + 1 = 0 mod n)."""
    if not (1 <= a <= c and (a + c + 1) % n == 0):
        raise ValueError('K(%d,%d) is not defined for n = %d' % (a, c, n))
    return ([('B',)] + [('S', j % n) for j in range(1, a + 1)] + [('T',)]
            + [('S', j % n) for j in range(a + 1, a + c + 1)])


def parse_sequence(n, text):
    """Parse 'G(a,c)', 'K(a,c)' or a comma-separated face list such as 'B,S2,T,S4,S5'."""
    text = text.strip()
    for name, builder in (('G', G_sequence), ('K', K_sequence)):
        if text.startswith(name + '('):
            if not text.endswith(')'):
                raise ValueError('bad sequence %r' % text)
            a, c = (int(x) for x in text[2:-1].split(','))
            return builder(n, a, c)
    faces = []
    for tok in text.split(','):
        tok = tok.strip()
        if tok in ('B', 'T'):
            faces.append((tok,))
        elif tok.startswith('S') and tok[1:].isdigit() and int(tok[1:]) < n:
            faces.append(('S', int(tok[1:])))
        else:
            raise ValueError('bad face %r in %r' % (tok, text))
    return faces


def family_member(n, faces):
    """'G(a,c)' or 'K(a,c)' if the face list is that member of the family, else None."""
    if faces.count(('T',)) != 1:
        return None
    k = faces.index(('T',))
    for name, builder, a, c in (('G', G_sequence, k, len(faces) - k - 1),
                                ('K', K_sequence, k - 1, len(faces) - k - 1)):
        try:
            if builder(n, a, c) == faces:
                return '%s(%d,%d)' % (name, a, c)
        except ValueError:
            pass
    return None


def face_data(n, f):
    """Counterclockwise vertex list, edge kinds (0: length 1, 1: length h) and turn (units pi/(2n))."""
    if f[0] == 'B':
        return [('b', (-k) % n) for k in range(n)], [0] * n, 4
    if f[0] == 'T':
        return [('t', k) for k in range(n)], [0] * n, 4
    j = f[1] % n
    return [('b', j), ('b', (j + 1) % n), ('t', (j + 1) % n), ('t', j)], [0, 1, 0, 1], n


# ---------------------------------------------------------------- development

class NotAFaceSequence(ValueError):
    pass


class Development:
    """Exact development of a face sequence; see the module docstring.

    Attributes: n, faces, A, E, D (pairs (p, q) of integer vectors: position p + h q),
    edges: list of the glued edges e_1, ..., e_N as ((label, position), (label, position))."""

    def __init__(self, n, faces):
        self.n = n
        self.faces = faces = [f if f[0] != 'S' else ('S', f[1] % n) for f in faces]
        N = len(faces) - 1
        if N < 1:
            raise NotAFaceSequence('fewer than two faces')
        for i in range(1, N + 1):
            if faces[i] == faces[i - 1]:
                raise NotAFaceSequence('F_%d = F_%d' % (i - 1, i))
        for i in range(1, N):
            if faces[i - 1] == faces[i + 1]:
                raise NotAFaceSequence('F_%d = F_%d' % (i - 1, i + 1))
        pos_mat, _ = _reduction_matrices(n)
        L = 2 * n

        def step(pos, direction, kind):
            p, q = pos[0].copy(), pos[1].copy()
            k = direction % (4 * n)
            sign = 1
            if k >= L:
                k, sign = k - L, -1
            (p if kind == 0 else q)[k] += sign
            return p, q

        def equal(x, y):
            return not np.any((x[0] - y[0]) @ pos_mat) and not np.any((x[1] - y[1]) @ pos_mat)

        verts, kinds, turn = face_data(n, faces[0])
        if ('b', 0) not in verts:
            raise NotAFaceSequence('b_0 is not a vertex of F_0')
        cur = (np.zeros(L, dtype=np.int64), np.zeros(L, dtype=np.int64))
        pos, dirs, d = {}, [], 0
        for k in range(len(verts)):
            pos[verts[k]] = cur
            dirs.append(d)
            cur = step(cur, d, kinds[k])
            d += turn
        self.A = pos[('b', 0)]
        self.edges = []
        prev = (verts, kinds, pos, dirs)
        for i in range(1, N + 1):
            pverts, pkinds, ppos, pdirs = prev
            verts, kinds, turn = face_data(n, faces[i])
            m = len(verts)
            pedge = {(pverts[k], pverts[(k + 1) % len(pverts)]): k for k in range(len(pverts))}
            shared = [(k, pedge[(verts[(k + 1) % m], verts[k])]) for k in range(m)
                      if (verts[(k + 1) % m], verts[k]) in pedge]
            if len(shared) != 1:
                raise NotAFaceSequence('F_%d and F_%d share %d edges' % (i - 1, i, len(shared)))
            k0, pk = shared[0]
            v, u = verts[k0], verts[(k0 + 1) % m]
            # the glued edge is traversed in opposite directions in the two faces
            d = pdirs[pk] + L
            pos, dirs, cur = {}, [None] * m, ppos[v]
            for s in range(m):
                k = (k0 + s) % m
                pos[verts[k]] = cur
                dirs[k] = d
                cur = step(cur, d, kinds[k])
                d += turn
            # internal consistency of the exact development
            assert pkinds[pk] == kinds[k0], 'edge length mismatch'
            assert equal(pos[u], ppos[u]), 'glued edge does not match'
            assert equal(cur, pos[v]), 'polygon does not close'
            self.edges.append(((v, pos[v]), (u, pos[u])))
            prev = (verts, kinds, pos, dirs)
        if ('b', 0) not in prev[2]:
            raise NotAFaceSequence('b_0 is not a vertex of F_N')
        self.E = prev[2][('b', 0)]
        self.D = (self.E[0] - self.A[0], self.E[1] - self.A[1])

    def sign_values(self):
        """Integer arrays C0, C1, C2 of shape (2N, 4n-1): row 2i (2i+1) holds the sine vectors of the
        coefficients a0, a1, a2 of the sign value of the first (second) endpoint of e_{i+1}."""
        n, L = self.n, 2 * self.n

        def im_conj(x, Y):                     # rows of Im(conj(x) y) for the rows y of Y
            C = np.zeros((Y.shape[0], 2 * L - 1), dtype=np.int64)
            for j in np.nonzero(x)[0]:
                C[:, L - 1 - j:2 * L - 1 - j] += x[j] * Y
            return C
        P = np.array([pt[0] - self.A[0] for e in self.edges for (_, pt) in e], dtype=np.int64)
        Q = np.array([pt[1] - self.A[1] for e in self.edges for (_, pt) in e], dtype=np.int64)
        Dp, Dq = self.D
        return im_conj(Dp, P), im_conj(Dp, Q) + im_conj(Dq, P), im_conj(Dq, Q)

    def length_squared_is(self, h, coeffs):
        """Exact test whether |D|^2 at the integer height h equals sum_e coeffs[e] z^e."""
        n = self.n
        D = self.D[0] + h * self.D[1]
        prod = {}
        for j in np.nonzero(D)[0]:
            for k in np.nonzero(D)[0]:
                prod[k - j] = prod.get(k - j, 0) + int(D[j]) * int(D[k])   # conj(D) D
        for e, c in coeffs.items():
            prod[e] = prod.get(e, 0) - c
        return element_is_zero(n, prod)

    def length(self, h):
        """|D| at height h, as an mpmath number (working precision of mpmath.mp)."""
        n = self.n
        z = mpmath.expjpi(mpmath.mpf(1) / (2 * n))
        x = sum(int(self.D[0][k]) * z ** k for k in range(2 * n))
        y = sum(int(self.D[1][k]) * z ** k for k in range(2 * n))
        return abs(x + mpmath.mpf(h) * y)


# ---------------------------------------------------------------- enclosures and signs

@lru_cache(maxsize=None)
def _sines(n):
    """Interval enclosures of sin(l pi/(2n)), l = 0, ..., n."""
    return [IV.sin(IV.pi * l / (2 * n)) for l in range(n + 1)]


def _fold(n, c):
    """Rewrite sum_l c_l sin(l pi/2n), l = -(2n-1)..2n-1, as sum_{l=1..n} g_l sin(l pi/2n),
    using sin(-x) = -sin(x) and sin(pi - x) = sin(x)."""
    L = 2 * n
    f = c[L - 1:].copy()                      # l = 0 .. 2n-1
    f[1:] -= c[L - 2::-1]                      # minus the terms with -l
    g = np.zeros(n + 1, dtype=object)
    for l in range(1, n + 1):
        g[l] = int(f[l]) + (int(f[L - l]) if l < n else 0)
    return g


def enclose(n, c):
    """Interval enclosure of sum_l c_l sin(l pi/(2n))."""
    s = _sines(n)
    g = _fold(n, c)
    acc = IV.mpf(0)
    for l in range(1, n + 1):
        if g[l]:
            acc += g[l] * s[l]
    return acc


class SignValues:
    """The sign values of a development with exact zero flags and interval enclosures."""

    def __init__(self, dev):
        self.n = n = dev.n
        self.C = dev.sign_values()
        _, im_mat = _reduction_matrices(n)
        self.zero = np.stack([~np.any(Ck @ im_mat, axis=1) for Ck in self.C], axis=1)
        self.rows = self.C[0].shape[0]
        self.coeffs = [tuple(IV.mpf(0) if self.zero[r, k] else enclose(n, self.C[k][r])
                             for k in range(3)) for r in range(self.rows)]

    def exact_sign_at(self, r, h):
        """Exact sign (-1, 0, 1) of the sign value of row r at the rational height h."""
        h = Fraction(h)
        p, q = h.numerator, h.denominator
        c = [int(a) * q * q + int(b) * p * q + int(d) * p * p
             for a, b, d in zip(self.C[0][r], self.C[1][r], self.C[2][r])]
        if sine_vector_is_zero(self.n, c):
            return 0
        n, prec = self.n, IV.prec
        try:
            while True:                        # a nonzero algebraic number: raise precision until decided
                s = [IV.sin(IV.pi * l / (2 * n)) for l in range(-(2 * n - 1), 2 * n)]
                v = IV.mpf(0)
                for cl, sl in zip(c, s):
                    if cl:
                        v += cl * sl
                if v.a > 0 or v.b < 0:
                    return 1 if v.a > 0 else -1
                IV.prec *= 2
        finally:
            IV.prec = prec

    def sign_on(self, r, lo, hi):
        """+1 or -1 if the sign value of row r is proved to have that sign on [lo, hi], else 0."""
        a0, a1, a2 = self.coeffs[r]
        z1, z2 = self.zero[r, 1], self.zero[r, 2]

        def sgn(x):
            return 1 if x.a > 0 else (-1 if x.b < 0 else 0)
        L, H = IV.mpf(lo), IV.mpf(hi)
        s_lo, s_hi = sgn(a0 + a1 * L + a2 * L * L), sgn(a0 + a1 * H + a2 * H * H)
        if s_lo and s_lo == s_hi:
            if z2:                             # linear (or constant): monotone on [lo, hi]
                return s_lo
            s2 = sgn(a2)
            if s2 and s2 != s_lo:              # concave and positive, or convex and negative, at both ends
                return s_lo
            if s2:
                vertex = -a1 / (2 * a2)
                if vertex.b < L.a or vertex.a > H.b:      # vertex outside [lo, hi]: monotone there
                    return s_lo
                if sgn(a0 - a1 * a1 / (4 * a2)) == s_lo:  # value at the vertex has the same sign
                    return s_lo
        elif s_lo and s_hi:
            return 0                           # opposite signs at the two ends
        return self._bisect(a0, a1, a2, mpmath.mpf(lo), mpmath.mpf(hi))

    @staticmethod
    def _bisect(a0, a1, a2, lo, hi):
        sign, stack = 0, [(lo, hi, 0)]
        while stack:
            x, y, depth = stack.pop()
            X = IV.mpf([x, y])
            v = a0 + X * (a1 + X * a2)
            s = 1 if v.a > 0 else (-1 if v.b < 0 else 0)
            if s == 0:
                if depth >= BISECTION_DEPTH:
                    return 0
                mid = (x + y) / 2
                stack += [(x, mid, depth + 1), (mid, y, depth + 1)]
            elif sign == 0:
                sign = s
            elif s != sign:
                return 0
        return sign


def certify(n, faces, lo, hi):
    """Prove that the face sequence works on P(n,h) for every h in [lo, hi] (lo <= hi, doubles).
    Returns (True, '') or (False, reason)."""
    try:
        dev = Development(n, faces)
    except NotAFaceSequence as exc:
        return False, 'not a face sequence: %s' % exc
    sv = SignValues(dev)
    for i in range(len(dev.edges)):
        s0 = sv.sign_on(2 * i, lo, hi)
        s1 = sv.sign_on(2 * i + 1, lo, hi)
        if s0 == 0 or s1 == 0 or s0 == s1:
            return False, 'condition (1) not proved at glued edge e_%d (signs %d, %d)' % (i + 1, s0, s1)
    return True, ''


def works_at(n, faces, h):
    """Exact decision whether the face sequence works on P(n,h) at the rational height h.
    Returns (True, '') or (False, reason)."""
    try:
        dev = Development(n, faces)
    except NotAFaceSequence as exc:
        return False, 'not a face sequence: %s' % exc
    sv = SignValues(dev)
    for i in range(len(dev.edges)):
        s0, s1 = sv.exact_sign_at(2 * i, h), sv.exact_sign_at(2 * i + 1, h)
        if s0 * s1 >= 0:
            return False, 'condition (1) fails at glued edge e_%d (signs %d, %d)' % (i + 1, s0, s1)
    return True, ''
