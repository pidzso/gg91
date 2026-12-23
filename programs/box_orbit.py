"""Closed saddle connections on the 1 x 1 x H box via its square-tiled translation cover (Proposition 7.2).

Usage:  python programs/box_orbit.py [H ...]        (default: H = 1 2 3)

Method (Section 7 of the paper), in exact integer arithmetic throughout:
  * The surface Omega of [0,1]^2 x [0,H] is tiled by 2 + 4H unit squares.  A square is given by its
    centre and an oriented frame (e1, e2) with e1 x e2 the outer normal, so that (e1, e2) is
    counterclockwise seen from outside; coordinates are doubled so that all of them are integers.
  * The canonical translation cover X: a square of X is a pair (square of Omega, k), k in Z/4, meaning
    that the direction "east" of X is the local direction number -k (mod 4) of the square, where the
    local directions 0, 1, 2, 3 are e1, e2, -e1, -e2.  The right and upper neighbours r(x), u(x)
    follow from the gluings of Omega, so X is the origami (r, u) with 4(2 + 4H) squares.  Each
    square of X carries the label of the box vertex at its bottom-left corner, or -1 if that
    corner is not a vertex.
  * Lattice points of an origami: bottom-left corners identified by BL(u(r(x))) = BL(r(u(x))).  A point
    with m > 1 squares at it is a cone point of angle 2 pi m; the singular points of X are the 8
    preimages of the box vertices (one each, angle 6 pi).
  * The orbit of X under T: (r, u) -> (r, u r^-1) and L: (r, u) -> (r u^-1, u) is computed with labels,
    up to relabelling of the squares (canonical form by breadth-first numbering from every square).
  * In every origami of the orbit, from every square whose bottom-left corner is singular, the
    horizontal saddle connection runs right until the first square with a singular bottom-left corner.
    It is closed if it ends at the point where it starts (same lattice-point class); the vertex labels
    of the two ends are compared as an independent check.
By Section 7, the box has a closed saddle connection if and only if some origami of the orbit has a
closed horizontal saddle connection.
"""
import argparse
import sys
from collections import Counter, deque


def box_surface(H):
    """Squares of the 1 x 1 x H box: list of (centre, e1, e2, normal) in doubled coordinates."""
    dim = (1, 1, H)
    squares = []
    for ax in range(3):
        for side in (0, 1):
            normal = tuple((1 if side else -1) if i == ax else 0 for i in range(3))
            i1, i2 = [i for i in range(3) if i != ax]
            e1 = tuple(int(i == i1) for i in range(3))
            e2 = tuple(int(i == i2) for i in range(3))
            if cross(e1, e2) != normal:
                e1, e2 = e2, e1
            for a in range(dim[i1]):
                for b in range(dim[i2]):
                    c = [0, 0, 0]
                    c[ax], c[i1], c[i2] = 2 * dim[ax] * side, 2 * a + 1, 2 * b + 1
                    squares.append((tuple(c), e1, e2, normal))
    return squares, dim


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def cover(H):
    """The origami X = (r, u) of the 1 x 1 x H box, with bottom-left vertex labels."""
    squares, dim = box_surface(H)
    index = {sq[0]: i for i, sq in enumerate(squares)}

    def local_dirs(sq):                     # local directions 0, 1, 2, 3 = e1, e2, -e1, -e2
        return [sq[1], sq[2], neg(sq[1]), neg(sq[2])]

    # crossing the edge of square i in local direction d leads to square j, whose local direction
    # number of the same geodesic direction is d + rot (mod 4)
    neighbour = {}
    for i, sq in enumerate(squares):
        for d, v in enumerate(local_dirs(sq)):
            mid = add(sq[0], v)               # midpoint of the edge (doubled coordinates)
            c2 = add(mid, v)
            if c2 in index and squares[index[c2]][3] == sq[3]:
                j, arrive = index[c2], v      # same face: continue straight
            else:
                arrive = neg(sq[3])           # fold over the edge of the box
                j = index[add(mid, arrive)]
            neighbour[(i, d)] = (j, (local_dirs(squares[j]).index(arrive) - d) % 4)

    vertices = sorted({(2 * x, 2 * y, 2 * z) for x in (0, dim[0]) for y in (0, dim[1]) for z in (0, dim[2])})
    vid = {v: k for k, v in enumerate(vertices)}
    X = [(i, k) for i in range(len(squares)) for k in range(4)]
    xid = {s: t for t, s in enumerate(X)}
    r, u, lab = [0] * len(X), [0] * len(X), [0] * len(X)
    for t, (i, k) in enumerate(X):
        # east of X is local direction -k; on arrival in square j it is local direction -k + rot
        j, rot = neighbour[(i, (-k) % 4)]
        r[t] = xid[(j, (k - rot) % 4)]
        j, rot = neighbour[(i, (1 - k) % 4)]  # north of X is local direction 1 - k
        u[t] = xid[(j, (k - rot) % 4)]
        c, e1, e2, _ = squares[i]
        # bottom-left corner: -east - north in the local frame
        sx, sy = [(-1, -1), (1, -1), (1, 1), (-1, 1)][(-k) % 4]
        corner = tuple(c[m] + sx * e1[m] + sy * e2[m] for m in range(3))
        lab[t] = vid.get(corner, -1)
    assert sorted(r) == list(range(len(X))) and sorted(u) == list(range(len(X))), 'r, u not permutations'
    return r, u, lab, len(squares)


def inverse(p):
    q = [0] * len(p)
    for a, b in enumerate(p):
        q[b] = a
    return q


def compose(p, q):
    """p after q."""
    return [p[q[a]] for a in range(len(q))]


def point_classes(r, u):
    """Lattice-point class of the bottom-left corner of every square (union-find)."""
    parent = list(range(len(r)))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for x in range(len(r)):
        a, b = find(u[r[x]]), find(r[u[x]])
        if a != b:
            parent[a] = b
    return [find(x) for x in range(len(r))]


def connected(r, u):
    seen, queue = {0}, deque([0])
    while queue:
        a = queue.popleft()
        for b in (r[a], u[a]):
            if b not in seen:
                seen.add(b)
                queue.append(b)
    return len(seen) == len(r)


def canonical(r, u, lab):
    """Canonical form up to relabelling of the squares: the least breadth-first numbering."""
    best = None
    for start in range(len(r)):
        order, seq = {start: 0}, [start]
        for a in seq:
            for b in (r[a], u[a]):
                if b not in order:
                    order[b] = len(seq)
                    seq.append(b)
        key = (tuple(order[r[a]] for a in seq), tuple(order[u[a]] for a in seq), tuple(lab[a] for a in seq))
        if best is None or key < best:
            best = key
    return best


def horizontal_connections(r, u, lab):
    """(start class, end class, start label, end label) of every horizontal saddle connection."""
    cls = point_classes(r, u)
    size = Counter(cls)
    singular = [size[cls[x]] > 1 for x in range(len(r))]
    out = []
    for x in range(len(r)):
        if singular[x]:
            y = r[x]
            while not singular[y]:
                y = r[y]
            out.append((cls[x], cls[y], lab[x], lab[y]))
    return out


def run(H):
    r, u, lab, nsq = cover(H)
    cls = point_classes(r, u)
    size = Counter(cls)
    labels = {}
    for x in range(len(r)):
        labels.setdefault(cls[x], set()).add(lab[x])
    singular = [c for c in size if size[c] > 1]
    print('H=%d: box surface %d squares, cover X %d squares, connected: %s' % (H, nsq, len(r), connected(r, u)))
    print('  cone points of X: %s (angle 2 pi m: m -> number)' % dict(sorted(Counter(size.values()).items())))
    sing_ok = (len(singular) == 8 and all(size[c] == 3 for c in singular)
               and sorted(next(iter(labels[c])) for c in singular) == list(range(8))
               and all(len(s) == 1 for s in labels.values())
               and all(labels[c] == {-1} for c in size if size[c] == 1))
    print('  singular points = the 8 box vertices, one preimage each, angle 6 pi: %s' % sing_ok)

    start = canonical(r, u, lab)
    orbit, queue = {start}, deque([start])
    while queue:
        rr, uu, ll = (list(x) for x in queue.popleft())
        for image in ((rr, compose(uu, inverse(rr)), ll), (compose(rr, inverse(uu)), uu, ll)):
            key = canonical(*image)
            if key not in orbit:
                orbit.add(key)
                queue.append(key)
    unlabelled = {canonical(k[0], k[1], [0] * len(r)) for k in orbit}
    total = closed = disagree = 0
    with_closed = 0
    for rr, uu, ll in sorted(orbit):
        found = False
        for a, b, la, lb in horizontal_connections(list(rr), list(uu), list(ll)):
            total += 1
            disagree += (a == b) != (la == lb)
            if a == b:
                closed += 1
                found = True
        with_closed += found
    print('  orbit under T and L: %d origamis (%d up to the vertex labels)' % (len(orbit), len(unlabelled)))
    print('  horizontal saddle connections: %d, closed: %d, orbit elements with a closed one: %d'
          % (total, closed, with_closed))
    print('  end points compared by lattice-point class and by vertex label: %d disagreements' % disagree)
    verdict = 'has a closed saddle connection' if closed else 'has no closed saddle connection'
    print('  => the 1 x 1 x %d box %s' % (H, verdict))
    return sing_ok and disagree == 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('H', nargs='*', type=int, default=[1, 2, 3])
    args = ap.parse_args()
    ok = all([run(H) for H in args.H])
    print('RESULT: ' + ('consistency checks passed' if ok else 'consistency checks FAILED'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
