# Lean 4 formalization for "Closed saddle connections on right prisms over regular polygons"

Six independent Lean files; each imports only Mathlib. Statement numbers are those of the compiled paper `gg91.pdf`. Notation: a point is a pair `(x, y)` of reals (in `FamilyY.lean` a complex number), `Delta(p, q) = p_x q_y - p_y q_x`, and a face sequence "works" when condition (1) of Lemma 2.1 holds at every glued edge, that is, the two sign values `Delta(D, x - A)` and `Delta(D, y - A)` of the endpoints of every glued edge `xy` have opposite signs.

## Scope in one paragraph

Wherever a development of a face sequence is involved, the Lean files take the vertex positions of the development, as written in the paper, as definitions, and prove the algebra from there: every sign value is computed in Lean from these positions, and the theorems say "given these positions, condition (1) holds at every glued edge if and only if ...". That the positions are those of the development, and Lemma 2.1 itself, are not formalized. The finite computation of Proposition 7.2 is checked by the Lean kernel on permutation tables that are data; Lean does not verify that these tables describe the box surface.

## What is proved

### `FamilyY.lean`: the unit-height family of Section 10

The face sequence `B, S_{2k+1}, T, S_{4k+2}, S_{4k+3}, B` on `P(6k+4, 1)`, `k >= 1`, with `u = (2k+1)pi/(6k+4)`, `s_j = sin(j u)`, `c_j = cos(j u)`. Definitions (taken from the development at `h = 1`, `A = b_0 = 0`): `D u` and the eight endpoints `b1 = b_{2k+1}`, `b2 = b_{2k+2}`, `t1 = t_{2k+1}`, `t2 = t_{2k+2}`, `t43 = t_{4k+3}`, `t42 = t_{4k+2}`, `b43 = b_{4k+3}`, `b44 = b_{4k+4}`, with `sigma = s_1/s_3`, `sigma' = s_2/s_3`, `tau = pi/3 - u`, `psi = pi/3 - 2u` (called rho, rho', omega and psi in the paper; the positions are those written in the Section 10 remark); `F_b1, ..., F_b44` are the closed forms of the sign values (called R_v in the paper).

| Lean | Meaning |
|---|---|
| `E_eq_D` | The endpoint `E` reached along the listed positions equals `D`, for all real `u`. |
| `s3_f` | If `sin 3u != 0`: `sin 3u * Delta(D, e^{i phi})` equals an explicit sum of four products of sines, for all `phi`. |
| `sign_values` | If `sin 3u != 0`: `4 sin 3u * Delta(D, v) = sin^2 u * F_v(u)` for the eight endpoints `v` (the ten sign values of the five glued edges; `t43` and `b43` are endpoints of two edges each). |
| `F_signs`, `value_signs` | For `pi/4 < u < pi/3`: `F_v` and `Delta(D, v)` are positive for `v = b1, t1, t43, b44` and negative for `v = b2, t2, t42, b43`. |
| `glued_edges_sep` | For `pi/4 < u < pi/3`: `Delta(D,x) Delta(D,y) < 0` at the five glued edges `b1 b2`, `t1 t2`, `t42 t43`, `b43 t43`, `b43 b44` (condition (1) with `A = 0`). |
| `u_range`, `works_unit_height` | For natural `k >= 1` and `u = (2k+1)pi/(6k+4)`: `3u = pi - pi/(6k+4)`, `3pi/10 <= u < pi/3`, and condition (1) holds at the five glued edges. |

The remaining theorems of the file are the trigonometric identities used on the way (`s3_eq`, ..., `app_t42`, `conv_*`, `G_*`, `comb_*`, `val_*`), each valid for all real `u`.

### `LargeHeights.lean`: Section 4 and Proposition 7.1

Here `sigma, gamma` are reals with `sigma > 0`, `sigma^2 + gamma^2 = 1` (in the paper `sigma = sin(2pi/n)`, `gamma = cos(2pi/n)`), `a, c >= 1` are natural numbers and `Phi = ac sigma - h^2 sigma - h gamma (a+c)`. Definitions (proofs of Theorem 4.2 and Proposition 4.3): for `G(a,c)`, `b_j = (j,0)`, `t_j = (j,h)` (`0 <= j <= a`), `t_{a+k} = (a,h) + k w`, `b_{a+k} = t_{a+k} - i h w`, `w = (gamma, sigma)`, `A = (0,0)`, `D = b_{a+c}`; for `K(a,c)`, `b_j = (j-1,0)`, `t_j = (j-1,h)` (`1 <= j <= a+1`), `A = -w`, the second band as for `G` and `D = b_{a+c+1} - A`. `WorksG` and `WorksK` list condition (1) at all glued edges (`a + c` edges for `G(a,c)`, `a + c + 1` for `K(a,c)`).

| Lean | Paper | Meaning |
|---|---|---|
| `G_values` | proof of Thm 4.2, items (i)-(iv) | The sign values of `G(a,c)` computed from the positions. |
| `G_works` | Theorem 4.2 | For `h > 0`: `G(a,c)` works iff `0 < Phi < h(1 - gamma) + sigma min(a,c)`. |
| `G_interval` | Theorem 4.2 | The same as `h_- < h < h_+`, with `h_+` the positive root of `sigma h^2 + gamma(a+c) h - ac sigma` and `h_-` the largest root of `sigma h^2 + (gamma(a+c) + 1 - gamma) h - sigma(ac - min(a,c))`, both written with square roots. |
| `Phi_eq` | Theorem 4.2 | `Phi = sigma (a - h lambda)(c - h lambda) - h^2/sigma`, `lambda = gamma/sigma`. |
| `K_values`, `K_works`, `K_interval` | Proposition 4.3 | For `1 <= a <= c`, `h > 0`: `K(a,c)` works iff `h < Phi < h(2 - gamma) + a sigma`, and the interval form with `k_-`, `k_+`. |
| `cor_window` | Corollary 4.4 | For `sigma > 0`, `gamma >= 0`, `sigma^2 + gamma^2 = 1`, an integer `n >= 2` and `h > (n-1) sigma`: with `a = floor(h lambda) + 1`, `a' = a - h lambda`, `H' = h/sigma`, every integer `c` with `a + c` divisible by `n` and `h lambda + H'^2/a' < c < h lambda + (H'^2 + H')/a' + 1` satisfies `c >= a >= 1` and the inequalities of Theorem 4.2, and such a `c` exists. |
| `cor_large` | Corollary 4.4 | For `n >= 4` and `h > H_n = (n-1) sin(2pi/n)` there are natural `a, c >= 1` with `a + c` divisible by `n` such that `G(a,c)` works (with `sigma = sin(2pi/n)`, `gamma = cos(2pi/n)`). |
| `H_lt_two_pi` | Corollary 4.4 | `(n-1) sin(2pi/n) < 2pi` for `n >= 2`. |
| `hF4_eq` | Theorem 3.4 at `n = 4` | The formula `x_F / sin(pi/4)` with `c = cos(pi/4)` equals `(sqrt 33 - 3)/6 = 0.4574...`. |
| `box_K12`, `box_G22`, `box_G17`, `box_K34`, `box_G26`, `box_G1c` | Proposition 7.1 | With `sigma = 1`, `gamma = 0` and `h > 0`: `K(1,2)` works iff `sqrt 2 - 1 < h < 1`; `G(2,2)` iff `1 < h < 2`; `G(1,7)` iff `2 < h < sqrt 7`; `K(3,4)` iff `sqrt 10 - 1 < h < 3`; `G(2,6)` iff `(sqrt 41 - 1)/2 < h < 2 sqrt 3`; `G(1,c)` (`c >= 1`) iff `h^2 < c < h^2 + h + 1`. |
| `exists_c` | Proposition 7.1 | For `h > 3` there is a natural `c = 3 mod 4` with `h^2 < c < h^2 + h + 1`. |
| `box_cover` | Proposition 7.1 | Every `h > 0` with `h != 1, 2` satisfies `h < (sqrt 33 - 3)/6` (the range of `F_2`) or one of `K(1,2)`, `G(2,2)`, `G(1,7)`, `K(3,4)`, `G(2,6)`, `G(1,c)` with `c = 3 mod 4` works. |

### `Triangular.lean`: Proposition 6.1

Definitions (proof of Proposition 6.1): for `W_k` (`k >= 1`) the band `[0,3k] x [0,h]` with `b_j = (j,0)`, `t_j = (j,h)`, the vertex `t_1 = (3k - 1/2, h + sqrt3/2)` of `T` and `D = (3k + (sqrt3/2) h, (3/2) h)`; for `V_k` (`k >= 0`) the band `[0,3k+2] x [0,h]`, `t_0 = (3k + 3/2, h + sqrt3/2)` and `D = (3k + 3/2 + (sqrt3/2) h, (3/2) h + sqrt3/2)`. The bounds alpha_k and beta_k of the paper are the Lean functions `a` and `b`: `alpha_k = a k = (sqrt3 k + sqrt(3k^2 + 12k + 4))/2`, `beta_k = b k = (sqrt3 (k+1) + sqrt(3(k+1)^2 + 12k + 8))/2`.

| Lean | Meaning |
|---|---|
| `W_works` | For `k >= 1`, `h > 0`: `W_k` works iff `sqrt3 (k-1) < h < sqrt3 k`. |
| `V_works` | For `k >= 0`, `h > 0`: `V_k` works iff `alpha_k < h < beta_k`. |
| `a_lt_b` | `alpha_{k-1} < sqrt3 k < beta_{k-1}` for `k >= 1`. |
| `tri_cover`, `tri_exists` | Every `h > 0` lies in some `(sqrt3 (k-1), sqrt3 k)`, `k >= 1`, or some `(alpha_k, beta_k)`, `k >= 0`; hence some `W_k` or `V_k` works. |

### `SmallHeights.lean`: Proposition 3.1, Lemma 3.3, Theorem 3.4, Lemma 5.1

Definitions: for `O = B, S_m, T, S_0` the positions of the proof of Proposition 3.1 with parameters `s, c, eta` (`s = sin theta`, `c = cos theta`, `2 s eta = 1 + c`); for `F_m` the positions of Table 1 with parameters `s, c, kappa` (`s kappa = c`, `sigma = 2sc`, `gamma = 1 - 2s^2`), `Fcrit` the critical condition (2) of Lemma 3.3, `xF c` the root formula of Theorem 3.4 and `hF n = xF(cos(pi/n)) / sin(pi/n)`.

| Lean | Paper | Meaning |
|---|---|---|
| `O_values` | Proposition 3.1 | The six sign values of `O`, computed from the positions. |
| `O_works` | Proposition 3.1 | For `s > 0`, `c >= 1/2`, `s^2 + c^2 = 1`, `h > 0`: `O` works iff `2h^2(1 - c) < 1`. |
| `O_works_n` | Proposition 3.1 | For `n >= 3`, `theta = pi/n`, `h > 0`: `O` works iff `h < 1/(2 sin(pi/(2n)))`. |
| `first_column`, `last_column` | proof of Lemma 3.3 | Condition (1) at a horizontal glued edge: in the first column (`e_1, ..., e_4`, height `y > 0`) it holds if `D_x y < D_y`; in the last column (`e_8, ..., e_12`, distance `d > 0` below `E`) it holds iff `D_x d < D_y`. |
| `F_critical` | Lemma 3.3 | For `s, c > 0`, `s^2 + c^2 = 1`, `gamma >= 0`, `h > 0`: condition (1) holds at all twelve glued edges iff `D_x (2 kappa + 3h) < D_y`. |
| `Q_neg_iff`, `Fcrit_iff` | Theorem 3.4 | For `x > 0`: `Q(x) < 0` iff `x < x_F`; the critical condition holds iff `s h < x_F`. |
| `F_works_n` | Theorem 3.4 | For `n >= 4` and `h > 0`: `F_m` (with `s = sin(pi/n)`, `c = cos(pi/n)`, `kappa = c/s`) works iff `h < h_F(n)`. |
| `xF_gt` | Theorem 3.4 | `x_F > 0.3316` when `3/4 <= c^2` and `0 < c <= 1`. |
| `glue_odd` | Lemma 5.1 | For `n >= 19`: `(n-1) sin(2pi/n) < 1/(2 sin(pi/(2n)))`. |
| `glue_even` | Lemma 5.1 | For `n >= 60`: `(n-1) sin(2pi/n) < h_F(n)`. |

### `BoxOrbit1.lean` and `BoxOrbit2.lean`: Proposition 7.2

`BoxOrbit1.lean` treats the cube (`d = 1`) and the box of height 3 (`d = 3`, a positive control), `BoxOrbit2.lean` the `1 x 1 x 2` box (`d = 2`); both start with the same general part.

An origami with `n` squares is a pair of permutations `r, u` of `Fin n` with a label per square (`0..7` the box vertex at the bottom-left corner, `8` a regular point). The shears act by `tau_1: (r,u) -> (r, u r^-1)`, `tau_2: (r,u) -> (r u^-1, u)` and their inverses; squares keep their labels. `Iso` is isomorphism of labelled origamis (a permutation of the squares carrying `r`, `u` and the labels), `IsoU` ignores the labels. The corner of square `x` is singular iff `comm x != x`, `comm = u r u^-1 r^-1`; two squares have the same corner iff they lie in one orbit of `comm`. The horizontal saddle connection from the corner of a singular square `x` runs through `r x, r^2 x, ...` to the first square with a singular corner; `NoClosed O` says that for every singular square this end square has a singular corner different from the corner of `x`.

| Lean | Meaning |
|---|---|
| `S1.X_singular`, `S2.X_singular` | In the cover of the box of height `d = 1, 2`, the singular corners are exactly the corners labelled by a box vertex. |
| `S1.orbit`, `S2.orbit` | Every origami obtained from the cover by a word in `tau_1, tau_2, tau_1^-1, tau_2^-1` is isomorphic (with labels) to one of 9 (`d = 1`, 24 squares) resp. 54 (`d = 2`, 40 squares) listed origamis, each listed origami is obtained in this way, and no two listed origamis are isomorphic. |
| `S1.orbit_unlabelled`, `S2.orbit_unlabelled` | Ignoring the labels, the listed origamis fall into exactly 9 resp. 27 isomorphism classes. |
| `S1.noClosed_orbit`, `S2.noClosed_orbit` | No origami in the orbit of the cover has a closed horizontal saddle connection. |
| `S3.closed_exists` | For the box of height 3 (56 squares), the origami obtained from the cover by `tau_1^3 tau_2^2` (word `[0,0,0,1,1]`) has a closed horizontal saddle connection (positive control). |

The kernel checks (`decide +kernel`) are split into chunks (`*_c0`, `*_c1`, ...). Non-isomorphism is proved by a spanning family of words: an isomorphism is determined by the image of one square `x0` (a square at the corner of box vertex 0), and every candidate image is refuted (`not_iso_of_span`, `not_isoU_of_span`). The listed origamis, the isomorphisms and the spanning words are data; the theorems hold whatever these data are, and Lean checks every claim about them.

## What is not formalized

- Lemma 2.1 (the criterion: condition (1) at every glued edge gives a closed saddle connection) and Section 2 in general: the surface of the prism, developments, geodesics.
- The developments: that the positions defined in `FamilyY.lean`, `LargeHeights.lean`, `Triangular.lean` and `SmallHeights.lean` are the vertex positions of the developments of the face sequences (Lemma 3.2 and the position computations in the proofs of Propositions 3.1, 4.3, 6.1, Theorem 4.2 and the Section 10 remark), and that the listed face sequences are face sequences with `b_0` on the first and last face.
- That the tables of `BoxOrbit1.lean` and `BoxOrbit2.lean` describe the translation cover of the box surface, and the reduction in Section 7 from closed saddle connections of the box to horizontal saddle connections of the origamis in the orbit (including the facts about `SL(2,Z)`, cone angles and the Riemann-Hurwitz count). The tables are data produced by the construction of `programs/box_orbit.py` (the adjacency of the unit squares of the box surface).
- Proposition 5.3 (the chains; computer-assisted with interval arithmetic) and Table 3.
- The assembly of Theorem 1.1 and Corollary 1.2 from the parts, the bound `h_F(n) > 0.3316 n/pi` for `6 <= n < 60` (only `x_F > 0.3316` is proved there), the asymptotics `h_F(n) = n/(3pi) + O(1/n)` and the numerical values of `h_F` in Theorem 3.4 other than `h_F(4)`, the length formulas, Computational result 9.1, and the remarks of Section 10 other than the sign computation of the unit-height family.

## Versions

- Lean `leanprover/lean4:v4.36.0`.
- Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## How to re-check

In a Lake project with this toolchain and this Mathlib revision (with the compiled Mathlib cache), put the `.lean` files in a folder `R/gg91` of the project and run, from the project folder, for each file:

```
lake env lean R/gg91/FamilyY.lean
```

Expected: exit status 0, no warnings and no errors, and only the output of the `#print axioms` commands at the end of each file, each listing a subset of `[propext, Classical.choice, Quot.sound]`. The files contain no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`. Checking takes about one to one and a half minutes per file, and about ten minutes and 5 GB of memory for `BoxOrbit2.lean`.

## Files

| File | Content |
|---|---|
| `FamilyY.lean` | The unit-height family of Section 10. |
| `LargeHeights.lean` | Theorem 4.2, Proposition 4.3, Corollary 4.4, Proposition 7.1. |
| `Triangular.lean` | Proposition 6.1. |
| `SmallHeights.lean` | Proposition 3.1, Lemma 3.3, Theorem 3.4, Lemma 5.1. |
| `BoxOrbit1.lean` | Proposition 7.2 for the cube, and the positive control for the box of height 3 (kernel computation; data tables included). |
| `BoxOrbit2.lean` | Proposition 7.2 for the `1 x 1 x 2` box (kernel computation; data tables included). |
| `README.md` | This file. |
