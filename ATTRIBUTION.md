# Attribution — MO-286696 (Lyapunov trace maximization)

## Prior work: accorneroluca (GitHub), public 2026-12-12T09:46Z
Comment on lefttosolve2/open-math-agents PR #146537, with files in accorneroluca/open-math-agents
(commits 621868c, 3e9f786; research/mo-286696/). Local copies: prior_accornero/.
Credited to them, with priority:
1. FIRST proof that the optimum is not expressible by radicals in general: A=[[-1,1,1],[0,-2,1],[0,0,-3]],
   optimum of degree 9 with Galois group S_9; extension to every dimension n>=3.
2. Rank one is NOT always optimal: a 3x3 integer example needing rank two (Lean-checked witness and
   rank-one bound); a 4x4 family A_w (|w|>=6) with unique rank-two maximizer and value 5/4.
3. Exact formula whenever A has quadratic minimal polynomial (covers all 2x2 A); a rank bound from the
   symmetric part of A.

## Our work (MATH-EVO G218–G224), independent, frozen 2026-12-19
Frozen archive G224_FROZEN_2026-12-19.zip (SHA256 6887d33b…), made before we saw the comment above.
1. Independent second proof of the no-radicals result with a DIFFERENT matrix
   A=[[-1,1/2,0],[0,-2,1/2],[1/2,0,-3]] and a DIFFERENT reduction to rank one: the quadratic form is
   positive definite (exact minors), hence convex, hence maximised at a rank-one X. (Their example
   proves the reduction differently.) Galois group S_9 by Dedekind (types (8,1) mod 113, (7,2) mod 11).
2. n=2: rank one always optimal, via an explicit Hessian criterion (tr H, det H formulas); closed form
   by a quartic. (The closed-form value for n=2 is covered by their quadratic-minimal-polynomial formula.)
3. Earlier closed forms: symmetric A; A=-aI+N with N^2=0 (G218–G224 reports).
4. Machine-checked (Lean) proof of the no-radicals theorem: IN PROGRESS (ours).
Our numerical "rank-one always" conjecture was WRONG; refuted by their item 2.

## Rule for any paper / release
State their priority in the abstract and introduction; present ours as an independent proof and a
formal verification; do not claim novelty of the mathematical statement.

## Lean formalization (2026-12-19), `lean_g225/`
- Ours: the full kernel-checked proof for A = [[-5,2,1],[0,-4,1],[0,0,-3]]. Main theorem: `G225.lyapunov_trace_max_not_solvable_by_radicals`. Axioms: propext, Classical.choice, Quot.sound only.
- Reused, not ours:
  - Dedekind–Frobenius cycle-type theorem by Samuel Schlesinger (cslib-frontier). Apache 2.0; the original file headers are kept.
  - Rabin irreducibility certificates (`polynomial_irred`), Jordan's theorem, and Abel–Ruffini (`solvableByRad`) from Mathlib.
  - The swap lemma is adapted from cslib's Quintics.lean.
- accorneroluca's priority on the S₉ result (his matrix [[-1,1,1],[0,-2,1],[0,0,-3]]) stands. His Lean file ThreeDimensional.lean was not used.

## Correction (2026-12-19, after re-reading his notes in prior_accornero/)
Some items listed above as "ours" are already in accorneroluca's notes. Credit them to him:
- The convexity reduction to rank one, via tr(P L(P)) = tr(-(A+A^T)P^2) > 0 when -(A+A^T) is positive definite (NoRadicals.md, Audit.md). Our LDL^T certificate is only the form Lean checks for our instance; it is not a new route.
- The n = 2 case: his closed formula (d + l^2)/(-2 d s) shows that the 2x2 optimum uses only square roots. Our Hessian computation is an independent check, not a new result.
- The extension to every dimension n >= 3 by appending scalar blocks (GeneralBound.md).

What remains ours:
- a different instance with a full proof;
- the elimination certificate;
- the observation that no root has to be identified, since every root of g is non-radical;
- the complete kernel-checked Lean formalization.
