# G225 Lean build report (2026-12-19)

## Main theorem (G225/Final.lean)
`G225.lyapunov_trace_max_not_solvable_by_radicals`:
for A = [[-5,2,1],[0,-4,1],[0,0,-3]],
∃ V : ℝ, IsGreatest {tr(P X) : X ⪰ 0, tr X = 1, A P + P Aᵀ = −X} V ∧ (V : ℂ) ∉ solvableByRad ℚ ℂ.

`#print axioms` gives [propext, Classical.choice, Quot.sound].
- No `sorry`, `admit`, `native_decide` or new `axiom`.
- No `maxHeartbeats` override, so every proof stays within the default heartbeat limit.

## Toolchain
- Lean 4.38.0-rc1 (commit 4b0b4e96).
- Mathlib v4.38.0-rc1 at 59eeb892afd065d2c2235b764388c2ea2f47e00b.
- Built on a RunPod cpu5c-32-64 pod.

## Clean build of the G225 library (Mathlib from cache)
Total: 41.2 s wall, 3.44 GB peak RAM.

| file | lines | time | content | source |
|---|---|---|---|---|
| KummerAndArtinSchreier | 1085 | 4.1 s | dependency of Dedekind | cslib-frontier (S. Schlesinger), unchanged apart from the import path |
| DedekindFrobenius | 1273 | 2.9 s | Dedekind cycle-type theorem | cslib-frontier, unchanged; one added variant `_of_separable` that replaces the discriminant hypothesis with separability (its proof is copied from the original) |
| Gal1 | 122 | 3.5 s | monic rescaling g; g irreducible (`polynomial_irred`); factorizations mod 59 and 73; ZMod irreducibility (Mathlib Rabin certificate); separability | G225 glue |
| Gal2 | 173 | 3.4 s | cycle types (7,2) and (8); transposition plus 8-cycle; 2-transitivity; Jordan (Mathlib); Gal ≅ S₉; not solvable; `root_not_solvableByRad` | G225 glue; the swap lemma is adapted from cslib Quintics |
| Cert | 11 | 25 s | elimination certificate (Singular `lift`), checked by `linear_combination` | G225 |
| Opt | 308 | 5.8 s | Lyapunov existence and uniqueness; LDLᵀ PSD; spectraplex bound via the decomposition X = Σ wwᵀ; compactness of the sphere; gradient conditions (derivatives); exclusion of z = 0; (Λ−210)·f9(Λ) = 0 | G225 glue |
| Final | 51 | 2.4 s | assembly | G225 |

Source size: 3023 lines, 326 KB in total.

## Proof outline
1. The maximum is Λ/5040, where Λ is the maximum of ph on the sphere.
2. Λ ≥ 840 > 210, and the maximizer has z ≠ 0. The critical equations then give f9(Λ) = 0.
3. g(cΛ) = c⁸ f9(Λ) = 0.
4. Gal(g) = S₉, so no root of g is solvable by radicals. We do not need to know which root it is: no Sturm counting or root isolation is required.

## Remaining missing lemmas
None.
