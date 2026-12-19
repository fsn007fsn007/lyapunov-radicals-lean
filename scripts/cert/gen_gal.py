import json
d=json.load(open('galdata.json'))
T=r'''import Mathlib
import G225

/-! # G225 Galois part: Gal(g/ℚ) ≅ S₉ for the monic rescaling `g` of the value polynomial `f9`.
Dedekind–Frobenius: Samuel Schlesinger (cslib-frontier). Rabin certificates: Mathlib.
Jordan's theorem: Mathlib. Only glue is written here. -/

open Polynomial Cslib.FieldTheory.AbelRuffiniAndGalois
open Lean Meta Elab Term Qq Mathlib.Tactic.PolynomialIrred

namespace G225

elab "zmod_rabin%" p:num l:term : term => do
  let p := p.getNat
  let lE ← elabTerm l (some q(List ℕ))
  let some fp := (← whnfD lE).listLit? |>.map (·.2) |>.bind (·.mapM (·.nat?)) |
    throwError "zmod_rabin%: expected a list literal of naturals"
  have fpQ : Q(List ℕ) := toExpr fp
  have n : ℕ := fp.length - 1
  let mut s := RabinState.init p fpQ n
  while s.m < n do
    let some s' := s.next? fp | throwError "zmod_rabin%: not irreducible modulo {p}"
    s := s'
  let ⟨_, g, h⟩ := s
  unless g.coeffs == [0, 1] do throwError "zmod_rabin%: not irreducible modulo {p}"
  return h

theorem natDegree_ofCoeffListZMod (p : ℕ) [Fact p.Prime] (l : List ℕ) (hl : l.getLastD 0 = 1) :
    (ofCoeffListZMod p l).natDegree = l.length - 1 := by
  have hl0 : l.getLastD 0 ≠ 0 := by rw [hl]; exact one_ne_zero
  have hm : (ofCoeffList l : ℕ[X]).Monic := by
    rw [Monic, leadingCoeff_ofCoeffList hl0, hl]
  rw [ofCoeffListZMod, hm.natDegree_map, natDegree_ofCoeffList hl0]

instance fact59 : Fact (Nat.Prime 59) := ⟨by norm_num⟩
instance fact73 : Fact (Nat.Prime 73) := ⟨by norm_num⟩

/-- Monic integer rescaling `g(Y) = c⁸ f9(Y / c)` of the value polynomial. -/
noncomputable def gZ : ℤ[X] := @@G@@

theorem gZ_monic : gZ.Monic := by unfold gZ; monicity!
theorem gZ_natDegree : gZ.natDegree = 9 := by unfold gZ; compute_degree!
theorem gZ_irred : Irreducible gZ := by unfold gZ; polynomial_irred

noncomputable def A59 : (ZMod 59)[X] := @@A59@@
noncomputable def B59 : (ZMod 59)[X] := @@B59@@
noncomputable def A73 : (ZMod 73)[X] := @@A73@@
noncomputable def B73 : (ZMod 73)[X] := @@B73@@

theorem A59_eq : ofCoeffListZMod 59 [29, 6, 1] = A59 := by
  simp [ofCoeffListZMod, ofCoeffList_cons, A59]; ring
theorem B59_eq : ofCoeffListZMod 59 [15, 58, 37, 40, 44, 29, 21, 1] = B59 := by
  simp [ofCoeffListZMod, ofCoeffList_cons, B59]; ring
theorem B73_eq : ofCoeffListZMod 73 [6, 54, 17, 12, 33, 2, 70, 36, 1] = B73 := by
  simp [ofCoeffListZMod, ofCoeffList_cons, B73]; ring

theorem A59_irr : Irreducible A59 := A59_eq ▸
  (zmod_rabin% 59 [29, 6, 1]).irreducible_ofCoeffListZMod
    (by rw [natDegree_ofCoeffListZMod _ _ (by decide)]; rfl) (by decide)
theorem B59_irr : Irreducible B59 := B59_eq ▸
  (zmod_rabin% 59 [15, 58, 37, 40, 44, 29, 21, 1]).irreducible_ofCoeffListZMod
    (by rw [natDegree_ofCoeffListZMod _ _ (by decide)]; rfl) (by decide)
theorem B73_irr : Irreducible B73 := B73_eq ▸
  (zmod_rabin% 73 [6, 54, 17, 12, 33, 2, 70, 36, 1]).irreducible_ofCoeffListZMod
    (by rw [natDegree_ofCoeffListZMod _ _ (by decide)]; rfl) (by decide)
theorem A73_irr : Irreducible A73 := by
  apply Polynomial.irreducible_of_degree_eq_one
  unfold A73; compute_degree!

theorem A59_deg : A59.natDegree = 2 := by unfold A59; compute_degree!
theorem B59_deg : B59.natDegree = 7 := by unfold B59; compute_degree!
theorem A73_deg : A73.natDegree = 1 := by unfold A73; compute_degree!
theorem B73_deg : B73.natDegree = 8 := by unfold B73; compute_degree!
theorem A59_monic : A59.Monic := by unfold A59; monicity!
theorem B59_monic : B59.Monic := by unfold B59; monicity!
theorem A73_monic : A73.Monic := by unfold A73; monicity!
theorem B73_monic : B73.Monic := by unfold B73; monicity!

theorem fac59 : gZ.map (Int.castRingHom (ZMod 59)) = A59 * B59 := by
  have h : (59 : (ZMod 59)[X]) = 0 := by
    have : (59 : ZMod 59) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congrArg Polynomial.C this
  unfold gZ A59 B59
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_neg, Polynomial.map_one]
  linear_combination (@@Q59@@) * h

theorem fac73 : gZ.map (Int.castRingHom (ZMod 73)) = A73 * B73 := by
  have h : (73 : (ZMod 73)[X]) = 0 := by
    have : (73 : ZMod 73) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congrArg Polynomial.C this
  unfold gZ A73 B73
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_neg, Polynomial.map_one]
  linear_combination (@@Q73@@) * h

/-- Two non-associated irreducibles of different degrees are coprime. -/
theorem coprime_of_irr {K : Type*} [Field K] {a b : K[X]} (ha : Irreducible a) (hb : Irreducible b)
    (hd : a.natDegree < b.natDegree) : IsCoprime a b := by
  refine (ha.coprime_iff_not_dvd).2 fun h => ?_
  have h2 := ha.dvd_symm hb h
  have := Polynomial.natDegree_le_of_dvd h2 ha.ne_zero
  omega

theorem sep59 : (gZ.map (Int.castRingHom (ZMod 59))).Separable := by
  rw [fac59]
  exact Polynomial.Separable.mul (PerfectField.separable_of_irreducible A59_irr) (PerfectField.separable_of_irreducible B59_irr)
    (coprime_of_irr A59_irr B59_irr (by rw [A59_deg, B59_deg]; omega))

theorem sep73 : (gZ.map (Int.castRingHom (ZMod 73))).Separable := by
  rw [fac73]
  exact Polynomial.Separable.mul (PerfectField.separable_of_irreducible A73_irr) (PerfectField.separable_of_irreducible B73_irr)
    (coprime_of_irr A73_irr B73_irr (by rw [A73_deg, B73_deg]; omega))

theorem gQ_irred : Irreducible (gZ.map (Int.castRingHom ℚ)) := by
  have := (gZ_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 gZ_irred
  simpa [algebraMap_int_eq] using this

theorem sepQ : (gZ.map (Int.castRingHom ℚ)).Separable := gQ_irred.separable

#print axioms fac59
#print axioms sep73
#print axioms gQ_irred

end G225
'''
for k,v in {'G':d['g'],'A59':d['59']['F1'],'B59':d['59']['F2'],'A73':d['73']['F1'],'B73':d['73']['F2'],'Q59':d['59']['Q'],'Q73':d['73']['Q']}.items():
    T=T.replace('@@'+k+'@@',v)
open('../pod/Gal1.lean','w',encoding='utf-8').write(T)
