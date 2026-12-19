import G225.Gal1

/-! # G225 Galois part II: Gal(g/ℚ) ≅ S₉, hence the value is not solvable by radicals.
Cycle-type lemma adapted from `isSwap_cube_of_cycleType_two_three` (cslib-frontier, Quintics.lean). -/

open Polynomial Cslib.FieldTheory.AbelRuffiniAndGalois

namespace G225

theorem isSwap_pow7 {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} (hct : π.cycleType = {2, 7}) : (π ^ 7).IsSwap := by
  have hcard_fac : π.cycleFactorsFinset.card = 2 := by
    rw [Equiv.Perm.cycleType_def] at hct
    have hc := congrArg Multiset.card hct
    rwa [Multiset.card_map, Finset.card_val] at hc
  obtain ⟨c₁, c₂, hne12, hfac_eq⟩ := Finset.card_eq_two.mp hcard_fac
  have hc1_mem : c₁ ∈ π.cycleFactorsFinset := hfac_eq ▸ Finset.mem_insert_self _ _
  have hc2_mem : c₂ ∈ π.cycleFactorsFinset :=
    hfac_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hc1_cyc : c₁.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc1_mem).left
  have hc2_cyc : c₂.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc2_mem).left
  have hdisj12 : Equiv.Perm.Disjoint c₁ c₂ :=
    Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc1_mem hc2_mem hne12
  have hprod12 : c₁ * c₂ = π := by
    have h := Equiv.Perm.cycleFactorsFinset_noncommProd π
    revert h
    generalize_proofs hp
    revert hp
    rw [hfac_eq]
    intro hp h
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_singleton.mpr hne12),
      Finset.noncommProd_singleton] at h
    exact h
  have hct12 : ({c₁.supportFinset.card, c₂.supportFinset.card} : Multiset ℕ) = {2, 7} := by
    rw [← hct, ← hprod12, hdisj12.cycleType_mul, hc1_cyc.cycleType, hc2_cyc.cycleType]
    rfl
  have hcases : (c₁.supportFinset.card = 2 ∧ c₂.supportFinset.card = 7) ∨
      (c₁.supportFinset.card = 7 ∧ c₂.supportFinset.card = 2) := by
    have h2mem : (2 : ℕ) ∈ ({c₁.supportFinset.card, c₂.supportFinset.card} : Multiset ℕ) := by
      rw [hct12]
      exact Multiset.mem_cons_self 2 {7}
    have hsum := congrArg Multiset.sum hct12
    change c₁.supportFinset.card + c₂.supportFinset.card = 2 + 7 at hsum
    change (2 : ℕ) ∈ c₁.supportFinset.card ::ₘ ({c₂.supportFinset.card} : Multiset ℕ) at h2mem
    rw [Multiset.mem_cons, Multiset.mem_singleton] at h2mem
    rcases h2mem with h | h
    · exact Or.inl ⟨h.symm, by omega⟩
    · exact Or.inr ⟨by omega, h.symm⟩
  rw [← hprod12, hdisj12.commute.mul_pow]
  have hsw : ∀ a b : Equiv.Perm α,
      a.IsCycle → b.IsCycle → a.supportFinset.card = 2 → b.supportFinset.card = 7 →
      (a ^ 7 * b ^ 7).IsSwap := by
    intro a b ha hb ha2 hb7
    have hb_7 : b ^ 7 = 1 := by rw [← hb7, ← hb.orderOf, pow_orderOf_eq_one]
    have ha_2 : a ^ 2 = 1 := by rw [← ha2, ← ha.orderOf, pow_orderOf_eq_one]
    have ha_7 : a ^ 7 = a := by
      calc
        a ^ 7 = (a ^ 2) ^ 3 * a := by group
        _ = a := by rw [ha_2, one_pow, one_mul]
    rw [hb_7, ha_7, mul_one]
    exact Equiv.Perm.isSwap_iff_cycleType.mpr (by rw [ha.cycleType, ha2])
  rcases hcases with ⟨h2, h7⟩ | ⟨h7, h2⟩
  · exact hsw c₁ c₂ hc1_cyc hc2_cyc h2 h7
  · rw [(hdisj12.commute.pow_pow 7 7).eq]
    exact hsw c₂ c₁ hc2_cyc hc1_cyc h2 h7

/-- **Gal(g/ℚ) is not solvable** (it is all of S₉). -/
theorem gal_not_solvable : ¬ Group.IsSolvable (gZ.map (Int.castRingHom ℚ)).Gal := by
  have hded59 := dedekind_mod_prime_cycleType_of_separable gZ gZ_monic
    (by norm_num : Nat.Prime 59) sepQ sep59 (r := 2) ![A59, B59]
    (fun i => by fin_cases i <;> simp [A59_monic, B59_monic])
    (fun i => by fin_cases i <;> simp [A59_irr, B59_irr])
    (by rw [fac59, Fin.prod_univ_two]; simp)
  have hded73 := dedekind_mod_prime_cycleType_of_separable gZ gZ_monic
    (by norm_num : Nat.Prime 73) sepQ sep73 (r := 2) ![A73, B73]
    (fun i => by fin_cases i <;> simp [A73_monic, B73_monic])
    (fun i => by fin_cases i <;> simp [A73_irr, B73_irr])
    (by rw [fac73, Fin.prod_univ_two]; simp)
  obtain ⟨α, hα⟩ := hded59.exists_roots
  obtain ⟨σ₁, π₁, hσ₁, hπ₁⟩ := hded59.exists_frob α hα
  obtain ⟨σ₂, π₂, hσ₂, hπ₂⟩ := hded73.exists_frob α hα
  let L := RatSplittingField gZ
  have hmapL : gZ.map (algebraMap ℤ L) =
      (gZ.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) := by
    rw [Polynomial.map_map]
    exact congrArg (fun φ => gZ.map φ) (RingHom.ext_int _ _)
  have hfacL := monic_eq_prod_X_sub_C_of_roots
    ((gZ_monic.map (Int.castRingHom ℚ)).map (algebraMap ℚ L))
    (by rw [Polynomial.natDegree_map, gZ_monic.natDegree_map]) α hα.injective
    fun t => by
      have h := hα.isRoot t
      rw [Polynomial.aeval_def, ← Polynomial.eval_map] at h
      exact (congrArg (Polynomial.eval (α t)) hmapL).symm.trans h
  obtain ⟨ρ, hρ⟩ := exists_galRootPermHom α hα.injective hfacL
  have hρ1 : ρ σ₁ = π₁ :=
    Equiv.Perm.ext fun k => hα.injective ((hρ σ₁ k).symm.trans (hσ₁ k))
  have hρ2 : ρ σ₂ = π₂ :=
    Equiv.Perm.ext fun k => hα.injective ((hρ σ₂ k).symm.trans (hσ₂ k))
  have hct1 : π₁.cycleType = {2, 7} := by
    rw [hπ₁, cycleTypeOfDegrees, show List.finRange 2 = [0, 1] by decide]
    simp [A59_deg, B59_deg]
    rfl
  have hct2 : π₂.cycleType = {8} := by
    rw [hπ₂, cycleTypeOfDegrees, show List.finRange 2 = [0, 1] by decide]
    simp [A73_deg, B73_deg]
  have hcard : Fintype.card (Fin gZ.natDegree) = 9 := by simp [gZ_natDegree]
  let H := ρ.range
  have hswap : (π₁ ^ 7).IsSwap := isSwap_pow7 hct1
  have hswapH : π₁ ^ 7 ∈ H := ⟨σ₁ ^ 7, by rw [map_pow, hρ1]⟩
  have hcyc : π₂.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by rw [hct2]; rfl)
  have hsupp : π₂.supportFinset.card = 8 := by
    rw [← Equiv.Perm.sum_cycleType, hct2]; rfl
  obtain ⟨a, ha⟩ : ∃ a, a ∉ π₂.supportFinset := by
    by_contra h
    push_neg at h
    have h1 := congrArg Finset.card (Finset.eq_univ_of_forall h)
    rw [hsupp, Finset.card_univ, hcard] at h1
    omega
  have hsub : π₂.supportFinset ⊆ Finset.univ.erase a := fun y hy =>
    Finset.mem_erase.2 ⟨fun h => ha (h ▸ hy), Finset.mem_univ _⟩
  have heq : π₂.supportFinset = Finset.univ.erase a :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard, hsupp])
  have hmov : ∀ x, x ≠ a → π₂ x ≠ x := fun x hx => by
    have : x ∈ π₂.supportFinset := heq ▸ Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩
    simpa using this
  have hfix : π₂ a = a := by simpa using ha
  have hroot : ∀ k, Polynomial.aeval (α k) (gZ.map (Int.castRingHom ℚ)) = 0 := fun k => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← hmapL, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hα.isRoot k
  have hmin : ∀ k, minpoly ℚ (α k) = gZ.map (Int.castRingHom ℚ) := fun k =>
    (minpoly.eq_of_irreducible_of_monic gQ_irred (hroot k)
      (gZ_monic.map (Int.castRingHom ℚ))).symm
  have htrans : ∀ i j, ∃ σ : L ≃ₐ[ℚ] L, σ (α i) = α j := fun i j => by
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (E := L)).1
      ((hmin j).trans (hmin i).symm)
    exact ⟨σ, hσ⟩
  haveI : MulAction.IsPretransitive H (Fin gZ.natDegree) := ⟨fun i j => by
    obtain ⟨σ, hσ⟩ := htrans i j
    exact ⟨⟨ρ σ, σ, rfl⟩, hα.injective ((hρ σ i).symm.trans hσ)⟩⟩
  have hstab : MulAction.IsPretransitive (MulAction.stabilizer H a)
      (SubMulAction.ofStabilizer H a) := ⟨fun x y => by
    have hxa : (x : Fin gZ.natDegree) ≠ a := (SubMulAction.mem_ofStabilizer_iff H a).1 x.prop
    have hya : (y : Fin gZ.natDegree) ≠ a := (SubMulAction.mem_ofStabilizer_iff H a).1 y.prop
    obtain ⟨k, hk⟩ := hcyc.exists_zpow_eq (hmov _ hxa) (hmov _ hya)
    have hmemH : π₂ ^ k ∈ H := ⟨σ₂ ^ k, by rw [map_zpow, hρ2]⟩
    have hst : (⟨π₂ ^ k, hmemH⟩ : H) ∈ MulAction.stabilizer H a := by
      rw [MulAction.mem_stabilizer_iff]
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix k
    exact ⟨⟨_, hst⟩, Subtype.ext hk⟩⟩
  have h2 : MulAction.IsMultiplyPretransitive H (Fin gZ.natDegree) 2 :=
    (SubMulAction.ofStabilizer.isMultiplyPretransitive (G := H) (n := 1) (a := a)).mpr
      (MulAction.is_one_pretransitive_iff.mpr hstab)
  have hprim : MulAction.IsPreprimitive H (Fin gZ.natDegree) :=
    MulAction.isPreprimitive_of_is_two_pretransitive h2
  have htop : H = ⊤ :=
    Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim _ hswap hswapH
  have hsurj : Function.Surjective ρ := fun π => by
    have : π ∈ H := htop ▸ Subgroup.mem_top π
    exact this
  intro hS
  have : Group.IsSolvable (L ≃ₐ[ℚ] L) := hS
  have h5 : 5 ≤ Cardinal.mk (Fin gZ.natDegree) := by
    rw [Cardinal.mk_fin, gZ_natDegree]; norm_num
  exact Equiv.Perm.not_isSolvable (Fin gZ.natDegree) h5 (Group.isSolvable_of_surjective hsurj)

/-- Any complex root of `g` is not expressible by radicals over ℚ. -/
theorem root_not_solvableByRad (x : ℂ) (hx : Polynomial.aeval x (gZ.map (Int.castRingHom ℚ)) = 0) :
    x ∉ solvableByRad ℚ ℂ := fun h =>
  gal_not_solvable (isSolvable_gal_of_irreducible h gQ_irred hx)

end G225
