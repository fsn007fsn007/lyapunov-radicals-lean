import G225.Opt

/-! # Main theorem (G225).
For A = [[-5,2,1],[0,-4,1],[0,0,-3]], the maximum of tr(P X) over X ⪰ 0, tr X = 1, where
A P + P Aᵀ = -X, exists and is not expressible by radicals over ℚ. -/

open Polynomial Matrix

namespace G225

/-- Values of the Lyapunov trace objective on the spectraplex. -/
def valueSet : Set ℝ := {r | ∃ X : Matrix (Fin 3) (Fin 3) ℝ, X.PosSemidef ∧ X.trace = 1 ∧
  ∃ P : Matrix (Fin 3) (Fin 3) ℝ, Am * P + P * Amᵀ = -X ∧ r = (P * X).trace}

theorem lyapunov_trace_max_not_solvable_by_radicals :
    ∃ V : ℝ, IsGreatest valueSet V ∧ (V : ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨v, hv, hhom⟩ := exists_max
  set lam := ph (v 0) (v 1) (v 2) with hlam
  refine ⟨lam / 5040, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨vecMulVec v v, ?_, ?_, Pm (vecMulVec v v),
      lyap _ (by simp [Matrix.transpose_vecMulVec]), ?_⟩
    · exact Matrix.posSemidef_iff_eq_sum_vecMulVec.mpr ⟨1, fun _ => v, by simp⟩
    · simp only [Sph, Set.mem_setOf_eq] at hv
      simp [Matrix.trace, Fin.sum_univ_three, vecMulVec_apply]
      linear_combination hv
    · rw [trace_eq_Bs, Bs_vecMulVec]
  · rintro r ⟨X, hX, htr, P, hP, rfl⟩
    have hXs : Xᵀ = X := by
      have := hX.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [lyap_unique X P hXs hP, trace_eq_Bs]
    exact value_le lam hhom X hX htr
  · have hf := max_root v hv hhom
    rw [← hlam] at hf
    intro hmem
    have hreal : aeval ((102297596092280832 : ℝ) * lam) (gZ.map (Int.castRingHom ℚ)) = 0 := by
      rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
      simp only [gZ, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_neg, map_one]
      unfold f9 at hf
      linear_combination ((102297596092280832 : ℝ)) ^ 8 * hf
    have hx : algebraMap ℚ ℂ ((102297596092280832 : ℚ) * 5040) * ((lam / 5040 : ℝ) : ℂ) =
        algebraMap ℝ ℂ ((102297596092280832 : ℝ) * lam) := by
      simp only [Complex.coe_algebraMap, map_mul, map_ofNat, eq_ratCast]
      push_cast; ring
    have hc : algebraMap ℝ ℂ ((102297596092280832 : ℝ) * lam) ∈ solvableByRad ℚ ℂ := by
      rw [← hx]
      exact (solvableByRad ℚ ℂ).mul_mem ((solvableByRad ℚ ℂ).algebraMap_mem _) hmem
    refine root_not_solvableByRad _ ?_ hc
    rw [Polynomial.aeval_algebraMap_apply, hreal, map_zero]

end G225
