import Mathlib
import G225.Gal2
import G225.Cert

/-! # G225 optimization part: the Lyapunov trace maximum for A = [[-5,2,1],[0,-4,1],[0,0,-3]]
equals Λ/5040 with Λ a root of f9; hence it is not expressible by radicals. -/

open Polynomial Matrix

namespace G225

def Am : Matrix (Fin 3) (Fin 3) ℝ := !![-5, 2, 1; 0, -4, 1; 0, 0, -3]

/-- Explicit Lyapunov solution for symmetric `X`. -/
noncomputable def Pm (X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(504 * X 0 0 + 224 * X 0 1 + 154 * X 0 2 + 56 * X 1 1 + 92 * X 1 2 + 41 * X 2 2) / 5040,
     (16 * X 0 1 + 2 * X 0 2 + 4 * X 1 1 + 4 * X 1 2 + X 2 2) / 144,
     (14 * X 0 2 + 4 * X 1 2 + 3 * X 2 2) / 112;
     (16 * X 0 1 + 2 * X 0 2 + 4 * X 1 1 + 4 * X 1 2 + X 2 2) / 144,
     (21 * X 1 1 + 6 * X 1 2 + X 2 2) / 168, (6 * X 1 2 + X 2 2) / 42;
     (14 * X 0 2 + 4 * X 1 2 + 3 * X 2 2) / 112, (6 * X 1 2 + X 2 2) / 42, X 2 2 / 6]

@[simp] theorem Am_00 : Am 0 0 = -5 := rfl
@[simp] theorem Am_01 : Am 0 1 = 2 := rfl
@[simp] theorem Am_02 : Am 0 2 = 1 := rfl
@[simp] theorem Am_10 : Am 1 0 = 0 := rfl
@[simp] theorem Am_11 : Am 1 1 = -4 := rfl
@[simp] theorem Am_12 : Am 1 2 = 1 := rfl
@[simp] theorem Am_20 : Am 2 0 = 0 := rfl
@[simp] theorem Am_21 : Am 2 1 = 0 := rfl
@[simp] theorem Am_22 : Am 2 2 = -3 := rfl
@[simp] theorem Pm_00 (X : Matrix (Fin 3) (Fin 3) ℝ) : Pm X 0 0 = (504 * X 0 0 + 224 * X 0 1 + 154 * X 0 2 + 56 * X 1 1 + 92 * X 1 2 + 41 * X 2 2) / 5040 := rfl
@[simp] theorem Pm_01 (X : Matrix (Fin 3) (Fin 3) ℝ) : Pm X 0 1 = (16 * X 0 1 + 2 * X 0 2 + 4 * X 1 1 + 4 * X 1 2 + X 2 2) / 144 := rfl
@[simp] theorem Pm_02 (X : Matrix (Fin 3) (Fin 3) ℝ) : Pm X 0 2 = (14 * X 0 2 + 4 * X 1 2 + 3 * X 2 2) / 112 := rfl
@[simp] theorem Pm_10 (X : Matrix (Fin 3) (Fin 3) ℝ) : Pm X 1 0 = (16 * X 0 1 + 2 * X 0 2 + 4 * X 1 1 + 4 * X 1 2 + X 2 2) / 144 := rfl
@[simp] theorem Pm_11 (X : Matrix (Fin 3) (Fin 3) ℝ) : Pm X 1 1 = (21 * X 1 1 + 6 * X 1 2 + X 2 2) / 168 := rfl
@[simp] theorem Pm_12 (X : Matrix (Fin 3) (Fin 3) ℝ) : Pm X 1 2 = (6 * X 1 2 + X 2 2) / 42 := rfl
@[simp] theorem Pm_20 (X : Matrix (Fin 3) (Fin 3) ℝ) : Pm X 2 0 = (14 * X 0 2 + 4 * X 1 2 + 3 * X 2 2) / 112 := rfl
@[simp] theorem Pm_21 (X : Matrix (Fin 3) (Fin 3) ℝ) : Pm X 2 1 = (6 * X 1 2 + X 2 2) / 42 := rfl
@[simp] theorem Pm_22 (X : Matrix (Fin 3) (Fin 3) ℝ) : Pm X 2 2 = X 2 2 / 6 := rfl

theorem Am_simp_set : True := trivial

theorem symm_entries {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ = U) :
    U 1 0 = U 0 1 ∧ U 2 0 = U 0 2 ∧ U 2 1 = U 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.transpose_apply] using congrFun (congrFun hU 0) 1
  · simpa [Matrix.transpose_apply] using congrFun (congrFun hU 0) 2
  · simpa [Matrix.transpose_apply] using congrFun (congrFun hU 1) 2

theorem lyap (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : Xᵀ = X) : Am * Pm X + Pm X * Amᵀ = -X := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Am_00, Am_01, Am_02, Am_10, Am_11, Am_12, Am_20, Am_21, Am_22, Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22] <;> linarith

theorem lyap_unique (X P : Matrix (Fin 3) (Fin 3) ℝ) (hX : Xᵀ = X)
    (hP : Am * P + P * Amᵀ = -X) : P = Pm X := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = P - Pm X := ⟨_, rfl⟩
  have hD : Am * D + D * Amᵀ = 0 := by
    rw [hDdef, Matrix.mul_sub, Matrix.sub_mul]
    have h2 := lyap X hX
    calc Am * P - Am * Pm X + (P * Amᵀ - Pm X * Amᵀ)
        = (Am * P + P * Amᵀ) - (Am * Pm X + Pm X * Amᵀ) := by abel
      _ = 0 := by rw [hP, h2, sub_self]
  have hE : ∀ i j, (Am * D + D * Amᵀ) i j = 0 := fun i j => by rw [hD]; rfl
  have e00 := hE 0 0; have e01 := hE 0 1; have e02 := hE 0 2
  have e10 := hE 1 0; have e11 := hE 1 1; have e12 := hE 1 2
  have e20 := hE 2 0; have e21 := hE 2 1; have e22 := hE 2 2
  simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Am_00, Am_01, Am_02, Am_10, Am_11, Am_12, Am_20, Am_21, Am_22, Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  have hz : D = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  rw [hDdef] at hz
  exact sub_eq_zero.mp hz

/-- Symmetrized bilinear form of the objective `X ↦ tr(P(X) X)`. -/
noncomputable def Bs : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => ((Pm X * Y).trace + (Pm Y * X).trace) / 2)
    (by intros; simp only [LinearMap.mk₂_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Am_00, Am_01, Am_02, Am_10, Am_11, Am_12, Am_20, Am_21, Am_22, Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22]; ring)
    (by intros; simp only [LinearMap.mk₂_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Am_00, Am_01, Am_02, Am_10, Am_11, Am_12, Am_20, Am_21, Am_22, Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22]; ring)
    (by intros; simp only [LinearMap.mk₂_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Am_00, Am_01, Am_02, Am_10, Am_11, Am_12, Am_20, Am_21, Am_22, Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22]; ring)
    (by intros; simp only [LinearMap.mk₂_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Am_00, Am_01, Am_02, Am_10, Am_11, Am_12, Am_20, Am_21, Am_22, Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22]; ring)

theorem Bs_symm (X Y : Matrix (Fin 3) (Fin 3) ℝ) : Bs X Y = Bs Y X := by
  simp [Bs]; ring

theorem trace_eq_Bs (X : Matrix (Fin 3) (Fin 3) ℝ) : (Pm X * X).trace = Bs X X := by
  simp [Bs]

theorem Bs_eq (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᵀ = U) : Bs U U = 426839*(U 2 2)^2/2630340 + 24355*((U 1 2) + 1678*(U 2 2)/24355)^2/88347 + 1803*((U 1 1) + 502*(U 1 2)/4207 + 697*(U 2 2)/37863)^2/14848 + 87*((U 0 2) - (U 1 1)/116 + 163*(U 1 2)/1218 + 85*(U 2 2)/812)^2/352 + 88*((U 0 1) + 17*(U 0 2)/352 + 43*(U 1 1)/352 + 73*(U 1 2)/616 + 137*(U 2 2)/4928)^2/405 + ((U 0 0) + 2*(U 0 1)/9 + 11*(U 0 2)/72 + (U 1 1)/18 + 23*(U 1 2)/252 + 41*(U 2 2)/1008)^2/10 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hU
  simp only [Bs, LinearMap.mk₂_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Am_00, Am_01, Am_02, Am_10, Am_11, Am_12, Am_20, Am_21, Am_22, Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22, h10, h20, h21]; ring

/-- The objective is a positive semidefinite quadratic form on symmetric matrices (LDLᵀ). -/
theorem Bs_nonneg (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᵀ = U) : 0 ≤ Bs U U := by
  rw [Bs_eq U hU]; positivity

/-- `5040 · tr(P(vvᵀ) vvᵀ)`. -/
def ph (x y z : ℝ) : ℝ := 504*x^4 + 224*x^3*y + 154*x^3*z + 1176*x^2*y^2 + 232*x^2*y*z + 1301*x^2*z^2 + 280*x*y^3 + 280*x*y^2*z + 430*x*y*z^2 + 270*x*z^3 + 630*y^4 + 180*y^3*z + 1470*y^2*z^2 + 240*y*z^3 + 840*z^4

theorem ph_hom (r x y z : ℝ) : ph (r * x) (r * y) (r * z) = r ^ 4 * ph x y z := by
  unfold ph; ring

theorem Bs_vecMulVec (w : Fin 3 → ℝ) :
    Bs (vecMulVec w w) (vecMulVec w w) = ph (w 0) (w 1) (w 2) / 5040 := by
  rw [Bs_eq _ (by simp [Matrix.transpose_vecMulVec])]
  simp only [vecMulVec_apply, ph]; ring

/-- Value bound: for feasible `X`, the objective is at most `Λ / 5040`. -/
theorem value_le (lam : ℝ) (hhom : ∀ a b c : ℝ, ph a b c ≤ lam * (a^2 + b^2 + c^2)^2)
    (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X.PosSemidef) (htr : X.trace = 1) :
    Bs X X ≤ lam / 5040 := by
  obtain ⟨m, w, hXw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  simp only [star_trivial] at hXw
  set W : _ → Matrix (Fin 3) (Fin 3) ℝ := fun i => vecMulVec (w i) (w i) with hWdef
  set nrm : _ → ℝ := fun i => w i 0 ^ 2 + w i 1 ^ 2 + w i 2 ^ 2 with hndef
  have hn0 : ∀ i, 0 ≤ nrm i := fun i => by positivity
  have hQi : ∀ i, Bs (W i) (W i) ≤ lam / 5040 * nrm i ^ 2 := fun i => by
    rw [hWdef, Bs_vecMulVec]
    have := hhom (w i 0) (w i 1) (w i 2)
    simp only [hndef]; linarith
  have hWsym : ∀ i, (W i)ᵀ = W i := fun i => by simp [hWdef, Matrix.transpose_vecMulVec]
  have hzero : ∀ i, nrm i = 0 → W i = 0 := fun i hi => by
    have h0 : ∀ k, w i k = 0 := by
      intro k; simp only [hndef] at hi
      fin_cases k <;> simp <;> nlinarith [sq_nonneg (w i 0), sq_nonneg (w i 1), sq_nonneg (w i 2)]
    ext a b; simp [hWdef, vecMulVec_apply, h0]
  have hpair : ∀ i j, Bs (W i) (W j) ≤ lam / 5040 * nrm i * nrm j := fun i j => by
    by_cases hi : nrm i = 0
    · simp [hzero i hi, hi]
    by_cases hj : nrm j = 0
    · simp [hzero j hj, hj]
    have hpi : 0 < nrm i := lt_of_le_of_ne (hn0 i) (Ne.symm hi)
    have hpj : 0 < nrm j := lt_of_le_of_ne (hn0 j) (Ne.symm hj)
    have hnn := Bs_nonneg (nrm j • W i - nrm i • W j)
      (by rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, hWsym, hWsym])
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hnn
    rw [Bs_symm (W j) (W i)] at hnn
    have key : (nrm i * nrm j) * Bs (W i) (W j) ≤ (nrm i * nrm j) * (lam / 5040 * nrm i * nrm j) := by
      nlinarith [mul_le_mul_of_nonneg_left (hQi i) (sq_nonneg (nrm j)),
        mul_le_mul_of_nonneg_left (hQi j) (sq_nonneg (nrm i))]
    exact le_of_mul_le_mul_left key (by positivity)
  have hsum : Bs X X = ∑ i, ∑ j, Bs (W i) (W j) := by
    rw [hXw]; simp [hWdef, map_sum, LinearMap.sum_apply]; exact Finset.sum_comm
  have htrs : ∑ i, nrm i = 1 := by
    rw [← htr, hXw, Matrix.trace_sum]
    simp [hndef, Matrix.trace, Fin.sum_univ_three, vecMulVec_apply, sq]
  rw [hsum]
  calc ∑ i, ∑ j, Bs (W i) (W j) ≤ ∑ i, ∑ j, lam / 5040 * nrm i * nrm j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = lam / 5040 * ((∑ i, nrm i) * (∑ j, nrm j)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = lam / 5040 := by rw [htrs]; ring

/-- Unit sphere in ℝ³. -/
def Sph : Set (Fin 3 → ℝ) := {v | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1}

theorem Sph_compact : IsCompact Sph := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset ?_
    intro v hv
    simp only [Sph, Set.mem_setOf_eq] at hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    fin_cases i <;> simp <;> constructor <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- Existence of a maximizer on the sphere, with the homogeneous bound. -/
theorem exists_max : ∃ v : Fin 3 → ℝ, v ∈ Sph ∧
    ∀ a b c : ℝ, ph a b c ≤ ph (v 0) (v 1) (v 2) * (a^2 + b^2 + c^2)^2 := by
  obtain ⟨v, hv, hmax⟩ := Sph_compact.exists_isMaxOn ⟨![0, 0, 1], by simp [Sph]⟩
    (f := fun v => ph (v 0) (v 1) (v 2)) (Continuous.continuousOn (by unfold ph; fun_prop))
  refine ⟨v, hv, fun a b c => ?_⟩
  set n := a^2 + b^2 + c^2 with hn
  by_cases h0 : n = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    subst ha hb hc; rw [h0]; simp [ph]
  have hnpos : 0 < n := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  set r := Real.sqrt n with hr
  have hrpos : 0 < r := Real.sqrt_pos.mpr hnpos
  have hr2 : r ^ 2 = n := Real.sq_sqrt hnpos.le
  have hu : ![a / r, b / r, c / r] ∈ Sph := by
    simp only [Sph, Set.mem_setOf_eq]; simp
    field_simp; rw [hr2]
  have hle := hmax hu
  simp only [Set.mem_setOf_eq] at hle
  simp at hle
  have hsc : ph a b c = r ^ 4 * ph (a / r) (b / r) (c / r) := by
    rw [← ph_hom]; congr 1 <;> field_simp
  rw [hsc]
  have : r ^ 4 = n ^ 2 := by rw [← hr2]; ring
  rw [this]
  nlinarith [sq_nonneg n]


theorem crit_x (lam x0 y0 z0 : ℝ) (hhom : ∀ a b c : ℝ, ph a b c ≤ lam * (a^2 + b^2 + c^2)^2)
    (hval : ph x0 y0 z0 = lam) (hS : x0^2 + y0^2 + z0^2 = 1) :
    -4*lam*x0^3 - 4*lam*x0*y0^2 - 4*lam*x0*z0^2 + 2016*x0^3 + 672*x0^2*y0 + 462*x0^2*z0 + 2352*x0*y0^2 + 464*x0*y0*z0 + 2602*x0*z0^2 + 280*y0^3 + 280*y0^2*z0 + 430*y0*z0^2 + 270*z0^3 = 0 := by
  let p : ℝ[X] := C (-lam*x0^4 - 2*lam*x0^2*y0^2 - 2*lam*x0^2*z0^2 - lam*y0^4 - 2*lam*y0^2*z0^2 - lam*z0^4 + 504*x0^4 + 224*x0^3*y0 + 154*x0^3*z0 + 1176*x0^2*y0^2 + 232*x0^2*y0*z0 + 1301*x0^2*z0^2 + 280*x0*y0^3 + 280*x0*y0^2*z0 + 430*x0*y0*z0^2 + 270*x0*z0^3 + 630*y0^4 + 180*y0^3*z0 + 1470*y0^2*z0^2 + 240*y0*z0^3 + 840*z0^4) + C (-4*lam*x0^3 - 4*lam*x0*y0^2 - 4*lam*x0*z0^2 + 2016*x0^3 + 672*x0^2*y0 + 462*x0^2*z0 + 2352*x0*y0^2 + 464*x0*y0*z0 + 2602*x0*z0^2 + 280*y0^3 + 280*y0^2*z0 + 430*y0*z0^2 + 270*z0^3) * X + C (-6*lam*x0^2 - 2*lam*y0^2 - 2*lam*z0^2 + 3024*x0^2 + 672*x0*y0 + 462*x0*z0 + 1176*y0^2 + 232*y0*z0 + 1301*z0^2) * X ^ 2 + C (-4*lam*x0 + 2016*x0 + 224*y0 + 154*z0) * X ^ 3 + C (504 - lam) * X ^ 4
  have heq : ∀ t, ph (x0 + t) y0 z0 - lam * ((x0 + t)^2 + y0^2 + z0^2)^2 = p.eval t := by
    intro t; simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_pow]; unfold ph; ring
  have hmax : IsLocalMax (fun t => p.eval t) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only
    rw [← heq, ← heq]
    have h1 := hhom (x0 + t) y0 z0
    have h0 : ph (x0 + 0) y0 z0 - lam * ((x0 + 0)^2 + y0^2 + z0^2)^2 = 0 := by
      simp only [add_zero]; rw [hval, hS]; ring
    linarith
  have hd := hmax.hasDerivAt_eq_zero (p.hasDerivAt 0)
  simp only [p, derivative_add, derivative_C, derivative_C_mul_X, derivative_C_mul_X_pow,
    eval_add, eval_zero, eval_C, eval_mul, eval_pow, eval_X, eval_natCast, eval_one] at hd
  linear_combination hd

theorem crit_y (lam x0 y0 z0 : ℝ) (hhom : ∀ a b c : ℝ, ph a b c ≤ lam * (a^2 + b^2 + c^2)^2)
    (hval : ph x0 y0 z0 = lam) (hS : x0^2 + y0^2 + z0^2 = 1) :
    -4*lam*x0^2*y0 - 4*lam*y0^3 - 4*lam*y0*z0^2 + 224*x0^3 + 2352*x0^2*y0 + 232*x0^2*z0 + 840*x0*y0^2 + 560*x0*y0*z0 + 430*x0*z0^2 + 2520*y0^3 + 540*y0^2*z0 + 2940*y0*z0^2 + 240*z0^3 = 0 := by
  let p : ℝ[X] := C (-lam*x0^4 - 2*lam*x0^2*y0^2 - 2*lam*x0^2*z0^2 - lam*y0^4 - 2*lam*y0^2*z0^2 - lam*z0^4 + 504*x0^4 + 224*x0^3*y0 + 154*x0^3*z0 + 1176*x0^2*y0^2 + 232*x0^2*y0*z0 + 1301*x0^2*z0^2 + 280*x0*y0^3 + 280*x0*y0^2*z0 + 430*x0*y0*z0^2 + 270*x0*z0^3 + 630*y0^4 + 180*y0^3*z0 + 1470*y0^2*z0^2 + 240*y0*z0^3 + 840*z0^4) + C (-4*lam*x0^2*y0 - 4*lam*y0^3 - 4*lam*y0*z0^2 + 224*x0^3 + 2352*x0^2*y0 + 232*x0^2*z0 + 840*x0*y0^2 + 560*x0*y0*z0 + 430*x0*z0^2 + 2520*y0^3 + 540*y0^2*z0 + 2940*y0*z0^2 + 240*z0^3) * X + C (-2*lam*x0^2 - 6*lam*y0^2 - 2*lam*z0^2 + 1176*x0^2 + 840*x0*y0 + 280*x0*z0 + 3780*y0^2 + 540*y0*z0 + 1470*z0^2) * X ^ 2 + C (-4*lam*y0 + 280*x0 + 2520*y0 + 180*z0) * X ^ 3 + C (630 - lam) * X ^ 4
  have heq : ∀ t, ph x0 (y0 + t) z0 - lam * (x0^2 + (y0 + t)^2 + z0^2)^2 = p.eval t := by
    intro t; simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_pow]; unfold ph; ring
  have hmax : IsLocalMax (fun t => p.eval t) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only
    rw [← heq, ← heq]
    have h1 := hhom x0 (y0 + t) z0
    have h0 : ph x0 (y0 + 0) z0 - lam * (x0^2 + (y0 + 0)^2 + z0^2)^2 = 0 := by
      simp only [add_zero]; rw [hval, hS]; ring
    linarith
  have hd := hmax.hasDerivAt_eq_zero (p.hasDerivAt 0)
  simp only [p, derivative_add, derivative_C, derivative_C_mul_X, derivative_C_mul_X_pow,
    eval_add, eval_zero, eval_C, eval_mul, eval_pow, eval_X, eval_natCast, eval_one] at hd
  linear_combination hd

theorem crit_z (lam x0 y0 z0 : ℝ) (hhom : ∀ a b c : ℝ, ph a b c ≤ lam * (a^2 + b^2 + c^2)^2)
    (hval : ph x0 y0 z0 = lam) (hS : x0^2 + y0^2 + z0^2 = 1) :
    -4*lam*x0^2*z0 - 4*lam*y0^2*z0 - 4*lam*z0^3 + 154*x0^3 + 232*x0^2*y0 + 2602*x0^2*z0 + 280*x0*y0^2 + 860*x0*y0*z0 + 810*x0*z0^2 + 180*y0^3 + 2940*y0^2*z0 + 720*y0*z0^2 + 3360*z0^3 = 0 := by
  let p : ℝ[X] := C (-lam*x0^4 - 2*lam*x0^2*y0^2 - 2*lam*x0^2*z0^2 - lam*y0^4 - 2*lam*y0^2*z0^2 - lam*z0^4 + 504*x0^4 + 224*x0^3*y0 + 154*x0^3*z0 + 1176*x0^2*y0^2 + 232*x0^2*y0*z0 + 1301*x0^2*z0^2 + 280*x0*y0^3 + 280*x0*y0^2*z0 + 430*x0*y0*z0^2 + 270*x0*z0^3 + 630*y0^4 + 180*y0^3*z0 + 1470*y0^2*z0^2 + 240*y0*z0^3 + 840*z0^4) + C (-4*lam*x0^2*z0 - 4*lam*y0^2*z0 - 4*lam*z0^3 + 154*x0^3 + 232*x0^2*y0 + 2602*x0^2*z0 + 280*x0*y0^2 + 860*x0*y0*z0 + 810*x0*z0^2 + 180*y0^3 + 2940*y0^2*z0 + 720*y0*z0^2 + 3360*z0^3) * X + C (-2*lam*x0^2 - 2*lam*y0^2 - 6*lam*z0^2 + 1301*x0^2 + 430*x0*y0 + 810*x0*z0 + 1470*y0^2 + 720*y0*z0 + 5040*z0^2) * X ^ 2 + C (-4*lam*z0 + 270*x0 + 240*y0 + 3360*z0) * X ^ 3 + C (840 - lam) * X ^ 4
  have heq : ∀ t, ph x0 y0 (z0 + t) - lam * (x0^2 + y0^2 + (z0 + t)^2)^2 = p.eval t := by
    intro t; simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_pow]; unfold ph; ring
  have hmax : IsLocalMax (fun t => p.eval t) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only
    rw [← heq, ← heq]
    have h1 := hhom x0 y0 (z0 + t)
    have h0 : ph x0 y0 (z0 + 0) - lam * (x0^2 + y0^2 + (z0 + 0)^2)^2 = 0 := by
      simp only [add_zero]; rw [hval, hS]; ring
    linarith
  have hd := hmax.hasDerivAt_eq_zero (p.hasDerivAt 0)
  simp only [p, derivative_add, derivative_C, derivative_C_mul_X, derivative_C_mul_X_pow,
    eval_add, eval_zero, eval_C, eval_mul, eval_pow, eval_X, eval_natCast, eval_one] at hd
  linear_combination hd


/-- The value polynomial `f9` (the minimal polynomial of `5040 ·` optimum, up to scaling). -/
def f9 (lam : ℝ) : ℝ := 102297596092280832*lam^9 - 405910984852434708480*lam^8 + 694676425268623276045568*lam^7 - 675903462467768625423914240*lam^6 + 413426183910396417399813584400*lam^5 - 165302441386987098105295436057000*lam^4 + 43298014494846003914512070289434375*lam^3 - 7177016145163461027316170232919568750*lam^2 + 684164440099084446373563935718122812500*lam - 28613945720986399647905793397094300625000

/-- Critical-point theorem: `Λ = max ph` on the sphere is a root of `f9`. -/
theorem max_root (v : Fin 3 → ℝ) (hv : v ∈ Sph)
    (hhom : ∀ a b c : ℝ, ph a b c ≤ ph (v 0) (v 1) (v 2) * (a^2 + b^2 + c^2)^2) :
    f9 (ph (v 0) (v 1) (v 2)) = 0 := by
  set lam := ph (v 0) (v 1) (v 2) with hlam
  simp only [Sph, Set.mem_setOf_eq] at hv
  have h840 : 840 ≤ lam := by
    have := hhom 0 0 1; simp [ph] at this; linarith
  have hz : v 2 ≠ 0 := by
    intro hz0
    have hS2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [hz0] at hv; linarith
    have hb : ph (v 0) (v 1) 0 ≤ 800 := by
      have hsos : 800 * (v 0 ^ 2 + v 1 ^ 2) ^ 2 - ph (v 0) (v 1) 0 =
          (fun x y : ℝ => (296) * (x^2 - 14*x*y/37)^2 + (14120/37) * (x*y - 259*y^2/706)^2 + (41880/353) * (y^2)^2) (v 0) (v 1) := by
        simp only; unfold ph; ring
      have hpos : 0 ≤ (fun x y : ℝ => (296) * (x^2 - 14*x*y/37)^2 + (14120/37) * (x*y - 259*y^2/706)^2 + (41880/353) * (y^2)^2) (v 0) (v 1) := by simp only; positivity
      rw [hS2] at hsos; linarith
    rw [hz0] at hlam; linarith
  have cx := crit_x lam (v 0) (v 1) (v 2) hhom rfl hv
  have cy := crit_y lam (v 0) (v 1) (v 2) hhom rfl hv
  have cz := crit_z lam (v 0) (v 1) (v 2) hhom rfl hv
  have hval : ph (v 0) (v 1) (v 2) = lam := rfl
  obtain ⟨x, hx⟩ : ∃ x, v 0 = x * v 2 := ⟨v 0 / v 2, by field_simp⟩
  obtain ⟨y, hy⟩ : ∃ y, v 1 = y * v 2 := ⟨v 1 / v 2, by field_simp⟩
  set z0 := v 2
  rw [hx, hy] at cx cy cz hv hval
  unfold ph at hval
  have h1 : -154*x^4 - 232*x^3*y - 586*x^3 - 280*x^2*y^2 - 188*x^2*y - 348*x^2 - 180*x*y^3 - 588*x*y^2 - 256*x*y - 758*x + 280*y^3 + 280*y^2 + 430*y + 270 = 0 := by
    have : z0 ^ 3 * (-154*x^4 - 232*x^3*y - 586*x^3 - 280*x^2*y^2 - 188*x^2*y - 348*x^2 - 180*x*y^3 - 588*x*y^2 - 256*x*y - 758*x + 280*y^3 + 280*y^2 + 430*y + 270) = 0 := by linear_combination cx - x * cz
    simpa [hz] using this
  have h2 : -154*x^3*y + 224*x^3 - 232*x^2*y^2 - 250*x^2*y + 232*x^2 - 280*x*y^3 - 20*x*y^2 - 250*x*y + 430*x - 180*y^4 - 420*y^3 - 180*y^2 - 420*y + 240 = 0 := by
    have : z0 ^ 3 * (-154*x^3*y + 224*x^3 - 232*x^2*y^2 - 250*x^2*y + 232*x^2 - 280*x*y^3 - 20*x*y^2 - 250*x*y + 430*x - 180*y^4 - 420*y^3 - 180*y^2 - 420*y + 240) = 0 := by linear_combination cy - y * cz
    simpa [hz] using this
  have h3 : -lam*x^4 - 2*lam*x^2*y^2 - 2*lam*x^2 - lam*y^4 - 2*lam*y^2 - lam + 504*x^4 + 224*x^3*y + 154*x^3 + 1176*x^2*y^2 + 232*x^2*y + 1301*x^2 + 280*x*y^3 + 280*x*y^2 + 430*x*y + 270*x + 630*y^4 + 180*y^3 + 1470*y^2 + 240*y + 840 = 0 := by
    have : z0 ^ 4 * (-lam*x^4 - 2*lam*x^2*y^2 - 2*lam*x^2 - lam*y^4 - 2*lam*y^2 - lam + 504*x^4 + 224*x^3*y + 154*x^3 + 1176*x^2*y^2 + 232*x^2*y + 1301*x^2 + 280*x*y^3 + 280*x*y^2 + 430*x*y + 270*x + 630*y^4 + 180*y^3 + 1470*y^2 + 240*y + 840) = 0 := by
      linear_combination hval - lam * (x^2 * z0^2 + y^2 * z0^2 + z0^2 + 1) * hv
    simpa [hz] using this
  have hc := elim_cert x y lam h1 h2 h3
  have hprod : (lam - 210) * f9 lam = 0 := by unfold f9; linear_combination (1 / (66295604166099085612945872045398034197877859986351872836768330507988891846929334003665021746098190721004993357027635057723659972036294103057397851534029590880) : ℝ) * hc
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · exact h

end G225
