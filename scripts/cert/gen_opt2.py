import pickle
Lc,dirs=pickle.load(open('optdata.pkl','rb'))
def dirblock(name, var):
    c=dirs[var]
    arg={'x':'(x0 + t) y0 z0','y':'x0 (y0 + t) z0','z':'x0 y0 (z0 + t)'}[var]
    nrm={'x':'((x0 + t)^2 + y0^2 + z0^2)','y':'(x0^2 + (y0 + t)^2 + z0^2)','z':'(x0^2 + y0^2 + (z0 + t)^2)'}[var]
    w={'x':'(x0 + t) y0 z0','y':'x0 (y0 + t) z0','z':'x0 y0 (z0 + t)'}[var]
    return f'''
theorem crit_{var} (lam x0 y0 z0 : ℝ) (hhom : ∀ a b c : ℝ, ph a b c ≤ lam * (a^2 + b^2 + c^2)^2)
    (hval : ph x0 y0 z0 = lam) (hS : x0^2 + y0^2 + z0^2 = 1) :
    {c[1]} = 0 := by
  let p : ℝ[X] := C ({c[0]}) + C ({c[1]}) * X + C ({c[2]}) * X ^ 2 + C ({c[3]}) * X ^ 3 + C ({c[4]}) * X ^ 4
  have heq : ∀ t, ph {arg} - lam * {nrm}^2 = p.eval t := by
    intro t; simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_pow]; unfold ph; ring
  have hmax : IsLocalMax (fun t => p.eval t) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only
    rw [← heq, ← heq]
    have h1 := hhom {w}
    have h0 : ph {arg.replace("+ t","+ 0")} - lam * {nrm.replace("+ t","+ 0")}^2 = 0 := by
      simp only [add_zero]; rw [hval, hS]; ring
    linarith
  have hd := hmax.hasDerivAt_eq_zero (p.hasDerivAt 0)
  simpa [p] using hd
'''
T=r'''import Mathlib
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
    simp [Am, Pm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;> linarith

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
  simp [Am, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  have hz : D = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  rw [hDdef] at hz
  exact sub_eq_zero.mp hz

/-- Symmetrized bilinear form of the objective `X ↦ tr(P(X) X)`. -/
noncomputable def Bs : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => ((Pm X * Y).trace + (Pm Y * X).trace) / 2)
    (by intros; simp [Pm, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]; ring)
    (by intros; simp [Pm, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]; ring)
    (by intros; simp [Pm, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]; ring)
    (by intros; simp [Pm, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]; ring)

theorem Bs_symm (X Y : Matrix (Fin 3) (Fin 3) ℝ) : Bs X Y = Bs Y X := by
  simp [Bs]; ring

theorem trace_eq_Bs (X : Matrix (Fin 3) (Fin 3) ℝ) : (Pm X * X).trace = Bs X X := by
  simp [Bs]

/-- The objective is a positive semidefinite quadratic form on symmetric matrices (LDLᵀ). -/
theorem Bs_nonneg (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : Uᵀ = U) : 0 ≤ Bs U U := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hU
  have : Bs U U = @@QSOS@@ := by
    simp [Bs, Pm, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, h10, h20, h21]; ring
  rw [this]; positivity

/-- `5040 · tr(P(vvᵀ) vvᵀ)`. -/
def ph (x y z : ℝ) : ℝ := @@PH@@

theorem ph_hom (r x y z : ℝ) : ph (r * x) (r * y) (r * z) = r ^ 4 * ph x y z := by
  unfold ph; ring

theorem Bs_vecMulVec (w : Fin 3 → ℝ) :
    Bs (vecMulVec w w) (vecMulVec w w) = ph (w 0) (w 1) (w 2) / 5040 := by
  simp [Bs, Pm, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, vecMulVec_apply, ph]; ring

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
    rw [hXw]; simp [hWdef, map_sum, LinearMap.sum_apply]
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
    subst ha hb hc; simp [ph]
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

@@DIRS@@

/-- The value polynomial `f9` (the minimal polynomial of `5040 ·` optimum, up to scaling). -/
def f9 (lam : ℝ) : ℝ := @@F9@@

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
          (fun x y : ℝ => @@BSOS@@) (v 0) (v 1) := by
        simp only; unfold ph; ring
      have hpos : 0 ≤ (fun x y : ℝ => @@BSOS@@) (v 0) (v 1) := by simp only; positivity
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
  have h1 : @@E1@@ = 0 := by
    have : z0 ^ 3 * (@@E1@@) = 0 := by linear_combination cx - x * cz
    simpa [hz] using this
  have h2 : @@E2@@ = 0 := by
    have : z0 ^ 3 * (@@E2@@) = 0 := by linear_combination cy - y * cz
    simpa [hz] using this
  have h3 : @@E3@@ = 0 := by
    have : z0 ^ 4 * (@@E3@@) = 0 := by
      linear_combination hval - lam * (x^2 * z0^2 + y^2 * z0^2 + z0^2 + 1) * hv
    simpa [hz] using this
  have hc := elim_cert x y lam h1 h2 h3
  have hprod : (lam - 210) * f9 lam = 0 := by unfold f9; linear_combination (1 / @@DEN@@ : ℝ) * hc
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · exact h

end G225
'''
import re
den=re.search(r'theorem G225.elim_cert.*?:\s*\n\s*(\S+?)\*', open('../pod/Cert.lean',encoding='utf-8').read(), re.S)
for k,v in Lc.items(): T=T.replace('@@'+k+'@@',v)
T=T.replace('@@DIRS@@', dirblock('x','x')+dirblock('y','y')+dirblock('z','z'))
open('../pod/Opt_tmpl.lean','w',encoding='utf-8').write(T)
print(len(T))
