import Mathlib
import G225.DedekindFrobenius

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
noncomputable def gZ : ℤ[X] := X ^ 9 - 405910984852434708480 * X ^ 8 + 71063728366959133863680372262578684952576 * X ^ 7 - 7073193314601104952108922182703804427215197694894515431669760 * X ^ 6 + 442582526422622549255568815264848471000361813201539629834619276855064573195059200 * X ^ 5 - 18102601070361719898401355850589485146492501185818696586476766312819790480127954236209578515628032000 * X ^ 4 + 485059620743195786220517018924167397886166171190893407085340413695636571215039725125033644921383626820012080522854400000 * X ^ 3 - 8225011102681521777380090412219851516912840252734753851484917787508620635901011466394587688336435100436554496250886979143840718808678400000 * X ^ 2 + 80208149291665916601306775341451258147018517916045048472965267229032152646609329363002247681436265688416639889509238622343314609543906398582818021048320000000 * X - 343163568390559584400975349932166662612595683810026413523494146819324423395106551603633785990133698883537918673970662899754096524205895339352869652880545856169500118876160000000

theorem gZ_monic : gZ.Monic := by unfold gZ; monicity!
theorem gZ_natDegree : gZ.natDegree = 9 := by unfold gZ; compute_degree!
theorem gZ_irred : Irreducible gZ := by unfold gZ; polynomial_irred

noncomputable def A59 : (ZMod 59)[X] := X ^ 2 + 6 * X + 29
noncomputable def B59 : (ZMod 59)[X] := X ^ 7 + 21 * X ^ 6 + 29 * X ^ 5 + 44 * X ^ 4 + 40 * X ^ 3 + 37 * X ^ 2 + 58 * X + 15
noncomputable def A73 : (ZMod 73)[X] := X + 40
noncomputable def B73 : (ZMod 73)[X] := X ^ 8 + 36 * X ^ 7 + 70 * X ^ 6 + 2 * X ^ 5 + 33 * X ^ 4 + 12 * X ^ 3 + 17 * X ^ 2 + 54 * X + 6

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
  linear_combination (- 6879847200888723873 * X ^ 8 + 1204469972321341251926785970552181100888 * X ^ 7 - 119884632450866185628964782757691600461274537201601956468993 * X ^ 6 + 7501398752925805919585912123133024932209522257653214064993547065340077511780645 * X ^ 5 - 306823746955283388108497556789652290618516969251164348923335022251182889493694139596772517214034467 * X ^ 4 + 8221349504121962478313847778375718608240104596455820459073566333824348664661690256356502456294637742712069161404311840 * X ^ 3 - 139406967842059691142035430715590703676488817842961929686185047245908824337305279091433689632820933905704313495777745409217639301842006804 * X ^ 2 + 1359460157485862993242487717651716239779974879932966923270597749644612756722192023101733011549767215057909150669648112243107027280405193196318949509293559292 * X - 5816331667636603125440260168341807840891452267966549381754138081683464803306890705146335355764977947178608791084248523724645703800099921005980841574246539935076273201290847465) * h

theorem fac73 : gZ.map (Int.castRingHom (ZMod 73)) = A73 * B73 := by
  have h : (73 : (ZMod 73)[X]) = 0 := by
    have : (73 : ZMod 73) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congrArg Polynomial.C this
  unfold gZ A73 B73
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_neg, Polynomial.map_one]
  linear_combination (- 5560424450033352172 * X ^ 8 + 973475731054234710461374962501077876042 * X ^ 7 - 96893059104124725371355098393202800372810927327322129200994 * X ^ 6 + 6062774334556473277473545414586965356169339906870405888145469545959788673904919 * X ^ 5 - 247980836580297532854813093843691577349212345011215021732558442641366992878465126523418883775726484 * X ^ 4 + 6644652338947887482472835875673525998440632482067032973771786488981322893356708563356625272895666120822083294833621911 * X ^ 3 - 112671384968240024347672471400271938587847126749791148650478325856282474464397417347871064223786782197761020496587492864984119435735320558 * X ^ 2 + 1098741771118711186319270895088373399274226272822534910588565304507289762282319580315099283307346105320775888897386830443059104240327484912093397548607123258 * X - 4700870799870679238369525341536529624830077860411320733198549956429101690343925364433339534111420532651204365396858395887042418139806785470587255518911587070815070121591232880) * h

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


end G225
