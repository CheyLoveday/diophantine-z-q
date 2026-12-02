import ZInQKernel.Contrib.OneProof.RC.LambdaCoef.Tate
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.Twist
import ZInQKernel.Contrib.OneProof.RC.CoefModules.Characters
import ZInQKernel.Contrib.RC53Assist.InnerLimitArith.Conjugation
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate17Frob
import ZInQKernel.Contrib.OneProof.RC.GlueSweep.TateChebotarev
import ZInQKernel.Contrib.OneProof.Ms2Calibration.MovingTrace
import ZInQKernel.Contrib.OneProof.RC.FibreDuality.ConjDual

/-!
# The Frobenius determinant on a quadratic twist at a moving prime

Manuscript: the moving-character Proposition (tex 3501–3515, 3686–3693): the moving prime `r` is
chosen with `v₂(1 ± a_r + r) ≤ c_E`, so that `v₂ det(1 − Φ_w | T) ≤ c_E` at the places `w ∣ r`,
for `T = T₂E^{(h)}`.

* `twistPtL`, `twTate`: the quadratic-twist identification `T₂(E^{(h)}) ≅ T₂(E)` over `K_S`
  (a square root of `h` in `K_S`), `ℤ₂`-linear; `twTate_smul`: `ι(σ P) = χ_h(σ) · σ ι(P)`.
* `det_one_sub_act_twist`: `det(1 − σ | T₂(E^{(h)})) = det(1 − χ_h(σ) σ | T₂(E))`.
* `det_one_sub_smul_act_conj`, `det_one_sub_smul_act_gksOfQ`: invariance under conjugation and
  the comparison with `ρ_T` on the Tate module of `E/ℚ`.
* `det_one_sub_smul_of_finrank_two`: `det(1 − c f) = 1 − c tr f + c² det f` in rank two.
* `intCast_dvd_two_pow_of_not_dvd`: `2^{c+1} ∤ x` in `ℤ` gives `x ∣ 2^c` in `ℤ₂`.
* `det_one_sub_frob_twist_dvd`: at a place `q` of residue degree one above `r`, with a Frobenius
  element at `r` fixing `K` whose prime lies over `q`, the bounds `2^{c+1} ∤ 1 ± a_r + r` give
  `det(1 − Φ_q | T₂(E^{(h)})) ∣ 2^c` (trace `a_r` from the Frobenius trace identity, determinant
  `r` proved); `det_one_sub_twist_dvd_of_conj`: the same for any conjugate of such a Frobenius.
* `det_one_sub_act_conj_kappa`: the outer conjugation of `K` preserves `det(1 − σ)`.
* `det_one_sub_frob_twist_dvd_split`, `forall_det_one_sub_frob_twist_dvd`: at both places of a
  split prime with the chosen rational Frobenius fixing `K` (coefficient setting), and at every
  new place lying above such a prime: the determinant form of the moving trace bound.

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQKernel.OneProof.R16.MovingTraceDet

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex (GKS)
open ZInQ.Manuscript.RC.CoefModules (KS galS quadChar)
open ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.TwistDictionary (twistK twistK_map)
open ZInQ.Manuscript.RC.KummerMaps (twistVariableChange twistVariableChange_smul
  twistVariableChange_u twistVariableChange_u_inv)

section Field

variable {K : Type} [Field K] (W : WeierstrassCurve K) (h : K)
  {L : Type} [Field L] [Algebra K L]

theorem two_ne_zero_map (h2 : (2 : K) ≠ 0) : (2 : L) ≠ 0 := by
  rw [← map_ofNat (algebraMap K L) 2]
  exact (map_ne_zero _).2 h2

theorem twistVC_smul_baseChange (h2 : (2 : K) ≠ 0) {q : L} (hq : q ≠ 0)
    (hqh : q ^ 2 = algebraMap K L h) :
    twistVariableChange (W.baseChange L) q hq • W.baseChange L = (twistK W h).baseChange L := by
  rw [twistVariableChange_smul (two_ne_zero_map h2) _ hq hqh]
  exact (twistK_map W (algebraMap K L) h).symm

variable [DecidableEq L]

/-- The quadratic-twist identification of point groups over an extension `L` of `K` containing a
square root `q` of `h`. -/
def twistPtL (h2 : (2 : K) ≠ 0) {q : L} (hq : q ≠ 0) (hqh : q ^ 2 = algebraMap K L h) :
    ((twistK W h).baseChange L).toAffine.Point ≃+ (W.baseChange L).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
    (twistVC_smul_baseChange W h h2 hq hqh).symm).trans
    (Affine.Point.addEquivVariableChange (W.baseChange L)
      (twistVariableChange (W.baseChange L) q hq))

omit [DecidableEq L] in
theorem twistPtL_nonsingular (h2 : (2 : K) ≠ 0) {q : L} (hq : q ≠ 0)
    (hqh : q ^ 2 = algebraMap K L h) {x y : L}
    (hxy : ((twistK W h).baseChange L).toAffine.Nonsingular x y) :
    (W.baseChange L).toAffine.Nonsingular (q⁻¹ ^ 2 * x)
        (q⁻¹ ^ 3 * y + q⁻¹ ^ 2 * (-(algebraMap K L W.a₁) / 2) * x +
          -(algebraMap K L W.a₃) / 2) := by
  have hns : (twistVariableChange (W.baseChange L) q hq •
      W.baseChange L).toAffine.Nonsingular x y :=
    (twistVC_smul_baseChange W h h2 hq hqh).symm ▸ hxy
  have h := (Affine.variableChange_nonsingular (W.baseChange L)
    (twistVariableChange (W.baseChange L) q hq) x y).mpr hns
  simpa [twistVariableChange_u, twistVariableChange, WeierstrassCurve.baseChange] using h

theorem twistPtL_some (h2 : (2 : K) ≠ 0) {q : L} (hq : q ≠ 0)
    (hqh : q ^ 2 = algebraMap K L h) {x y : L}
    (hxy : ((twistK W h).baseChange L).toAffine.Nonsingular x y) :
    twistPtL W h h2 hq hqh (.some x y hxy) =
      .some _ _ (twistPtL_nonsingular W h h2 hq hqh hxy) := by
  have hns : (twistVariableChange (W.baseChange L) q hq •
      W.baseChange L).toAffine.Nonsingular x y :=
    (twistVC_smul_baseChange W h h2 hq hqh).symm ▸ hxy
  have e1 : twistPtL W h h2 hq hqh (.some x y hxy) =
      Affine.Point.equivVariableChange (W.baseChange L)
        (twistVariableChange (W.baseChange L) q hq) (.some x y hns) := by
    simp only [twistPtL, AddEquiv.trans_apply, AddEquiv.cast_apply,
      Affine.Point.coe_addEquivVariableChange]
    congr 1
    exact Affine.Point.cast_some (twistVC_smul_baseChange W h h2 hq hqh).symm hxy
  rw [e1, Affine.Point.equivVariableChange_some]
  congr 1
  simp [twistVariableChange, WeierstrassCurve.baseChange]

omit [DecidableEq L] in
/-- `σ q = ± q` for a `K`-automorphism `σ` of `L` and a square root `q` of `h ∈ K`. -/
theorem sqrt_cases {q : L} (hqh : q ^ 2 = algebraMap K L h) (σ : L ≃ₐ[K] L) :
    σ q = q ∨ σ q = -q := by
  have hsq : (σ q) ^ 2 = q ^ 2 := by rw [← map_pow, hqh, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- **Equivariance**: `ι(σ P) = ε · σ ι(P)` with `σ q = ε q`. -/
theorem twistPtL_map (h2 : (2 : K) ≠ 0) {q : L} (hq : q ≠ 0)
    (hqh : q ^ 2 = algebraMap K L h) (σ : L ≃ₐ[K] L) (ε : ℤ)
    (hε : (σ q = q ∧ ε = 1) ∨ (σ q = -q ∧ ε = -1))
    (P : ((twistK W h).baseChange L).toAffine.Point) :
    twistPtL W h h2 hq hqh (Affine.Point.map (σ : L →ₐ[K] L) P) =
      ε • Affine.Point.map (σ : L →ₐ[K] L) (twistPtL W h h2 hq hqh P) := by
  have h1 : σ (algebraMap K L W.a₁) = algebraMap K L W.a₁ := AlgEquiv.commutes _ _
  have h3 : σ (algebraMap K L W.a₃) = algebraMap K L W.a₃ := AlgEquiv.commutes _ _
  rcases P with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, smul_zero]
  · rw [Affine.Point.map_some, twistPtL_some, twistPtL_some, Affine.Point.map_some]
    rcases hε with ⟨hσq, rfl⟩ | ⟨hσq, rfl⟩
    · rw [one_smul]
      congr 1
      · simp only [AlgEquiv.coe_toAlgHom, map_mul, map_pow, map_inv₀, hσq]
      · simp only [AlgEquiv.coe_toAlgHom, map_add, map_mul, map_pow, map_inv₀, map_div₀, map_neg,
          map_ofNat, hσq, h1, h3]
    · rw [neg_one_zsmul, Affine.Point.neg_some]
      congr 1
      · simp only [AlgEquiv.coe_toAlgHom, map_mul, map_pow, map_inv₀, hσq, inv_neg, even_two,
          Even.neg_pow]
      · simp only [AlgEquiv.coe_toAlgHom, map_add, map_mul, map_pow, map_inv₀, map_div₀, map_neg,
          map_ofNat, hσq, h1, h3, Affine.negY, WeierstrassCurve.baseChange,
          WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
        have h2' : (2 : L) ≠ 0 := two_ne_zero_map h2
        field_simp
        ring

end Field


section Tate

variable {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  (W : WeierstrassCurve K) (h : K) (h2 : (2 : K) ≠ 0) {s : KS K S} (hs0 : s ≠ 0)
  (hs : s ^ 2 = algebraMap K (KS K S) h)

open scoped Classical in
/-- The twist identification on points over `K_S`. -/
def twPt : Pt K S (twistK W h) ≃+ Pt K S W :=
  twistPtL W h h2 hs0 hs

/-- The twist identification on `2^n`-torsion over `K_S`. -/
def twLev (n : ℕ) : Lev K S (twistK W h) n ≃+ Lev K S W n where
  toFun t := ⟨twPt S W h h2 hs0 hs (t : Pt K S (twistK W h)), by
    rw [mem_lev_iff, ← map_nsmul, two_pow_nsmul_lev t, map_zero]⟩
  invFun t := ⟨(twPt S W h h2 hs0 hs).symm (t : Pt K S W), by
    rw [mem_lev_iff, ← map_nsmul, two_pow_nsmul_lev t, map_zero]⟩
  left_inv t := Subtype.ext ((twPt S W h h2 hs0 hs).symm_apply_apply _)
  right_inv t := Subtype.ext ((twPt S W h h2 hs0 hs).apply_symm_apply _)
  map_add' a b := Subtype.ext (map_add (twPt S W h h2 hs0 hs) (a : Pt K S (twistK W h)) b)

theorem coe_twLev (n : ℕ) (t : Lev K S (twistK W h) n) :
    (twLev S W h h2 hs0 hs n t : Pt K S W) = twPt S W h h2 hs0 hs (t : Pt K S (twistK W h)) :=
  rfl

theorem coe_twLev_symm (n : ℕ) (t : Lev K S W n) :
    ((twLev S W h h2 hs0 hs n).symm t : Pt K S (twistK W h)) =
      (twPt S W h h2 hs0 hs).symm (t : Pt K S W) :=
  rfl

/-- The twist identification on Tate modules, as an additive map. -/
def twTateAdd : TateS K S (twistK W h) →+ TateS K S W where
  toFun P := ⟨fun n => twLev S W h h2 hs0 hs n ((P : ∀ n, Lev K S (twistK W h) n) n), by
    intro n
    apply Subtype.ext
    rw [coe_transLev, coe_twLev, coe_twLev, ← map_nsmul]
    exact congrArg _ (P.two_smul_pt n)⟩
  map_zero' := Subtype.ext (funext fun n => map_zero _)
  map_add' P Q := Subtype.ext (funext fun n => map_add _ _ _)

theorem twTateAdd_pt (P : TateS K S (twistK W h)) (n : ℕ) :
    (twTateAdd S W h h2 hs0 hs P).pt n = twPt S W h h2 hs0 hs (P.pt n) :=
  rfl

/-- The inverse of the twist identification on Tate modules. -/
def twTateAddInv : TateS K S W →+ TateS K S (twistK W h) where
  toFun P := ⟨fun n => (twLev S W h h2 hs0 hs n).symm ((P : ∀ n, Lev K S W n) n), by
    intro n
    apply Subtype.ext
    rw [coe_transLev, coe_twLev_symm, coe_twLev_symm, ← map_nsmul]
    exact congrArg _ (P.two_smul_pt n)⟩
  map_zero' := Subtype.ext (funext fun n => map_zero _)
  map_add' P Q := Subtype.ext (funext fun n => map_add _ _ _)

theorem twTateAddInv_pt (P : TateS K S W) (n : ℕ) :
    (twTateAddInv S W h h2 hs0 hs P).pt n = (twPt S W h h2 hs0 hs).symm (P.pt n) :=
  rfl

/-- **The quadratic-twist identification of Tate modules** `T(E^{(h)}) ≅ T(E)` over `ℤ₂`. -/
def twTate : TateS K S (twistK W h) ≃ₗ[ℤ_[2]] TateS K S W where
  toFun := twTateAdd S W h h2 hs0 hs
  invFun := twTateAddInv S W h h2 hs0 hs
  left_inv P := TateS.ext' fun n => by
    rw [twTateAddInv_pt, twTateAdd_pt, AddEquiv.symm_apply_apply]
  right_inv P := TateS.ext' fun n => by
    rw [twTateAdd_pt, twTateAddInv_pt, AddEquiv.apply_symm_apply]
  map_add' := map_add _
  map_smul' a P := TateS.ext' fun n => by
    rw [RingHom.id_apply, twTateAdd_pt, TateS.pt_padicSmul, TateS.pt_padicSmul, twTateAdd_pt,
      map_nsmul]

theorem twTate_pt (P : TateS K S (twistK W h)) (n : ℕ) :
    (twTate S W h h2 hs0 hs P).pt n = twPt S W h h2 hs0 hs (P.pt n) :=
  rfl

/-- The sign `χ_h(σ) ∈ {±1}`, as an integer. -/
def eps (σ : GKS K S) : ℤ := ((quadChar s hs hs0 σ : ℤˣ) : ℤ)

theorem eps_spec (σ : GKS K S) :
    (galS K S σ s = s ∧ eps S h hs0 hs σ = 1) ∨ (galS K S σ s = -s ∧ eps S h hs0 hs σ = -1) := by
  classical
  by_cases hσ : galS K S σ s = s
  · left
    refine ⟨hσ, ?_⟩
    simp [eps, quadChar, hσ]
  · right
    rcases sqrt_cases h hs (galS K S σ) with h1 | h1
    · exact absurd h1 hσ
    · refine ⟨h1, ?_⟩
      simp [eps, quadChar, hσ]

theorem TateS.pt_zsmul' {V : WeierstrassCurve K} (z : ℤ) (P : TateS K S V) (n : ℕ) :
    (z • P).pt n = z • P.pt n :=
  rfl

/-- **Equivariance of the Tate-module twist**: `ι(σ P) = χ_h(σ) · σ ι(P)`. -/
theorem twTate_smul (σ : GKS K S) (P : TateS K S (twistK W h)) :
    twTate S W h h2 hs0 hs (σ • P) = eps S h hs0 hs σ • (σ • twTate S W h h2 hs0 hs P) := by
  classical
  refine TateS.ext' fun n => ?_
  rw [twTate_pt, TateS.pt_zsmul', TateS.pt_smul, TateS.pt_smul, twTate_pt]
  exact twistPtL_map W h h2 hs0 hs (galS K S σ) _ (eps_spec S h hs0 hs σ) _

/-- The action of `σ ∈ G_{K,S}` on `T_2`, as a `ℤ₂`-linear map. -/
def act (V : WeierstrassCurve K) (σ : GKS K S) : TateS K S V →ₗ[ℤ_[2]] TateS K S V where
  toFun x := σ • x
  map_add' x y := smul_add _ x y
  map_smul' c x := smul_comm σ c x

include h2 in
/-- **The twisted Frobenius determinant**: `det(1 − σ | T(E^{(h)})) = det(1 − χ_h(σ) σ | T(E))`. -/
theorem det_one_sub_act_twist (σ : GKS K S) :
    LinearMap.det (1 - act S (twistK W h) σ) =
      LinearMap.det (1 - (eps S h hs0 hs σ : ℤ_[2]) • act S W σ) := by
  have hconj : (1 - act S (twistK W h) σ) =
      ((twTate S W h h2 hs0 hs).symm.conj (1 - (eps S h hs0 hs σ : ℤ_[2]) • act S W σ)) := by
    apply LinearMap.ext
    intro P
    apply (twTate S W h h2 hs0 hs).injective
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_symm, map_sub,
      LinearEquiv.apply_symm_apply]
    change _ - twTate S W h h2 hs0 hs (σ • P) = _ - (eps S h hs0 hs σ : ℤ_[2]) • (σ • _)
    rw [twTate_smul, ← Int.cast_smul_eq_zsmul ℤ_[2]]
  rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc]
  exact LinearMap.det_conj _ _

end Tate


section TwoByTwo

/-- `det(1 − c f) = 1 − c tr f + c² det f` on a free module of rank two. -/
theorem det_one_sub_smul_of_finrank_two {R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (hM : Module.finrank R M = 2) (c : R) (f : M →ₗ[R] M) :
    LinearMap.det (1 - c • f) = 1 - c * LinearMap.trace R M f + c ^ 2 * LinearMap.det f := by
  let b : Module.Basis (Fin 2) R M := Module.finBasisOfFinrankEq R M hM
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, LinearMap.trace_eq_matrix_trace R b,
    map_sub, map_smul, LinearMap.toMatrix_one, Matrix.det_fin_two, Matrix.det_fin_two,
    Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  ring

/-- If `2^{c+1} ∤ x` in `ℤ`, then `x ∣ 2^c` in `ℤ₂`. -/
theorem intCast_dvd_two_pow_of_not_dvd {x : ℤ} {c : ℕ} (hx : ¬ (2 : ℤ) ^ (c + 1) ∣ x) :
    ((x : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ c) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (dvd_zero _)
  obtain ⟨e, m, hm, hxm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hx0) 2
    (by norm_num)
  have hec : e ≤ c := by
    by_contra hce
    apply hx
    have h1 : (2 : ℤ) ^ (c + 1) ∣ (x.natAbs : ℤ) := by
      rw [hxm]
      push_cast
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    exact (Int.dvd_natAbs).mp (by exact_mod_cast h1)
  have hmu : IsUnit ((m : ℤ) : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => hm ?_)
    have h := (PadicInt.norm_int_lt_one_iff_dvd (m : ℤ)).mp hlt
    exact_mod_cast h
  obtain ⟨v, hv⟩ := hmu
  have key : ((x.natAbs : ℤ) : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ c := by
    rw [hxm, ← Nat.sub_add_cancel hec, pow_add]
    refine ⟨(2 : ℤ_[2]) ^ (c - e) * ↑v⁻¹, ?_⟩
    push_cast
    rw [show ((m : ℤ_[2])) = ((m : ℤ) : ℤ_[2]) by push_cast; rfl, ← hv]
    calc (2 : ℤ_[2]) ^ (c - e) * 2 ^ e
        = (2 : ℤ_[2]) ^ (c - e) * 2 ^ e * (↑v * ↑v⁻¹) := by simp
      _ = 2 ^ e * ↑v * (2 ^ (c - e) * ↑v⁻¹) := by ring
  rcases Int.natAbs_eq x with hxa | hxa
  · rw [hxa]
    exact key
  · rw [hxa, Int.cast_neg, neg_dvd]
    exact key

end TwoByTwo


section Frob

open ZInQ.Manuscript.RC.PrintsArith (GalQ Qbar TateMod tateRep)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gksOfQ tateSEquiv tateSEquiv_gksOfQ_smul)
open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces)
open ZInQ.Manuscript.RC.Wiring (urFrobElt urFrobElt_conj_of_above)

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- Conjugate group elements have the same `det(1 − c σ)` on `T_2`. -/
theorem det_one_sub_smul_act_conj (V : WeierstrassCurve K) (c : ℤ_[2]) (γ x : GKS K S) :
    LinearMap.det (1 - c • act S V (γ * x * γ⁻¹)) = LinearMap.det (1 - c • act S V x) := by
  let A : TateS K S V ≃ₗ[ℤ_[2]] TateS K S V := DistribMulAction.toLinearEquiv ℤ_[2] _ γ
  have hconj : (1 - c • act S V (γ * x * γ⁻¹)) = A.conj (1 - c • act S V x) := by
    apply LinearMap.ext
    intro P
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, map_sub, map_smul]
    change P - c • ((γ * x * γ⁻¹) • P) = A (A.symm P) - c • (γ • (x • (A.symm P)))
    rw [LinearEquiv.apply_symm_apply]
    change P - c • ((γ * x * γ⁻¹) • P) = P - c • (γ • (x • (γ⁻¹ • P)))
    rw [mul_smul, mul_smul]
  rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc]
  exact LinearMap.det_conj _ _

theorem free_tateMod (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : Set (HeightOneSpectrum (𝓞 K)))
    [HasFullTwoTorsion K S (E.baseChange K)] (e : AlgebraicClosure K ≃ₐ[ℚ] Qbar) :
    Module.Free ℤ_[2] (TateMod E 2) := by
  have : Module.Free ℤ_[2] (TateS K S (E.baseChange K)) := free_tate
  exact Module.Free.of_equiv (tateSEquiv S E e)

theorem finrank_tateMod (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : Set (HeightOneSpectrum (𝓞 K)))
    [HasFullTwoTorsion K S (E.baseChange K)] (e : AlgebraicClosure K ≃ₐ[ℚ] Qbar) :
    Module.finrank ℤ_[2] (TateMod E 2) = 2 := by
  rw [← (tateSEquiv S E e).finrank_eq]
  exact finrank_tate

theorem finite_tateMod (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : Set (HeightOneSpectrum (𝓞 K)))
    [HasFullTwoTorsion K S (E.baseChange K)] (e : AlgebraicClosure K ≃ₐ[ℚ] Qbar) :
    Module.Finite ℤ_[2] (TateMod E 2) := by
  have : Module.Free ℤ_[2] (TateMod E 2) := free_tateMod E S e
  exact Module.finite_of_finrank_eq_succ (finrank_tateMod E S e)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
  [HasFullTwoTorsion K S (E.baseChange K)] (e : AlgebraicClosure K ≃ₐ[ℚ] Qbar)

/-- On `T_2E` over `K_S`, the image of `g ∈ G_ℚ` fixing `K` acts as `ρ_T(g)`. -/
theorem det_one_sub_smul_act_gksOfQ (c : ℤ_[2]) (g : GalQ)
    (hg : ∀ x : K, g (e (algebraMap K (AlgebraicClosure K) x)) =
      e (algebraMap K (AlgebraicClosure K) x)) :
    LinearMap.det (1 - c • act S (E.baseChange K) (gksOfQ S e g hg)) =
      LinearMap.det (1 - c • tateRep E 2 g) := by
  have hconj : (1 - c • act S (E.baseChange K) (gksOfQ S e g hg)) =
      (tateSEquiv S E e).symm.conj (1 - c • tateRep E 2 g) := by
    apply LinearMap.ext
    intro P
    apply (tateSEquiv S E e).injective
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_symm, map_sub, map_smul,
      LinearEquiv.apply_symm_apply]
    change _ - c • tateSEquiv S E e (gksOfQ S e g hg • P) = _
    rw [tateSEquiv_gksOfQ_smul]
  rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc]
  exact LinearMap.det_conj _ _

/-- **The Frobenius determinant on the twist, from a conjugate of a rational Frobenius.** If
`Φ = γ · g · γ⁻¹` with `g ∈ G_ℚ` a Frobenius at `r` fixing `K`, then `det(1 − Φ | T₂(E^{(h)}))`
is `1 ∓ a_r + r`, so the bounds `2^{c+1} ∤ 1 ± a_r + r` give `det(1 − Φ) ∣ 2^c` in `ℤ₂`. -/
theorem det_one_sub_twist_dvd_of_conj (h : K) (h2 : (2 : K) ≠ 0) {s : KS K S} (hs0 : s ≠ 0)
    (hs : s ^ 2 = algebraMap K (KS K S) h) (Φ : GKS K S) (cE r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : ZInQ.Manuscript.RC.Nonvanishing.GoodAt E r)
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace E)
    (hb3 : ¬ (2 : ℤ) ^ (cE + 1) ∣ 1 + E.LFunction r + r)
    (hb4 : ¬ (2 : ℤ) ^ (cE + 1) ∣ 1 - E.LFunction r + r)
    (g : GalQ) (hgK : ∀ x : K, g (e (algebraMap K (AlgebraicClosure K) x)) =
      e (algebraMap K (AlgebraicClosure K) x))
    (hIsFrob : ZInQ.Contrib.ChebFD.C10.IsFrobAt g r) (γ : GKS K S)
    (hγ : Φ = γ * gksOfQ S e g hgK * γ⁻¹) :
    LinearMap.det (1 - act S (twistK (E.baseChange K) h) Φ) ∣ (2 : ℤ_[2]) ^ cE := by
  have := free_tateMod E S e
  have := finite_tateMod E S e
  rw [det_one_sub_act_twist S (E.baseChange K) h h2 hs0 hs, hγ, det_one_sub_smul_act_conj,
    det_one_sub_smul_act_gksOfQ E e,
    det_one_sub_smul_of_finrank_two (finrank_tateMod E S e),
    hT r hr hr2 hgood g hIsFrob,
    ZInQ.Manuscript.RC.GlueSweep.Tate.det_tateRep_eq_of_isFrobAt E hr2 hIsFrob]
  rcases eps_spec S h hs0 hs (γ * gksOfQ S e g hgK * γ⁻¹) with ⟨-, hε⟩ | ⟨-, hε⟩
  · rw [hε]
    convert intCast_dvd_two_pow_of_not_dvd hb4 using 1
    push_cast
    ring
  · rw [hε]
    convert intCast_dvd_two_pow_of_not_dvd hb3 using 1
    push_cast
    ring

/-- **The Frobenius determinant at a place of residue degree one above `r`, on the twist.**
Given a Frobenius element `g ∈ G_ℚ` at `r` fixing `K` whose prime lies over the place `q` of
residue degree one, `det(1 − Φ_q | T₂(E^{(h)})) ∣ 2^c` under the bounds `2^{c+1} ∤ 1 ± a_r + r`. -/
theorem det_one_sub_frob_twist_dvd {S' : Set (HeightOneSpectrum (𝓞 K))} (h : K)
    (h2 : (2 : K) ≠ 0) {s : KS K S} (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap K (KS K S) h)
    (q : NewPlaces K S S') (cE r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2)
    (hgood : ZInQ.Manuscript.RC.Nonvanishing.GoodAt E r)
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace E)
    (hb3 : ¬ (2 : ℤ) ^ (cE + 1) ∣ 1 + E.LFunction r + r)
    (hb4 : ¬ (2 : ℤ) ^ (cE + 1) ∣ 1 - E.LFunction r + r)
    (g : GalQ) (P : Ideal ZInQ.Contrib.ChebFD.C10.Zbar) [P.IsPrime]
    (hPr : Ideal.under ℤ P = Ideal.span {(r : ℤ)})
    (hfrob : ∀ x y : ZInQ.Contrib.ChebFD.C10.Zbar, (y : Qbar) = g x - (x : Qbar) ^ r → y ∈ P)
    (hgK : ∀ x : K, g (e (algebraMap K (AlgebraicClosure K) x)) =
      e (algebraMap K (AlgebraicClosure K) x))
    (hPq : Ideal.under (𝓞 K)
        (Ideal.comap (ZInQ.Contrib.RC53Assist.FrobeniusMatch.integersEquiv e) P) =
        (q : HeightOneSpectrum (𝓞 K)).asIdeal)
    (hcard : Nat.card (𝓞 K ⧸ (q : HeightOneSpectrum (𝓞 K)).asIdeal) = r) :
    LinearMap.det (1 - act S (twistK (E.baseChange K) h) (urFrobElt K q)) ∣ (2 : ℤ_[2]) ^ cE := by
  obtain ⟨γ, hγ⟩ := urFrobElt_conj_of_above e g r P hPr hfrob hgK q hPq hcard
  exact det_one_sub_twist_dvd_of_conj E e h h2 hs0 hs _ cE r (Fact.out) hr2 hgood hT hb3 hb4 g hgK
    ⟨P, inferInstance, hPr, hfrob⟩ γ hγ

end Frob


section Split

open ZInQ.Manuscript.RC.PrintsArith (GalQ Qbar)
open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces)
open ZInQ.Manuscript.RC.Wiring (TateCoef FrobQFixes SplitPlacesAt frobQ frobQ_conj_split
  isFrobAtC10_frobQ urFrobElt frobConjugatePlaces_proved)

/-- The outer conjugation `κ` of `K` preserves `det(1 − σ)` on the Tate module of a curve
fixed by `κ`. -/
theorem det_one_sub_act_conj_kappa {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (Cc : ZInQ.Manuscript.RC.CoefModules.ActualConj K S)
    (V : WeierstrassCurve K) (hV : V.map ↑Cc.κ = V) (σ : GKS K S) :
    LinearMap.det (1 - act S V (Cc.conj σ)) = LinearMap.det (1 - act S V σ) := by
  let A : TateS K S V ≃ₗ[ℤ_[2]] TateS K S V :=
    LinearEquiv.ofInvolutive (ZInQ.Manuscript.RC.FibreDuality.conjTate Cc V hV)
      (ZInQ.Manuscript.RC.FibreDuality.conjTate_conjTate Cc V hV)
  have hconj : (1 - act S V (Cc.conj σ)) = A.conj (1 - act S V σ) := by
    apply LinearMap.ext
    intro P
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, map_sub]
    change P - (Cc.conj σ) • P = A (A.symm P) - A (σ • (A.symm P))
    rw [LinearEquiv.apply_symm_apply]
    change P - (Cc.conj σ) • P =
      P - ZInQ.Manuscript.RC.FibreDuality.conjTate Cc V hV (σ • (A.symm P))
    rw [ZInQ.Manuscript.RC.FibreDuality.conjTate_smul]
    change P - (Cc.conj σ) • P = P - Cc.conj σ • A (A.symm P)
    rw [LinearEquiv.apply_symm_apply]
  rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc]
  exact LinearMap.det_conj _ _

/-- **The trace bound at both places of a split moving prime, in the coefficient setting.** For
the places `w, w' = κ(w)` of `K` above a split prime `r` (`SplitPlacesAt`), with the chosen
rational Frobenius at `r` fixing `K` (`FrobQFixes`), the bounds `2^{c+1} ∤ 1 ± a_r + r` give
`det(1 − Φ_w | T₂(E^{(h)})) ∣ 2^c`. -/
theorem det_one_sub_frob_twist_dvd_split {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (C : TateCoef E) (Cc : ZInQ.Manuscript.RC.CoefModules.ActualConj C.K C.S)
    [HasFullTwoTorsion C.K C.S (E.baseChange C.K)] (h : C.K) (h2 : (2 : C.K) ≠ 0)
    {s : KS C.K C.S} (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap C.K (KS C.K C.S) h)
    (cE r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hgood : ZInQ.Manuscript.RC.Nonvanishing.GoodAt E r)
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace E)
    (hb3 : ¬ (2 : ℤ) ^ (cE + 1) ∣ 1 + E.LFunction r + r)
    (hb4 : ¬ (2 : ℤ) ^ (cE + 1) ∣ 1 - E.LFunction r + r)
    (hfix : FrobQFixes C r) {S : Set (HeightOneSpectrum (𝓞 C.K))} {w w' : NewPlaces C.K C.S S}
    (hpl : SplitPlacesAt C Cc r w w') (hκh : Cc.κ h = h) :
    LinearMap.det (1 - act C.S (twistK (E.baseChange C.K) h) (urFrobElt C.K w)) ∣
      (2 : ℤ_[2]) ^ cE := by
  have hF := isFrobAtC10_frobQ hr
  rcases frobQ_conj_split C Cc hr hfix hpl with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
  · exact det_one_sub_twist_dvd_of_conj E C.e h h2 hs0 hs _ cE r hr hr2 hgood hT hb3 hb4
      (frobQ r) hfix hF γ hγ
  · obtain ⟨g, hg⟩ := frobConjugatePlaces_proved S Cc w' w hpl.symm.conj
    have hdet := det_one_sub_twist_dvd_of_conj E C.e h h2 hs0 hs _ cE r hr hr2 hgood hT hb3 hb4
      (frobQ r) hfix hF γ hγ
    have hV : (twistK (E.baseChange C.K) h).map ↑Cc.κ = twistK (E.baseChange C.K) h := by
      rw [twistK_map, ZInQ.Manuscript.RC.KummerMaps.tate_baseChange_map_kappa E Cc]
      congr 1
    have hc := det_one_sub_smul_act_conj (twistK (E.baseChange C.K) h) (1 : ℤ_[2]) g
      (Cc.conj (urFrobElt C.K w'))
    simp only [one_smul] at hc
    rw [hg, hc, det_one_sub_act_conj_kappa Cc _ hV]
    exact hdet

/-- **The moving trace bound in determinant form, at every new place.** If every new place `q`
lies above a split prime `r` (with its conjugate place) at which the chosen rational Frobenius
fixes `K`, and `r` satisfies the bounds `2^{c+1} ∤ 1 ± a_r + r`, then
`det(1 − Φ_q | T₂(E^{(h)})) ∣ 2^c` for every new place `q`. -/
theorem forall_det_one_sub_frob_twist_dvd {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (C : TateCoef E) (Cc : ZInQ.Manuscript.RC.CoefModules.ActualConj C.K C.S)
    [HasFullTwoTorsion C.K C.S (E.baseChange C.K)] (h : C.K) (h2 : (2 : C.K) ≠ 0)
    {s : KS C.K C.S} (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap C.K (KS C.K C.S) h)
    (hκh : Cc.κ h = h) (cE : ℕ) (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace E)
    {S : Set (HeightOneSpectrum (𝓞 C.K))}
    (hQ : ∀ q : NewPlaces C.K C.S S, ∃ (r : ℕ) (q' : NewPlaces C.K C.S S), r.Prime ∧ r ≠ 2 ∧
      ZInQ.Manuscript.RC.Nonvanishing.GoodAt E r ∧
      ¬ (2 : ℤ) ^ (cE + 1) ∣ 1 + E.LFunction r + r ∧
      ¬ (2 : ℤ) ^ (cE + 1) ∣ 1 - E.LFunction r + r ∧
      FrobQFixes C r ∧ SplitPlacesAt C Cc r q q') :
    ∀ q : NewPlaces C.K C.S S,
      LinearMap.det (1 - act C.S (twistK (E.baseChange C.K) h) (urFrobElt C.K q)) ∣
        (2 : ℤ_[2]) ^ cE := by
  intro q
  obtain ⟨r, q', hr, hr2, hgood, hb3, hb4, hfix, hpl⟩ := hQ q
  exact det_one_sub_frob_twist_dvd_split C Cc h h2 hs0 hs cE r hr hr2 hgood hT hb3 hb4 hfix hpl hκh

end Split

end ZInQKernel.OneProof.R16.MovingTraceDet
