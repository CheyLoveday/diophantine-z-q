import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoExpStarZD
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituent
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoDeRhamFacts
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoTwistShared

/-!
# The Betti generators `e_B^±`, the periods `Ω^±` and the coordinates `b^±` from the period datum

Kato fixes a rational basis `e_B^±` of the `±`-lines of `V_ℚ(f)` under complex conjugation (§6.3; any rational
generator serves). Here the generator is a choice inside the period datum's own de Rham facts, and the period and the
`δ`-coordinate are its coordinates:

* `pdPmPart Pd ε := ½ (1 + ε ι_B)` on `ℂ ⊗ V_B` and `pdDeltaXi Pd := Σ_g n_g δ(g)` (the period-datum forms of
  `ZD.pmPart` / `deltaXiZD`, equal to them through `toZetaDataWith` by `rfl`); `PdDeRhamFacts2 Pd` is the body of
  `ZD.KatoDeRhamFacts2` at the period datum.
* `ebDef Pd σ` (a nonzero vector of the `σ`-eigenline when one exists), `ΩperDef Pd σ`, `bεDef Pd σ` (its
  coordinates), by classical choice.
* `ebDef_ne_zero`, `ebDef_eigen`, `hper_def`, `hδ_def` (PROVED from `PdDeRhamFacts2`), and their `_sign` forms with
  `if p then 1 else -1` / `decide p`.
* `pmPart_toZetaDataWith`, `deltaXiZD_toZetaDataWith`, `pdDeRhamFacts2_of_toZetaDataWith` (`rfl`): the node forms at
  `Zl.toZetaDataWith zl` are the period-datum forms.
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Manuscript.RC.KatoSupport.KatoPeriodDatum

open ZInQ.Contrib.K16KatoModular

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'} (Pd : KatoPeriodDatum W)

/-- The `ε`-part `½ (1 + ε ι_B)` on `ℂ ⊗ V_B` (the period-datum form of `ZD.pmPart`). -/
def pdPmPart (ε : ℂ) : ℂ ⊗[ℚ] Pd.VB →ₗ[ℂ] ℂ ⊗[ℚ] Pd.VB :=
  (1 / 2 : ℂ) • (LinearMap.id + ε • LinearMap.baseChange ℂ Pd.ιB)

/-- `δ_ξ = Σ_g n_g δ(g)` (the period-datum form of `deltaXiZD`). -/
def pdDeltaXi : Pd.VB :=
  Pd.ξ.sum fun g n => n • Pd.δ g

/-- The de Rham facts of Kato §6.3 at the period datum (the body of `ZD.KatoDeRhamFacts2`). -/
def PdDeRhamFacts2 : Prop :=
  Module.finrank ℚ Pd.Sf = 1 ∧ (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] Pd.f₀)) = ⊤ ∧ Module.finrank ℚ Pd.VB = 2 ∧
    Module.finrank ℚ ↥(LinearMap.ker (Pd.ιB - LinearMap.id)) = 1 ∧
    Module.finrank ℚ ↥(LinearMap.ker (Pd.ιB + LinearMap.id)) = 1 ∧
    ∃ act : (ℂ ≃ₐ[ℝ] ℂ) →* Module.End ℚ Pd.VB, act Complex.conjAe = Pd.ιB

open Classical in
/-- A nonzero vector of the `σ`-eigenline of `ι_B` (`σ = true ↦ +1`, `false ↦ -1`), if one exists. -/
def ebDef (σ : Bool) : Pd.VB :=
  if h : ∃ v : Pd.VB, v ≠ 0 ∧ Pd.ιB v = (if σ then (1 : ℚ) else -1) • v then h.choose else 0

open Classical in
/-- The period `Ω^σ`: the coordinate of `pmPart_σ(per_f(f₀))` on `1 ⊗ e_B^σ`. -/
def ΩperDef (σ : Bool) : ℂ :=
  if h : ∃ c : ℂ, pdPmPart Pd (if σ then 1 else -1) (Pd.perf Pd.f₀) = c • ((1 : ℂ) ⊗ₜ[ℚ] ebDef Pd σ)
  then h.choose else 0

open Classical in
/-- The rational coordinate `b^σ` of `pmPart_σ(1 ⊗ δ_ξ)` on `1 ⊗ e_B^σ`. -/
def bεDef (σ : Bool) : ℚ :=
  if h : ∃ b : ℚ, pdPmPart Pd (if σ then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] pdDeltaXi Pd) =
      (b : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ebDef Pd σ)
  then h.choose else 0

variable {Pd}

theorem iota_iota (h2 : PdDeRhamFacts2 Pd) (v : Pd.VB) : Pd.ιB (Pd.ιB v) = v := by
  obtain ⟨act, hact⟩ := h2.2.2.2.2.2
  have hc : Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) := by
    ext z
    simp
  have h1 : act Complex.conjAe * act Complex.conjAe = 1 := by
    rw [← map_mul, hc, map_one]
  rw [hact] at h1
  exact LinearMap.congr_fun h1 v

theorem finrank_eigen (h2 : PdDeRhamFacts2 Pd) (σ : Bool) :
    Module.finrank ℚ ↥(LinearMap.ker (Pd.ιB - (if σ then (1 : ℚ) else -1) • LinearMap.id)) = 1 := by
  cases σ
  · have h := h2.2.2.2.2.1
    have e : Pd.ιB - (if false = true then (1 : ℚ) else -1) • LinearMap.id = Pd.ιB + LinearMap.id := by
      ext v
      simp
    rw [e]
    exact h
  · have h := h2.2.2.2.1
    have e : Pd.ιB - (if true = true then (1 : ℚ) else -1) • LinearMap.id = Pd.ιB - LinearMap.id := by
      ext v
      simp
    rw [e]
    exact h

theorem mem_eigen_iff (σ : Bool) (v : Pd.VB) :
    v ∈ LinearMap.ker (Pd.ιB - (if σ then (1 : ℚ) else -1) • LinearMap.id) ↔
      Pd.ιB v = (if σ then (1 : ℚ) else -1) • v := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

theorem exists_eigen (h2 : PdDeRhamFacts2 Pd) (σ : Bool) :
    ∃ v : Pd.VB, v ≠ 0 ∧ Pd.ιB v = (if σ then (1 : ℚ) else -1) • v := by
  obtain ⟨v, hv, -⟩ := ((finrank_eq_one_iff' (K := ℚ)).mp (finrank_eigen h2 σ))
  exact ⟨v, fun h => hv (Subtype.ext h), (mem_eigen_iff (Pd := Pd) σ v).mp v.2⟩

theorem ebDef_spec (h2 : PdDeRhamFacts2 Pd) (σ : Bool) :
    ebDef Pd σ ≠ 0 ∧ Pd.ιB (ebDef Pd σ) = (if σ then (1 : ℚ) else -1) • ebDef Pd σ := by
  have h := exists_eigen h2 σ
  unfold ebDef
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

variable (Pd) in
theorem ebDef_ne_zero (h2 : PdDeRhamFacts2 Pd) (σ : Bool) : ebDef Pd σ ≠ 0 :=
  (ebDef_spec h2 σ).1

variable (Pd) in
theorem ebDef_eigen (h2 : PdDeRhamFacts2 Pd) (σ : Bool) :
    Pd.ιB (ebDef Pd σ) = (if σ then (1 : ℚ) else -1) • ebDef Pd σ :=
  (ebDef_spec h2 σ).2

/-- Every vector of the `σ`-eigenline is a rational multiple of `e_B^σ`. -/
theorem eigen_eq_smul_ebDef (h2 : PdDeRhamFacts2 Pd) (σ : Bool) (w : Pd.VB)
    (hw : Pd.ιB w = (if σ then (1 : ℚ) else -1) • w) : ∃ c : ℚ, w = c • ebDef Pd σ := by
  let e : ↥(LinearMap.ker (Pd.ιB - (if σ then (1 : ℚ) else -1) • LinearMap.id)) :=
    ⟨ebDef Pd σ, (mem_eigen_iff σ _).mpr (ebDef_eigen Pd h2 σ)⟩
  have he : e ≠ 0 := fun h => ebDef_ne_zero Pd h2 σ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' e he).mp (finrank_eigen h2 σ)
    ⟨w, (mem_eigen_iff σ w).mpr hw⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

theorem sign_sq (σ : Bool) : (if σ then (1 : ℚ) else -1) * (if σ then (1 : ℚ) else -1) = 1 := by
  cases σ <;> norm_num

/-- `v = a e_B^+ + b e_B^-` with `a, b ∈ ℚ`. -/
theorem exists_coordQ (h2 : PdDeRhamFacts2 Pd) (v : Pd.VB) :
    ∃ a b : ℚ, v = a • ebDef Pd true + b • ebDef Pd false := by
  have hp : Pd.ιB ((1 / 2 : ℚ) • (v + Pd.ιB v)) = (if true then (1 : ℚ) else -1) • ((1 / 2 : ℚ) • (v + Pd.ιB v)) := by
    rw [map_smul, map_add, iota_iota h2]
    simp only [↓reduceIte, one_smul]
    rw [add_comm]
  have hm : Pd.ιB ((1 / 2 : ℚ) • (v - Pd.ιB v)) =
      (if false then (1 : ℚ) else -1) • ((1 / 2 : ℚ) • (v - Pd.ιB v)) := by
    rw [map_smul, map_sub, iota_iota h2]
    simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, smul_sub]
    abel
  obtain ⟨a, ha⟩ := eigen_eq_smul_ebDef h2 true _ hp
  obtain ⟨b, hb⟩ := eigen_eq_smul_ebDef h2 false _ hm
  refine ⟨a, b, ?_⟩
  rw [← ha, ← hb, ← smul_add]
  have : v + Pd.ιB v + (v - Pd.ιB v) = (2 : ℚ) • v := by
    rw [two_smul]
    abel
  rw [this, smul_smul]
  norm_num

theorem sign_cast (σ : Bool) : ((if σ then (1 : ℚ) else -1 : ℚ) : ℂ) = (if σ then (1 : ℂ) else -1) := by
  cases σ <;> simp

theorem pdPmPart_tmul (ε : ℂ) (v : Pd.VB) :
    pdPmPart Pd ε ((1 : ℂ) ⊗ₜ[ℚ] v) = (1 / 2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] v + ε • ((1 : ℂ) ⊗ₜ[ℚ] Pd.ιB v)) := by
  simp [pdPmPart, LinearMap.baseChange_tmul]

theorem tmul_smul_rat (q : ℚ) (v : Pd.VB) :
    (1 : ℂ) ⊗ₜ[ℚ] (q • v) = (q : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
  rw [TensorProduct.tmul_smul]
  exact (Rat.cast_smul_eq_qsmul ℂ q _).symm

/-- `pmPart_σ (1 ⊗ e_B^τ)`: `1 ⊗ e_B^σ` for `τ = σ`, `0` for `τ ≠ σ`. -/
theorem pdPmPart_ebDef (h2 : PdDeRhamFacts2 Pd) (σ τ : Bool) :
    pdPmPart Pd (if σ then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] ebDef Pd τ) =
      if σ = τ then (1 : ℂ) ⊗ₜ[ℚ] ebDef Pd τ else 0 := by
  rw [pdPmPart_tmul, ebDef_eigen Pd h2 τ, tmul_smul_rat, sign_cast, smul_smul]
  cases σ <;> cases τ <;> norm_num <;> rw [← add_smul] <;> norm_num

/-- `pmPart_σ (1 ⊗ v) = a • (1 ⊗ e_B^σ)` with `a ∈ ℚ`. -/
theorem pdPmPart_tmul_eq (h2 : PdDeRhamFacts2 Pd) (σ : Bool) (v : Pd.VB) :
    ∃ a : ℚ, pdPmPart Pd (if σ then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] v) = (a : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ebDef Pd σ) := by
  obtain ⟨a, b, hv⟩ := exists_coordQ h2 v
  have e : (1 : ℂ) ⊗ₜ[ℚ] v = (a : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ebDef Pd true) + (b : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ebDef Pd false) := by
    rw [hv, TensorProduct.tmul_add, tmul_smul_rat, tmul_smul_rat]
  rw [e, map_add, map_smul, map_smul, pdPmPart_ebDef h2, pdPmPart_ebDef h2]
  cases σ
  · exact ⟨b, by simp⟩
  · exact ⟨a, by simp⟩

/-- `pmPart_σ x = c • (1 ⊗ e_B^σ)` for every `x ∈ ℂ ⊗ V_B`. -/
theorem pdPmPart_eq (h2 : PdDeRhamFacts2 Pd) (σ : Bool) (x : ℂ ⊗[ℚ] Pd.VB) :
    ∃ c : ℂ, pdPmPart Pd (if σ then 1 else -1) x = c • ((1 : ℂ) ⊗ₜ[ℚ] ebDef Pd σ) := by
  induction x using TensorProduct.inductionOn with
  | tmul z v =>
    obtain ⟨a, ha⟩ := pdPmPart_tmul_eq h2 σ v
    refine ⟨z * a, ?_⟩
    have e : z ⊗ₜ[ℚ] v = z • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, ha, smul_smul]
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [map_add, hc, hd, add_smul]⟩

variable (Pd) in
theorem hper_def (h2 : PdDeRhamFacts2 Pd) (σ : Bool) :
    pdPmPart Pd (if σ then 1 else -1) (Pd.perf Pd.f₀) = ΩperDef Pd σ • ((1 : ℂ) ⊗ₜ[ℚ] ebDef Pd σ) := by
  have h := pdPmPart_eq h2 σ (Pd.perf Pd.f₀)
  unfold ΩperDef
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

variable (Pd) in
theorem hδ_def (h2 : PdDeRhamFacts2 Pd) (σ : Bool) :
    pdPmPart Pd (if σ then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] pdDeltaXi Pd) =
      (bεDef Pd σ : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ebDef Pd σ) := by
  have h := pdPmPart_tmul_eq h2 σ (pdDeltaXi Pd)
  unfold bεDef
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-! ### Sign forms: `if p then 1 else -1` with `decide p` (the shape of the constituents' fields) -/

variable (Pd) in
theorem ebDef_ne_zero_sign (h2 : PdDeRhamFacts2 Pd) (p : Prop) [Decidable p] : ebDef Pd (decide p) ≠ 0 :=
  ebDef_ne_zero Pd h2 (decide p)

variable (Pd) in
theorem hper_def_sign (h2 : PdDeRhamFacts2 Pd) (p : Prop) [Decidable p] :
    pdPmPart Pd (if p then 1 else -1) (Pd.perf Pd.f₀) =
      ΩperDef Pd (decide p) • ((1 : ℂ) ⊗ₜ[ℚ] ebDef Pd (decide p)) := by
  rw [show (if p then (1 : ℂ) else -1) = if decide p = true then 1 else -1 by simp only [decide_eq_true_eq]]
  exact hper_def Pd h2 (decide p)

variable (Pd) in
theorem hδ_def_sign (h2 : PdDeRhamFacts2 Pd) (p : Prop) [Decidable p] :
    pdPmPart Pd (if p then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] pdDeltaXi Pd) =
      (bεDef Pd (decide p) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ebDef Pd (decide p)) := by
  rw [show (if p then (1 : ℂ) else -1) = if decide p = true then 1 else -1 by simp only [decide_eq_true_eq]]
  exact hδ_def Pd h2 (decide p)

/-! ### Bridges to the node forms (all `rfl`) -/

section Bridges

variable [E'.IsElliptic] {M : ℕ} [NeZero M]

theorem pmPart_toZetaDataWith (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord) (ε : ℂ) :
    ZInQ.Manuscript.RC.Even.ExpStar.ZD.pmPart (Zl.toZetaDataWith zl) ε = pdPmPart Pd ε :=
  rfl

theorem deltaXiZD_toZetaDataWith (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord) :
    ZInQ.Manuscript.RC.Even.AppE.deltaXiZD (Zl.toZetaDataWith zl) = pdDeltaXi Pd :=
  rfl

theorem pdDeRhamFacts2_of_toZetaDataWith (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord)
    (h : ZInQ.Manuscript.RC.Even.ExpStar.ZD.KatoDeRhamFacts2 (Zl.toZetaDataWith zl)) : PdDeRhamFacts2 Pd :=
  h

end Bridges

end ZInQ.Manuscript.RC.KatoSupport.KatoPeriodDatum
