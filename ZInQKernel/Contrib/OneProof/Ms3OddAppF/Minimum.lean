import ZInQKernel.Contrib.OneProof.Ms3OddAppF.SievedFinal

/-!
# The two odd minima (lane T8)

Manuscript `diophantine_zq.tex`, Proposition `ex:app-odd-minimum` (tex 10151–10200: "Fix the
original odd filter, the detecting sequence …, and one nonprincipal ultrafilter on its stages
… (F.4)–(F.5) before any odd minimum is chosen. The bounded-weight visible depths therefore have
an attained finite integer minimum `δ_o`"), the order of choices (tex 2538–2545: the minimum is
chosen on the stages of the odd source; tex 2595–2603: the final companion `k` is fixed after
it, "excluding the fixed odd support"), and the intrinsic odd filter, which the primes of `k` do
not resieve (tex 9487–9489, 10588–10596).

The field `hx : ExtraDepthAbove …` of `W4OAppF` / `OddAppFSieved` compares two minima at the final
datum:
* `δ`, the least visible depth over the admissible rows (`IsLeast W.depthSet δ`), which is how the
  generic assembly of Theorem 5.3 hands `δ` to the post leaves; the admissible rows are prime to
  all of `W.S`, which contains the primes of the final `k`;
* the manuscript's `δ_o`, the least visible depth over the intrinsic (original) odd filter, which
  keeps indices divisible by primes of `k`; this is what the odd inputs consume (`hmin`).

Results (all PROVED):
* `depth_ge_of_F5`: (F.5) bounds every visible depth of a filter below by `-C`;
* `exists_isLeast_of_F5`: the attained minimum `δ_o` over a filter containing the admissible rows
  exists (tex 10187–10195: nonempty by the admissible rows, bounded below by (F.5)), and
  `δ_o ≤ δ`;
* `extraDepthAbove_iff`: `ExtraDepthAbove δ ↔ δ_o = δ`;
* `ms3_oddMinimum` (at the canonical final datum): from (F.5) on the intrinsic odd filter and
  the post leaves' `δ`, the manuscript's `δ_o` exists, `δ_o ≤ δ`, and `hx ↔ δ_o = δ`.

So `hx` is exactly the statement that the minimum handed down by the assembly is the
manuscript's `δ_o`. The manuscript chooses `δ_o` on the original odd filter before `k` exists
and never re-minimizes over the rows prime to `k` ("No minimum is changed on omitting a vertex
or adding stationary tests", tex 10166–10167); it contains no argument that the minimum over the
rows prime to `k` equals `δ_o`. `Ms3Gap_oddMinimum` isolates this as an interface statement
between the assembly's order of choices (where `k = kSelection C₀ T` is fixed before `δ`) and the
manuscript's.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3OddAppF

open Filter
open ZInQ.Contrib.CloudB3RC53.AppGEndpoints (DepthSet QLe omega)
open ZInQ.Manuscript.RC.Ms2OddSide (ExtraDepthAbove isLeast_odd_iff depthSet_mono)

/-! ## Generic facts -/

section Generic

variable {U : Ultrafilter ℕ} {M : ℕ → ℕ} {v : ℕ → ℤ → WithTop ℤ}

/-- **(F.5) bounds the visible depths below** (PROVED): if `min(M, ω(n) − C) ≤ v(n)` on a filter,
every visible depth along that filter is at least `−C`. -/
theorem depth_ge_of_F5 {odd : ℕ → ℤ → Prop} {C : ℚ}
    (hF5 : ∀ j (n : ℤ), odd j n → QLe (min (M j : ℚ) (omega n - C)) (v j n)) :
    ∀ r ∈ DepthSet U M v odd, -C ≤ (r : ℚ) := by
  rintro r ⟨Wb, Ds, hev⟩
  obtain ⟨θ, hodd, -, hlt, heq⟩ := hev.exists
  have h := hF5 θ (Ds θ) hodd _ heq
  rw [heq] at hlt
  have hlt' : ((omega (Ds θ) : ℤ) + r : ℤ) < (M θ : ℤ) := by exact_mod_cast hlt
  have hlt'' : ((omega (Ds θ) : ℚ) + r) < (M θ : ℚ) := by exact_mod_cast hlt'
  have h' : min (M θ : ℚ) (omega (Ds θ) - C) ≤ (omega (Ds θ) : ℚ) + r := by
    have := h
    push_cast at this
    exact this
  rcases le_total (M θ : ℚ) (omega (Ds θ) - C) with hle | hle
  · rw [min_eq_left hle] at h'
    linarith
  · rw [min_eq_right hle] at h'
    linarith

/-- **The attained minimum over a filter containing the admissible rows** (PROVED; tex
10187–10195): it exists when (F.5) holds on the filter and the admissible rows have a least
visible depth `δ`, and it is at most `δ`. -/
theorem exists_isLeast_of_F5 {adm odd : ℕ → ℤ → Prop} (hsub : ∀ θ d, adm θ d → odd θ d)
    {δ : ℤ} (hδ : IsLeast (DepthSet U M v adm) δ) {C : ℚ}
    (hF5 : ∀ j (n : ℤ), odd j n → QLe (min (M j : ℚ) (omega n - C)) (v j n)) :
    ∃ δo : ℤ, IsLeast (DepthSet U M v odd) δo ∧ δo ≤ δ := by
  classical
  have hne : δ ∈ DepthSet U M v odd := depthSet_mono hsub hδ.1
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, z ∈ DepthSet U M v odd → b ≤ z := by
    refine ⟨⌈-C⌉, fun z hz => ?_⟩
    exact Int.ceil_le.mpr (depth_ge_of_F5 hF5 z hz)
  obtain ⟨δo, hδo, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨δ, hne⟩
  exact ⟨δo, ⟨hδo, fun z hz => hmin z hz⟩, hmin δ hne⟩

/-- **`ExtraDepthAbove` says exactly that the two minima agree** (PROVED). -/
theorem extraDepthAbove_iff {adm odd : ℕ → ℤ → Prop} (hsub : ∀ θ d, adm θ d → odd θ d)
    {δ δo : ℤ} (hδ : IsLeast (DepthSet U M v adm) δ) (hδo : IsLeast (DepthSet U M v odd) δo) :
    ExtraDepthAbove U M v adm odd δ ↔ δo = δ := by
  rw [← isLeast_odd_iff hsub hδ]
  constructor
  · exact fun h => hδo.unique h
  · rintro rfl
    exact hδo

end Generic

/-! ## The canonical final datum -/

section Canonical

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar oddStagedWithChoices
  canonCoordInputsK)
open ZInQ.Contrib.OneProof.Ms2Final

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}

/-- **Isolated (interface): the minimum handed down by the assembly is the manuscript's `δ_o`.**
At the canonical final datum, the post leaves' `δ` (least visible depth over the admissible rows,
which are prime to the primes of the final `k`) is the least visible depth over the intrinsic odd
filter of the canonical label data (the manuscript's `δ_o`, tex 10187–10195, chosen before `k`,
tex 2595–2603). By `ms3_oddMinimum` it is equivalent to `hx`. Kind: definition (Prop). -/
def Ms3Gap_oddMinimum (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)) : Prop :=
  IsLeast (DepthSet
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
      (fun j n => vZ
        (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible)
    δ

/-- **The two minima at the canonical final datum** (PROVED): from (F.5) on the intrinsic odd
filter and the post leaves' `δ`, the manuscript's `δ_o` (least visible depth over the intrinsic
odd filter) exists, `δ_o ≤ δ`, and the field `hx` holds iff `δ_o = δ`; and `hx` holds iff the
isolated statement `Ms3Gap_oddMinimum`. -/
theorem ms3_oddMinimum (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (C : ℚ)
    (hF5 : ∀ j (n : ℤ), (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible
        j n →
      QLe (min (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
          δ).Mθ j : ℚ) (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
          δ).aθ j n))) :
    (∃ δo : ℤ, IsLeast (DepthSet
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
        (fun j n => vZ
          (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
        (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c
          hodd (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
          (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible)
        δo ∧ δo ≤ δ ∧
      (ExtraDepthAbove
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
        (fun j n => vZ
          (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).admissible
        (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c
          hodd (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
          (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible
        δ ↔ δo = δ)) ∧
    (ExtraDepthAbove
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
        (fun j n => vZ
          (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).admissible
        (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c
          hodd (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
          (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible
        δ ↔ Ms3Gap_oddMinimum (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd
          hℓ c) := by
  have hsub := w4o_admissible_sub_odd
    (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
      (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG))
  obtain ⟨δo, hδo, hle⟩ := exists_isLeast_of_F5 hsub hδ hF5
  exact ⟨⟨δo, hδo, hle, extraDepthAbove_iff hsub hδ hδo⟩, (isLeast_odd_iff hsub hδ).symm⟩

end Canonical

end ZInQ.Contrib.OneProof.Ms3OddAppF
