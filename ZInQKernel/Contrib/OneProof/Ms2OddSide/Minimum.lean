import ZInQKernel.Contrib.OneProof.MsFinalGlue.ThetaBinding

/-!
# The odd minimum `δ_o` is chosen after staging, and the intrinsic odd filter

Manuscript `diophantine_zq.tex`, Proposition `ex:app-odd-minimum` (tex 10151–10200: "Fix the
original odd filter, the detecting sequence …, and one nonprincipal ultrafilter on its stages
… The bounded-weight visible depths therefore have an attained finite integer minimum `δ_o`"),
tex 2538–2545 and 2584–2593.

## `δ_o` after staging in the canonical data

In the canonical data with `a_θ` bound by the stage setups (`MsFinalGlue.dataMθ`), the final
datum is `(dataMθ … ℓ h).withChoices h δ`, which is the bound data of the transported setup
(`MsFinalGlue.dataMθ_final`, `rfl`). The post leaves of `MsFinalGlue.RCLeavesM` and of
`MsRetarget.RCLeavesMS` are asked only for `δ` with `IsLeast (dataMθ … ℓ h).depthSet δ`, the
minimum over the bound coefficients, so `δ_o` is chosen after staging. The consumer's attained
minimum `OddMinimumTarget` at the final datum is then that hypothesis:

* `oddMinimumTarget_final` (PROVED): `OddMinimumTarget` at the canonical final datum;
* `oddMinimumTarget_final_bound` (PROVED): the same on the bound data of the transported setup,
  the data on which `oddStageSource_sieved` and `oddDensityModels_actual` are stated.

## The intrinsic odd filter and the admissible rows

`WData.depthSet` and `OddMinimumTarget` are over the admissible rows `W.admissible`; the odd
inputs `OddDensity.OddInputs` ask for the minimum over the intrinsic odd filter
`D.oddAdmissible`, which also contains the indices divisible by a prime of `W.S` outside
`Sunit` (`MsOddModel.extra_index_dvd`). The two minima agree exactly when the depths along the
extra indices do not go below `δ_o`:

* `depthSet_mono` (PROVED);
* `ExtraDepthAbove` (statement): every depth attained along extra indices is `≥ δ`;
* `isLeast_odd_iff` (PROVED): given the minimum `δ` over the admissible rows, `δ` is the minimum
  over the odd filter iff `ExtraDepthAbove δ`;
* `hmin_final_iff` (PROVED): at the canonical final datum and any label data whose odd filter
  contains the admissible rows, the field `hmin` of the odd inputs is equivalent to
  `ExtraDepthAbove δ`;
* `lowerBound_odd_iff` (PROVED): the App F lower bound on the odd filter splits into the bound on
  the admissible rows and the bound on the extra indices.

So the two `δ_o` gaps reduce to one statement about the extra indices, where `a_θ` reads the
Heegner selection at parameters outside the prepared filter.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2OddSide

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.AppGEndpoints (DepthSet QLe omega)
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open Filter

/-! ## The canonical final datum -/

section Final

variable (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ))
  (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))

/-- **`OddMinimumTarget` at the canonical final datum** (PROVED): it is the hypothesis under
which the post leaves are asked. -/
theorem oddMinimumTarget_final (ℓ : ℕ) (h δ : ℤ)
    (hδ : IsLeast (dataMθ D₀ C₀ T Θ ℓ h).depthSet δ) :
    OddMinimumTarget ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ) :=
  hδ

/-- **`OddMinimumTarget` on the bound data of the transported setup** (PROVED). -/
theorem oddMinimumTarget_final_bound (ℓ : ℕ) (h δ : ℤ)
    (hδ : IsLeast (dataMθ D₀ C₀ T Θ ℓ h).depthSet δ) :
    OddMinimumTarget (ThetaBound.boundData (setupWithChoices (W := dataMθ D₀ C₀ T Θ ℓ h) δ
      (ThetaBound.rethetaSetup (Θ ℓ h).s (Θ ℓ h).rep)) (StageKummer.level ℓ)) := by
  rw [← dataMθ_final]
  exact oddMinimumTarget_final D₀ C₀ T Θ ℓ h δ hδ

end Final

/-! ## The odd filter and the admissible rows -/

section Filters

variable {U : Ultrafilter ℕ} {M : ℕ → ℕ} {v : ℕ → ℤ → WithTop ℤ}

/-- The depth set is monotone in the filter (PROVED). -/
theorem depthSet_mono {adm adm' : ℕ → ℤ → Prop} (h : ∀ θ d, adm θ d → adm' θ d) :
    DepthSet U M v adm ⊆ DepthSet U M v adm' := by
  rintro r ⟨Wb, Ds, hev⟩
  exact ⟨Wb, Ds, hev.mono fun θ ⟨h1, h2⟩ => ⟨h θ _ h1, h2⟩⟩

/-- **The depths along the extra indices do not go below `δ`** (statement): every depth attained
along a bounded-weight sequence of indices of the odd filter outside the admissible rows is at
least `δ`. -/
def ExtraDepthAbove (U : Ultrafilter ℕ) (M : ℕ → ℕ) (v : ℕ → ℤ → WithTop ℤ)
    (adm odd : ℕ → ℤ → Prop) (δ : ℤ) : Prop :=
  ∀ r ∈ DepthSet U M v (fun θ d => odd θ d ∧ ¬ adm θ d), δ ≤ r

/-- **The minimum over the odd filter is the minimum over the admissible rows exactly when the
extra depths stay above it** (PROVED). -/
theorem isLeast_odd_iff {adm odd : ℕ → ℤ → Prop} (hsub : ∀ θ d, adm θ d → odd θ d) {δ : ℤ}
    (hδ : IsLeast (DepthSet U M v adm) δ) :
    IsLeast (DepthSet U M v odd) δ ↔ ExtraDepthAbove U M v adm odd δ := by
  constructor
  · intro h r hr
    exact h.2 (depthSet_mono (fun θ d hd => hd.1) hr)
  · intro hx
    refine ⟨depthSet_mono hsub hδ.1, ?_⟩
    rintro r ⟨Wb, Ds, hev⟩
    by_cases ha : ∀ᶠ θ in (U : Filter ℕ), adm θ (Ds θ)
    · exact hδ.2 ⟨Wb, Ds, (hev.and ha).mono fun θ ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩⟩
    · have hna : ∀ᶠ θ in (U : Filter ℕ), ¬ adm θ (Ds θ) := Ultrafilter.eventually_not.mpr ha
      exact hx r ⟨Wb, Ds, (hev.and hna).mono fun θ ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩

/-- The App F lower bound on the odd filter splits into the admissible rows and the extra
indices (PROVED). -/
theorem lowerBound_odd_iff {ℓ : ℕ} (W : WData ℓ) (odd : ℕ → ℤ → Prop) (C : ℚ) :
    (∀ j (n : ℤ), odd j n →
        QLe (min (W.Mθ j : ℚ) (omega n - C)) (vZ (W.aθ j n))) ↔
      (∀ j (n : ℤ), odd j n ∧ W.admissible j n →
        QLe (min (W.Mθ j : ℚ) (omega n - C)) (vZ (W.aθ j n))) ∧
      (∀ j (n : ℤ), odd j n ∧ ¬ W.admissible j n →
        QLe (min (W.Mθ j : ℚ) (omega n - C)) (vZ (W.aθ j n))) := by
  constructor
  · intro h
    exact ⟨fun j n hn => h j n hn.1, fun j n hn => h j n hn.1⟩
  · rintro ⟨h1, h2⟩ j n hn
    by_cases ha : W.admissible j n
    · exact h1 j n ⟨hn, ha⟩
    · exact h2 j n ⟨hn, ha⟩

/-- **The field `hmin` of the odd inputs at a datum whose `δo` is the minimum over the admissible
rows** (PROVED equivalence): for any label data whose odd filter contains the admissible rows,
`hmin` holds iff `ExtraDepthAbove`. -/
theorem hmin_iff_extra {ℓ : ℕ} {W : WData ℓ} (D : AddressGenuine.LabelData W)
    (hsub : ∀ θ d, W.admissible θ d → D.oddAdmissible θ d) (hδ : OddMinimumTarget W) :
    IsLeast (DepthSet W.stages W.Mθ (fun j n => vZ (W.aθ j n)) D.oddAdmissible) W.δo ↔
      ExtraDepthAbove W.stages W.Mθ (fun j n => vZ (W.aθ j n)) W.admissible D.oddAdmissible
        W.δo :=
  isLeast_odd_iff hsub hδ

/-- The odd filter of a label data contains the admissible rows when the admissible rows are
prime to `W.S` (PROVED). -/
theorem admissible_sub_odd {ℓ : ℕ} {W : WData ℓ} (D : AddressGenuine.LabelData W)
    (hS : ∀ θ d, W.admissible θ d → ∀ p ∈ W.S, p.Prime → ¬ (p : ℤ) ∣ d) :
    ∀ θ d, W.admissible θ d → D.oddAdmissible θ d := fun θ d hd =>
  (D.oddAdmissible_iff θ d (hS θ d hd)).mpr hd

/-- **`hmin` at the canonical final datum** (PROVED equivalence): for the post leaves' `δ`, the
field `hmin` of the odd inputs at any label data whose odd filter contains the admissible rows is
equivalent to `ExtraDepthAbove δ`. -/
theorem hmin_final_iff (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) (ℓ : ℕ) (h δ : ℤ)
    (hδ : IsLeast (dataMθ D₀ C₀ T Θ ℓ h).depthSet δ)
    (D : AddressGenuine.LabelData ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ))
    (hsub : ∀ θ d, ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).admissible θ d →
      D.oddAdmissible θ d) :
    IsLeast (DepthSet ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).stages
        ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).Mθ
        (fun j n => vZ (((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).aθ j n)) D.oddAdmissible)
        ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).δo ↔
      ExtraDepthAbove ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).stages
        ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).Mθ
        (fun j n => vZ (((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).aθ j n))
        ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).admissible D.oddAdmissible δ :=
  hmin_iff_extra D hsub (oddMinimumTarget_final D₀ C₀ T Θ ℓ h δ hδ)

end Filters

end ZInQ.Manuscript.RC.Ms2OddSide
