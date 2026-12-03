import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Canonical
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsFinalGlue_OddTransport

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Canonical` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms6Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even EvenReading KSplitSeed KSplitOldUnit CompanionUnit
open ZInQ.Manuscript.RC.Wiring.KernelFields
/-- **A family of central normalizations at every `ℓ > 0`** (the type of the guarded binder). -/
abbrev CNGNC : Type _ := ∀ ℓ : ℕ, 0 < ℓ → CentralNormalizationNC (Ecurve ℓ)

/-- **The base data with `L_*` read from the normalization at `ℓ > 0`**: at `ℓ > 0` the `L_*` of
`C₀ ℓ hℓ`, at `ℓ = 0` that of `D₀ ℓ h`; every other field is that of `D₀ ℓ h`. -/
def pinLstarGNC (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC) (ℓ : ℕ) (h : ℤ) : WData ℓ :=
  { D₀ ℓ h with
    Lstar := fun k => if hℓ : 0 < ℓ then (C₀ ℓ hℓ).Lstar k else (D₀ ℓ h).Lstar k }

/-- At `ℓ > 0` the pinned `L_*` is that of the normalization. PROVED. -/
theorem pinLstarG_LstarNC (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC) {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) :
    (pinLstarGNC D₀ C₀ ℓ h).Lstar = (C₀ ℓ hℓ).Lstar := by
  funext k
  show (if hℓ : 0 < ℓ then (C₀ ℓ hℓ).Lstar k else (D₀ ℓ h).Lstar k) = _
  rw [dite_eq_left_of_eq_true (eq_true hℓ)]

open Classical in
/-- **The final companion chosen by the separate negative source, at `ℓ > 0`**: the `k` of a
chosen `SelectionNC (C₀ ℓ hℓ) (oldSupport ℓ) (T ℓ h) h` if `ℓ > 0` and one exists, else
`kChoice ℓ h`. -/
def kSelectionGNC (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ) (ℓ : ℕ) (h : ℤ) : ℤ :=
  if hℓ : 0 < ℓ then
    if hA : Nonempty (SelectionNC (C₀ ℓ hℓ) (oldSupport ℓ) (T ℓ h) h) then (Classical.choice hA).k
    else kChoice ℓ h
  else kChoice ℓ h

section Branch

variable {C₀ : CNGNC} {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}
/-- In the selection branch, `kSelectionGNC` is the `k` of the chosen selection. PROVED. -/
theorem kSelectionG_of_nonemptyNC (hℓ : 0 < ℓ)
    (hA : Nonempty (SelectionNC (C₀ ℓ hℓ) (oldSupport ℓ) (T ℓ h) h)) :
    kSelectionGNC C₀ T ℓ h = (Classical.choice hA).k := by
  unfold kSelectionGNC
  rw [dite_eq_left_of_eq_true (eq_true hℓ), dite_eq_left_of_eq_true (eq_true hA)]

/-- **The old unit at the chosen `k`** (PROVED). -/
theorem companionOldUnit_kSelectionGNC (hℓ : 0 < ℓ)
    (hA : Nonempty (SelectionNC (C₀ ℓ hℓ) (oldSupport ℓ) (T ℓ h) h)) :
    CompanionOldUnitNC (Classical.choice hA).old (kSelectionGNC C₀ T ℓ h) := by
  rw [kSelectionG_of_nonemptyNC hℓ hA]
  exact (Classical.choice hA).oldUnit

end Branch

/-- **The supports of a selection lie in the fixed support of any choice taking its `k`**
(PROVED; the proof of `MsFinalGlue.finalSupport_subset_supportOfK`, for any `kSel`). -/
theorem finalSupport_subset_supportOfKGNC {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h : ℤ} {Tr : Finset ℕ}
    {C : CentralNormalizationNC (Ecurve ℓ)} (hTa : Tr ⊆ avoidSet ℓ h)
    (A : SelectionNC C (oldSupport ℓ) Tr h) (hkA : kSel ℓ h = A.k) :
    finalSupport ℓ (oldSupport ℓ) Tr h A.k ⊆ supportOfK kSel ℓ h := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact levelPrimes_subset_supportOfK _ ℓ h hp
    · exact exclusions_subset_supportOfK _ hTa hp
  · rw [← hkA] at hp
    exact Finset.mem_union_right _ hp

/-- **The canonical data of the final theorem with the guarded normalizations**: `canonDataK`
over `pinLstarGNC D₀ C₀` at the selection-based `k`. -/
abbrev dataMGNC (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ) :
    ∀ ℓ : ℕ, ℤ → WData ℓ :=
  canonDataK (pinLstarGNC D₀ C₀) (kSelectionGNC C₀ T)

/-- **`hC` at `ℓ > 0`** (PROVED): every final datum over `dataMGNC` has the `L_*` of `C₀ ℓ hℓ`. -/
theorem dataMG_LstarNC (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (h δ : ℤ) :
    (C₀ ℓ hℓ).Lstar = ((dataMGNC D₀ C₀ T ℓ h).withChoices h δ).Lstar :=
  (pinLstarG_LstarNC D₀ C₀ hℓ h).symm

end ZInQ.Contrib.OneProof.Ms6Final
