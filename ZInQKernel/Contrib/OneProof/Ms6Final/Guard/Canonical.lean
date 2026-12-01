import ZInQKernel.Contrib.OneProof.MsFinalGlue.Final

/-!
# The canonical data with the central normalizations asked only at `ℓ > 0`

Manuscript `diophantine_zq.tex`, fixing the final companion (tex 2595–2603) and the central
normalization `L_*` of the twists of `E_ℓ` (tex 2403–2446).

At `ℓ = 0` every quadratic twist of `E_0` is the cuspidal cubic `y² = x³`; its `L`-function is `1`,
so no central normalization of `E_0` exists (the anchor at `h = 1` and `h = 2` would make `√2`
rational). A family of normalizations over every `ℓ` is therefore empty. Here the family is
asked only at `ℓ > 0`, `C₀ : ∀ ℓ, 0 < ℓ → CentralNormalization (Ecurve ℓ)`, and the canonical data
read it only there:

* `CNG` (the type of such families);
* `pinLstarG D₀ C₀`: the base data with `L_*` that of `C₀ ℓ hℓ` at `ℓ > 0`; at `ℓ = 0` the `L_*` of
  `D₀` (a `dite` inside the field, so every other field is that of `D₀` by definition);
  `pinLstarG_Lstar` (PROVED), `pinLstarG_zero` (PROVED: at `ℓ = 0` it is `D₀`);
* `kSelectionG C₀ T`: the `k` of a chosen selection of `C₀ ℓ hℓ` at `ℓ > 0` if one exists, else
  `kChoice`; `kSelectionG_kSpec` (PROVED);
* `dataMG D₀ C₀ T := canonDataK (pinLstarG D₀ C₀) (kSelectionG C₀ T)`, `kSpecMG`, `dataMG_Lstar`;
* the selection branch: `kSelectionG_of_nonempty`, `companionOldUnit_kSelectionG`,
  `central_kSelectionG`, `exists_selection_kSelectionG` (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even EvenReading KSplitSeed KSplitOldUnit CompanionUnit
open ZInQ.Manuscript.RC.Wiring.KernelFields

/-- **A family of central normalizations at every `ℓ > 0`** (the type of the guarded binder). -/
abbrev CNG : Type _ := ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)

/-! ## The base data with the pinned `L_*` -/

/-- **The base data with `L_*` read from the normalization at `ℓ > 0`**: at `ℓ > 0` the `L_*` of
`C₀ ℓ hℓ`, at `ℓ = 0` that of `D₀ ℓ h`; every other field is that of `D₀ ℓ h`. -/
def pinLstarG (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (ℓ : ℕ) (h : ℤ) : WData ℓ :=
  { D₀ ℓ h with
    Lstar := fun k => if hℓ : 0 < ℓ then (C₀ ℓ hℓ).Lstar k else (D₀ ℓ h).Lstar k }

/-- At `ℓ > 0` the pinned `L_*` is that of the normalization. PROVED. -/
theorem pinLstarG_Lstar (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) :
    (pinLstarG D₀ C₀ ℓ h).Lstar = (C₀ ℓ hℓ).Lstar := by
  funext k
  show (if hℓ : 0 < ℓ then (C₀ ℓ hℓ).Lstar k else (D₀ ℓ h).Lstar k) = _
  rw [dite_eq_left_of_eq_true (eq_true hℓ)]

/-- At `ℓ = 0` the data are the base data, with no normalization read. PROVED. -/
theorem pinLstarG_zero (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (h : ℤ) :
    pinLstarG D₀ C₀ 0 h = D₀ 0 h := by
  have e : (fun k => if hℓ : 0 < (0 : ℕ) then (C₀ 0 hℓ).Lstar k else (D₀ 0 h).Lstar k) =
      (D₀ 0 h).Lstar := by
    funext k
    rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl 0))]
  unfold pinLstarG
  rw [e]

/-! ## The selection at `ℓ > 0` -/

open Classical in
/-- **The final companion chosen by the separate negative source, at `ℓ > 0`**: the `k` of a
chosen `Selection (C₀ ℓ hℓ) (oldSupport ℓ) (T ℓ h) h` if `ℓ > 0` and one exists, else
`kChoice ℓ h`. -/
def kSelectionG (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ) (ℓ : ℕ) (h : ℤ) : ℤ :=
  if hℓ : 0 < ℓ then
    if hA : Nonempty (Selection (C₀ ℓ hℓ) (oldSupport ℓ) (T ℓ h) h) then (Classical.choice hA).k
    else kChoice ℓ h
  else kChoice ℓ h

/-- **`kSelectionG` satisfies `KSpec`** (PROVED from BCDT and Hasse's bound, as
`kSelection_kSpec`). -/
theorem kSelectionG_kSpec (hB : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hH : PrintsAnalytic.HasseConvergence) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ) :
    KSpec (kSelectionG C₀ T) where
  disjoint ℓ h := by
    unfold kSelectionG
    split
    · split
      · rename_i hA
        rw [Finset.disjoint_left]
        intro p hp hpk
        exact (Classical.choice hA).filter.2.2.2 p (avoidSet_subset_exclusions ℓ (T ℓ h) h hp)
          (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hpk))
      · exact avoidSet_disjoint_kChoice ℓ h
    · exact avoidSet_disjoint_kChoice ℓ h
  companion ℓ h hℓ hex := by
    unfold kSelectionG
    rw [dite_eq_left_of_eq_true (eq_true hℓ)]
    split
    · exact isCompanionFor_of_selection hB hH hℓ
        (hstar_ne_zero_of_isCompanionFor hex.choose_spec) _
    · exact kChoice_spec hex

section Branch

variable {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}

/-- In the selection branch, `kSelectionG` is the `k` of the chosen selection. PROVED. -/
theorem kSelectionG_of_nonempty (hℓ : 0 < ℓ)
    (hA : Nonempty (Selection (C₀ ℓ hℓ) (oldSupport ℓ) (T ℓ h) h)) :
    kSelectionG C₀ T ℓ h = (Classical.choice hA).k := by
  unfold kSelectionG
  rw [dite_eq_left_of_eq_true (eq_true hℓ), dite_eq_left_of_eq_true (eq_true hA)]

/-- **The old unit at the chosen `k`** (PROVED). -/
theorem companionOldUnit_kSelectionG (hℓ : 0 < ℓ)
    (hA : Nonempty (Selection (C₀ ℓ hℓ) (oldSupport ℓ) (T ℓ h) h)) :
    CompanionOldUnit (Classical.choice hA).old (kSelectionG C₀ T ℓ h) := by
  rw [kSelectionG_of_nonempty hℓ hA]
  exact (Classical.choice hA).oldUnit

/-- In the selection branch, `L_*(k) ≠ 0` for the chosen normalization. PROVED. -/
theorem central_kSelectionG (hℓ : 0 < ℓ)
    (hA : Nonempty (Selection (C₀ ℓ hℓ) (oldSupport ℓ) (T ℓ h) h)) :
    (C₀ ℓ hℓ).Lstar (kSelectionG C₀ T ℓ h) ≠ 0 := by
  rw [kSelectionG_of_nonempty hℓ hA]
  exact (Classical.choice hA).central

/-- **The selection branch is taken under the hypotheses of `exists_selection_of_prints`**
(PROVED). -/
theorem exists_selection_kSelectionG (hℓ : 0 < ℓ) (hw : RootNumber (Ecurve ℓ) (-1))
    (hM : PrintsAnalytic.ModularNewform) (hH : PrintsAnalytic.HasseConvergence)
    (hBFH : Nonvanishing.BFHNonvanishing) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (h9 : EvenLowerBound (Ecurve ℓ) (C₀ ℓ hℓ)) (hT : ∀ p ∈ T ℓ h, p.Prime) :
    ∃ hA : Nonempty (Selection (C₀ ℓ hℓ) (oldSupport ℓ) (T ℓ h) h),
      kSelectionG C₀ T ℓ h = (Classical.choice hA).k ∧
        CompanionOldUnit (Classical.choice hA).old (kSelectionG C₀ T ℓ h) := by
  have hA := exists_selection_of_prints hℓ hw hM hH hBFH hWN hW hR (C₀ ℓ hℓ) h9 (oldSupport ℓ)
    (T ℓ h) oldSupport_prime hT h
  exact ⟨hA, kSelectionG_of_nonempty hℓ hA, companionOldUnit_kSelectionG hℓ hA⟩

end Branch

/-- **The supports of a selection lie in the fixed support of any choice taking its `k`**
(PROVED; the proof of `MsFinalGlue.finalSupport_subset_supportOfK`, for any `kSel`). -/
theorem finalSupport_subset_supportOfKG {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h : ℤ} {Tr : Finset ℕ}
    {C : CentralNormalization (Ecurve ℓ)} (hTa : Tr ⊆ avoidSet ℓ h)
    (A : Selection C (oldSupport ℓ) Tr h) (hkA : kSel ℓ h = A.k) :
    finalSupport ℓ (oldSupport ℓ) Tr h A.k ⊆ supportOfK kSel ℓ h := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact levelPrimes_subset_supportOfK _ ℓ h hp
    · exact exclusions_subset_supportOfK _ hTa hp
  · rw [← hkA] at hp
    exact Finset.mem_union_right _ hp

/-! ## The canonical data -/

/-- **The canonical data of the final theorem with the guarded normalizations**: `canonDataK`
over `pinLstarG D₀ C₀` at the selection-based `k`. -/
abbrev dataMG (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ) :
    ∀ ℓ : ℕ, ℤ → WData ℓ :=
  canonDataK (pinLstarG D₀ C₀) (kSelectionG C₀ T)

/-- **`hC` at `ℓ > 0`** (PROVED): every final datum over `dataMG` has the `L_*` of `C₀ ℓ hℓ`. -/
theorem dataMG_Lstar (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (h δ : ℤ) :
    (C₀ ℓ hℓ).Lstar = ((dataMG D₀ C₀ T ℓ h).withChoices h δ).Lstar :=
  (pinLstarG_Lstar D₀ C₀ hℓ h).symm

/-- `KSpec` of the guarded selection-based `k` (PROVED, BCDT from `Prints`, Hasse's bound
PROVED). -/
theorem kSpecMG (P : Prints) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ) : KSpec (kSelectionG C₀ T) :=
  kSelectionG_kSpec P.bcdt ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved C₀ T

end ZInQ.Contrib.OneProof.Ms6Final
