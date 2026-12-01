import ZInQKernel.Contrib.OneProof.RCKernelFields.FieldsK
import ZInQKernel.Contrib.OneProof.RC.CompanionUnit.Provider
import ZInQKernel.Contrib.OneProof.RC.KSplitOldUnit.Transport

/-!
# Theorem 5.3: the final companion chosen by the separate negative source

The address leaf reads the final companion through `CompanionOldUnit` (the transported lower
bound `transported_lower_of_companion_old_unit`), so `k` must be the one chosen by
`CompanionUnit.Selection C₀ Sold T h` with `Sold = S₀ ∪ primes(N)`. This file defines that
choice and shows that it satisfies `KSpec`, so that `canonDataK` and the constructors over it
apply.

* `kSelection C₀ T ℓ h`: the `k` of a (classically chosen) `Selection (C₀ ℓ) (oldSupport ℓ)
  (T ℓ h) h` if one exists, else `kChoice ℓ h`.
* `kSelection_kSpec` (PROVED from BCDT and Hasse's bound): `KSpec (kSelection C₀ T)`. In the
  selection branch the properties come from `Selection.filter` (`NegativeFilter`: `k < 0`,
  squarefree, unit squares at the primes of `2N`, prime to `Sold ∪ T ∪ primes(h) ⊇ avoidSet`),
  `Selection.modEight` (`k ≡ 1 mod 8`, so `k ≡ 1 mod 4` and `k ≠ −1, −3`) and `Selection.central`
  (`L_*(k) ≠ 0`, hence `L(E_ℓ^{(k)}, 1) ≠ 0` by `lstar_ne_zero_iff_of_bcdt`); otherwise from
  `kChoice_kSpec`.
* `companionOldUnit_kSelection` (PROVED): in the selection branch, `CompanionOldUnit O
  (kSelection C₀ T ℓ h)` for the old source `O` of the chosen selection.
* `transported_lower_canonDataK` (PROVED): for `T ℓ h ⊆ avoidSet ℓ h`, the supports of the
  selection lie in `supportOfK`, so the transported lower bound holds for the data
  `canonDataK D₀ (kSelection C₀ T)` in the selection branch.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Wiring.KernelFields

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even EvenReading KSplitSeed KSplitOldUnit CompanionUnit

/-- The old support of the selection: `S₀ ∪ primes(N)`. -/
def oldSupport (ℓ : ℕ) : Finset ℕ :=
  S0 ℓ ∪ (CST.newformLevel (Ecurve ℓ)).primeFactors

theorem oldSupport_prime {ℓ : ℕ} : ∀ p ∈ oldSupport ℓ, p.Prime := by
  intro p hp
  simp only [oldSupport, S0, Finset.mem_union, Finset.mem_insert] at hp
  rcases hp with (rfl | rfl | hp) | hp
  · exact Nat.prime_two
  · exact Nat.prime_three
  all_goals exact Nat.prime_of_mem_primeFactors hp

/-- The avoidance set lies in the exclusions of the selection. -/
theorem avoidSet_subset_exclusions (ℓ : ℕ) (T : Finset ℕ) (h : ℤ) :
    avoidSet ℓ h ⊆ exclusions (oldSupport ℓ) T h := by
  intro p hp
  simp only [avoidSet, exclusions, oldSupport, Finset.mem_union] at hp ⊢
  tauto

open Classical in
/-- **The final companion chosen by the separate negative source**: the `k` of a chosen
`Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h` if one exists, else `kChoice ℓ h`. -/
def kSelection (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (ℓ : ℕ) (h : ℤ) : ℤ :=
  if hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h) then (Classical.choice hA).k
  else kChoice ℓ h

/-- **A selected `k` has the companion properties** (PROVED from `NegativeFilter`, `modEight`
and `central`, with `L_*(k) ≠ 0 ↔ L(E_ℓ^{(k)}, 1) ≠ 0` from BCDT and Hasse's bound). -/
theorem isCompanionFor_of_selection (hB : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hH : PrintsAnalytic.HasseConvergence) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {C : CentralNormalization (Ecurve ℓ)} {T : Finset ℕ} {h : ℤ} (h0 : h ≠ 0)
    (A : Selection C (oldSupport ℓ) T h) : IsCompanionFor ℓ h A.k := by
  let : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hℓ
  have h8 := A.modEight
  obtain ⟨hk0, hsf, hsq, hav⟩ := A.filter
  refine ⟨hk0, hsf, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro p hp hd
    exact hsq p (Nat.mem_primeFactors.mpr ⟨hp, hd, mul_ne_zero two_ne_zero A.level_pos.ne'⟩)
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd]
    refine Nat.coprime_of_dvd fun p hp hpk hph => ?_
    exact hav p (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp, hph, Int.natAbs_ne_zero.mpr h0⟩)) (Int.natCast_dvd.mpr hpk)
  · exact (GlueSweep.Even.lstar_ne_zero_iff_of_bcdt hB hH C hk0.ne).mp A.central
  · exact fun p hp => hav p (avoidSet_subset_exclusions ℓ T h hp)

/-- **`kSelection` satisfies `KSpec`** (PROVED from BCDT and Hasse's bound). -/
theorem kSelection_kSpec (hB : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hH : PrintsAnalytic.HasseConvergence) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) : KSpec (kSelection C₀ T) where
  disjoint ℓ h := by
    unfold kSelection
    split
    · rename_i hA
      rw [Finset.disjoint_left]
      intro p hp hpk
      exact (Classical.choice hA).filter.2.2.2 p (avoidSet_subset_exclusions ℓ (T ℓ h) h hp)
        (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hpk))
    · exact avoidSet_disjoint_kChoice ℓ h
  companion ℓ h hℓ hex := by
    unfold kSelection
    split
    · exact isCompanionFor_of_selection hB hH hℓ
        (hstar_ne_zero_of_isCompanionFor hex.choose_spec) _
    · exact kChoice_spec hex

/-! ## The selection branch -/

section Branch

variable {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ}
  {h : ℤ}

/-- In the selection branch, `kSelection` is the `k` of the chosen selection. -/
theorem kSelection_of_nonempty (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h)) :
    kSelection C₀ T ℓ h = (Classical.choice hA).k := by
  unfold kSelection
  simp only [hA, ↓reduceDIte]

/-- In the other branch, `kSelection` is `kChoice`. -/
theorem kSelection_of_isEmpty (hA : ¬ Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h)) :
    kSelection C₀ T ℓ h = kChoice ℓ h := by
  unfold kSelection
  simp only [hA, ↓reduceDIte]

/-- **The old unit at the chosen `k`** (PROVED): in the selection branch, `CompanionOldUnit O
(kSelection C₀ T ℓ h)` for the old source `O` of the chosen selection. -/
theorem companionOldUnit_kSelection
    (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h)) :
    CompanionOldUnit (Classical.choice hA).old (kSelection C₀ T ℓ h) := by
  rw [kSelection_of_nonempty hA]
  exact (Classical.choice hA).oldUnit

/-- In the selection branch, `L_*(k) ≠ 0` for the chosen normalization. -/
theorem central_kSelection (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h)) :
    (C₀ ℓ).Lstar (kSelection C₀ T ℓ h) ≠ 0 := by
  rw [kSelection_of_nonempty hA]
  exact (Classical.choice hA).central

/-- **The selection branch is taken under the hypotheses of `exists_selection_of_prints`**
(PROVED): the chosen `k` is the `k` of a selection, with its old unit. -/
theorem exists_selection_kSelection (hℓ : 0 < ℓ) (hw : RootNumber (Ecurve ℓ) (-1))
    (hM : PrintsAnalytic.ModularNewform) (hH : PrintsAnalytic.HasseConvergence)
    (hBFH : Nonvanishing.BFHNonvanishing) (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (h9 : EvenLowerBound (Ecurve ℓ) (C₀ ℓ)) (hT : ∀ p ∈ T ℓ h, p.Prime) :
    ∃ hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h),
      kSelection C₀ T ℓ h = (Classical.choice hA).k ∧
        CompanionOldUnit (Classical.choice hA).old (kSelection C₀ T ℓ h) := by
  have hA := exists_selection_of_prints hℓ hw hM hH hBFH hWN hW hR (C₀ ℓ) h9 (oldSupport ℓ)
    (T ℓ h) oldSupport_prime hT h
  exact ⟨hA, kSelection_of_nonempty hA, companionOldUnit_kSelection hA⟩

end Branch

/-! ## The supports of the selection lie in the fixed support -/

/-- The level primes `primes(2N)` lie in the fixed support. -/
theorem levelPrimes_subset_supportOfK (kSel : ℕ → ℤ → ℤ) (ℓ : ℕ) (h : ℤ) :
    levelPrimes ℓ ⊆ supportOfK kSel ℓ h := by
  intro p hp
  obtain ⟨hpp, hd, hne⟩ := Nat.mem_primeFactors.mp hp
  apply avoidSet_subset_supportOfK
  rcases (Nat.Prime.dvd_mul hpp).mp hd with h2 | hN
  · rw [(Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2]
    exact S0_subset_avoidSet ℓ h (by simp [S0])
  · exact Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hpp, hN, right_ne_zero_of_mul hne⟩)

/-- For `T ⊆ avoidSet`, the exclusions of the selection lie in the fixed support. -/
theorem exclusions_subset_supportOfK (kSel : ℕ → ℤ → ℤ) {ℓ : ℕ} {h : ℤ} {T : Finset ℕ}
    (hT : T ⊆ avoidSet ℓ h) : exclusions (oldSupport ℓ) T h ⊆ supportOfK kSel ℓ h := by
  intro p hp
  apply avoidSet_subset_supportOfK
  simp only [exclusions, oldSupport, Finset.mem_union] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · exact S0_subset_avoidSet ℓ h hp
  · exact Finset.mem_union_right _ hp
  · exact hT hp
  · exact hstar_subset_avoidSet ℓ h hp

/-- **The transported lower bound for the data over `kSelection`** (PROVED): in the selection
branch, with `T ℓ h ⊆ avoidSet ℓ h`, `transported_lower_of_companion_old_unit` applies to the
data `canonDataK D₀ (kSelection C₀ T) ℓ h`, its support and the old source of the chosen
selection. -/
theorem transported_lower_canonDataK (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}
    (hT : T ℓ h ⊆ avoidSet ℓ h)
    (hA : Nonempty (Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h))
    {hk : (canonDataK D₀ (kSelection C₀ T) ℓ h).kfin < 0}
    (G : GenuineEvenSource (C₀ ℓ) hk (supportOfK (kSelection C₀ T) ℓ h)) :
    ∀ n, S0Filter (supportOfK (kSelection C₀ T) ℓ h) 1 n → G.r n ≠ 0 →
      (omegaN n : ℤ) ≤ padicValRat 2 (G.r n) :=
  transported_lower_of_companion_old_unit (Classical.choice hA).old G
    (levelPrimes_subset_supportOfK _ ℓ h) (exclusions_subset_supportOfK _ hT)
    Finset.subset_union_right (companionOldUnit_kSelection hA)

end ZInQ.Manuscript.RC.Wiring.KernelFields
