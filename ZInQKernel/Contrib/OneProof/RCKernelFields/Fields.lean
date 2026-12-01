import ZInQKernel.Contrib.CloudB3RC53.Companion.Leaf

/-!
# Theorem 5.3: three fields of `RCLeaves` constructed with no printed source

`RCLeaves` (`RC/Wiring/Leaves.lean`) asks for the interface data `data : ∀ ℓ, ℤ → WData ℓ`,
and, inside `PreLeaves`/`PostLeaves`, for the fixed support `stage_support : StageSupport W` and
the final companion `companion : CompanionLeaf W`. This file fills these three fields.

* `canonData D₀`: the canonical data choice over arbitrary base data `D₀`. At `(ℓ, h)` the final
  companion `k` is chosen (classically) among the integers with every property of
  `Companion.exists_companion` at the avoidance set `S₀ ∪ primes(h) ∪ primes(N)` (`avoidSet`), the
  fixed support is `S = avoidSet ∪ primes(k)` (`supportOf`), and the prepared filter is
  `preparedSeparated (avoidSet) S`. Every other field of the data is that of `D₀ ℓ h`. If no such
  `k` exists the choice is `k = 1` (this branch never occurs at an admissible `ℓ` with root number
  `−1` and `h ≠ 0`, by `exists_isCompanionFor`).
* `stageSupport_canonData` (PROVED, no hypothesis): `StageSupport` for the canonical data at every
  `ℓ` and `h`, by definition of the choice.
* `companionLeaf_canonData` and `companionLeaf_of_preLeaves` (PROVED): `CompanionLeaf` for the
  canonical data, from `Companion.companionLeaf_of`, `exists_companion` (Hoffstein–Luo, BFH's twist
  sign, BCDT and `w(E_ℓ) = −1`) and `LstarTarget`, obtained by `lstarTarget_of` from the odd
  instance `odd_staged`, kept an explicit input.
* `rcLeavesKernel`: an `RCLeaves` whose `data`, `pre.stage_support` and `post.companion` are these,
  every other field passed through (`PreRest`, `PostRest`, and the four print fields), given
  `Prints` (for BCDT and modularity, which give Hoffstein–Luo, the twist sign and the root number
  through the same public theorems that `RCLeaves.hl`, `RCLeaves.twistSign` and
  `RCLeaves.rootNumberExists` use).

The level of `E_ℓ` is positive by BCDT (`ModularWeil.exists_form_at_newformLevel`), so the level
primes form a finite set containing every prime of the level, as `exists_companion` requires.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Wiring.KernelFields

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53

/-! ## The canonical data choice -/

/-- The avoidance set of the final companion: `S₀ ∪ primes(h) ∪ primes(N)`, `N` the level of
`E_ℓ`. -/
def avoidSet (ℓ : ℕ) (h : ℤ) : Finset ℕ :=
  S0 ℓ ∪ h.natAbs.primeFactors ∪ (CST.newformLevel (Ecurve ℓ)).primeFactors

/-- `k` has every property produced by `Companion.exists_companion` at the avoidance set
`avoidSet ℓ h` and at `h_* = h`. -/
def IsCompanionFor (ℓ : ℕ) (h k : ℤ) : Prop :=
  k < 0 ∧ Squarefree k ∧ k ≠ -1 ∧ k ≠ -3 ∧ k % 4 = 1 ∧
    (∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → UnitSquareAt p k) ∧
    IsCoprime k h ∧ AnalyticRank (Etw ℓ k) 0 ∧ (∀ p ∈ avoidSet ℓ h, ¬ (p : ℤ) ∣ k)

open Classical in
/-- The chosen final companion: a `k` with `IsCompanionFor ℓ h k` if one exists, else `1`. -/
def kChoice (ℓ : ℕ) (h : ℤ) : ℤ :=
  if hk : ∃ k, IsCompanionFor ℓ h k then hk.choose else 1

/-- The fixed support: the avoidance set enlarged by the primes of the chosen `k`. -/
def supportOf (ℓ : ℕ) (h : ℤ) : Finset ℕ :=
  avoidSet ℓ h ∪ (kChoice ℓ h).natAbs.primeFactors

/-- **The canonical data choice** over base data `D₀`: the fixed support `supportOf ℓ h`, the
final companion `kChoice ℓ h` and the prepared filter `preparedSeparated (avoidSet ℓ h)
(supportOf ℓ h)`; every other field is that of `D₀ ℓ h`. -/
def canonData (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (ℓ : ℕ) (h : ℤ) : WData ℓ :=
  { D₀ ℓ h with
    S := supportOf ℓ h
    kfin := kChoice ℓ h
    prepared := preparedSeparated (avoidSet ℓ h) (supportOf ℓ h) }

theorem canonData_S (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (ℓ : ℕ) (h : ℤ) :
    (canonData D₀ ℓ h).S = supportOf ℓ h := rfl

theorem canonData_kfin (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (ℓ : ℕ) (h : ℤ) :
    (canonData D₀ ℓ h).kfin = kChoice ℓ h := rfl

theorem canonData_prepared (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (ℓ : ℕ) (h : ℤ) :
    (canonData D₀ ℓ h).prepared = preparedSeparated (avoidSet ℓ h) (supportOf ℓ h) := rfl

/-! ## Elementary facts about the choice -/

theorem avoidSet_prime {ℓ : ℕ} {h : ℤ} : ∀ p ∈ avoidSet ℓ h, p.Prime := by
  intro p hp
  simp only [avoidSet, S0, Finset.mem_union, Finset.mem_insert] at hp
  rcases hp with ((rfl | rfl | hp) | hp) | hp
  · exact Nat.prime_two
  · exact Nat.prime_three
  all_goals exact Nat.prime_of_mem_primeFactors hp

theorem supportOf_prime {ℓ : ℕ} {h : ℤ} : ∀ p ∈ supportOf ℓ h, p.Prime := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact avoidSet_prime p hp
  · exact Nat.prime_of_mem_primeFactors hp

theorem S0_subset_avoidSet (ℓ : ℕ) (h : ℤ) : S0 ℓ ⊆ avoidSet ℓ h := fun _ hp =>
  Finset.mem_union_left _ (Finset.mem_union_left _ hp)

theorem hstar_subset_avoidSet (ℓ : ℕ) (h : ℤ) : h.natAbs.primeFactors ⊆ avoidSet ℓ h := fun _ hp =>
  Finset.mem_union_left _ (Finset.mem_union_right _ hp)

theorem avoidSet_subset_supportOf (ℓ : ℕ) (h : ℤ) : avoidSet ℓ h ⊆ supportOf ℓ h :=
  Finset.subset_union_left

/-- The avoidance set is disjoint from the primes of the chosen `k` (in both branches). -/
theorem avoidSet_disjoint_kChoice (ℓ : ℕ) (h : ℤ) :
    Disjoint (avoidSet ℓ h) (kChoice ℓ h).natAbs.primeFactors := by
  unfold kChoice
  split
  · rename_i hk
    have hs := hk.choose_spec
    rw [Finset.disjoint_left]
    intro p hp hpk
    exact hs.2.2.2.2.2.2.2.2 p hp (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hpk))
  · simp

/-- The chosen `k` has the companion properties whenever some integer has them. -/
theorem kChoice_spec {ℓ : ℕ} {h : ℤ} (hex : ∃ k, IsCompanionFor ℓ h k) :
    IsCompanionFor ℓ h (kChoice ℓ h) := by
  unfold kChoice
  split
  · rename_i hk
    exact hk.choose_spec
  · exact absurd hex ‹_›

/-- The level of `E_ℓ` is positive (BCDT; `ℓ > 0`). -/
theorem newformLevel_pos (hBCDT : ZInQ.Manuscript.PoleS12.BCDTThmA) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    0 < CST.newformLevel (Ecurve ℓ) :=
  (ModularWeil.exists_form_at_newformLevel _
    (hBCDT _ (Nonvanishing.curve_nat_isElliptic hℓ))).1

/-- **A companion at the avoidance set exists** (PROVED from `Companion.exists_companion`). -/
theorem exists_isCompanionFor (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hBCDT : ZInQ.Manuscript.PoleS12.BCDTThmA) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1)) {h : ℤ} (h0 : h ≠ 0) :
    ∃ k, IsCompanionFor ℓ h k := by
  have hN := newformLevel_pos hBCDT hℓ
  exact Companion.exists_companion hHL hTS hBCDT hℓ hw avoidSet_prime
    (S0_subset_avoidSet ℓ h (by simp [S0])) (S0_subset_avoidSet ℓ h (by simp [S0]))
    (fun p hp hpd => S0_subset_avoidSet ℓ h
      (by simp only [S0, Finset.mem_insert]; exact Or.inr (Or.inr
        (Nat.mem_primeFactors.mpr ⟨hp, hpd, hℓ.ne'⟩))))
    (fun p hp hpd => Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpd, hN.ne'⟩))
    h0

/-! ## Field 2: the fixed support, by definition -/

/-- **`PreLeaves.stage_support` for the canonical data** (PROVED, at every `ℓ` and `h`, with no
hypothesis): the support `avoidSet ∪ primes(k)` consists of primes and contains `S₀` and the
primes of `h`; the intrinsic unit support is `avoidSet`, disjoint from the primes of `k`. -/
theorem stageSupport_canonData (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (ℓ : ℕ) (h : ℤ) :
    StageSupport ((canonData D₀ ℓ h).withHstar h) where
  support_prime := supportOf_prime
  support_base := (S0_subset_avoidSet ℓ h).trans (avoidSet_subset_supportOf ℓ h)
  support_hstar := (hstar_subset_avoidSet ℓ h).trans (avoidSet_subset_supportOf ℓ h)
  prepared_eq := ⟨avoidSet ℓ h, avoidSet_subset_supportOf ℓ h, S0_subset_avoidSet ℓ h,
    hstar_subset_avoidSet ℓ h, avoidSet_disjoint_kChoice ℓ h, rfl⟩

/-! ## Field 3: the final companion -/

/-- **`PostLeaves.companion` for the canonical data** (PROVED from `Companion.companionLeaf_of`
and `exists_companion`), with `LstarTarget` by `lstarTarget_of` from the odd instance, an explicit
input. -/
theorem companionLeaf_canonData (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hBCDT : ZInQ.Manuscript.PoleS12.BCDTThmA) (hRN : Nonvanishing.FromRC8.RootNumberExists)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hw : RootNumber (Ecurve ℓ) (-1)) {h : ℤ} (hG : IsGenusPartner ℓ h)
    (hodd : Nonempty (OddStagedInstance ((canonData D₀ ℓ h).withHstar h))) (δ : ℤ) :
    CompanionLeaf ((canonData D₀ ℓ h).withChoices h δ) := by
  obtain ⟨I⟩ := hodd
  have hL : LstarTarget ((canonData D₀ ℓ h).withHstar h).toRCData :=
    lstarTarget_of hℓ hRN (lstarNormalized_of_instance I.toOddInstance.toGenusOddInstance)
  obtain ⟨hk0, hksq, h1, h3, hk4, h2N, hcop, hL0, -⟩ :=
    kChoice_spec (exists_isCompanionFor hHL hTS hBCDT hℓ hw hG.1.ne)
  exact Companion.companionLeaf_of _ hL ⟨hk0, hksq, h1, h3, hk4, h2N, hcop, hL0⟩
    (fun p hp hpd => Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hpd, Int.natAbs_ne_zero.mpr hk0.ne⟩))

/-- **`PreLeaves → CompanionLeaf` for the canonical data** (PROVED): the root number `−1` from
`rootNumberNode_proof`, BCDT from `Prints`, and the odd instance of the given `PreLeaves`. -/
theorem companionLeaf_of_preLeaves (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (P : Prints)
    (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hRN : Nonvanishing.FromRC8.RootNumberExists) {ℓ : ℕ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ} (hG : IsGenusPartner ℓ h)
    (hp : PreLeaves ((canonData D₀ ℓ h).withHstar h)) (δ : ℤ) :
    CompanionLeaf ((canonData D₀ ℓ h).withChoices h δ) :=
  companionLeaf_canonData D₀ hHL hTS P.bcdt hRN hadm.1 (rootNumberNode_proof P ℓ hadm hSel) hG
    hp.odd_staged δ

/-! ## The constructor -/

/-- The fields of `PreLeaves` other than `stage_support`, passed through. -/
structure PreRest {ℓ : ℕ} (W : WData ℓ) : Prop where
  aux_factor : AuxFactorInputs W
  even_upper : EvenUpperRC11Inputs W
  odd_staged : Nonempty (OddStagedInstance W)
  eq35 : Eq35InputsGenuineABoundedR W

/-- The fields of `PostLeaves` other than `companion`, passed through. -/
structure PostRest {ℓ : ℕ} (W : WData ℓ) : Prop where
  address : ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf W
  calibration : CalibrationInputsH W.toRCData
  common_coordinate : CommonCoordinateInputsNF W.toRCData
  prim_regular : PrimRegularityInputsHPK W.toRCData
  clearing_model : ClearingInputsG3Q2 W.toRCData
  base_zero : BaseZeroLeafInputsText W.toRCData

/-- Modularity in newform form from `Prints` and the three print fields (the same term as
`RCLeaves.modularNewform`). -/
theorem modularNewform_of_fields (P : Prints)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ) :
    PrintsAnalytic.ModularNewform :=
  PrintsAnalytic.modularNewform_of_printed P.bcdt
    (ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973ConjugateEigenforms.of_embedded shim)
    ZInQ.Contrib.RC53Assist.NewformGlueG0.li1975StrongMultiplicityOneWeightTwo_proved car fal

/-- **`RCLeaves` with `data`, `pre.stage_support` and `post.companion` constructed**: `data` is
`canonData D₀`, `stage_support` is `stageSupport_canonData`, `companion` is
`companionLeaf_canonData` (Hoffstein–Luo, the twist sign and the root numbers obtained from the
print fields and `Prints` as in `RCLeaves.hl`, `RCLeaves.twistSign`, `RCLeaves.rootNumberExists`;
the odd instance from `PreRest.odd_staged`). Every other field is passed through. -/
def rcLeavesKernel (P : Prints) (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      PreRest ((canonData D₀ ℓ h).withHstar h))
    (post : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      ∀ δ : ℤ, IsLeast (canonData D₀ ℓ h).depthSet δ →
        PostRest ((canonData D₀ ℓ h).withChoices h δ)) : RCLeaves where
  hlPrint := hlPrint
  shimuraEmbeddings := shim
  carayolEulerFactors := car
  faltingsRigidity := fal
  data := canonData D₀
  pre ℓ hadm hSel h hG :=
    let R := pre ℓ hadm hSel h hG
    { stage_support := stageSupport_canonData D₀ ℓ h
      aux_factor := R.aux_factor
      even_upper := R.even_upper
      odd_staged := R.odd_staged
      eq35 := R.eq35 }
  post ℓ hadm hSel h hG δ hδ :=
    let R := post ℓ hadm hSel h hG δ hδ
    { companion :=
        companionLeaf_canonData D₀
          (Nonvanishing.FromRC8.hoffsteinLuo_of_curve
            (TwistDictionary.hoffsteinLuoCurve_of_print hlPrint
              (modularNewform_of_fields P shim car fal)
              ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved))
          (Nonvanishing.FromRC8.bfhTwistSign_of_curve
            (TwistDictionary.twistedRootNumberCurve_of_print
              PrintsAnalytic.twistedFunctionalEquation_proved
              (modularNewform_of_fields P shim car fal)
              ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
            (GlueSweep.Ana.levelSupport_of_modularNewform
              (modularNewform_of_fields P shim car fal)))
          P.bcdt
          (fun _ hA => PrintsAnalytic.exists_rootNumber (modularNewform_of_fields P shim car fal)
            ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA)
          hadm.1 (rootNumberNode_proof P ℓ hadm hSel) hG (pre ℓ hadm hSel h hG).odd_staged δ
      address := R.address
      calibration := R.calibration
      common_coordinate := R.common_coordinate
      prim_regular := R.prim_regular
      clearing_model := R.clearing_model
      base_zero := R.base_zero }

/-- The constructor's data field is the canonical choice. -/
theorem rcLeavesKernel_data (P : Prints) (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (pre) (post) :
    (rcLeavesKernel P hlPrint shim car fal D₀ pre post).data = canonData D₀ := rfl

/-- **Theorem 5.3 from `Prints` and the remaining inputs** (PROVED):
`restrictedConverseGenuine_of_leaves` at `rcLeavesKernel`. -/
theorem restrictedConverseGenuine_of_kernelFields (P : Prints)
    (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      PreRest ((canonData D₀ ℓ h).withHstar h))
    (post : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      ∀ δ : ℤ, IsLeast (canonData D₀ ℓ h).depthSet δ →
        PostRest ((canonData D₀ ℓ h).withChoices h δ)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leaves P (rcLeavesKernel P hlPrint shim car fal D₀ pre post)

end ZInQ.Manuscript.RC.Wiring.KernelFields
