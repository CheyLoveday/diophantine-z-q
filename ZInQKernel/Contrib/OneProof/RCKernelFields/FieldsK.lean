import ZInQKernel.Contrib.OneProof.RCKernelFields.Fields

/-!
# Theorem 5.3: the kernel fields over an arbitrary choice of the final companion

`Fields.lean` builds `data`, `pre.stage_support` and `post.companion` of `RCLeaves` from one fixed
choice of the final companion, `kChoice`. This file does the same for any choice
`kSel : ℕ → ℤ → ℤ` satisfying `KSpec`, so that another leaf may fix `k` by its own selection.

* `KSpec kSel`: the two properties of `kChoice` that the fixed support and the companion leaf
  use. (1) `disjoint`: at every `ℓ` and `h`, the primes of `kSel ℓ h` avoid `avoidSet ℓ h`
  (used by `StageSupport.prepared_eq`). (2) `companion`: at every `ℓ > 0` and `h` for which some
  integer has the properties `IsCompanionFor ℓ h` (those of `Companion.exists_companion`:
  `k < 0`, squarefree, `k ≠ −1, −3`, `k ≡ 1 (mod 4)`, a unit square at every prime of `2N`, prime
  to `h`, `L(E_ℓ^{(k)}, 1) ≠ 0` and prime to `avoidSet ℓ h`), so does `kSel ℓ h` (used by
  `Companion.companionLeaf_of`; `L_*(k) ≠ 0` then follows from `LstarTarget`).
* `kChoice_kSpec`: `kChoice` satisfies `KSpec`.
* `canonDataK D₀ kSel`: the data of `canonData D₀` with `kfin := kSel ℓ h`, the support
  `avoidSet ℓ h ∪ primes(kSel ℓ h)` and the prepared filter
  `preparedSeparated (avoidSet ℓ h) (supportOfK kSel ℓ h)`. `canonDataK D₀ kChoice` is
  `canonData D₀` by `rfl`.
* `stageSupport_canonDataK`, `companionLeaf_canonDataK`, `companionLeaf_of_preLeavesK`: the two
  fields for every `kSel` with `KSpec kSel`.
* `rcLeavesKernelK` and `restrictedConverseGenuine_of_kernelFieldsK`: the constructor and the
  final theorem of `Fields.lean` over `canonDataK D₀ kSel`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Wiring.KernelFields

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53

/-! ## The specification of a choice of the final companion -/

/-- **The specification of a choice of the final companion.** `disjoint`: the primes of the
chosen `k` avoid the avoidance set, at every `ℓ` and `h`. `companion`: at `ℓ > 0`, whenever some
integer has the properties `IsCompanionFor ℓ h`, the chosen `k` has them. -/
structure KSpec (kSel : ℕ → ℤ → ℤ) : Prop where
  disjoint : ∀ (ℓ : ℕ) (h : ℤ), Disjoint (avoidSet ℓ h) (kSel ℓ h).natAbs.primeFactors
  companion : ∀ (ℓ : ℕ) (h : ℤ), 0 < ℓ → (∃ k, IsCompanionFor ℓ h k) →
    IsCompanionFor ℓ h (kSel ℓ h)

/-- `kChoice` satisfies the specification. -/
theorem kChoice_kSpec : KSpec kChoice where
  disjoint := avoidSet_disjoint_kChoice
  companion _ _ _ hex := kChoice_spec hex

/-- No integer has the companion properties at `h = 0` (it would be a negative unit, `−1`). -/
theorem hstar_ne_zero_of_isCompanionFor {ℓ : ℕ} {h k : ℤ} (hk : IsCompanionFor ℓ h k) :
    h ≠ 0 := by
  rintro rfl
  obtain ⟨hk0, -, h1, -, -, -, hcop, -, -⟩ := hk
  rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hcop) with rfl | rfl
  · omega
  · exact h1 rfl

/-! ## The data over a choice -/

/-- The fixed support over the choice `kSel`. -/
def supportOfK (kSel : ℕ → ℤ → ℤ) (ℓ : ℕ) (h : ℤ) : Finset ℕ :=
  avoidSet ℓ h ∪ (kSel ℓ h).natAbs.primeFactors

/-- **The data over the choice `kSel`**: the fixed support `supportOfK kSel ℓ h`, the final
companion `kSel ℓ h` and the prepared filter `preparedSeparated (avoidSet ℓ h)
(supportOfK kSel ℓ h)`; every other field is that of `D₀ ℓ h`. -/
def canonDataK (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) (ℓ : ℕ) (h : ℤ) : WData ℓ :=
  { D₀ ℓ h with
    S := supportOfK kSel ℓ h
    kfin := kSel ℓ h
    prepared := preparedSeparated (avoidSet ℓ h) (supportOfK kSel ℓ h) }

theorem canonDataK_S (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) (ℓ : ℕ) (h : ℤ) :
    (canonDataK D₀ kSel ℓ h).S = supportOfK kSel ℓ h := rfl

theorem canonDataK_kfin (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) (ℓ : ℕ) (h : ℤ) :
    (canonDataK D₀ kSel ℓ h).kfin = kSel ℓ h := rfl

theorem canonDataK_prepared (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) (ℓ : ℕ) (h : ℤ) :
    (canonDataK D₀ kSel ℓ h).prepared =
      preparedSeparated (avoidSet ℓ h) (supportOfK kSel ℓ h) := rfl

theorem canonDataK_Lstar (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) (ℓ : ℕ) (h : ℤ) :
    (canonDataK D₀ kSel ℓ h).Lstar = (D₀ ℓ h).Lstar := rfl

/-- At `kChoice` the data are those of `canonData`. -/
theorem canonDataK_kChoice (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) :
    canonDataK D₀ kChoice = canonData D₀ := rfl

theorem supportOfK_prime {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h : ℤ} :
    ∀ p ∈ supportOfK kSel ℓ h, p.Prime := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact avoidSet_prime p hp
  · exact Nat.prime_of_mem_primeFactors hp

theorem avoidSet_subset_supportOfK (kSel : ℕ → ℤ → ℤ) (ℓ : ℕ) (h : ℤ) :
    avoidSet ℓ h ⊆ supportOfK kSel ℓ h :=
  Finset.subset_union_left

/-! ## Field 2: the fixed support -/

/-- **`PreLeaves.stage_support` over a choice satisfying `KSpec`** (PROVED, at every `ℓ` and
`h`): the support `avoidSet ∪ primes(k)` consists of primes and contains `S₀` and the primes of
`h`; the intrinsic unit support is `avoidSet`, disjoint from the primes of `k` by
`KSpec.disjoint`. -/
theorem stageSupport_canonDataK (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) {kSel : ℕ → ℤ → ℤ}
    (hK : KSpec kSel) (ℓ : ℕ) (h : ℤ) :
    StageSupport ((canonDataK D₀ kSel ℓ h).withHstar h) where
  support_prime := supportOfK_prime
  support_base := (S0_subset_avoidSet ℓ h).trans (avoidSet_subset_supportOfK kSel ℓ h)
  support_hstar := (hstar_subset_avoidSet ℓ h).trans (avoidSet_subset_supportOfK kSel ℓ h)
  prepared_eq := ⟨avoidSet ℓ h, avoidSet_subset_supportOfK kSel ℓ h, S0_subset_avoidSet ℓ h,
    hstar_subset_avoidSet ℓ h, hK.disjoint ℓ h, rfl⟩

/-! ## Field 3: the final companion -/

/-- **`PostLeaves.companion` over a choice satisfying `KSpec`** (PROVED from
`Companion.companionLeaf_of`, `exists_isCompanionFor` and `KSpec.companion`), with `LstarTarget`
by `lstarTarget_of` from the odd instance, an explicit input. -/
theorem companionLeaf_canonDataK (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) {kSel : ℕ → ℤ → ℤ}
    (hK : KSpec kSel)
    (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hBCDT : ZInQ.Manuscript.PoleS12.BCDTThmA) (hRN : Nonvanishing.FromRC8.RootNumberExists)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hw : RootNumber (Ecurve ℓ) (-1)) {h : ℤ} (hG : IsGenusPartner ℓ h)
    (hodd : Nonempty (OddStagedInstance ((canonDataK D₀ kSel ℓ h).withHstar h))) (δ : ℤ) :
    CompanionLeaf ((canonDataK D₀ kSel ℓ h).withChoices h δ) := by
  obtain ⟨I⟩ := hodd
  have hL : LstarTarget ((canonDataK D₀ kSel ℓ h).withHstar h).toRCData :=
    lstarTarget_of hℓ hRN (lstarNormalized_of_instance I.toOddInstance.toGenusOddInstance)
  obtain ⟨hk0, hksq, h1, h3, hk4, h2N, hcop, hL0, -⟩ :=
    hK.companion ℓ h hℓ (exists_isCompanionFor hHL hTS hBCDT hℓ hw hG.1.ne)
  exact Companion.companionLeaf_of _ hL ⟨hk0, hksq, h1, h3, hk4, h2N, hcop, hL0⟩
    (fun p hp hpd => Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hpd, Int.natAbs_ne_zero.mpr hk0.ne⟩))

/-- **`PreLeaves → CompanionLeaf` over a choice satisfying `KSpec`** (PROVED): the root number
`−1` from `rootNumberNode_proof`, BCDT from `Prints`, and the odd instance of the given
`PreLeaves`. -/
theorem companionLeaf_of_preLeavesK (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) {kSel : ℕ → ℤ → ℤ}
    (hK : KSpec kSel) (P : Prints)
    (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hRN : Nonvanishing.FromRC8.RootNumberExists) {ℓ : ℕ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ} (hG : IsGenusPartner ℓ h)
    (hp : PreLeaves ((canonDataK D₀ kSel ℓ h).withHstar h)) (δ : ℤ) :
    CompanionLeaf ((canonDataK D₀ kSel ℓ h).withChoices h δ) :=
  companionLeaf_canonDataK D₀ hK hHL hTS P.bcdt hRN hadm.1 (rootNumberNode_proof P ℓ hadm hSel)
    hG hp.odd_staged δ

/-! ## The constructor over a choice -/

/-- **`RCLeaves` over a choice satisfying `KSpec`**: `data` is `canonDataK D₀ kSel`,
`stage_support` is `stageSupport_canonDataK`, `companion` is `companionLeaf_canonDataK` (with
Hoffstein–Luo, the twist sign and the root numbers obtained as in `rcLeavesKernel`). Every other
field is passed through. -/
def rcLeavesKernelK (P : Prints) (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) (hK : KSpec kSel)
    (pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      PreRest ((canonDataK D₀ kSel ℓ h).withHstar h))
    (post : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      ∀ δ : ℤ, IsLeast (canonDataK D₀ kSel ℓ h).depthSet δ →
        PostRest ((canonDataK D₀ kSel ℓ h).withChoices h δ)) : RCLeaves where
  hlPrint := hlPrint
  shimuraEmbeddings := shim
  carayolEulerFactors := car
  faltingsRigidity := fal
  data := canonDataK D₀ kSel
  pre ℓ hadm hSel h hG :=
    let R := pre ℓ hadm hSel h hG
    { stage_support := stageSupport_canonDataK D₀ hK ℓ h
      aux_factor := R.aux_factor
      even_upper := R.even_upper
      odd_staged := R.odd_staged
      eq35 := R.eq35 }
  post ℓ hadm hSel h hG δ hδ :=
    let R := post ℓ hadm hSel h hG δ hδ
    { companion :=
        companionLeaf_canonDataK D₀ hK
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

/-- The constructor's data field is the data over the choice. -/
theorem rcLeavesKernelK_data (P : Prints) (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) (hK : KSpec kSel) (pre) (post) :
    (rcLeavesKernelK P hlPrint shim car fal D₀ kSel hK pre post).data = canonDataK D₀ kSel :=
  rfl

/-- At `kChoice` the constructor is `rcLeavesKernel`. -/
theorem rcLeavesKernelK_kChoice (P : Prints) (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      PreRest ((canonData D₀ ℓ h).withHstar h))
    (post : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      ∀ δ : ℤ, IsLeast (canonData D₀ ℓ h).depthSet δ →
        PostRest ((canonData D₀ ℓ h).withChoices h δ)) :
    rcLeavesKernelK P hlPrint shim car fal D₀ kChoice kChoice_kSpec pre post =
      rcLeavesKernel P hlPrint shim car fal D₀ pre post :=
  rfl

/-- **Theorem 5.3 from `Prints` and the remaining inputs, over a choice satisfying `KSpec`**
(PROVED): `restrictedConverseGenuine_of_leaves` at `rcLeavesKernelK`. -/
theorem restrictedConverseGenuine_of_kernelFieldsK (P : Prints)
    (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) (hK : KSpec kSel)
    (pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      PreRest ((canonDataK D₀ kSel ℓ h).withHstar h))
    (post : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      ∀ δ : ℤ, IsLeast (canonDataK D₀ kSel ℓ h).depthSet δ →
        PostRest ((canonDataK D₀ kSel ℓ h).withChoices h δ)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leaves P
    (rcLeavesKernelK P hlPrint shim car fal D₀ kSel hK pre post)

end ZInQ.Manuscript.RC.Wiring.KernelFields
