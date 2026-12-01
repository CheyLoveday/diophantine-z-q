import ZInQKernel.Contrib.OneProof.MsRetarget.FinalGS
import ZInQKernel.Contrib.OneProof.MsSourceTable.Joint

/-!
# Group C: the pre leaves and the top-level even bound

Manuscript `diophantine_zq.tex`: Theorem 5.3 (tex 2403–2446), with (3.5) (tex 2441–2446,
4909–5202, 3895–3986), the auxiliary factor and the partitionable even upper estimate
(Definition 7.8, Lemma 7.11, Proposition 7.13, tex 2176–2341; Proposition G.2,
tex 10056–10149), and (E.9) from (3.2).

Adapters for the inputs of `restrictedConverseGenuine_of_leavesMSGS` of group C:

* `pre2_supportSpec` (PROVED): the support condition of the canonical pre datum, from the
  stage support of `canonDataK`;
* `pre2Gap_partition W hS` (the isolated bridge): the partition predicate of `W` is the
  contraction certificate of the source table on its own support. The canonical data copy the
  partition predicate of the free base data `D₀ ℓ h`, so this is a condition on `D₀`;
  `pre2Base D₀ C₀ T` installs it, and `pre2Gap_partition_base` proves it there;
* `pre2_auxEven_of_sourceJoint` (PROVED): `SourceJoint W hS` and the bridge give
  `AuxFactorInputs W` and `EvenUpperRC11Inputs W`;
* `pre2_aux_factor`, `pre2_even_upper` (PROVED from the inputs `Pre2AuxEvenInputs`): the fields at
  the binders of `RCLeavesMSGS.pre`, through `sourceJoint_of_prints`;
* `Pre2Eq35Inputs W`, `pre2_eq35` (PROVED from the inputs): the stagewise (3.5) leaf, with (4.6)
  from the calibration models at the package (`eq46_of_calibrationModelRI`) and `E_ℓ` elliptic
  from admissibility;
* `pre2_pre` (PROVED from the inputs): the whole `PreRestMS` field;
* `pre2_h9`, `pre2_h9_of_inputs`, `pre2_h9_kato` (PROVED from the inputs): the top-level
  hypothesis `h9` from (3.2) at the fixed level `N₀ ℓ`, or from Kato's leaf and the Appendix E
  construction; `Pre2AuxEvenCore.toInputsBase`: over `pre2Base` the bridge is discharged.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes EvenPlace
open ZInQ.Manuscript.RC.EvenAuxFaithful ZInQ.Manuscript.RC.AppFRealization
open ZInQ.Manuscript.RC.MsSourceTable
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)

/-! ## Admissibility -/

/-- `E_ℓ` is elliptic at an admissible `ℓ`. Kind: PROVED. -/
theorem pre2_isElliptic {ℓ : ℕ} (hadm : Adm ℓ) : (Ecurve ℓ).IsElliptic :=
  PoleRC.curve_isElliptic (by exact_mod_cast hadm.1.ne')

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ}

/-! ## The support condition of the canonical pre datum -/

/-- Every element of the canonical support is prime. Kind: PROVED. -/
theorem pre2_prime_of_mem_supportOfK {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h : ℤ} {p : ℕ}
    (hp : p ∈ supportOfK kSel ℓ h) : p.Prime := by
  simp only [supportOfK, avoidSet, S0, Finset.mem_union, Finset.mem_insert,
    Nat.mem_primeFactors] at hp
  rcases hp with (((rfl | rfl | hp) | hp) | hp) | hp
  · exact Nat.prime_two
  · exact Nat.prime_three
  all_goals exact hp.1

/-- **The support condition `SupportSpec` of the canonical pre datum** (its support is
`avoidSet ℓ h ∪ primes(k)`, which contains `2`, `3` and the primes of `ℓ`). Kind: PROVED. -/
theorem pre2_supportSpec (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (h : ℤ) : SupportSpec ((dataM D₀ C₀ T ℓ h).withHstar h) := by
  have hS0 : S0 ℓ ⊆ ((dataM D₀ C₀ T ℓ h).withHstar h).S := by
    intro p hp
    change p ∈ supportOfK (kSelection C₀ T) ℓ h
    simp only [supportOfK, avoidSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hp))
  refine ⟨fun p hp => pre2_prime_of_mem_supportOfK hp, hS0 (by simp [S0]),
    hS0 (by simp [S0]), fun p hp hd => hS0 ?_⟩
  simp [S0, Nat.mem_primeFactors, hp, hd, hℓ.ne']

/-! ## The partition predicate: the isolated bridge -/

/-- **The isolated bridge for the auxiliary factor and the even upper estimate**: the partition
predicate of `W` is the contraction certificate of the source table `sourceTable W hS` on the
support of `W`. `SourceJoint W hS` proves both leaves on the record `sourceRecord W hS`, which is
`W` with its partition predicate replaced by this certificate; the canonical data copy the
partition predicate of the free base data. Kind: definition (a statement, not proved here). -/
def pre2Gap_partition {ℓ : ℕ} (W : WData ℓ) (hS : SupportSpec W) : Prop :=
  W.Partitionable = partitionCertificate W hS (sourceTable W hS)

/-- Under the bridge the record carrying the certificate is `W` itself. Kind: PROVED. -/
theorem pre2_sourceRecord_eq {ℓ : ℕ} {W : WData ℓ} {hS : SupportSpec W}
    (hG : pre2Gap_partition W hS) : sourceRecord W hS = W := by
  show withPartition W (partitionCertificate W hS (sourceTable W hS)) = W
  rw [← hG]
  rfl

/-- **Both leaves from `SourceJoint` and the bridge.** Kind: PROVED. -/
theorem pre2_auxEven_of_sourceJoint {ℓ : ℕ} {W : WData ℓ} {hS : SupportSpec W}
    (hJ : SourceJoint W hS) (hG : pre2Gap_partition W hS) :
    AuxFactorInputs W ∧ EvenUpperRC11Inputs W := by
  obtain ⟨ha, -, he⟩ := sourceJoint_leaves hJ
  rw [pre2_sourceRecord_eq hG] at ha he
  exact ⟨ha, he⟩

/-- **Base data with the certificate installed**: the base data `D₀ ℓ h` with partition predicate
the contraction certificate of the source table of the canonical pre datum (at `ℓ > 0`; the
predicate of `D₀ ℓ h` otherwise). Every other field is that of `D₀ ℓ h`. Kind: definition. -/
def pre2Base (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) : ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  withPartition (D₀ ℓ h) (fun d =>
    if hℓ : 0 < ℓ then
      partitionCertificate ((dataM D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpec D₀ C₀ T hℓ h)
        (sourceTable ((dataM D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpec D₀ C₀ T hℓ h)) d
    else (D₀ ℓ h).Partitionable d)

/-- **The bridge holds over `pre2Base`.** Kind: PROVED. -/
theorem pre2Gap_partition_base (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (h : ℤ) :
    pre2Gap_partition ((dataM (pre2Base D₀ C₀ T) C₀ T ℓ h).withHstar h)
      (pre2_supportSpec (pre2Base D₀ C₀ T) C₀ T hℓ h) := by
  funext d
  show (if hℓ : 0 < ℓ then _ else _) = _
  simp only [hℓ, ↓reduceDIte]
  rfl

/-! ## The auxiliary factor and the even upper estimate -/

/-- **The inputs of the auxiliary factor and the even upper estimate other than the bridge**
(fields and kinds):

* `prints` (PRINT bundle), `modular` (PRINT, modularity), `waldNV`, `waldCor` (PRINT,
  Waldspurger), `ramsey` (App E algebraic model), `carayol` (PRINT, Carayol Théorème A);
* `scalar32` (manuscript, (3.2) at the fixed level `N₀ ℓ`, for `C₀ ℓ`);
* `localInputs` (App F local components: manuscript and PRINT, see `SourceLocalInputs`) at every
  reference source of every source family with character orders over the canonical pre datum.

Kind: definition (data). -/
structure Pre2AuxEvenCore (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ) : Type 1 where
  prints : Prints
  modular : ModularNewform
  waldNV : WaldspurgerNonvanishing
  waldCor : WaldspurgerCor2
  ramsey : AppE.RamseyAlgebraicModel
  carayol : CarayolRefold.CarayolThmAFrob
  scalar32 : ∀ ℓ : ℕ, Adm ℓ → Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) (C₀ ℓ)
  localInputs : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (h : ℤ), IsGenusPartner ℓ h →
    ∀ (P : SourceFamily ((dataM D₀ C₀ T ℓ h).withHstar h) (C₀ ℓ))
      (hO : ∀ τ hτ, PhaseOrigin (P τ hτ).phaseData),
      ∀ τ hτ, SourceLocalInputs (pre2_supportSpec D₀ C₀ T hadm.1 h) (P τ hτ) (hO τ hτ) carayol

/-- **The inputs of the auxiliary factor and the even upper estimate**: `Pre2AuxEvenCore` and the
bridge `partition` (`pre2Gap_partition` at the canonical pre datum; PROVED over `pre2Base` by
`pre2Gap_partition_base`, see `Pre2AuxEvenCore.toInputsBase`). Kind: definition (data). -/
structure Pre2AuxEvenInputs (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ) : Type 1
    extends Pre2AuxEvenCore D₀ C₀ T where
  partition : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (h : ℤ), IsGenusPartner ℓ h →
    pre2Gap_partition ((dataM D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpec D₀ C₀ T hadm.1 h)

/-- **Over `pre2Base` the bridge is PROVED**: the core inputs give the full inputs. Kind:
definition. -/
def Pre2AuxEvenCore.toInputsBase (I : Pre2AuxEvenCore (pre2Base D₀ C₀ T) C₀ T) :
    Pre2AuxEvenInputs (pre2Base D₀ C₀ T) C₀ T :=
  { I with partition := fun _ hadm h _ => pre2Gap_partition_base D₀ C₀ T hadm.1 h }

/-- **`SourceJoint` at the canonical pre datum** (`sourceJoint_of_prints`; `C₀ ℓ` has the
`L_*` of the datum by definition). Kind: PROVED (from the inputs). -/
theorem pre2_sourceJoint (I : Pre2AuxEvenInputs D₀ C₀ T) {ℓ : ℕ} (hadm : Adm ℓ) (h : ℤ)
    (hG : IsGenusPartner ℓ h) :
    SourceJoint ((dataM D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpec D₀ C₀ T hadm.1 h) :=
  sourceJoint_of_prints (C := C₀ ℓ) (pre2_supportSpec D₀ C₀ T hadm.1 h) rfl hadm.1 I.prints
    I.modular ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved I.waldNV I.waldCor I.ramsey
    (I.scalar32 ℓ hadm) I.carayol (I.localInputs ℓ hadm h hG)

/-- **Both leaves at the binders of `RCLeavesMSGS.pre`.** Kind: PROVED (from the inputs). -/
theorem pre2_auxEven (I : Pre2AuxEvenInputs D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      AuxFactorInputs ((dataM D₀ C₀ T ℓ h).withHstar h) ∧
        EvenUpperRC11Inputs ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm _ h hG => pre2_auxEven_of_sourceJoint (pre2_sourceJoint I hadm h hG)
    (I.partition ℓ hadm h hG)

/-- **The field `aux_factor`.** Kind: PROVED (from the inputs). -/
theorem pre2_aux_factor (I : Pre2AuxEvenInputs D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      AuxFactorInputs ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG => (pre2_auxEven I ℓ hadm hSel h hG).1

/-- **The field `even_upper`.** Kind: PROVED (from the inputs). -/
theorem pre2_even_upper (I : Pre2AuxEvenInputs D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      EvenUpperRC11Inputs ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG => (pre2_auxEven I ℓ hadm hSel h hG).2

/-! ## The stagewise (3.5) leaf -/

section Eq35

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The inputs of the stagewise (3.5) leaf with (4.6) from calibration models at the package**
(fields and kinds):

* `pkg` (definition, data; manuscript fields inside, see `InstanceData`): the ring-instance
  package (tex 2403–2446, 4909–4972);
* `central` (manuscript, Lemma 8.8, tex 3895–3986): `CentralComparison pkg r`;
* `cal` (manuscript, the calibration (4.6), tex 3987–4141): calibration models at the package's
  coordinates, with moving primes of the package (`CalibrationAtPackage`);
* `hreg` (manuscript, Proposition 9.6's regularity, tex 4976–5200);
* `hout` (manuscript, tex 4936–4964): the outer families pinned to the package, no genuineness.

Kind: definition (data). -/
structure Pre2Eq35Inputs (W : WData ℓ) : Type 1 where
  pkg : MsEq35.RingInstancePackage W
  central : ∀ r, CentralComparison pkg r
  cal : ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ r, Nonempty (MsEq35.CalibrationAtPackage pkg vL G₀ r)
  hreg : ∀ r : Eq35Leaf.RingInstance W, RegularityInputsILP ℓ r.h r.k (pkg.uprim r)
  hout : ∀ A, MsEq35.OuterPinnedNoGen pkg A

/-- **The stagewise inputs from `Pre2Eq35Inputs`**: (4.6) with `C₀ = 2 v₂L + 2 G₀ + 5` by
`eq46_of_calibrationModelRI`. Kind: PROVED. -/
theorem Pre2Eq35Inputs.stagewise {W : WData ℓ} (E : Pre2Eq35Inputs W) :
    Eq35StagewiseInputs E.pkg := by
  obtain ⟨vL, G₀, hvL, hcal⟩ := E.cal
  exact ⟨E.central, ⟨2 * vL + 2 * G₀ + 5, fun r =>
    Eq35Leaf.eq46_of_calibrationModelRI hvL (hcal r).some.model.toRI⟩, E.hreg, E.hout⟩

/-- `Pre2Eq35Inputs` gives the stagewise leaf. Kind: PROVED. -/
theorem Pre2Eq35Inputs.toLeafS {W : WData ℓ} (E : Pre2Eq35Inputs W) : Eq35LeafS ℓ W :=
  ⟨inferInstance, E.pkg, E.stagewise⟩

end Eq35

/-- **The field `eq35`** at the binders of `RCLeavesMSGS.pre`, `E_ℓ` elliptic from
admissibility. Kind: PROVED (from the inputs). -/
theorem pre2_eq35
    (E : ∀ (ℓ : ℕ) (hadm : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      @Pre2Eq35Inputs ℓ (pre2_isElliptic hadm) ((dataM D₀ C₀ T ℓ h).withHstar h)) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Eq35LeafS ℓ ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG =>
    @Pre2Eq35Inputs.toLeafS ℓ (pre2_isElliptic hadm) _ (E ℓ hadm hSel h hG)

/-! ## The whole pre field -/

/-- **The field `pre` of `RCLeavesMSGS`.** Kind: PROVED (from the inputs). -/
theorem pre2_pre (I : Pre2AuxEvenInputs D₀ C₀ T)
    (E : ∀ (ℓ : ℕ) (hadm : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      @Pre2Eq35Inputs ℓ (pre2_isElliptic hadm) ((dataM D₀ C₀ T ℓ h).withHstar h)) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      PreRestMS ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG =>
    ⟨pre2_aux_factor I ℓ hadm hSel h hG, pre2_even_upper I ℓ hadm hSel h hG,
      pre2_eq35 E ℓ hadm hSel h hG⟩

/-! ## The top-level even bound `h9` -/

/-- **`h9` from the same (3.2) as the auxiliary inputs** (`pre2_h9` below). Kind: PROVED (from the
inputs). -/
theorem pre2_h9_of_inputs (I : Pre2AuxEvenCore D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ) :=
  fun ℓ hadm => evenLowerBound_of_scalar32 hadm.1 I.prints
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved (I.scalar32 ℓ hadm)

/-- **`h9` from (3.2) at the fixed level** (`evenLowerBound_of_scalar32`: the forward rank-zero
theorem and the twist continuations from `Prints`, Hasse's bound PROVED). Kind: PROVED (from the
inputs). -/
theorem pre2_h9 (P : Prints)
    (hs : ∀ ℓ : ℕ, Adm ℓ → Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) (C₀ ℓ)) :
    ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ) :=
  fun ℓ hadm => evenLowerBound_of_scalar32 hadm.1 P
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved (hs ℓ hadm)

open ZInQ.Manuscript.RC.PrintsArith EvenUpperText in
/-- **(3.2) at the fixed level from Kato's leaf and the Appendix E construction**
(`appEOutputs_of_kato_fixed`, `evenScalar32_of_appE`). Kind: PROVED (from the inputs). -/
theorem pre2_scalar32_of_kato (P : Prints) (hK : PrintsArith.KatoZetaLeaf)
    (hcm : PrintsArith.CMjInteger)
    (hE : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @Even.AppEFromKato (Ecurve ℓ) (pre2_isElliptic hadm) (N₀ ℓ) (C₀ ℓ)) :
    ∀ ℓ : ℕ, Adm ℓ → Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) (C₀ ℓ) :=
  fun ℓ hadm => Even.evenScalar32_of_appE
    (level_pos_of_bcdt P.bcdt hadm.1).ne'
    (AppE32Fixed.appEOutputs_of_kato_fixed hK hcm hadm.1 (C₀ ℓ) (hE ℓ hadm))

/-- **`h9` from Kato's leaf and the Appendix E construction.** Kind: PROVED (from the inputs). -/
theorem pre2_h9_kato (P : Prints) (hK : PrintsArith.KatoZetaLeaf)
    (hcm : PrintsArith.CMjInteger)
    (hE : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @Even.AppEFromKato (Ecurve ℓ) (pre2_isElliptic hadm) (N₀ ℓ) (C₀ ℓ)) :
    ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ) :=
  pre2_h9 P (pre2_scalar32_of_kato P hK hcm hE)

end ZInQ.Contrib.OneProof.Ms2Final
