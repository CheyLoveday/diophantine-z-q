import ZInQKernel.Contrib.OneProof.Ms2Final.Pre
import ZInQKernel.Contrib.OneProof.Ms2AppFLocal.Route
import ZInQKernel.Contrib.OneProof.Ms2AppFLocal.Components

/-!
# Group W2: the App F local components (gaps G1, G2) wired into the pre adapters

Manuscript `diophantine_zq.tex`, Appendix F, the local components (tex 9773–9876), feeding the
auxiliary factor and the partitionable even upper estimate (Proposition G.2,
tex 10056–10149).

The first-wave adapter `pre2_sourceJoint` obtains `SourceJoint W hS` from
`sourceJoint_of_prints`, whose App F input is the field `localInputs` of `Pre2AuxEvenCore`
(`SourceLocalInputs` at every reference source, stated on the attachments of
`CarayolThmAFrob`, field `carayol`). The second-wave route `scopedRealizations_of_joint`
produces `ScopedRealizations` directly from Carayol's joint leaf, Miyake's bound and Casselman's
oldspace dimension at the explicit principal series; it bypasses `SourceLocalInputs` (and
`PrincipalInputsLeaf`) altogether. The adapters here therefore produce `SourceJoint W hS`.

* `w2f_sourceJoint_of_joint` (PROVED from the listed leaves): `SourceJoint W hS` from the
  inputs of `sourceJoint_of_prints` with `carayol` and `localInputs` replaced by
  `CarayolThmAJointDet`, `MiyakeThm4617` and `CasselmanOldspacePS` (no GLUE leaf);
* `w2f_sourceJoint_of_componentsM` (PROVED from the inputs): the same from the restated local
  inputs `SourceLocalInputsM` (the actual rows only), with Carayol's leaf `CarayolThmAFrob`;
* `w2f_localInputsM_of_localInputs` (definition): the first-wave field `localInputs` gives the
  restated one (a genuine weakening, `SourceLocalInputs.toM`);
* `w2f_localInputsM_of_ms` (definition): the restated inputs at the constructed components from
  Miyake's bound and the printed leaves `MsPrintedLeaves` there;
* `W2fCore`, `W2fInputs` (data): the core of `Pre2AuxEvenCore` with `carayol` and
  `localInputs` replaced by the three leaves of the joint route; `W2fCore.ofPre2` keeps the
  shared fields of a first-wave core; `W2fCore.toInputsBase` discharges the partition bridge
  over `pre2Base`;
* `w2f_sourceJoint`, `w2f_auxEven`, `w2f_aux_factor`, `w2f_even_upper`, `w2f_pre`,
  `w2f_h9_of_inputs` (PROVED from the inputs): the first-wave conclusions of `pre2_sourceJoint`,
  `pre2_auxEven`, `pre2_aux_factor`, `pre2_even_upper`, `pre2_pre`, `pre2_h9_of_inputs` from the
  new inputs, for an arbitrary base family `D₀`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes EvenPlace
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.EvenAuxFaithful ZInQ.Manuscript.RC.AppFRealization
open ZInQ.Manuscript.RC.MsSourceTable ZInQ.Manuscript.RC.MsAppFLocal ZInQ.Manuscript.RC.Ms2AppFLocal
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)

/-! ## `SourceJoint` from the second-wave inputs, at one record -/

section General

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}

/-- **`SourceJoint` from Carayol's joint leaf** (the route `scopedRealizations_of_joint`, no
local-component input, no GLUE leaf): the inputs of `sourceJoint_of_prints` with `hCarayol` and
the local inputs `I` replaced by `CarayolThmAJointDet`, `MiyakeThm4617` and
`CasselmanOldspacePS`. Kind: PROVED (from the inputs). -/
theorem w2f_sourceJoint_of_joint (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ)
    (hP : Prints) (hM : ModularNewform) (hH : HasseConvergence)
    (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS) : SourceJoint W hS := by
  obtain ⟨P, hO⟩ := exists_family_with_origin hS hCW hℓ hWN hW hR hP.bcdt hH
    (hcond_of_support hS hℓ hM) (evenLowerBound_of_scalar32 hℓ hP hH hs)
  exact sourceJoint_of_scoped hS P _ (scopedRealizations_of_joint hS P hO hJoint hMiy hOld) hCW
    hℓ hM hH hs

/-- **`SourceJoint` from the restated local inputs** `SourceLocalInputsM` at every reference
source of every family with character orders (the statement of `sourceJoint_of_prints` with
`SourceLocalInputs` weakened to `SourceLocalInputsM`). Kind: PROVED (from the inputs). -/
theorem w2f_sourceJoint_of_componentsM (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar)
    (hℓ : 0 < ℓ) (hP : Prints) (hM : ModularNewform) (hH : HasseConvergence)
    (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (I : ∀ (P : SourceFamily W C) (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData),
      ∀ τ h, SourceLocalInputsM hS (P τ h) (hO τ h) hCarayol) : SourceJoint W hS := by
  obtain ⟨P, hO⟩ := exists_family_with_origin hS hCW hℓ hWN hW hR hP.bcdt hH
    (hcond_of_support hS hℓ hM) (evenLowerBound_of_scalar32 hℓ hP hH hs)
  exact sourceJoint_of_scoped hS P _
    (scopedRealizations_of_componentsM hS P hO hCarayol (I P hO)) hCW hℓ hM hH hs

/-- **The first-wave local inputs give the restated ones** (`SourceLocalInputs.toM`).
Kind: definition. -/
def w2f_localInputsM_of_localInputs (hS : SupportSpec W)
    (hCarayol : CarayolRefold.CarayolThmAFrob)
    (I : ∀ (P : SourceFamily W C) (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData),
      ∀ τ h, SourceLocalInputs hS (P τ h) (hO τ h) hCarayol) :
    ∀ (P : SourceFamily W C) (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData),
      ∀ τ h, SourceLocalInputsM hS (P τ h) (hO τ h) hCarayol :=
  fun P hO τ h => (I P hO τ h).toM

/-- **The restated local inputs at the constructed components** `msComponent`, from Miyake's
bound and the printed leaves `MsPrintedLeaves` at every reference source (its Carayol
conjunct is the GLUE leaf, see `msComponent_carayolLeaf_iff`). Kind: definition. -/
def w2f_localInputsM_of_ms (hS : SupportSpec W) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (hMiy : MiyakeThm4617)
    (hL : ∀ (P : SourceFamily W C) (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData) τ h,
      MsPrintedLeaves hS (P τ h) (scopedOfSource hS (P τ h) (hO τ h))
        (origin_two hS (P τ h) (hO τ h)) hCarayol hMiy) :
    ∀ (P : SourceFamily W C) (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData),
      ∀ τ h, SourceLocalInputsM hS (P τ h) (hO τ h) hCarayol :=
  fun P hO τ h => msSourceLocalInputs hS (P τ h) (hO τ h) hCarayol hMiy (hL P hO τ h)

end General

/-! ## The pre adapters over the second-wave inputs -/

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ}

/-- **The core inputs with the App F local components from Carayol's joint leaf** (fields and
kinds):

* `prints` (PRINT bundle), `modular` (PRINT, modularity), `waldNV`, `waldCor` (PRINT,
  Waldspurger), `ramsey` (App E algebraic model), `scalar32` (manuscript, (3.2) at the fixed
  level `N₀ ℓ`): as in `Pre2AuxEvenCore`;
* `joint` (PRINT, Carayol 1986, Théorème A, joint form with the ramified line and the inertia
  determinant), `miyake` (PRINT, Miyake Thm 4.6.17), `oldspacePS` (PRINT, Casselman's oldspace
  dimension at the explicit principal series): replacing `carayol` and `localInputs`.

Kind: definition (data). -/
structure W2fCore (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) : Type 1 where
  prints : Prints
  modular : ModularNewform
  waldNV : WaldspurgerNonvanishing
  waldCor : WaldspurgerCor2
  ramsey : AppE.RamseyAlgebraicModel
  scalar32 : ∀ ℓ : ℕ, Adm ℓ → Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) (C₀ ℓ)
  joint : EvenDensity.BridgeB.CarayolThmAJointDet
  miyake : MiyakeThm4617
  oldspacePS : CasselmanOldspacePS

/-- **The shared fields of a first-wave core with the three leaves of the joint route.**
Kind: definition. -/
def W2fCore.ofPre2 (I : Pre2AuxEvenCore D₀ C₀ T)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS) : W2fCore C₀ where
  prints := I.prints
  modular := I.modular
  waldNV := I.waldNV
  waldCor := I.waldCor
  ramsey := I.ramsey
  scalar32 := I.scalar32
  joint := hJoint
  miyake := hMiy
  oldspacePS := hOld

/-- **The second-wave inputs with the partition bridge** (`pre2Gap_partition`, as in
`Pre2AuxEvenInputs`). Kind: definition (data). -/
structure W2fInputs (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ) : Type 1
    extends W2fCore C₀ where
  partition : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (h : ℤ), IsGenusPartner ℓ h →
    pre2Gap_partition ((dataM D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpec D₀ C₀ T hadm.1 h)

/-- **Over `pre2Base` the bridge is PROVED.** Kind: definition. -/
def W2fCore.toInputsBase (I : W2fCore C₀) : W2fInputs (pre2Base D₀ C₀ T) C₀ T :=
  { I with partition := fun _ hadm h _ => pre2Gap_partition_base D₀ C₀ T hadm.1 h }

/-- **`SourceJoint` at the canonical pre datum from the second-wave core** (the conclusion of
`pre2_sourceJoint`; no genus-partner hypothesis is needed). Kind: PROVED (from the inputs). -/
theorem w2f_sourceJoint (I : W2fCore C₀) {ℓ : ℕ} (hadm : Adm ℓ) (h : ℤ) :
    SourceJoint ((dataM D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpec D₀ C₀ T hadm.1 h) :=
  w2f_sourceJoint_of_joint (C := C₀ ℓ) (pre2_supportSpec D₀ C₀ T hadm.1 h) rfl hadm.1 I.prints
    I.modular ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved I.waldNV I.waldCor I.ramsey
    (I.scalar32 ℓ hadm) I.joint I.miyake I.oldspacePS

/-- **Both leaves at the binders of `RCLeavesMSGS.pre`** (the conclusion of `pre2_auxEven`).
Kind: PROVED (from the inputs). -/
theorem w2f_auxEven (I : W2fInputs D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      AuxFactorInputs ((dataM D₀ C₀ T ℓ h).withHstar h) ∧
        EvenUpperRC11Inputs ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm _ h hG => pre2_auxEven_of_sourceJoint (w2f_sourceJoint I.toW2fCore hadm h)
    (I.partition ℓ hadm h hG)

/-- **The field `aux_factor`** (the conclusion of `pre2_aux_factor`). Kind: PROVED (from the
inputs). -/
theorem w2f_aux_factor (I : W2fInputs D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      AuxFactorInputs ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG => (w2f_auxEven I ℓ hadm hSel h hG).1

/-- **The field `even_upper`** (the conclusion of `pre2_even_upper`). Kind: PROVED (from the
inputs). -/
theorem w2f_even_upper (I : W2fInputs D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      EvenUpperRC11Inputs ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG => (w2f_auxEven I ℓ hadm hSel h hG).2

/-- **The field `pre` of `RCLeavesMSGS`** (the conclusion of `pre2_pre`). Kind: PROVED (from
the inputs). -/
theorem w2f_pre (I : W2fInputs D₀ C₀ T)
    (E : ∀ (ℓ : ℕ) (hadm : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      @Pre2Eq35Inputs ℓ (pre2_isElliptic hadm) ((dataM D₀ C₀ T ℓ h).withHstar h)) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      PreRestMS ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG =>
    ⟨w2f_aux_factor I ℓ hadm hSel h hG, w2f_even_upper I ℓ hadm hSel h hG,
      pre2_eq35 E ℓ hadm hSel h hG⟩

/-- **`h9` from the second-wave core** (the conclusion of `pre2_h9_of_inputs`, from the same
(3.2)). Kind: PROVED (from the inputs). -/
theorem w2f_h9_of_inputs (I : W2fCore C₀) :
    ∀ ℓ : ℕ, Adm ℓ → EvenLowerBound (Ecurve ℓ) (C₀ ℓ) :=
  pre2_h9 I.prints I.scalar32

/-! ## Fit checks against the first-wave adapters -/

/-- The joint route gives the conclusion of `pre2_sourceJoint`. -/
example (I₁ : Pre2AuxEvenInputs D₀ C₀ T) (I : W2fCore C₀) {ℓ : ℕ} (hadm : Adm ℓ) (h : ℤ)
    (hG : IsGenusPartner ℓ h) :
    pre2_sourceJoint I₁ hadm h hG = w2f_sourceJoint (D₀ := D₀) (T := T) I hadm h :=
  rfl

/-- The joint route feeds `pre2_auxEven_of_sourceJoint`. -/
example (I : W2fInputs D₀ C₀ T) {ℓ : ℕ} (hadm : Adm ℓ) (h : ℤ) (hG : IsGenusPartner ℓ h) :
    AuxFactorInputs ((dataM D₀ C₀ T ℓ h).withHstar h) ∧
      EvenUpperRC11Inputs ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  pre2_auxEven_of_sourceJoint (w2f_sourceJoint I.toW2fCore hadm h) (I.partition ℓ hadm h hG)

/-- `w2f_pre` has the conclusion of `pre2_pre`. -/
example (I₁ : Pre2AuxEvenInputs D₀ C₀ T) (I : W2fInputs D₀ C₀ T)
    (E : ∀ (ℓ : ℕ) (hadm : Adm ℓ), SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      @Pre2Eq35Inputs ℓ (pre2_isElliptic hadm) ((dataM D₀ C₀ T ℓ h).withHstar h)) :
    pre2_pre I₁ E = w2f_pre I E :=
  rfl

/-- `w2f_h9_of_inputs` has the conclusion of `pre2_h9_of_inputs`. -/
example (I₁ : Pre2AuxEvenCore D₀ C₀ T) (I : W2fCore C₀) :
    pre2_h9_of_inputs I₁ = w2f_h9_of_inputs I :=
  rfl

/-- The first-wave field `localInputs` feeds the restated route. -/
example (I₁ : Pre2AuxEvenCore D₀ C₀ T) {ℓ : ℕ} (hadm : Adm ℓ) (h : ℤ)
    (hG : IsGenusPartner ℓ h) :
    SourceJoint ((dataM D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpec D₀ C₀ T hadm.1 h) :=
  w2f_sourceJoint_of_componentsM (C := C₀ ℓ) (pre2_supportSpec D₀ C₀ T hadm.1 h) rfl hadm.1
    I₁.prints I₁.modular ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved I₁.waldNV
    I₁.waldCor I₁.ramsey (I₁.scalar32 ℓ hadm) I₁.carayol
    (w2f_localInputsM_of_localInputs _ I₁.carayol (I₁.localInputs ℓ hadm h hG))

end ZInQ.Contrib.OneProof.Ms2Final
