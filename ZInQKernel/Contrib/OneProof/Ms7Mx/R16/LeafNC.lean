import ZInQKernel.Contrib.OneProof.Ms74Final.Eq35
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.Base77M

/-!
# The (3.5) leaf and its base without the central comparison

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), Lemma 8.8 (tex 3895–3986), the
calibration (tex 3987–4141), the proof of Proposition `ex:limits-uniform-lower-bound`
(tex 4909–5202).

The stagewise leaf `Ms74Final.Eq35LeafS3V` carries a field `central` (the central comparison of
Lemma 8.8 at the package), filled from the base's `comp`. The leaf is used only through
`Eq35LeafS3V.toTarget`, which reads `h46`, `hreg` and `hout`; an env census of the headline
closure finds no reader of `central`, of the inputs' `casesOn` or `rec`, and no reader of the
base's `comp` other than the producer of `central`. The base's `facts` is read by the claims of
the derived package and stays. What the calibration (4.6) uses from Lemma 8.8 (the central class
and functional are those of the ring-class point, with free-coefficient valuation `j_rc + v₂(L)`,
tex 3900–3907, 3947–3981, used at tex 4061–4064) is assumed in consequence form in the calibration
inputs' coordinate models (`CoordinateModelsK.hPc`, `.kum`), which are unchanged.

* `Eq35StagewiseInputs3W`, `Eq35LeafS3W` (definitions): as `Eq35StagewiseInputs3V`,
  `Eq35LeafS3V`, without `central`; `Eq35LeafS3W.toTarget` (PROVED, by the proof of
  `Eq35LeafS3V.toTarget`); `Eq35LeafS3V.toW` (PROVED: the old leaf gives the new).
* `E6BaseN77MW` (data): as `E6BaseN77M`, without `comp`; `E6BaseN77MW.facts'` (PROVED),
  `E6BaseN77MW.Q` (definition, the derived package, by the definition of `E6BaseN77M.Q`);
  `E6BaseN77M.toW` (definition), `E6BaseN77M.toW_Q` (PROVED: the packages agree).

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQKernel.OneProof.R16.LeafNC

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms7E6 (RegularityInputsILPUnit NOSInertiaTwoPower)
open ZInQ.Contrib.OneProof.Ms74Final (OuterValLarge Eq35StagewiseInputs3V Eq35LeafS3V
  eq35Target_of_package_largeV)
open ZInQ.Contrib.OneProof.Ms3Eq35 (RetainedInstanceDataT CentralFibreFacts)
open ZInQ.Contrib.OneProof.Ms7Mx.RSV (RIPrintsM coreRM RetainedPackageTM
  retainedClaimsT_of_routeBM)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 (E6BaseN77M PoitouTateH2Tail)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.RC53Assist.CalibrationShape (MilneGlobalDimensionTwo)
open scoped PowerSeries.WithPiTopology

/-! ### The leaf -/

section Leaf

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The inputs of the stagewise (3.5) leaf, without the central comparison**: the fields of
`Ms74Final.Eq35StagewiseInputs3V` other than `central`. Definition. -/
structure Eq35StagewiseInputs3W (pkg : RingInstancePackage W) : Prop where
  /-- (4.6) at the package's coordinate -/
  h46 : ∃ C₀ : ℤ, ∀ r, Eq46At W C₀ r (pkg.uprim r)
  /-- the regularity up to units at the package's coordinate -/
  hreg : ∀ r : RingInstance W, RegularityInputsILPUnit ℓ r.h r.k (pkg.uprim r)
  /-- the outer input -/
  hout : ∀ A, OuterValLarge pkg A

end Leaf

/-- **The stagewise (3.5) leaf without the central comparison.** Definition. -/
def Eq35LeafS3W (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : (Ecurve ℓ).IsElliptic, ∃ pkg : RingInstancePackage W, Eq35StagewiseInputs3W pkg

/-- **The leaf gives (3.5)**, by the proof of `Eq35LeafS3V.toTarget`. PROVED. -/
theorem Eq35LeafS3W.toTarget {ℓ : ℕ} {W : WData ℓ} (h : Eq35LeafS3W ℓ W) : Eq35Target W := by
  obtain ⟨_, pkg, hin⟩ := h
  obtain ⟨C₀, h46⟩ := hin.h46
  exact eq35Target_of_package_largeV pkg C₀ h46 hin.hreg hin.hout

/-- **The old leaf gives the new one** (forget `central`). PROVED. -/
theorem Eq35LeafS3V.toW {ℓ : ℕ} {W : WData ℓ} (h : Eq35LeafS3V ℓ W) : Eq35LeafS3W ℓ W := by
  obtain ⟨i, pkg, hin⟩ := h
  exact ⟨i, pkg, ⟨hin.h46, hin.hreg, hin.hout⟩⟩

/-! ### The base -/

section Base

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The base of the reduced (3.5) inputs without the central comparison** (tex 2403–2446,
4385–4451, 4767–4777, 4927–4934): the fields of `E6BaseN77M` other than `comp`. Definition
(data). -/
structure E6BaseN77MW : Type 1 where
  /-- the retained data at every instance -/
  D : ∀ r : RingInstance W, RetainedInstanceDataT W r
  /-- the central fibre facts at every instance -/
  facts : ∀ r : RingInstance W, CentralFibreFacts (coreRM pr ((D r).toData hN)).limit

namespace E6BaseN77MW

/-- The central fibre facts in the form the claims ask, as `E6BaseN77M.facts'`. PROVED. -/
theorem facts' (B : E6BaseN77MW W pr hN) (r : RingInstance W) :
    CentralFibreFacts (limitModel
      (ZInQ.Contrib.OneProof.Ms7Mx.RSV.RetainedInstanceData.stageModelM pr ((B.D r).toData hN))
      ((B.D r).toData hN).U) := by
  convert B.facts r using 0

/-- **The derived package**, by the definition of `E6BaseN77M.Q`. Definition. -/
def Q (B : E6BaseN77MW W pr hN) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) : RetainedPackageTM W pr hN where
  D := B.D
  claims r := retainedClaimsT_of_routeBM ((B.D r).toData hN) pr hcd hPT hNOS
    ZInQ.Contrib.OneProof.Ms7Mx.G3.sqrtInertiaFixed_proved
    (ZInQ.Contrib.OneProof.Ms7Mx.E6.isComplex_of_neg _
      (ZInQ.Contrib.OneProof.Ms7Mx.E6.ringInstance_k_neg r))
    (ZInQ.Contrib.OneProof.Ms7Mx.E6.two_mem_S₀_of_supportText _ (B.D r).hS)
    (ZInQ.Contrib.OneProof.Ms7Mx.E6.S₀_finite_of_supportText _ hN
      (ZInQ.Contrib.OneProof.Ms7Final.SweepA.ringInstance_h_ne_zero r) (B.D r).hS)
    (B.facts' r)

end E6BaseN77MW

/-- The base without `comp`. Definition. -/
def toW (B : E6BaseN77M W pr hN) : E6BaseN77MW W pr hN :=
  ⟨B.D, B.facts⟩

/-- **The packages agree.** PROVED. -/
theorem toW_Q (B : E6BaseN77M W pr hN) (hcd : MilneGlobalDimensionTwo) (hPT : PoitouTateH2Tail)
    (hNOS : NOSInertiaTwoPower ℓ) : (toW B).Q hcd hPT hNOS = B.Q hcd hPT hNOS :=
  rfl

end Base

end ZInQKernel.OneProof.R16.LeafNC
