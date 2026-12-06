import ZInQKernel.Contrib.RC53Assist.Reciprocity.LocalCompatibility
import ZInQKernel.Contrib.BrauerT14T15.Kummer2

/-!
# The supported mod-two Brauer class and its outside-support vanishing

Construct the Brauer class of a native mod-two class by inflation and the sign map. The
existing unramified vanishing and Brauer comparison give the two restrictions outside `S`.
-/

set_option autoImplicit false

namespace ZInQ.Manuscript.RC.SelmerComplex.OutsideSupport

open HomologicalComplex IsDedekindDomain
open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open ZInQ.Contrib.BrauerT14T15 ZInQ.Contrib.RC53Assist.Reciprocity
open scoped NumberField

noncomputable section

variable (K : Type) [Field K] [NumberField K]
  (S : Set (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K))

/-- The native restriction map on degree-two continuous cohomology vanishes outside `S`. -/
theorem resCochains_homologyMap_eq_zero (hv : v ∉ S)
    (a : contCohomology (ZMod 2) (GKS K S) (TrivMod (GKS K S) (ZMod 2)) 2) :
    (homologyMap (resCochains (k := ZMod 2) (M := TrivMod (GKS K S) (ZMod 2))
      (locMap K S v)) 2).hom a = 0 := by
  apply (contH2AddEquiv (ZMod 2) (Gloc K v)
    (ResMod (locMap K S v) (TrivMod (GKS K S) (ZMod 2)))).injective
  rw [contH2AddEquiv_res, map_zero]
  exact localizeMuTwoH2_eq_zero_of_notMem K S v hv _

/-- The sign Brauer class of the explicit continuous cocycle class. -/
private def explicitBrauerClass : H2 (GKS K S) (TrivMod (GKS K S) (ZMod 2)) →+ Br K :=
  (unitsRepH2Equiv K).toAddMonoidHom.comp
    (explicitMap2 (GKS K S) (TrivMod (GKS K S) (ZMod 2)) (AbsoluteGaloisGroup K) (UnitsCoeff K)
      ((resAbsCont K S).comp (absoluteGaloisGroupRestrictEquiv K).symm) (sgn K)
      continuous_of_discreteTopology (fun g a => (smul_sgn g a).symm))

/-- The Brauer class obtained from a native continuous class by inflation and `t ↦ (-1)^t`. -/
def supportedBrauerClass :
    contCohomology (ZMod 2) (GKS K S) (TrivMod (GKS K S) (ZMod 2)) 2 →+ Br K :=
  (explicitBrauerClass K S).comp
    (contH2AddEquiv (ZMod 2) (GKS K S) (TrivMod (GKS K S) (ZMod 2))).toAddMonoidHom

private def residualRoots : SquareRootCoefficients K S (TrivMod (GKS K S) (ZMod 2)) :=
  ⟨squareRootCoordinates K S, squareRootCoordinates_smul K S⟩

private theorem explicitBrauerConstruction :
    GlobalBrauerConstruction K S (residualRoots K S) (explicitBrauerClass K S) := by
  refine ⟨sgn K, fun g a => (smul_sgn g a).symm, ?_, fun _ => rfl⟩
  change (sgn K ((squareRootCoordinates K S).symm
    (squareRootCoordinates K S (show TrivMod (GKS K S) (ZMod 2) from (1 : ZMod 2))))).toMul = -1
  rw [AddEquiv.symm_apply_apply, sgn_one, toMul_ofMul]

/-- The supported mod-two Brauer class vanishes over every finite completion outside `S`. -/
theorem brBaseChange_supportedBrauerClass_eq_zero
    (a : contCohomology (ZMod 2) (GKS K S) (TrivMod (GKS K S) (ZMod 2)) 2) (hv : v ∉ S) :
    brBaseChange K (v.adicCompletion K) (supportedBrauerClass K S a) = 0 := by
  let x := contH2AddEquiv (ZMod 2) (GKS K S) (TrivMod (GKS K S) (ZMod 2)) a
  let e := muTwoH2Dictionary K S (residualRoots K S)
  have h := globalBrauer_outsideS K S (residualRoots K S) (explicitBrauerClass K S)
    (explicitBrauerConstruction K S) v hv (e.symm x)
  change brBaseChange K (v.adicCompletion K) (explicitBrauerClass K S (e (e.symm x))) = 0 at h
  rw [AddEquiv.apply_symm_apply] at h
  exact h

/-- The finite local invariant of the supported mod-two class vanishes outside `S`. -/
theorem finiteInvAt_supportedBrauerClass_eq_zero
    (a : contCohomology (ZMod 2) (GKS K S) (TrivMod (GKS K S) (ZMod 2)) 2) (hv : v ∉ S) :
    finiteInvAt K v (supportedBrauerClass K S a) = 0 :=
  (finiteInvAt_eq_zero_iff K v _).2 (brBaseChange_supportedBrauerClass_eq_zero K S v a hv)

/-- The finite Brauer support of the inflated class is contained in the chosen set of places. -/
theorem brauerSupport_supportedBrauerClass_subset
    (a : contCohomology (ZMod 2) (GKS K S) (TrivMod (GKS K S) (ZMod 2)) 2) :
    (brauerSupport K (supportedBrauerClass K S a) : Set (HeightOneSpectrum (𝓞 K))) ⊆ S := by
  intro w hw
  by_contra h
  exact (mem_brauerSupport K).1 hw (finiteInvAt_supportedBrauerClass_eq_zero K S w a h)

end

end ZInQ.Manuscript.RC.SelmerComplex.OutsideSupport
