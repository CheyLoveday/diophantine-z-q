import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Repair
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Consumers

/-!
# The repaired route: the pin to the stage comparisons, and base zero

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986), (5.7c) (tex 5315–5353) and the
base-zero lemma (tex 4330–4376).

* `BaseZeroPin Q hE K S hFull Z` (definition, data): the comparison matrices `fₛ` of the repaired
  data are those of the genuine composite at the stage `s`:
  `M ⊗ ℤ/2^s --j⊗1--> C_K ⊗ ℤ/2^s --ιₛ--> (fibre t = 0 of the stage Selmer cone) --p--> stage model`,
  with `ιₛ` the stage comparison of Lemma 8.8 (a chain map of the actual Selmer complexes over
  `ℤ₂/2^s`) and `p` the projection of the package's own stage retract (`stageFibreSelRetract`), in
  each degree `0 … 3`. This pins the maps that induce the realization; `g`, `h`, `k`, `λ` only
  witness that they are invertible over `ℚ₂`.
* `BaseZeroInputsRep pkg hF` (definition, data), **`BaseZeroInputsRep.toGS`** (definition: the model
  `BaseZeroModelGS`, with `central`, `ι`, `hcyc`, `hiota`, `hkappa` derived from the repaired
  realization), `BaseZeroLeafGSRep` and **`BaseZeroLeafGSRep.toGS`** (PROVED: `BaseZeroLeafGS pkg`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2CentralFibre

open CategoryTheory Matrix Filter NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv Rz stageFibreData)
open ZInQ.Contrib.OneProof.MsLemma88 (CentralRealization centralKummerDims_of_realization)

section Pin

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {G : Set ℕ}
  {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **The comparison matrices are those of the genuine stage composite** (tex 3951–3968,
5315–5335): at `U`-many retained stages `s`, in each degree `n = 0 … 3`, for `y` in the block model
of `M ⊗ ℤ/2^s`, `p (ιₛ ((j ⊗ 1) y)) = fₛ,ₙ y`, with `ιₛ` the comparison of the actual Selmer
complexes over `ℤ₂/2^s` (Lemma 8.8 at the stage) and `p` the projection of the package's stage
retract. Definition (data). -/
structure BaseZeroPin (Q : GenuineStageSTURS P h28 hI hInj U hU G HC)
    (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n))
    (Z : BaseZeroRepair Q hE K S hFull) : Type 1 where
  /-- the stage comparison `C_K ⊗ ℤ/2^s → (fibre t = 0 of the stage Selmer cone)` -/
  ι : ∀ s, s ∈ G →
    GHom (bcCx (Rz s) (haveI := isElliptic_curveOver hE K
      selCx (tateKummerSelData S (curveOver ℓ K) hFull))) (selCx (stageFibreData P s))
  /-- degree `0` -/
  pin0 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
    ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 0,
      (stageFibreSelRetract Q.pre hs).p.f 0 0 rfl ((ι s hs).f 0 0 rfl
        ((bcHom (Rz s) Z.j).f 0 0 rfl (blockEquiv (Rz s) Z.M 0 y))) =
        ((Z.cmp s).f0.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y
  /-- degree `1` -/
  pin1 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
    ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 1,
      (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl ((ι s hs).f 1 1 rfl
        ((bcHom (Rz s) Z.j).f 1 1 rfl (blockEquiv (Rz s) Z.M 1 y))) =
        ((Z.cmp s).f1.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y
  /-- degree `2` -/
  pin2 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
    ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 2,
      (stageFibreSelRetract Q.pre hs).p.f 2 2 rfl ((ι s hs).f 2 2 rfl
        ((bcHom (Rz s) Z.j).f 2 2 rfl (blockEquiv (Rz s) Z.M 2 y))) =
        ((Z.cmp s).f2.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y
  /-- degree `3` -/
  pin3 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
    ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 3,
      (stageFibreSelRetract Q.pre hs).p.f 3 3 rfl ((ι s hs).f 3 3 rfl
        ((bcHom (Rz s) Z.j).f 3 3 rfl (blockEquiv (Rz s) Z.M 3 y))) =
        ((Z.cmp s).f3.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y

end Pin

/-! ### Base zero on the repaired route -/

section BaseZero

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Manuscript.RC.Limits (stageIdeal MilneADT_I_2_8 ulimVec ulimMat)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroModelGS BaseZeroLeafGS PackageStages45 toQ)
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The base-zero inputs on the repaired route** (tex 4330–4376, 3895–3968, 5315–5335): the
Heegner point and the Kummer support; the repaired data `rep` (a finite free model of `C_K` and the
retained stagewise comparisons) with the pin `pin` to the genuine stage composites; the dimensions
`(0,1,1,0)` of `Hⁱ(K₀)`; the stages of (4.5); and `hjay` against the repaired realization.
Definition (data). -/
structure BaseZeroInputsRep (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : Type 1 where
  /-- the conductor-one Heegner point over the package's field -/
  P : (curveOver ℓ pkg.C.K).toAffine.Point
  /-- its Heegner data -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (W.toRCData.kfin : ℚ) pkg.C.K P
  /-- the support of the Kummer complex -/
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  /-- the repaired data: a finite free model of `C_K` and the retained stagewise comparisons -/
  rep : BaseZeroRepair (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull
  /-- the comparisons are the genuine stage composites -/
  pin : BaseZeroPin (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull rep
  /-- `dim H⁰(K₀) = 0` -/
  dim0 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 0) = 0
  /-- `dim H¹(K₀) = 1` -/
  dim1 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 1) = 1
  /-- `dim H²(K₀) = 1` -/
  dim2 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 2) = 1
  /-- `dim H³(K₀) = 0` -/
  dim3 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 3) = 0
  /-- the retained boundaries (4.5) on the package's own address-0 stage models -/
  stages : PackageStages45 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.mats
    (pkg.fam Co Ce F hF).U P
  /-- the limit Kummer coordinates are a central cycle of class `e₁(c_K(P))` -/
  hjay : ∃ hc : toQ (ulimVec (pkg.fam Co Ce F hF).U stages.jay) ∈
      LinearMap.ker (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1.mulVecLin,
    (Submodule.Quotient.mk ⟨_, hc⟩ : matH1 (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q))
      = (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull rep).e1
        (ratKummer ‹_› pkg.C.K S hFull hdiv P)

namespace BaseZeroInputsRep

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} (M : BaseZeroInputsRep pkg hF)

/-- The repaired realization of the package's central fibre. Definition. -/
abbrev R := baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K M.S M.hFull
  M.rep

/-- **The base-zero model with the central comparison realized on the repaired route.**
Definition. -/
def toGS : BaseZeroModelGS pkg hF where
  P := M.P
  heegner := M.heegner
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := centralKummerDims_of_realization M.dim0 M.dim1 M.dim2 M.dim3 M.R
  iota := tiedLift _ M.R.e1
  hcyc := tiedLift_cycle _ M.R.e1
  hiota := tiedLift_inj _ M.R.e1
  stages := M.stages
  hkappa := by
    obtain ⟨hc, hcls⟩ := M.hjay
    exact tiedLift_represent _ M.R.e1 _ _ hc hcls

end BaseZeroInputsRep

/-- **The base-zero leaf on the repaired route** (tex 4330–4376). Kind: definition. -/
def BaseZeroLeafGSRep (pkg : GenuineSelmerPackageK W) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (BaseZeroInputsRep pkg hF)

/-- **It gives the base-zero leaf `BaseZeroLeafGS`.** PROVED. -/
theorem BaseZeroLeafGSRep.toGS {pkg : GenuineSelmerPackageK W} (h : BaseZeroLeafGSRep pkg) :
    BaseZeroLeafGS pkg :=
  fun hSel hk Co Ce F hF => (h hSel hk Co Ce F hF).map BaseZeroInputsRep.toGS

/-- It gives the current leaf `BaseZeroLeafInputsText`. PROVED. -/
theorem BaseZeroLeafGSRep.toText {pkg : GenuineSelmerPackageK W} (h : BaseZeroLeafGSRep pkg) :
    BaseZeroLeafInputsText W.toRCData :=
  h.toGS.toText

end BaseZero

/-! ### (3.5) and clearing on the repaired route -/

section Others

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.CalPoint (GlobalDivisionTowers rationalKummerClass)
open ZInQ.Manuscript.RC.Limits (ulimMat)
open ZInQ.Contrib.OneProof.MsRetarget

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **Lemma 8.8 at the ring instance `r` on the repaired route** (tex 3895–3986, 5315–5335): as
`CentralComparison pkg r`, with the realization from repaired data whose stage matrices `Tᵢ` have
the central fibre of the inner-limit model as ultralimit (`hC0`–`hC2`). Kind: definition. -/
def CentralComparisonRep (pkg : RingInstancePackage W) (r : RingInstance W) : Prop :=
  ∃ (E' : WeierstrassCurve (pkg.inst r).data.P.K) (_ : E'.IsElliptic)
    (_ : DecidableEq (pkg.inst r).data.P.K)
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers
      (pkg.inst r).data.P.K)))
    (hFull : ∀ n : ℕ, FullTorsion (pkg.inst r).data.P.K S E' (2 ^ n))
    (hdiv : GlobalDivisionTowers S E') (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (T0 : ℕ → Matrix (Fin ((pkg.inst r).data.a 1)) (Fin ((pkg.inst r).data.a 0)) ℤ_[2])
    (T1 : ℕ → Matrix (Fin ((pkg.inst r).data.a 2)) (Fin ((pkg.inst r).data.a 1)) ℤ_[2])
    (T2 : ℕ → Matrix (Fin ((pkg.inst r).data.a 3)) (Fin ((pkg.inst r).data.a 2)) ℤ_[2])
    (Z : KummerRepair (riFibre pkg r) U T0 T1 T2 S E' hFull)
    (hC0 : (riFibre pkg r).d0 = (ulimMat U T0).map ρQ)
    (hC1 : (riFibre pkg r).d1 = (ulimMat U T1).map ρQ)
    (hC2 : (riFibre pkg r).d2 = (ulimMat U T2).map ρQ)
    (Pt : E'.toAffine.Point) (m : ℚ_[2]),
    E' = (ZInQ.Manuscript.RC.Etw ℓ r.h).baseChange (pkg.inst r).data.P.K ∧
      (Z.toRealization hU hC0 hC1 hC2).e1 (m • rationalKummerClass S E' hFull hdiv Pt) =
        riClass pkg r

/-- **It gives `CentralComparison pkg r`.** PROVED. -/
theorem CentralComparisonRep.toComparison {pkg : RingInstancePackage W} {r : RingInstance W}
    (h : CentralComparisonRep pkg r) : CentralComparison pkg r := by
  obtain ⟨E', hE', hD, S, hFull, hdiv, U, hU, T0, T1, T2, Z, hC0, hC1, hC2, Pt, m, hE, hcls⟩ := h
  refine ⟨E', hE', hD, S, hFull, hdiv, Z.toRealization hU hC0 hC1 hC2, Pt, m, hE, ?_⟩
  convert hcls using 0

end Others

section ClearingRep

open ZInQ.Contrib.OneProof.MsRetarget (oldFibre)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (FullCore)
open ZInQ.Contrib.OneProof.GenuineSelmerB (kummerK0)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Manuscript.RC.Limits (ulimMat)

/-- **The field `central` of the stagewise clearing data on the repaired route** ((5.7c) at
`t = 0`, tex 5251–5353), from repaired data whose stage matrices have the central fibre of the
augmented old complex as ultralimit. PROVED. -/
theorem clearingCentral_of_repair {ℓ : ℕ} (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic)
    {Qn : Type} [Fintype Qn] [DecidableEq Qn] {b dK hK cE tK : ℕ}
    (core : FullCore Qn b dK hK cE tK) (K : Type) [Field K] [NumberField K]
    (Sk : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K Sk (curveOver ℓ K) (2 ^ n))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (T0 : ℕ → Matrix (Fin core.oldC.m0 ⊕ Unit ⊕ Fin core.oldC.m1) (Fin core.oldC.m0) ℤ_[2])
    (T1 : ℕ → Matrix (Fin core.oldC.m1 ⊕ Unit ⊕ Fin core.oldC.m2)
      (Fin core.oldC.m0 ⊕ Unit ⊕ Fin core.oldC.m1) ℤ_[2])
    (T2 : ℕ → Matrix (Fin core.oldC.m2) (Fin core.oldC.m1 ⊕ Unit ⊕ Fin core.oldC.m2) ℤ_[2])
    (Z : haveI := isElliptic_curveOver hE K
      KummerRepair (oldFibre core) U T0 T1 T2 Sk (curveOver ℓ K) hFull)
    (hC0 : (oldFibre core).d0 = (ulimMat U T0).map ρQ)
    (hC1 : (oldFibre core).d1 = (ulimMat U T1).map ρQ)
    (hC2 : (oldFibre core).d2 = (ulimMat U T2).map ρQ) :
    Nonempty (CentralRealization (oldFibre core) (kummerK0 hE K Sk hFull)) := by
  have := isElliptic_curveOver hE K
  exact ⟨Z.toRealization hU hC0 hC1 hC2⟩

end ClearingRep

end ZInQ.Contrib.OneProof.Ms2CentralFibre
