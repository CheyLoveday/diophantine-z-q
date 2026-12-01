import ZInQKernel.Contrib.OneProof.Ms7Mx.RSV.Retained
import ZInQKernel.Contrib.OneProof.Ms3Eq35.Assembly
import ZInQKernel.Contrib.OneProof.Ms3Eq35.Cal.Adapter
import ZInQKernel.Contrib.OneProof.Ms7E6.Central.Rep3
import ZInQKernel.Contrib.OneProof.Ms7E6.RegUnit.Unit
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.H3Dual
import ZInQKernel.Contrib.OneProof.Ms7E14.Adapters

/-!
# The consumers of the retained package on `RIPrintsM`

Manuscript `diophantine_zq.tex`: the support (tex 2724–2741, 4468–4472), Lemma
`ex:limits-kernel-detection` (tex 4767–4772), Lemma `ex:arith-conjugate-duality` (tex 2761–2777),
Lemma `ex:limits-inner-limit` (tex 4391–4451), Lemma 8.8 (tex 3895–3986), Proposition
`ex:arith-central-calibration` (tex 3987–4141) and the proof of Proposition
`ex:limits-uniform-lower-bound` (tex 4909–5200).

The retained package and its consumers read `pr : RIPrints` only through the retained models
(`RetainedInstanceData.a pr`, `G pr`, `RM pr`, `lamM pr`, `stageModel pr`), which are chosen from
Lemma 9.1, whose proof reads `RIPrints.hS`. Here each consumer that mentions `pr` is restated at
`pr : RIPrintsM` (`Retained.lean`), by its own proof:

* `Ms3Eq35/Claims.lean`: `RetainedClaimsTM`, `RetainedClaimsTM.toClaimsM`,
  `RetainedClaimsTM.corankM`, `RetainedPackageTM`, `RetainedPackageTM.toRetainedM`;
* `Ms7E6/Central/Pre.lean`: `coreRM` (the claim-free core; `RICore`, `CompCore`,
  `CentralFibreFacts` and `centralComparisonRep3_of_core` read no `pr` and are used as they are);
* `Ms7Mx/E6/H3Dual.lean`: `retainedClaimsT_of_printsH3M`;
* `Ms3Eq35/Cal/Adapter.lean`, `Ms3Eq35/Assembly.lean`: `RIMovingInputsM`,
  `calibrationAtPackage_of_inputsM`, `cal_of_inputsM`, `RIMovingInputsTM`,
  `RIMovingInputsTM.toMovingM`;
* `Ms7E6/RegUnit/Unit.lean`: `CoordModelURM`, `GaloisURM`, `regularityInputsILPAt_of_unitSplitM`,
  `regularityInputsILPUnit_of_unitSplitM`;
* `Ms7E14/Adapters.lean`: `riPrintsM_of_book` (`RIPrintsM` from the calibration book and the six
  printed inputs, with no Silverman VII.6.3);
* agreement (PROVED): at `riPrintsM_of_riPrints pr` the old objects give the new ones field by
  field (`coreRM_eq` by `rfl`, `retainedClaimsTM_of`, `retainedPackageTM_of` with
  `retainedPackageTM_of_toPackage` by `rfl`, `riMovingInputsTM_of`, `coordModelURM_of`,
  `galoisURM_of`), so nothing more is asked.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.RSV

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms2Retained
open ZInQ.Contrib.OneProof.Ms3Eq35
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

/-! ### The claims and the package (`Ms3Eq35/Claims.lean`) -/

section Claims

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (W : WData ℓ)

variable {W}

/-- **The text's statements behind the claims** at a ring instance (tex 4767–4772, 2765–2777,
4927–4934), as `Ms3Eq35.RetainedClaimsT`, with the central fibre facts of the inner limit of the
retained models from `RIPrintsM`. Kind: definition (a proposition; manuscript inputs). -/
structure RetainedClaimsTM (pr : RIPrintsM) {r : RingInstance W}
    (D : Ms2Retained.RetainedInstanceData W r) : Prop where
  h0 : ∀ᶠ s in (D.U : Filter ℕ), letI := D.dec s; StageH0SplitT (riCx D.P s)
  h3 : ∀ᶠ s in (D.U : Filter ℕ), letI := D.dec s; StageH3KilledT (riCx D.P s)
  central : CentralFibreFacts (limitModel (RetainedInstanceData.stageModelM pr D) D.U)

namespace RetainedClaimsTM

variable {pr : RIPrintsM} {r : RingInstance W} {D : Ms2Retained.RetainedInstanceData W r}

/-- **The claims of the retained package** (tex 4767–4772, 2765–2777, 4927–4934), as
`Ms3Eq35.RetainedClaimsT.toClaims`. Kind: PROVED. -/
theorem toClaimsM (hT : RetainedClaimsTM pr D) : RetainedClaimsM pr D where
  resH0 := resH0_of_stage D.P D.dec (RetainedInstanceData.aM pr D)
    (RetainedInstanceData.GM pr D) (RetainedInstanceData.RMM pr D) (fun s _ => D.x s)
    (RetainedInstanceData.lamMM pr D) D.U D.hU (RetainedInstanceData.hGM pr D) hT.h0
  resH3 := resH3_of_stage D.P D.dec (RetainedInstanceData.aM pr D)
    (RetainedInstanceData.GM pr D) (RetainedInstanceData.RMM pr D) (fun s _ => D.x s)
    (RetainedInstanceData.lamMM pr D) D.U D.hU (RetainedInstanceData.hGM pr D) hT.h3
  notBdry := notBdry_of_central _ hT.central

/-- **Generic corank one** of the derived minimal completed model (tex 4930–4934), as
`Ms3Eq35.RetainedClaimsT.corank`. Kind: PROVED. -/
theorem corankM (hT : RetainedClaimsTM pr D) :
    (RetainedInstanceData.toInstanceDataM pr D hT.toClaimsM).reductionHyp.GenericCorankOne :=
  genericCorankOne_of_central _ hT.central _

end RetainedClaimsTM

variable (W)

/-- **The ring-instance package with every claim derived** (tex 2403–2446, 4909–4972), as
`Ms3Eq35.RetainedPackageT`, at `RIPrintsM`. Kind: definition (data). -/
structure RetainedPackageTM (pr : RIPrintsM) (hN : newformLevel (Ecurve ℓ) ≠ 0) : Type 1 where
  D : ∀ r : RingInstance W, RetainedInstanceDataT W r
  claims : ∀ r, RetainedClaimsTM pr ((D r).toData hN)

variable {W}

/-- **The retained package from the derived claims**: `hpin`, `claims` and `corank` PROVED, as
`Ms3Eq35.RetainedPackageT.toRetained`. Kind: definition. -/
def RetainedPackageTM.toRetainedM {pr : RIPrintsM} {hN : newformLevel (Ecurve ℓ) ≠ 0}
    (Q : RetainedPackageTM W pr hN) : RetainedPackageM W pr where
  D r := (Q.D r).toData hN
  claims r := (Q.claims r).toClaimsM
  corank r := (Q.claims r).corankM

/-- The package's instance data are the derived ones (definitional). Kind: PROVED. -/
theorem RetainedPackageTM.toRetainedM_D {pr : RIPrintsM} {hN : newformLevel (Ecurve ℓ) ≠ 0}
    (Q : RetainedPackageTM W pr hN) (r : RingInstance W) :
    Q.toRetainedM.D r = (Q.D r).toData hN :=
  rfl

end Claims

/-! ### The claim-free core (`Ms7E6/Central/Pre.lean`) -/

section Core

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {r : RingInstance W}

/-- **The core of retained instance data** (tex 4391–4451: the retained models of Lemma 9.1, the
stage class and the transported functional), as `Ms7E6.coreR`, from `RIPrintsM`.
Definition. -/
abbrev coreRM (pr : RIPrintsM) (D : Ms2Retained.RetainedInstanceData W r) : Ms7E6.RICore r :=
  ⟨D.P, D.dec, D.U, D.hU, RetainedInstanceData.aM pr D, RetainedInstanceData.GM pr D,
    RetainedInstanceData.hGM pr D, RetainedInstanceData.RMM pr D, fun s _ => D.x s,
    fun s _ => D.hx s, RetainedInstanceData.lamMM pr D, RetainedInstanceData.lamM_closedM pr D⟩

end Core

/-! ### The claims from the printed facts and the narrowed duality (`Ms7Mx/E6/H3Dual.lean`) -/

section H3

open ZInQ.Contrib.OneProof.Ms7E6 (NOSInertiaTwoPower SqrtInertiaFixed)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 (H3DualAt)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {r : RingInstance W}
  (D : Ms2Retained.RetainedInstanceData W r)

/-- **`RetainedClaimsTM` from the printed facts, the narrowed duality and the central fibre
facts** (tex 2761–2777, 4774–4777, 4927–4934), as `Ms7Mx.E6.retainedClaimsT_of_printsH3`.
Kind: PROVED. -/
theorem retainedClaimsT_of_printsH3M (pr : RIPrintsM) (hN : NOSInertiaTwoPower ℓ)
    (hQ : SqrtInertiaFixed) (hK : ∀ w : InfinitePlace D.P.K, w.IsComplex)
    (h2 : ∀ s, ∀ v : HeightOneSpectrum (𝓞 D.P.K), (2 : 𝓞 D.P.K) ∈ v.asIdeal → v ∈ D.P.S₀ s)
    (hfin : ∀ s, (D.P.S₀ s).Finite) (hD : ∀ᶠ s in (D.U : Filter ℕ), H3DualAt D.P s)
    (hc : CentralFibreFacts (limitModel (RetainedInstanceData.stageModelM pr D) D.U)) :
    RetainedClaimsTM pr D where
  h0 := Ms7E6.retainedH0_of_prints D hN hQ
  h3 := Ms7Mx.E6.retainedH3_of_printsH3 D hN hQ hK h2 hfin hD
  central := hc

end H3

/-! ### The calibration inputs (`Ms3Eq35/Cal/Adapter.lean`, `Ms3Eq35/Assembly.lean`) -/

section Cal

open ZInQ.Manuscript.MsEq35 (CalibrationAtPackage)
open ZInQ.Contrib.OneProof.MsCalibration (MovingTraceBound)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}

/-- **The moving inputs of a retained package** (tex 3500–3702, as used at tex 4066–4075), as
`Ms3Eq35.RIMovingInputs`, for a package from `RIPrintsM`: the tame-inertia bound, the degree one of
the moving places, the trace bound and `h ≠ 0`. Kind: definition (a proposition). -/
structure RIMovingInputsM (Q : RetainedPackageM W pr) (cE : ℕ) : Prop where
  tame : ZInQ.Contrib.OneProof.Ms2Calibration.TameInertiaTwoPower
  deg : ∀ (r : RingInstance W) (s : ℕ),
    Nat.card (NumberField.RingOfIntegers (Q.D r).P.K ⧸ ((Q.D r).P.Ψ.placeR s).asIdeal) =
      (Q.D r).P.Ψ.r s
  trace : ∀ (r : RingInstance W) (s : ℕ), MovingTraceBound ℓ ((Q.D r).P.Ψ.r s) cE
  hne : ∀ r : RingInstance W, r.h ≠ 0

/-- **The calibration model at the package from the inputs** (tex 3987–4141, 4066–4075), as
`Ms3Eq35.calibrationAtPackage_of_inputs`: a retained stage `s` with `c_E + 1 ≤ s` and `r_s ∤ h`,
the presentation's moving prime `r_s` with the genuine trace, sign and exponent. Kind: PROVED. -/
theorem calibrationAtPackage_of_inputsM (Q : RetainedPackageM W pr) {cE : ℕ}
    (hmov : RIMovingInputsM Q cE) {vL G₀ : ℤ} (r : RingInstance W)
    (I : CalRIInputs W vL G₀ r.h r.k (Q.toPackage.uprim r)) :
    Nonempty (CalibrationAtPackage Q.toPackage vL G₀ r) := by
  obtain ⟨s, hsG, hs, hh⟩ := exists_stage (Q.D r).U (Q.D r).hU
    (RetainedInstanceData.hGM pr (Q.D r)) (Q.D r).P.Ψ.r_injective (hmov.hne r) (cE + 1)
  have hc := two_pow_dvd_of_tame hmov.tame (Q.D r).P.Ψ s (hmov.deg r s)
  have hm := movingFieldsAt_of_bound ((Q.D r).P.Ψ.r_prime s) hh hc (by omega) (hmov.trace r s)
  exact ⟨{ model := I.toRIP _ _ _ _ hm
           stage := s
           stage_mem := hsG
           hrmov := rfl }⟩

/-- **The field `cal` of the (3.5) inputs from the finer calibration inputs** (tex 3987–4141,
4909–4972), as `Ms3Eq35.cal_of_inputs`, for a retained package from `RIPrintsM`.
Kind: PROVED (from the inputs). -/
theorem cal_of_inputsM (Q : RetainedPackageM W pr) (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL)
    (hmov : RIMovingInputsM Q cE)
    (hin : ∀ r : RingInstance W, Nonempty (CalRIInputs W vL G₀ r.h r.k (Q.toPackage.uprim r))) :
    ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ r, Nonempty (CalibrationAtPackage Q.toPackage vL G₀ r) :=
  ⟨vL, G₀, hvL, fun r => calibrationAtPackage_of_inputsM Q hmov r (hin r).some⟩

variable {hN : newformLevel (Ecurve ℓ) ≠ 0}

/-- **The moving-prime inputs of the calibration without `h ≠ 0`**, as
`Ms3Eq35.RIMovingInputsT`, for a derived package from `RIPrintsM`. Kind: definition
(a proposition). -/
structure RIMovingInputsTM (Q : RetainedPackageTM W pr hN) (cE : ℕ) : Prop where
  tame : ZInQ.Contrib.OneProof.Ms2Calibration.TameInertiaTwoPower
  deg : ∀ (r : RingInstance W) (s : ℕ),
    Nat.card (NumberField.RingOfIntegers (Q.D r).P.K ⧸ ((Q.D r).P.Ψ.placeR s).asIdeal) =
      (Q.D r).P.Ψ.r s
  trace : ∀ (r : RingInstance W) (s : ℕ), MovingTraceBound ℓ ((Q.D r).P.Ψ.r s) cE

/-- **`h ≠ 0` is PROVED** from the presentation (`√h ≠ 0`), as `Ms3Eq35.RIMovingInputsT.toMoving`.
Kind: PROVED. -/
theorem RIMovingInputsTM.toMovingM {Q : RetainedPackageTM W pr hN} {cE : ℕ}
    (hm : RIMovingInputsTM Q cE) : RIMovingInputsM Q.toRetainedM cE where
  tame := hm.tame
  deg := hm.deg
  trace := hm.trace
  hne r := h_ne_zero_of_presentation (Q.D r).P

end Cal

/-! ### Height-one regularity up to units (`Ms7E6/RegUnit/Unit.lean`) -/

section RegUnit

open IsLocalRing
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (selCx)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (toFracAt toFracAt_injective)
open ZInQ.Contrib.CloudB3RC53.SwitchInputs (SwitchFamily)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Limits (stageIdeal_tendsToZero)
open ZInQ.Manuscript.RC.CoefModules (ActualConj)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.RC53Assist.InnerLimitMoving (IntegralMatrixStageData selmerStages
  derivativeDiagram retainedRestrictionStages)
open ZInQ.Contrib.OneProof.Ms3Eq35 (finrank_eq_two exists_sqrt baseChange_map_conj)
open ZInQ.Contrib.OneProof.Ms7E6
open scoped PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrintsM}

/-- **The identification up to units, over the instance's own field** (tex 4976–4980,
3877–3892), as `Ms7E6.CoordModelUR`, for a retained package from `RIPrintsM`: an address moving
family, a retained limit of it, an integral model of its finite side at `𝔭`, and a unit
`ε ∈ Λ_𝔭^×` with `coord`. Kind: definition (data). -/
structure CoordModelURM (Q : RetainedPackageM W pr) (r : RingInstance W) (P : Ideal Lambda)
    [P.IsPrime] where
  /-- The address's actual moving stage family. -/
  A : AddressMovingFamily ℓ r.h ((Ecurve ℓ).baseChange (Q.D r).P.K)
  /-- Its retained limit. -/
  L : MovingRetainedLimit A.Fam
  /-- The integral model of the finite side at `𝔭`. -/
  Dfin : IntegralMatrixStageData stageIdeal_tendsToZero L.hU
    (algebraMap Lambda (Localization.AtPrime P)) (toFracAt P)
    (selmerStages (derivativeDiagram L.C (retainedRestrictionStages L.D) .finite))
  /-- The unit of `Λ_𝔭` (the choice of basis and generator). -/
  ε : (Localization.AtPrime P)ˣ
  /-- The identification up to the unit. -/
  coord : Dfin.stage.u = toFracAt P ε * Q.toPackage.uprim r

/-- **The Galois-side fields over a model** (tex 4976–5136), as `Ms7E6.GaloisUR`.
Kind: definition (data). -/
structure GaloisURM {Q : RetainedPackageM W pr} {r : RingInstance W} {P : Ideal Lambda}
    [P.IsPrime] (M : CoordModelURM Q r P) where
  /-- The places. -/
  S : Set (HeightOneSpectrum (𝓞 (Q.D r).P.K))
  /-- The actual conjugation. -/
  Cn : ActualConj (Q.D r).P.K S
  /-- Full two-torsion over `S`. -/
  full : HasFullTwoTorsion (Q.D r).P.K S ((Ecurve ℓ).baseChange (Q.D r).P.K)
  /-- The configuration family over `Λ_𝔭`. -/
  Φ : SwitchFamily (ResAt P) (Localization.AtPrime P)
  /-- It is genuine at `𝔭`. -/
  hΦ : IsGenuineFamilyAt P Φ
  /-- The pin. -/
  pin : Nonempty (HomotopyEquiv (selCx (Φ.fibre Φ.actual)).toCC (M.L.finiteFibre P).toCC)
  /-- The nonquadratic switching inputs at the model's own coordinate. -/
  nq : ¬ Φ.quadratic (resAt P) →
    ∃ X : InnerLimitSwitchPinned P Cn (baseChange_map_conj ℓ Cn.κ) M.A Φ (toFracAt P)
      M.Dfin.stage.u, X.stage Φ.actual = M.Dfin.stage
  /-- The quadratic switching inputs at the model's own coordinate, at `(t)` and `(t + 2)` only. -/
  q : ((PowerSeries.X : Lambda) ∈ P ∨ (PowerSeries.X : Lambda) + 2 ∈ P) →
    Φ.quadratic (resAt P) →
    ∃ G : HomologySwitchDataPK Φ (toFracAt P) (resAt P) M.Dfin.stage.u,
      G.stage Φ.actual = M.Dfin.stage

/-- **The faithful-pin clause at the model's own coordinate**, as
`Ms7E6.regularityInputsILPAt_of_unitSplit`. Kind: PROVED. -/
theorem regularityInputsILPAt_of_unitSplitM {Q : RetainedPackageM W pr} {r : RingInstance W}
    {P : Ideal Lambda} [P.IsPrime] (M : CoordModelURM Q r P) (G : GaloisURM M) :
    RegularityInputsILPAt ℓ r.h r.k M.Dfin.stage.u P := by
  refine ⟨G.Φ, G.hΦ, (Q.D r).P.K, inferInstance, inferInstance, G.S, G.Cn,
    (Ecurve ℓ).baseChange (Q.D r).P.K, baseChange_map_conj ℓ G.Cn.κ, inferInstance, G.full,
    rfl, finrank_eq_two (Q.D r).P r.rough.1, exists_sqrt (Q.D r).P, M.A, M.L, M.Dfin, G.pin, ?_⟩
  by_cases hq : G.Φ.quadratic (resAt P)
  · obtain ⟨X, hX⟩ := G.q (ZInQ.Contrib.OneProof.Ms3Eq35.mem_of_quadratic G.hΦ hq) hq
    exact Or.inr ⟨hq, X, hX⟩
  · obtain ⟨X, hX⟩ := G.nq hq
    exact Or.inl ⟨X, hX⟩

/-- **The unit form of the regularity at the package's coordinate from the unit split** at every
height-one `𝔭 ≠ (2)`, as `Ms7E6.regularityInputsILPUnit_of_unitSplit`. Kind: PROVED. -/
theorem regularityInputsILPUnit_of_unitSplitM (Q : RetainedPackageM W pr) (r : RingInstance W)
    (I : Q.toPackage.uprim r ≠ 0 → ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} → ∃ M : CoordModelURM Q r P, Nonempty (GaloisURM M)) :
    RegularityInputsILPUnit ℓ r.h r.k (Q.toPackage.uprim r) := by
  by_cases h0 : Q.toPackage.uprim r = 0
  · exact Or.inl h0
  · refine Or.inr fun P _ hP hne => ?_
    obtain ⟨M, ⟨G⟩⟩ := I h0 P hP hne
    refine ⟨M.ε, ?_⟩
    rw [← M.coord]
    exact regularityInputsILPAt_of_unitSplitM M G

end RegUnit

/-! ### The printed inputs from the calibration book (`Ms7E14/Adapters.lean`) -/

/-- **`RIPrintsM` from the calibration book** (as `Ms7E14.riPrints_of_book`, without Silverman
VII.6.3): the field `h410` is produced from the book's `milneGlobalDimensionTwo`
(`Ms7E14.riPrints_h410_redundant`). Kind: PROVED. -/
theorem riPrintsM_of_book (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps)
    (h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex)
    (h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8)
    (h23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness) :
    RIPrintsM :=
  ⟨Ms7E14.riPrints_h410_redundant B, h51, h28, h23, hlcd, hloc, hglob⟩

/-! ### Agreement with the consumers of `RIPrints` -/

section Agree

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}

/-- The claim-free cores agree (definitional). Kind: PROVED. -/
theorem coreRM_eq {r : RingInstance W} (D : Ms2Retained.RetainedInstanceData W r) :
    coreRM (riPrintsM_of_riPrints pr) D = Ms7E6.coreR pr D :=
  rfl

/-- The text's statements of `Ms3Eq35/Claims.lean` are the ones here. Kind: PROVED. -/
theorem retainedClaimsTM_of {r : RingInstance W} {D : Ms2Retained.RetainedInstanceData W r}
    (hT : RetainedClaimsT pr D) : RetainedClaimsTM (riPrintsM_of_riPrints pr) D :=
  ⟨hT.h0, hT.h3, hT.central⟩

variable {hN : newformLevel (Ecurve ℓ) ≠ 0}

/-- A derived package of `Ms3Eq35/Claims.lean` gives a derived package here. Kind: definition. -/
def retainedPackageTM_of (Q : RetainedPackageT W pr hN) :
    RetainedPackageTM W (riPrintsM_of_riPrints pr) hN where
  D := Q.D
  claims r := retainedClaimsTM_of (Q.claims r)

/-- The two retained packages agree (definitional). Kind: PROVED. -/
theorem retainedPackageTM_of_toRetained (Q : RetainedPackageT W pr hN) :
    (retainedPackageTM_of Q).toRetainedM = retainedPackageM_of pr Q.toRetained :=
  rfl

/-- The two packages of `MsEq35/Package.lean` agree (definitional). Kind: PROVED. -/
theorem retainedPackageTM_of_toPackage (Q : RetainedPackageT W pr hN) :
    (retainedPackageTM_of Q).toRetainedM.toPackage = Q.toRetained.toPackage :=
  rfl

/-- The moving inputs of `Ms3Eq35/Assembly.lean` are the ones here. Kind: PROVED. -/
theorem riMovingInputsTM_of {Q : RetainedPackageT W pr hN} {cE : ℕ}
    (hm : RIMovingInputsT Q cE) : RIMovingInputsTM (retainedPackageTM_of Q) cE :=
  ⟨hm.tame, hm.deg, hm.trace⟩

/-- An identification up to units of `Ms7E6/RegUnit/Unit.lean` gives one here. Kind: definition. -/
def coordModelURM_of {Q : RetainedPackage W pr} {r : RingInstance W}
    {P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda} [P.IsPrime] (M : Ms7E6.CoordModelUR Q r P) :
    CoordModelURM (retainedPackageM_of pr Q) r P where
  A := M.A
  L := M.L
  Dfin := M.Dfin
  ε := M.ε
  coord := M.coord

/-- The Galois-side fields of `Ms7E6/RegUnit/Unit.lean` give the ones here. Kind: definition. -/
def galoisURM_of {Q : RetainedPackage W pr} {r : RingInstance W}
    {P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda} [P.IsPrime] {M : Ms7E6.CoordModelUR Q r P}
    (G : Ms7E6.GaloisUR M) : GaloisURM (coordModelURM_of M) where
  S := G.S
  Cn := G.Cn
  full := G.full
  Φ := G.Φ
  hΦ := G.hΦ
  pin := G.pin
  nq := G.nq
  q := G.q

end Agree

end ZInQ.Contrib.OneProof.Ms7Mx.RSV
