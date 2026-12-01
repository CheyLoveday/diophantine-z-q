import ZInQKernel.Contrib.OneProof.Ms3Eq35.Assembly
import ZInQKernel.Contrib.OneProof.Ms3Interface.StagePins

/-!
# The (3.5) inputs with the outer models pinned on an outer-large set

Manuscript `diophantine_zq.tex`, (3.5) (tex 2441–2446), Lemma 9.1 (tex 4391–4451; the rank bound
is not uniform, tex 4404–4407), the proof of Proposition 9.6 (tex 4927–4964: the outer family of
each sequence, its size fixed "on an outer-large set", tex 4937–4939), Lemma 8.8 (tex 3895–3986).

The outer input of the stagewise (3.5) leaf, `MsEq35.OuterPinnedNoGen pkg A`, asks for ONE family of
retained outer models whose starting model at every companion pair of budget `A` is the package's:
one minimal-model size for every companion pair. The text fixes the size only on an outer-large
set of each sequence. Here:

* `OuterPinnedLarge pkg A` (definition): for every sequence of companion pairs, a family of retained
  outer models with switch data along the sequence whose starting models are the package's on an
  outer-large set of the sequence; `outerPinnedLarge_of_noGen` (PROVED): it is implied by the old
  input;
* `eq35Target_of_package_large` (PROVED): (3.5) from the package, (4.6), regularity and
  `OuterPinnedLarge`, by the same uniform lower bound (`exLimitsUniformLowerBound` asks the
  coordinate identity only eventually along each sequence);
* `Eq35StagewiseInputs3`, `Eq35LeafS3` (definitions), `Eq35LeafS3.toTarget` (PROVED);
* `Eq35InputsAll` (definition, data): the reduced (3.5) inputs (`Ms3Eq35.RetainedPackageT`: the
  stage support pinned to the text's list with the places above `h`, `notBdry` and `corank` from
  the `t = 0` fibre; `cal`, `hreg` from their inputs), the central comparison with the stage pins
  (`CentralComparisonRep3`), and `OuterPinnedLarge`; `Eq35InputsAll.toLeaf` (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Interface

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring Filter
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance mem_lambdaHalf_of_ILP)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedInstanceModel RetainedOuterModels
  RetainedOuterSwitchData)
open ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.OneProof.MsRetarget (CentralComparison)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The outer input with the starting models the package's on an outer-large set of each
sequence** (tex 4936–4964; 4937–4939). Kind: definition. -/
def OuterPinnedLarge (pkg : RingInstancePackage W) (A : ℕ) : Prop :=
  ∀ inst : ℕ → CompanionPair W A,
    ∃ (Pl : Type) (T : RetainedOuterModels OO (FractionRing OO) (CompanionPair W A) Pl),
      (∀ᶠ j in (Filter.hyperfilter ℕ : Filter ℕ),
        (⟨T.nOf [], T.model (inst j) []⟩ : Σ n, RetainedInstanceModel OO (FractionRing OO) n) =
          ⟨pkg.n (inst j).toRingInstance, pkg.X (inst j).toRingInstance⟩) ∧
      RetainedOuterSwitchData (Filter.hyperfilter ℕ) (2 : OO) T inst

/-- **The old outer input gives the new one** (PROVED): one family for every sequence, the
starting models the package's everywhere. -/
theorem outerPinnedLarge_of_noGen {pkg : RingInstancePackage W} {A : ℕ}
    (h : OuterPinnedNoGen pkg A) : OuterPinnedLarge pkg A := by
  obtain ⟨Pl, T, hpin, hsw⟩ := h
  exact fun inst => ⟨Pl, T, Eventually.of_forall fun j => hpin (inst j), hsw inst⟩

/-- **(3.5) from the package with the outer models pinned on an outer-large set** (tex 2441–2446,
4909–5202): as `eq35Target_of_package_noGen`, with `C_R(E, A) = C + C₀ + 2A`; the outer coordinate
identity is used only eventually along each sequence. Kind: PROVED (from the inputs). -/
theorem eq35Target_of_package_large (pkg : RingInstancePackage W) (C₀ : ℤ)
    (h46 : ∀ r, Eq46At W C₀ r (pkg.uprim r))
    (hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (pkg.uprim r))
    (hout : ∀ A, OuterPinnedLarge pkg A) : Eq35Target W := by
  intro A
  obtain ⟨C, -, hC⟩ := exLimitsUniformLowerBound vO iotaO valuationOfO_genuine A
    (fun i : CompanionPair W A => pkg.uprim i.toRingInstance)
    (fun inst => by
      obtain ⟨Pl, T, hpin, hsw⟩ := hout A inst
      refine ⟨0, ((hsw.toGenuine injective_algebraMap_OO).toOuterSwitchData
        injective_algebraMap_OO isPiAdicOn_two_vO 0).toProcess vO _, [], ?_⟩
      filter_upwards [hpin] with j hj
      change vO ((T.toGenuine (2 : OO) injective_algebraMap_OO).model (inst j) []).coordOf =
        vO (iotaO (pkg.uprim (inst j).toRingInstance))
      rw [T.toGenuine_coordOf injective_algebraMap_OO (inst j) []]
      have hc := congrArg
        (fun p : Σ n, RetainedInstanceModel OO (FractionRing OO) n => p.2.coord) hj
      simp only at hc
      rw [hc, pkg.iotaO_uprim])
    (fun i => (eq35RegularHyp_iff_mem_lambdaHalf _).mpr
      (mem_lambdaHalf_of_ILP (hreg i.toRingInstance)))
  refine ⟨(C : ℤ) + (C₀ + 2 * (A : ℤ)), ?_⟩
  intro h k' hprep hrank hrough hω
  obtain ⟨uh, huh, -, h35⟩ := hC ⟨h, k', hprep, hrank, hrough, hω⟩
  obtain ⟨t, err, ht, herr, hv⟩ := h46 ⟨h, k', hprep, hrank, hrough⟩ uh huh
  obtain ⟨hne, hval⟩ := v2_eq_coe_iff.mp hv
  have hcard : k'.natAbs.primeFactors.card ≤ A := by
    have := card_primeFactors_natAbs k'
    omega
  have h46' : |Padic.valuation (centralSpecialization uh) -
      (2 * W.jrc h k' - 4 * (ZInQ.Manuscript.RC.omega h : ℤ) - sFun ℓ h - sFun ℓ (h * k') -
        ∑ p ∈ k'.natAbs.primeFactors, (t p : ℤ))| ≤ C₀ := by
    rw [hval]
    convert herr using 2
    ring
  have key := h35 (W.jrc h k') (ZInQ.Manuscript.RC.omega h : ℤ) (sFun ℓ h) (sFun ℓ (h * k')) C₀
    k'.natAbs.primeFactors (fun p => (t p : ℤ)) hne
    (fun p _ => ⟨Int.natCast_nonneg _, by exact_mod_cast ht p⟩) hcard h46'
  linarith

/-- **The inputs of the stagewise (3.5) leaf with the outer input of the text** (fields as
`MsRetarget.Eq35StagewiseInputs`, `hout` at `OuterPinnedLarge`). Kind: definition. -/
structure Eq35StagewiseInputs3 (pkg : RingInstancePackage W) : Prop where
  central : ∀ r, CentralComparison pkg r
  h46 : ∃ C₀ : ℤ, ∀ r, Eq46At W C₀ r (pkg.uprim r)
  hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (pkg.uprim r)
  hout : ∀ A, OuterPinnedLarge pkg A

omit [(Ecurve ℓ).IsElliptic] in
/-- **The stagewise (3.5) leaf with the outer input of the text.** Kind: definition. -/
def Eq35LeafS3 (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : (Ecurve ℓ).IsElliptic, ∃ pkg : RingInstancePackage W, Eq35StagewiseInputs3 pkg

omit [(Ecurve ℓ).IsElliptic] in
/-- **The leaf gives (3.5)** (PROVED, `eq35Target_of_package_large`). -/
theorem Eq35LeafS3.toTarget (h : Eq35LeafS3 ℓ W) : Eq35Target W := by
  obtain ⟨_, pkg, hin⟩ := h
  obtain ⟨C₀, h46⟩ := hin.h46
  exact eq35Target_of_package_large pkg C₀ h46 hin.hreg hin.hout

/-- **The (3.5) inputs with every reduced field and the outer input of the text**: the derived
retained package `Q` (stage support of the text with the places above `h`; `resH0`, `resH3`,
`notBdry`, `corank` PROVED from the stage statements and the `t = 0` fibre facts), the central
comparison with the repair matrices pinned to the stage models and the comparisons to the stage
composites (`CentralComparisonRep3`), the calibration inputs, the regularity inputs at the
height-one primes, and the outer input `OuterPinnedLarge`. Kind: definition (data). -/
structure Eq35InputsAll (W : WData ℓ) (pr : RIPrints) (hN : newformLevel (Ecurve ℓ) ≠ 0) :
    Type 1 where
  Q : Ms3Eq35.RetainedPackageT W pr hN
  central3 : ∀ r, CentralComparisonRep3 Q.toRetained.toPackage r
  cE : ℕ
  vL : ℤ
  G₀ : ℤ
  hvL : 0 ≤ vL
  hmov : Ms3Eq35.RIMovingInputsT Q cE
  hin : ∀ r : RingInstance W,
    Nonempty (Ms3Eq35.CalRIInputs W vL G₀ r.h r.k (Q.toRetained.toPackage.uprim r))
  IR : ∀ (r : RingInstance W) (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime],
    P.height = 1 → P ≠ Ideal.span {2} → Nonempty (Ms3Eq35.RegPrimeInputs Q.toRetained r P)
  houtL : ∀ A, OuterPinnedLarge Q.toRetained.toPackage A

/-- **The stagewise leaf from `Eq35InputsAll`** (PROVED): `central` from the pinned comparison
(`CentralComparisonRep3.toRep`, `CentralComparisonRep.toComparison`), (4.6) with
`C₀ = 2 v₂L + 2 G₀ + 5` from the calibration inputs (`Ms3Eq35.cal_of_inputs`,
`eq46_of_calibrationModelRI`), the regularity from `Ms3Eq35.hreg_of_regPrimeInputs`. -/
theorem Eq35InputsAll.toLeaf {pr : RIPrints} {hN : newformLevel (Ecurve ℓ) ≠ 0}
    (I : Eq35InputsAll W pr hN) : Eq35LeafS3 ℓ W := by
  obtain ⟨vL, G₀, hvL, hcal⟩ := Ms3Eq35.cal_of_inputs I.Q.toRetained I.cE I.vL I.G₀ I.hvL
    I.hmov.toMoving I.hin
  exact ⟨inferInstance, I.Q.toRetained.toPackage,
    ⟨fun r => (I.central3 r).toRep.toComparison,
      ⟨2 * vL + 2 * G₀ + 5, fun r =>
        Eq35Leaf.eq46_of_calibrationModelRI hvL (hcal r).some.model.toRI⟩,
      Ms3Eq35.hreg_of_regPrimeInputs I.Q.toRetained I.IR, I.houtL⟩⟩

end ZInQ.Contrib.OneProof.Ms3Interface
