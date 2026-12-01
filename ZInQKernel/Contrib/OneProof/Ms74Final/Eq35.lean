import ZInQKernel.Contrib.OneProof.Ms74Final.Inputs

/-!
# Theorem 5.3, edition MS7.4: the outer input of (3.5), narrowed to the starting valuations

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446), the proof of Proposition
`ex:limits-uniform-lower-bound` (tex 4909–5202; the outer family of a sequence, tex 4936–4964).

The outer input of edition MS7.2, `Ms3Interface.OuterPinnedLarge pkg A`, asks along every sequence
of
companion pairs of budget `A` for a family of retained outer models with switch data whose starting
model (size and model) is the package's on an outer-large set. Its only consumer,
`Ms7E6.eq35Target_of_package_largeU`, reads that pin only through the valuation of the starting
coordinate: it needs `v(coord of the starting model) = v(ι(u_prim))` eventually along the sequence.
Here:

* `OuterValLarge pkg A` (definition): `OuterPinnedLarge` with the exact starting-model equality
  replaced by the eventual equality of the starting-coordinate valuations;
  `outerValLarge_of_pinnedLarge` (PROVED): the old input gives the new one;
* `eq35Target_of_package_largeV` (PROVED): (3.5) from the package, (4.6), the regularity up to units
  and `OuterValLarge`, by the argument of `Ms7E6.eq35Target_of_package_largeU`;
* `Eq35StagewiseInputs3V`, `Eq35LeafS3V` (definitions), `Eq35LeafS3V.toTarget`,
  `Eq35LeafS3U.toV` (PROVED);
* `Eq35InputsMS74` (definition, data): the fields of `Ms7Final.Eq35InputsMS7` with `houtV` in place
  of `houtL`; `Eq35InputsMS74.toLeaf`, `Eq35InputsMS74.toTarget` (PROVED);
  `Eq35InputsMS7.toMS74` (definition): the old inputs give the new ones.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms74Final

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring Filter
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedInstanceModel RetainedOuterModels
  RetainedOuterSwitchData)
open ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.OneProof.MsRetarget (CentralComparison)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms3Interface (OuterPinnedLarge)
open ZInQ.Contrib.OneProof.Ms7E6
open ZInQ.Contrib.OneProof.Ms7Final (Eq35InputsMS7)

attribute [local instance] Nat.fact_prime_two

section Leaf

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The outer input with the starting coordinates of the package's valuation on an outer-large
set of each sequence** (tex 4936–4964): along every sequence of companion pairs of budget `A`, a
family of retained outer models with switch data whose starting coordinate has, eventually along
the sequence, the valuation of `ι(u_prim)`. Kind: definition. -/
def OuterValLarge (pkg : RingInstancePackage W) (A : ℕ) : Prop :=
  ∀ inst : ℕ → CompanionPair W A,
    ∃ (Pl : Type) (T : RetainedOuterModels OO (FractionRing OO) (CompanionPair W A) Pl),
      (∀ᶠ j in (Filter.hyperfilter ℕ : Filter ℕ),
        vO ((T.toGenuine (2 : OO) injective_algebraMap_OO).model (inst j) []).coordOf =
          vO (iotaO (pkg.uprim (inst j).toRingInstance))) ∧
      RetainedOuterSwitchData (Filter.hyperfilter ℕ) (2 : OO) T inst

/-- **The outer input of edition MS7.2 gives the new one** (PROVED): equal starting models have
equal starting coordinates. -/
theorem outerValLarge_of_pinnedLarge {pkg : RingInstancePackage W} {A : ℕ}
    (h : OuterPinnedLarge pkg A) : OuterValLarge pkg A := by
  intro inst
  obtain ⟨Pl, T, hpin, hsw⟩ := h inst
  refine ⟨Pl, T, ?_, hsw⟩
  filter_upwards [hpin] with j hj
  rw [T.toGenuine_coordOf injective_algebraMap_OO (inst j) []]
  have hc := congrArg
    (fun p : Σ n, RetainedInstanceModel OO (FractionRing OO) n => p.2.coord) hj
  simp only at hc
  rw [hc, pkg.iotaO_uprim]

/-- **(3.5) from the package with the starting valuations pinned on an outer-large set**
(tex 2441–2446, 4909–5202): the argument of `Ms7E6.eq35Target_of_package_largeU`, with the outer
coordinate identity read from `OuterValLarge`. Kind: PROVED (from the inputs). -/
theorem eq35Target_of_package_largeV (pkg : RingInstancePackage W) (C₀ : ℤ)
    (h46 : ∀ r, Eq46At W C₀ r (pkg.uprim r))
    (hreg : ∀ r : RingInstance W, RegularityInputsILPUnit ℓ r.h r.k (pkg.uprim r))
    (hout : ∀ A, OuterValLarge pkg A) : Eq35Target W := by
  intro A
  obtain ⟨C, -, hC⟩ := exLimitsUniformLowerBound vO iotaO valuationOfO_genuine A
    (fun i : CompanionPair W A => pkg.uprim i.toRingInstance)
    (fun inst => by
      obtain ⟨Pl, T, hpin, hsw⟩ := hout A inst
      exact ⟨0, ((hsw.toGenuine injective_algebraMap_OO).toOuterSwitchData
        injective_algebraMap_OO isPiAdicOn_two_vO 0).toProcess vO _, [], hpin⟩)
    (fun i => (eq35RegularHyp_iff_mem_lambdaHalf _).mpr
      (hreg i.toRingInstance).mem_lambdaHalf)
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

/-- **The inputs of the stagewise (3.5) leaf with the narrowed outer input** (fields as
`Ms7E6.Eq35StagewiseInputs3U`, `hout` at `OuterValLarge`). Kind: definition. -/
structure Eq35StagewiseInputs3V (pkg : RingInstancePackage W) : Prop where
  central : ∀ r, CentralComparison pkg r
  h46 : ∃ C₀ : ℤ, ∀ r, Eq46At W C₀ r (pkg.uprim r)
  hreg : ∀ r : RingInstance W, RegularityInputsILPUnit ℓ r.h r.k (pkg.uprim r)
  hout : ∀ A, OuterValLarge pkg A

end Leaf

/-- **The stagewise (3.5) leaf with the narrowed outer input.** Kind: definition. -/
def Eq35LeafS3V (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : (Ecurve ℓ).IsElliptic, ∃ pkg : RingInstancePackage W, Eq35StagewiseInputs3V pkg

/-- **The leaf gives (3.5)** (PROVED, `eq35Target_of_package_largeV`). -/
theorem Eq35LeafS3V.toTarget {ℓ : ℕ} {W : WData ℓ} (h : Eq35LeafS3V ℓ W) : Eq35Target W := by
  obtain ⟨_, pkg, hin⟩ := h
  obtain ⟨C₀, h46⟩ := hin.h46
  exact eq35Target_of_package_largeV pkg C₀ h46 hin.hreg hin.hout

/-- **The leaf of edition MS7.2 gives the new one** (PROVED). -/
theorem Eq35LeafS3U.toV {ℓ : ℕ} {W : WData ℓ} (h : Eq35LeafS3U ℓ W) : Eq35LeafS3V ℓ W := by
  obtain ⟨hE, pkg, hin⟩ := h
  exact ⟨hE, pkg, hin.central, hin.h46, hin.hreg,
    fun A => outerValLarge_of_pinnedLarge (hin.hout A)⟩

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The reduced (3.5) inputs of edition MS7.4** (definition, data): the fields of
`Ms7Final.Eq35InputsMS7`, with the outer input `houtV : ∀ A, OuterValLarge …` in place of
`houtL : ∀ A, OuterPinnedLarge …`. -/
structure Eq35InputsMS74 (hℓ : 0 < ℓ) : Type 1 where
  /-- the base (Lemma 8.8 on the claim-free core, the stage prints) -/
  base : E6Base W pr hN
  /-- the moving constant -/
  cE : ℕ
  /-- the valuation of the fixed multiplier -/
  vL : ℤ
  /-- it is nonnegative -/
  hvL : 0 ≤ vL
  /-- the moving inputs -/
  hmov : ZInQ.Contrib.OneProof.Ms3Eq35.RIMovingInputsT base.Q cE
  /-- the ring-instance calibration on the genuine invariants, at `h ≠ 0` (tex 4022–4141) -/
  hinGM : ∀ r : RingInstance W, ∀ hne : r.h ≠ 0,
    Nonempty (Ms7E5.RingInstance.CalRIInputsGM W hℓ vL r.h r.k hne
      (base.Q.toRetained.toPackage.uprim r))
  /-- the regularity identification up to units of `Λ_𝔭` (unit split) -/
  IRU : ∀ r : RingInstance W, base.Q.toRetained.toPackage.uprim r ≠ 0 →
    ∀ (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} → ∃ M : CoordModelUR base.Q.toRetained r P, Nonempty (GaloisUR M)
  /-- the outer input, at the starting valuations -/
  houtV : ∀ A, OuterValLarge base.Q.toRetained.toPackage A

/-- **The stagewise leaf from the inputs of edition MS7.4** (PROVED): as
`Ms7Final.Eq35InputsMS7.toLeaf` (`hin` with `G₀ = 8` from `Ms7E13.hin_of_inputsG_elem`; `central`,
(4.6) and the regularity as in `Ms7E6.Eq35InputsE6U.toLeaf`), the outer input `houtV`. -/
theorem Eq35InputsMS74.toLeaf {hℓ : 0 < ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS74 W pr hN hℓ) : Eq35LeafS3V ℓ W := by
  obtain ⟨vL, G₀, hvL, hcal⟩ := ZInQ.Contrib.OneProof.Ms3Eq35.cal_of_inputs I.base.Q.toRetained
    I.cE I.vL 8 I.hvL I.hmov.toMoving
    (Ms7E13.hin_of_inputsG_elem hℓ hMW
      (fun r => I.base.Q.toRetained.toPackage.uprim r) (fun r hne => ⟨(I.hinGM r hne).some.toG⟩)
      (Ms7Final.SweepA.ringInstance_h_zero_branch _))
  exact ⟨inferInstance, I.base.Q.toRetained.toPackage,
    ⟨fun r => (I.base.central3 r).toRep.toComparison,
      ⟨2 * vL + 2 * G₀ + 5, fun r =>
        Eq35Leaf.eq46_of_calibrationModelRI hvL (hcal r).some.model.toRI⟩,
      fun r => regularityInputsILPUnit_of_unitSplit I.base.Q.toRetained r (I.IRU r), I.houtV⟩⟩

/-- **(3.5) from the inputs of edition MS7.4** (PROVED). -/
theorem Eq35InputsMS74.toTarget {hℓ : 0 < ℓ}
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (I : Eq35InputsMS74 W pr hN hℓ) : Eq35Target W :=
  (I.toLeaf hMW).toTarget

/-- **The inputs of edition MS7.2 give the new ones** (definition): every field passed through,
`houtV` from `houtL` by `outerValLarge_of_pinnedLarge`. -/
def Eq35InputsMS7.toMS74 {hℓ : 0 < ℓ} (I : Eq35InputsMS7 W pr hN hℓ) :
    Eq35InputsMS74 W pr hN hℓ where
  base := I.base
  cE := I.cE
  vL := I.vL
  hvL := I.hvL
  hmov := I.hmov
  hinGM := I.hinGM
  IRU := I.IRU
  houtV A := outerValLarge_of_pinnedLarge (I.houtL A)

end Inputs

end ZInQ.Contrib.OneProof.Ms74Final
