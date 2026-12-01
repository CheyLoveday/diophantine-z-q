import ZInQKernel.Contrib.OneProof.Ms7E6.RegUnit.Unit
import ZInQKernel.Contrib.OneProof.Ms7E6.Assembly

/-!
# The stagewise (3.5) leaf with the regularity up to units of `Λ_𝔭`

Manuscript `diophantine_zq.tex`, (3.5) (tex 2441–2446), the proof of Proposition
`ex:limits-uniform-lower-bound` (tex 4909–5200).

The stagewise leaf `Ms3Interface.Eq35LeafS3` asks `RegularityInputsILP` at the package's
coordinates, and its only consumer (`eq35Target_of_package_large`) reads it through
`u ∈ Λ[1/2]` (`mem_lambdaHalf_of_ILP`). Here:

* `Eq35StagewiseInputs3U pkg`, `Eq35LeafS3U` (definitions): as the originals, with `hreg` at
  `RegularityInputsILPUnit`; **`eq35Target_of_package_largeU`**, **`Eq35LeafS3U.toTarget`**
  (PROVED, the same argument, the regularity through `RegularityInputsILPUnit.mem_lambdaHalf`);
  **`Eq35LeafS3.toU`** (PROVED: the old leaf gives the new one);
* `Eq35InputsE6U W pr hN` (data): the reduced (3.5) inputs (`Eq35InputsE6`) with the regularity
  inputs in the unit split (`CoordModelUR`, `GaloisUR`); **`Eq35InputsE6U.toLeaf`** (PROVED);
  **`Eq35InputsE6.toU`** (definition: the exact inputs give the unit inputs).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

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
open ZInQ.Contrib.OneProof.Ms3Interface (OuterPinnedLarge Eq35LeafS3 Eq35StagewiseInputs3)

attribute [local instance] Nat.fact_prime_two

section Leaf

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **(3.5) from the package with the regularity up to units** (tex 2441–2446, 4909–5202): as
`Ms3Interface.eq35Target_of_package_large`, with the regularity read from
`RegularityInputsILPUnit` (through `u ∈ Λ[1/2]`). Kind: PROVED (from the inputs). -/
theorem eq35Target_of_package_largeU (pkg : RingInstancePackage W) (C₀ : ℤ)
    (h46 : ∀ r, Eq46At W C₀ r (pkg.uprim r))
    (hreg : ∀ r : RingInstance W, RegularityInputsILPUnit ℓ r.h r.k (pkg.uprim r))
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

/-- **The inputs of the stagewise (3.5) leaf with the regularity up to units** (fields as
`Ms3Interface.Eq35StagewiseInputs3`, `hreg` at `RegularityInputsILPUnit`). Kind: definition. -/
structure Eq35StagewiseInputs3U (pkg : RingInstancePackage W) : Prop where
  central : ∀ r, CentralComparison pkg r
  h46 : ∃ C₀ : ℤ, ∀ r, Eq46At W C₀ r (pkg.uprim r)
  hreg : ∀ r : RingInstance W, RegularityInputsILPUnit ℓ r.h r.k (pkg.uprim r)
  hout : ∀ A, OuterPinnedLarge pkg A

end Leaf

/-- **The stagewise (3.5) leaf with the regularity up to units.** Kind: definition. -/
def Eq35LeafS3U (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : (Ecurve ℓ).IsElliptic, ∃ pkg : RingInstancePackage W, Eq35StagewiseInputs3U pkg

/-- **The leaf gives (3.5)** (PROVED, `eq35Target_of_package_largeU`). -/
theorem Eq35LeafS3U.toTarget {ℓ : ℕ} {W : WData ℓ} (h : Eq35LeafS3U ℓ W) : Eq35Target W := by
  obtain ⟨_, pkg, hin⟩ := h
  obtain ⟨C₀, h46⟩ := hin.h46
  exact eq35Target_of_package_largeU pkg C₀ h46 hin.hreg hin.hout

/-- **The old leaf gives the new one** (the exact regularity gives the unit form). Kind: PROVED. -/
theorem Eq35LeafS3.toU {ℓ : ℕ} {W : WData ℓ} (h : Eq35LeafS3 ℓ W) : Eq35LeafS3U ℓ W := by
  obtain ⟨hE, pkg, hin⟩ := h
  exact ⟨hE, pkg, hin.central, hin.h46, fun r => RegularityInputsILP.toUnit (hin.hreg r), hin.hout⟩

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (Ecurve ℓ) ≠ 0}

variable (W pr hN) in
/-- **The reduced (3.5) inputs with the regularity inputs in the unit split** (fields as
`Eq35InputsE6`; `IRU`: at every instance with `u_prim(r) ≠ 0` and every height-one `𝔭 ≠ (2)`, an
integral model whose coordinate is a `Λ_𝔭`-unit multiple of `u_prim(r)` and the Galois-side fields
over it). Kind: definition (data). -/
structure Eq35InputsE6U : Type 1 where
  base : E6Base W pr hN
  cE : ℕ
  vL : ℤ
  G₀ : ℤ
  hvL : 0 ≤ vL
  hmov : ZInQ.Contrib.OneProof.Ms3Eq35.RIMovingInputsT base.Q cE
  hin : ∀ r : RingInstance W,
    Nonempty (ZInQ.Contrib.OneProof.Ms3Eq35.CalRIInputs W vL G₀ r.h r.k
      (base.Q.toRetained.toPackage.uprim r))
  IRU : ∀ r : RingInstance W, base.Q.toRetained.toPackage.uprim r ≠ 0 →
    ∀ (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} → ∃ M : CoordModelUR base.Q.toRetained r P, Nonempty (GaloisUR M)
  houtL : ∀ A, OuterPinnedLarge base.Q.toRetained.toPackage A

/-- **The stagewise leaf with the regularity up to units from the reduced inputs** (PROVED):
`central` from the pinned comparison (`E6Base.central3`), (4.6) from the calibration inputs, the
regularity from the unit split (`regularityInputsILPUnit_of_unitSplit`). -/
theorem Eq35InputsE6U.toLeaf (I : Eq35InputsE6U W pr hN) : Eq35LeafS3U ℓ W := by
  obtain ⟨vL, G₀, hvL, hcal⟩ := ZInQ.Contrib.OneProof.Ms3Eq35.cal_of_inputs I.base.Q.toRetained
    I.cE I.vL I.G₀ I.hvL I.hmov.toMoving I.hin
  exact ⟨inferInstance, I.base.Q.toRetained.toPackage,
    ⟨fun r => (I.base.central3 r).toRep.toComparison,
      ⟨2 * vL + 2 * G₀ + 5, fun r =>
        Eq35Leaf.eq46_of_calibrationModelRI hvL (hcal r).some.model.toRI⟩,
      fun r => regularityInputsILPUnit_of_unitSplit I.base.Q.toRetained r (I.IRU r), I.houtL⟩⟩

/-- **The exact reduced inputs with the split regularity give the unit inputs** (`ε = 1`).
Kind: definition. -/
def Eq35InputsE6U.ofExactSplit (B : E6Base W pr hN) (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL)
    (hmov : ZInQ.Contrib.OneProof.Ms3Eq35.RIMovingInputsT B.Q cE)
    (hin : ∀ r : RingInstance W,
      Nonempty (ZInQ.Contrib.OneProof.Ms3Eq35.CalRIInputs W vL G₀ r.h r.k
        (B.Q.toRetained.toPackage.uprim r)))
    (IS : ∀ (r : RingInstance W) (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime],
      P.height = 1 → P ≠ Ideal.span {2} →
        ∃ M : CoordModelR B.Q.toRetained r P, Nonempty (GaloisR M))
    (houtL : ∀ A, OuterPinnedLarge B.Q.toRetained.toPackage A) : Eq35InputsE6U W pr hN where
  base := B
  cE := cE
  vL := vL
  G₀ := G₀
  hvL := hvL
  hmov := hmov
  hin := hin
  IRU r _ P _ hP hne := by
    obtain ⟨M, ⟨G⟩⟩ := IS r P hP hne
    exact ⟨coordModelUR_of_coordModelR M, ⟨galoisUR_of_galoisR G⟩⟩
  houtL := houtL

end Inputs

end ZInQ.Contrib.OneProof.Ms7E6
