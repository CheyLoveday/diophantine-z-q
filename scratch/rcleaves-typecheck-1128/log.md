# rcleaves-typecheck-1128 results log

Base: main b8f901a1d106686d4d7fc9d7c84fbaf2ffadf442, branch wip/rcleaves-typecheck-1128.

## Inputs

All seven md5s match the brief:

| file | md5 | status |
|---|---|---|
| keys.md | 21fabf6aa11646eba97a75d72da1af47 | OK |
| rc-steps.tsv | 2716cb44c70a51300256852aaa4a6132 | OK |
| scan-report.md | f53e07d5e3ef87e80cab256650a4b873 | OK |
| scan-log.md | e3dc1b5b1ffbf8d98bcc1f2b705e3c93 | OK |
| scan-verdict.md | 71f7f0e1676f0a2f4ce66b43cbcd7c2f | OK |
| skeptic-check-1128.md | 1cc78262a1439b386b569b7dea03577f | OK |

## Package state

`.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean` exists; aesop, batteries, importGraph,
LeanSearchClient, plausible, proofwidgets, Qq have build/lib/lean. Cli has no build dir (a lake-exe
dependency of importGraph, not imported by any Lean module). Toolchain leanprover/lean4:v4.35.0.

## Builds

Command for every build (from the worktree root):
`LEAN_NUM_THREADS=4 systemd-run --user --scope -q -p CPUQuota=1600% -p MemoryMax=60G nice lake build TARGET`

### Build 1: ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves

Host before: load 3.2, 157 GB available. No own Lean process running. Output: warnings only (deprecations,
unused simp args, module-system notices); no `error`. Tail:

```
✔ [11553/11553] Built ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves (6.0s)
Build completed successfully (11553 jobs).
EXIT 0
```

### Build 2: ZInQKernel.Contrib.OneProof.RC.BaseZeroAssembly.Coordinate47

No `error` in the output. Tail:

```
Build completed successfully (10418 jobs).
EXIT 0
```

### Build 3: ZInQKernel.Contrib.OneProof.RC.BaseZeroLimit.Central

No `error` in the output. Tail:

```
Build completed successfully (10373 jobs).
EXIT 0
```

### Build 4: ZInQKernel.Contrib.OneProof.RC.Wiring.InnerLimitAddressPin

No `error` in the output. Tail:

```
Build completed successfully (10986 jobs).
EXIT 0
```

### Build 5: ZInQKernel.Contrib.OneProof.RC.Wiring.GenuineEq35ILP

No `error` in the output. Tail:

```
Build completed successfully (10992 jobs).
EXIT 0
```

### Build 6: ZInQKernel.Contrib.OneProof.RC.Wiring.GenuineSwitchPKNonVacuity

No `error` in the output. Tail:

```
Build completed successfully (10457 jobs).
EXIT 0
```

## Checks

Command for every check (from the worktree root): `LEAN_NUM_THREADS=4 systemd-run --user --scope -q -p CPUQuota=1600% -p MemoryMax=60G nice lake env lean FILE`, FILE in a scratch directory outside the repository (written below as `<scratch>/NAME`). Host load stayed below 10 and available memory above 150 GB before every run; no own Lean process was running.

### c01_R1R2.lean

```lean
import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves
import ZInQKernel.Contrib.OneProof.RC.Wiring.InnerLimitAddressPin
import ZInQKernel.Contrib.OneProof.RC.Wiring.GenuineEq35ILP
import ZInQKernel.Contrib.OneProof.RC.Wiring.GenuineSwitchPKNonVacuity

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open ZInQ.Manuscript.RC.Uniform (Lambda lambdaHalfToFrac)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (SelData selCx)

/-- The collapse condition `E` of `GenuineSwitchCollapse.lean`, verbatim from
`regularityInputsGPK_iff_of_unitFibre`'s hypothesis. -/
def HypE : Prop := ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} →
      (2 : ResAt P) ≠ 0 ∧ ∃ F : SelData (ResAt P), IsGaloisSelData F ∧
        Nonempty (HomotopyEquiv (selCx F).toCC (unitFibre P))

-- c01a: R1's form feeds both consumer sites of `rcSteps_of_leaves` (Leaves.lean:722, :725-727)
example (P : Prints) (hA : GenusOdd.ArtinFactorization) {ℓ : ℕ} (W : WData ℓ)
    (hq : PostLeaves W) (hI : PrimRegularityInputsILP W.toRCData) :
    HeightOneTarget W.toRCData ∧ BaseZeroTarget W.toRCData :=
  ⟨heightOneTarget_of_ILP _ hI (commonCoordinateTarget_of_NF hq.common_coordinate),
   baseZeroTarget_of_LF P (commonCoordinateInputsLF_of_NF hq.common_coordinate)
      (primRegularityInputs_of_ILP _ hI) (baseZeroLeafInputs_of_text hA hq.base_zero)⟩

-- c01b: both forms give PrimRegularityInputs
example {ℓ : ℕ} (D : RCData ℓ) : PrimRegularityInputsHPK D → PrimRegularityInputs D :=
  primRegularityInputs_of_HPK D
example {ℓ : ℕ} (D : RCData ℓ) : PrimRegularityInputsILP D → PrimRegularityInputs D :=
  primRegularityInputs_of_ILP D

-- c01c: under E, the HPK clause is exactly u ∈ Λ[1/2]
theorem regularityInputsHPK_iff_of_E (hE : HypE) (u : FractionRing Lambda) :
    RegularityInputsHPK u ↔ u ∈ lambdaHalfToFrac.range :=
  ⟨fun h => h.mem_lambdaHalf,
   fun hu => regularity_GPK_to_HPK ((regularityInputsGPK_iff_of_unitFibre hE u).mpr hu)⟩

-- c01d: under E, PrimRegularityInputs → PrimRegularityInputsHPK (so HPK ↔ PrimRegularityInputs)
theorem primHPK_of_prim_of_E (hE : HypE) {ℓ : ℕ} (D : RCData ℓ) (h : PrimRegularityInputs D) :
    PrimRegularityInputsHPK D := by
  intro Co Ce F hF x
  obtain ⟨u, hT, hu⟩ := exists_isTExpansion_of_inLamHalf ((primRegularityInputs_iff D).mp h Co Ce F hF x)
  exact ⟨u, hT, (regularityInputsHPK_iff_of_E hE u).mpr hu⟩

-- c01e: under E, ILP → HPK, pointwise and at the leaf
theorem regularityInputsHPK_of_ILP_of_E (hE : HypE) {ℓ : ℕ} {h k : ℤ} {u : FractionRing Lambda}
    (hI : RegularityInputsILP ℓ h k u) : RegularityInputsHPK u :=
  (regularityInputsHPK_iff_of_E hE u).mpr hI.mem_lambdaHalf
theorem primHPK_of_ILP_of_E (hE : HypE) {ℓ : ℕ} (D : RCData ℓ) (hI : PrimRegularityInputsILP D) :
    PrimRegularityInputsHPK D :=
  primHPK_of_prim_of_E hE D (primRegularityInputs_of_ILP D hI)

-- c01f: R2. Both eq35 forms give the common form RL; under E, RL → R (so R ↔ RL) and RP → R
example {ℓ : ℕ} (W : WData ℓ) : Eq35InputsGenuineABoundedR W → Eq35InputsGenuineABoundedRL W :=
  Eq35InputsGenuineABoundedR.toRL W
example {ℓ : ℕ} (W : WData ℓ) : Eq35InputsGenuineABoundedRP W → Eq35InputsGenuineABoundedRL W :=
  Eq35InputsGenuineABoundedRP.toRL W
theorem eq35R_of_RL_of_E (hE : HypE) {ℓ : ℕ} (W : WData ℓ) (hin : Eq35InputsGenuineABoundedRL W) :
    Eq35InputsGenuineABoundedR W := by
  obtain ⟨uprim, C₀, hreg, h46, hout⟩ := hin
  exact ⟨uprim, C₀, fun h k' hp hr hro => (regularityInputsHPK_iff_of_E hE _).mpr (hreg h k' hp hr hro),
    h46, hout⟩
theorem eq35R_of_RP_of_E (hE : HypE) {ℓ : ℕ} (W : WData ℓ) (hin : Eq35InputsGenuineABoundedRP W) :
    Eq35InputsGenuineABoundedR W :=
  eq35R_of_RL_of_E hE W (Eq35InputsGenuineABoundedRP.toRL W hin)
-- R2's consumer
example {ℓ : ℕ} (W : WData ℓ) (hin : Eq35InputsGenuineABoundedRP W) : Eq35Target W :=
  eq35Target_of_inputsARP W hin

#print axioms primHPK_of_ILP_of_E
#print axioms eq35R_of_RP_of_E

end ZInQ.Manuscript.RC.Wiring
```

Output:

```
'ZInQ.Manuscript.RC.Wiring.primHPK_of_ILP_of_E' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZInQ.Manuscript.RC.Wiring.eq35R_of_RP_of_E' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT 0
```

### c02_S15S16.lean

```lean
import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves
import ZInQKernel.Contrib.OneProof.RC.Wiring.InnerLimitAddressPin
import ZInQKernel.Contrib.OneProof.RC.CoefModules.Collapse

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open CategoryTheory Module NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Uniform (Lambda lambdaHalfToFrac)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (SelData selCx)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Manuscript.RC.SelmerComplex (GKS galoisSelData GaloisLocalConditions)

-- c02a: the two tree statements, as stated
example (u : FractionRing Lambda) : CoefModules.RegularityInputsActual u ↔ u = 0 :=
  CoefModules.regularityInputsActual_iff u
example {k : Type} [Field k] {A F : Type} [CommRing A] [Field F] {Φ : SwitchFamily k A}
    {ι : A →+* F} {ρ : A →+* k} (hι : Function.Injective ι) (u : F)
    (h0 : finrank k ((selCx (Φ.fibre Φ.actual)).toCC.homology 1) = 0) :
    IsEmpty (GenuineSwitchDataPK Φ ι ρ u) :=
  isEmpty_genuineSwitchDataPK_of_h1_eq_zero hι u h0

-- c02b: homology-level data force H¹ of the actual fibre to be nonzero
theorem HomologySwitchDataPK.one_le_h1' {k : Type} [Field k] {A F : Type} [CommRing A] [Field F]
    {Φ : SwitchFamily k A} {ι : A →+* F} {ρ : A →+* k} {u : F} (hι : Function.Injective ι)
    (G : HomologySwitchDataPK Φ ι ρ u) :
    1 ≤ finrank k ((selCx (Φ.fibre Φ.actual)).toCC.homology 1) := by
  rw [← fiberDim_eq_h1 k A F ι ρ (G.stage Φ.actual) (Φ.fibre Φ.actual) ⟨G.model Φ.actual⟩]
  obtain ⟨i, hi⟩ := G.class_ne_zero Φ.actual Reach.start
  exact TwoTermStage.one_le_fiberDim_of_ne_zero hι ρ _ fun h => hi (congrFun h i)

/-- The current field's clause tied to 2-power-torsion actual fibres (as `RegularityInputsActual`,
with `HomologySwitchDataPK` in place of `GenuineSwitchData`). -/
def RegularityInputsHPKActual (u : FractionRing Lambda) : Prop :=
  u = 0 ∨ ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} →
    ∃ Φ : SwitchFamily (ResAt P) (Localization.AtPrime P), IsGenuineFamilyAt P Φ ∧
      (∃ (K : Type) (_ : Field K) (_ : NumberField K) (S : Set (HeightOneSpectrum (𝓞 K)))
        (M : Type) (_ : AddCommGroup M) (_ : Module (ResAt P) M)
        (_ : DistribMulAction (GKS K S) M) (_ : SMulCommClass (GKS K S) (ResAt P) M)
        (_ : TopologicalSpace M) (_ : ContinuousAdd M) (_ : ContinuousConstSMul (ResAt P) M)
        (_ : ContinuousSMul (GKS K S) M) (Δ : GaloisLocalConditions K S (ResAt P) M) (n : ℕ),
        (∀ m : M, (2 ^ n : ℕ) • m = 0) ∧ (∀ v (n : ℤ), Function.Injective ((Δ.i v).f n n rfl)) ∧
          Φ.fibre Φ.actual = galoisSelData K S (ResAt P) M Δ) ∧
      Nonempty (HomologySwitchDataPK Φ (UniformSwitch.toFracAt P) (resAt P) u)

-- c02c: the trap reaches the current form once it is tied to the finite data
theorem regularityInputsHPKActual_iff (u : FractionRing Lambda) :
    RegularityInputsHPKActual u ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | h
  · exact h
  · have hP := CoefModules.height_span_X
    have hne := CoefModules.span_X_ne_span_two
    obtain ⟨Φ, -, ⟨K, _, _, S, M, _, _, _, _, _, _, _, _, Δ, n, hM, hΔ, hΦ⟩, ⟨G⟩⟩ :=
      h (Ideal.span {(PowerSeries.X : Lambda)}) hP hne
    have := CoefModules.subsingleton_of_two_pow_smul (CoefModules.two_ne_zero_resAt _ hP hne) M n hM
    have h1 := G.one_le_h1' (UniformSwitch.toFracAt_injective _)
    rw [hΦ] at h1
    have := homology_subsingleton_of_X _ 1 (CoefModules.subsingleton_selCx_galois K S M Δ hΔ 1)
    rw [Module.finrank_zero_of_subsingleton] at h1
    omega

-- c02d: the ILP clause at a prime forces H¹ ≠ 0 of the pinned finite fibre
theorem RegularityInputsILPAt.one_le_h1_finiteFibre {ℓ : ℕ} {h k : ℤ} {u : FractionRing Lambda}
    {P : Ideal Lambda} [P.IsPrime] (hI : RegularityInputsILPAt ℓ h k u P) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (W : WeierstrassCurve K) (_ : W.IsElliptic)
      (Fam : MovingStageFamily W) (L : MovingRetainedLimit Fam),
      1 ≤ finrank (ResAt P) ((L.finiteFibre P).toCC.homology 1) := by
  obtain ⟨Φ, -, K, _, _, S, Cn, W, hW, _, _, -, -, -, A, L, Dfin, ⟨e⟩, hb⟩ := hI
  refine ⟨K, inferInstance, inferInstance, W, inferInstance, A.Fam, L, ?_⟩
  rcases hb with ⟨X, -⟩ | ⟨-, G, -⟩
  · rw [← X.fiberDim_eq_pinned _ e]
    obtain ⟨i, hi⟩ := X.class_ne_zero Φ.actual Reach.start
    exact TwoTermStage.one_le_fiberDim_of_ne_zero (UniformSwitch.toFracAt_injective P) _ _
      fun h => hi (congrFun h i)
  · rw [← ((e.toHomologyIso 1).toLinearEquiv).finrank_eq]
    exact G.one_le_h1' (UniformSwitch.toFracAt_injective P)

-- c02e: so `RegularityInputsILP` with `u ≠ 0` needs, at every height-one 𝔭 ≠ (2), a retained limit
-- whose finite fibre at 𝔭 has nonzero H¹
theorem RegularityInputsILP.need {ℓ : ℕ} {h k : ℤ} {u : FractionRing Lambda}
    (hI : RegularityInputsILP ℓ h k u) (hu : u ≠ 0) :
    ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (W : WeierstrassCurve K) (_ : W.IsElliptic)
        (Fam : MovingStageFamily W) (L : MovingRetainedLimit Fam),
        1 ≤ finrank (ResAt P) ((L.finiteFibre P).toCC.homology 1) := by
  rcases hI with h0 | hI
  · exact absurd h0 hu
  · intro P _ hP hne
    exact (hI P hP hne).one_le_h1_finiteFibre

-- c02f: S16, the range of the x = 0 clause of the current field: every final family, address 0
example {ℓ : ℕ} (D : RCData ℓ) (h : PrimRegularityInputsHPK D) :
    ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      ∃ u : FractionRing Lambda, IsTExpansion u (D.uPrim F 0) ∧ RegularityInputsHPK u :=
  fun Co Ce F hF => h Co Ce F hF 0

/-- R6: the x = 0 clause asked only under full two-primary Selmer corank one over `K = ℚ(√k)`. -/
def PrimRegularityInputsHPKR6 {ℓ : ℕ} (D : RCData ℓ) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → ∀ x : Addr F.b,
    (x = 0 → SelmerCorankOneOverK ℓ D.kfin) →
    ∃ u : FractionRing Lambda, IsTExpansion u (D.uPrim F x) ∧ RegularityInputsHPK u

-- c02g: R6 is weaker than the current field, and gives it back under the corank hypothesis
theorem primHPKR6_of_HPK {ℓ : ℕ} (D : RCData ℓ) (h : PrimRegularityInputsHPK D) :
    PrimRegularityInputsHPKR6 D := fun Co Ce F hF x _ => h Co Ce F hF x
theorem primHPK_of_R6 {ℓ : ℕ} (D : RCData ℓ) (h : PrimRegularityInputsHPKR6 D)
    (hSel : SelmerCorankOneOverK ℓ D.kfin) : PrimRegularityInputsHPK D :=
  fun Co Ce F hF x => h Co Ce F hF x fun _ => hSel

-- c02h: the consumers against R6. base_zero closes (its target and leaf both carry hSel):
example (P : Prints) (hA : GenusOdd.ArtinFactorization) {ℓ : ℕ} (W : WData ℓ)
    (hq : PostLeaves W) (hR6 : PrimRegularityInputsHPKR6 W.toRCData) : BaseZeroTarget W.toRCData :=
  fun hSel => baseZeroTarget_of_LF P (commonCoordinateInputsLF_of_NF hq.common_coordinate)
      (primRegularityInputs_of_HPK _ (primHPK_of_R6 _ hR6 hSel))
      (baseZeroLeafInputs_of_text hA hq.base_zero) hSel
-- S10's consumer closes too:
example {ℓ : ℕ} {D : RCData ℓ} (h47 : CommonCoordinateTarget D) (hR6 : PrimRegularityInputsHPKR6 D)
    (h : BaseZeroAssembly.BaseZeroLeafInputs D) : BaseZeroAssembly.BaseZeroInputsCST D :=
  fun hSel => BaseZeroAssembly.baseZeroInputsCST_of_leaf h47
    (heightOneTarget_of_HPK D (primHPK_of_R6 D hR6 hSel) h47) h hSel
-- height_one and clearing close only under the corank hypothesis:
example {ℓ : ℕ} (D : RCData ℓ) (hR6 : PrimRegularityInputsHPKR6 D) (h47 : CommonCoordinateTarget D) :
    SelmerCorankOneOverK ℓ D.kfin → HeightOneTarget D :=
  fun hSel => heightOneTarget_of_HPK D (primHPK_of_R6 D hR6 hSel) h47
example {ℓ : ℕ} (D : RCData ℓ) (hR6 : PrimRegularityInputsHPKR6 D) (h47 : CommonCoordinateTarget D)
    (hc : ClearingInputsG3Q2 D) : SelmerCorankOneOverK ℓ D.kfin → ClearingTarget D :=
  fun hSel => clearingTarget_of_G3Q2 D (heightOneTarget_of_HPK D (primHPK_of_R6 D hR6 hSel) h47) hc
-- and at the address x ≠ 0, R6 gives the regularity unconditionally:
example {ℓ : ℕ} (D : RCData ℓ) (hR6 : PrimRegularityInputsHPKR6 D) (h47 : CommonCoordinateTarget D) :
    ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → ∀ x : Addr F.b, x ≠ 0 →
      InLamHalf (D.uTilde F x) := by
  intro Co Ce F hF x hx
  obtain ⟨u, hT, hu⟩ := hR6 Co Ce F hF x (fun h0 => absurd h0 hx)
  obtain ⟨ε, hε, h⟩ := h47 Co Ce F hF x
  rw [h]
  exact inLamHalf_lamUnit_mul hε (inLamHalf_of_isTExpansion hT hu.mem_lambdaHalf)

#print axioms regularityInputsHPKActual_iff
#print axioms RegularityInputsILP.need

end ZInQ.Manuscript.RC.Wiring
```

Output:

```
<scratch>/c02_S15S16.lean:120:50: error(lean.unknownIdentifier): Unknown identifier `BaseZeroAssembly.BaseZeroInputsCST`
'ZInQ.Manuscript.RC.Wiring.regularityInputsHPKActual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZInQ.Manuscript.RC.Wiring.RegularityInputsILP.need' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT 1
```

### c02r_S15S16.lean

c02 with one identifier corrected: `BaseZeroInputsCST` lives in `ZInQ.Manuscript.RC.Wiring` (RC/Wiring/Height.lean:197), not in `BaseZeroAssembly`. Only that line differs.

```lean
import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves
import ZInQKernel.Contrib.OneProof.RC.Wiring.InnerLimitAddressPin
import ZInQKernel.Contrib.OneProof.RC.CoefModules.Collapse

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open CategoryTheory Module NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Uniform (Lambda lambdaHalfToFrac)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (SelData selCx)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Manuscript.RC.SelmerComplex (GKS galoisSelData GaloisLocalConditions)

-- c02a: the two tree statements, as stated
example (u : FractionRing Lambda) : CoefModules.RegularityInputsActual u ↔ u = 0 :=
  CoefModules.regularityInputsActual_iff u
example {k : Type} [Field k] {A F : Type} [CommRing A] [Field F] {Φ : SwitchFamily k A}
    {ι : A →+* F} {ρ : A →+* k} (hι : Function.Injective ι) (u : F)
    (h0 : finrank k ((selCx (Φ.fibre Φ.actual)).toCC.homology 1) = 0) :
    IsEmpty (GenuineSwitchDataPK Φ ι ρ u) :=
  isEmpty_genuineSwitchDataPK_of_h1_eq_zero hι u h0

-- c02b: homology-level data force H¹ of the actual fibre to be nonzero
theorem HomologySwitchDataPK.one_le_h1' {k : Type} [Field k] {A F : Type} [CommRing A] [Field F]
    {Φ : SwitchFamily k A} {ι : A →+* F} {ρ : A →+* k} {u : F} (hι : Function.Injective ι)
    (G : HomologySwitchDataPK Φ ι ρ u) :
    1 ≤ finrank k ((selCx (Φ.fibre Φ.actual)).toCC.homology 1) := by
  rw [← fiberDim_eq_h1 k A F ι ρ (G.stage Φ.actual) (Φ.fibre Φ.actual) ⟨G.model Φ.actual⟩]
  obtain ⟨i, hi⟩ := G.class_ne_zero Φ.actual Reach.start
  exact TwoTermStage.one_le_fiberDim_of_ne_zero hι ρ _ fun h => hi (congrFun h i)

/-- The current field's clause tied to 2-power-torsion actual fibres (as `RegularityInputsActual`,
with `HomologySwitchDataPK` in place of `GenuineSwitchData`). -/
def RegularityInputsHPKActual (u : FractionRing Lambda) : Prop :=
  u = 0 ∨ ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} →
    ∃ Φ : SwitchFamily (ResAt P) (Localization.AtPrime P), IsGenuineFamilyAt P Φ ∧
      (∃ (K : Type) (_ : Field K) (_ : NumberField K) (S : Set (HeightOneSpectrum (𝓞 K)))
        (M : Type) (_ : AddCommGroup M) (_ : Module (ResAt P) M)
        (_ : DistribMulAction (GKS K S) M) (_ : SMulCommClass (GKS K S) (ResAt P) M)
        (_ : TopologicalSpace M) (_ : ContinuousAdd M) (_ : ContinuousConstSMul (ResAt P) M)
        (_ : ContinuousSMul (GKS K S) M) (Δ : GaloisLocalConditions K S (ResAt P) M) (n : ℕ),
        (∀ m : M, (2 ^ n : ℕ) • m = 0) ∧ (∀ v (n : ℤ), Function.Injective ((Δ.i v).f n n rfl)) ∧
          Φ.fibre Φ.actual = galoisSelData K S (ResAt P) M Δ) ∧
      Nonempty (HomologySwitchDataPK Φ (UniformSwitch.toFracAt P) (resAt P) u)

-- c02c: the trap reaches the current form once it is tied to the finite data
theorem regularityInputsHPKActual_iff (u : FractionRing Lambda) :
    RegularityInputsHPKActual u ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | h
  · exact h
  · have hP := CoefModules.height_span_X
    have hne := CoefModules.span_X_ne_span_two
    obtain ⟨Φ, -, ⟨K, _, _, S, M, _, _, _, _, _, _, _, _, Δ, n, hM, hΔ, hΦ⟩, ⟨G⟩⟩ :=
      h (Ideal.span {(PowerSeries.X : Lambda)}) hP hne
    have := CoefModules.subsingleton_of_two_pow_smul (CoefModules.two_ne_zero_resAt _ hP hne) M n hM
    have h1 := G.one_le_h1' (UniformSwitch.toFracAt_injective _)
    rw [hΦ] at h1
    have := homology_subsingleton_of_X _ 1 (CoefModules.subsingleton_selCx_galois K S M Δ hΔ 1)
    rw [Module.finrank_zero_of_subsingleton] at h1
    omega

-- c02d: the ILP clause at a prime forces H¹ ≠ 0 of the pinned finite fibre
theorem RegularityInputsILPAt.one_le_h1_finiteFibre {ℓ : ℕ} {h k : ℤ} {u : FractionRing Lambda}
    {P : Ideal Lambda} [P.IsPrime] (hI : RegularityInputsILPAt ℓ h k u P) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (W : WeierstrassCurve K) (_ : W.IsElliptic)
      (Fam : MovingStageFamily W) (L : MovingRetainedLimit Fam),
      1 ≤ finrank (ResAt P) ((L.finiteFibre P).toCC.homology 1) := by
  obtain ⟨Φ, -, K, _, _, S, Cn, W, hW, _, _, -, -, -, A, L, Dfin, ⟨e⟩, hb⟩ := hI
  refine ⟨K, inferInstance, inferInstance, W, inferInstance, A.Fam, L, ?_⟩
  rcases hb with ⟨X, -⟩ | ⟨-, G, -⟩
  · rw [← X.fiberDim_eq_pinned _ e]
    obtain ⟨i, hi⟩ := X.class_ne_zero Φ.actual Reach.start
    exact TwoTermStage.one_le_fiberDim_of_ne_zero (UniformSwitch.toFracAt_injective P) _ _
      fun h => hi (congrFun h i)
  · rw [← ((e.toHomologyIso 1).toLinearEquiv).finrank_eq]
    exact G.one_le_h1' (UniformSwitch.toFracAt_injective P)

-- c02e: so `RegularityInputsILP` with `u ≠ 0` needs, at every height-one 𝔭 ≠ (2), a retained limit
-- whose finite fibre at 𝔭 has nonzero H¹
theorem RegularityInputsILP.need {ℓ : ℕ} {h k : ℤ} {u : FractionRing Lambda}
    (hI : RegularityInputsILP ℓ h k u) (hu : u ≠ 0) :
    ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (W : WeierstrassCurve K) (_ : W.IsElliptic)
        (Fam : MovingStageFamily W) (L : MovingRetainedLimit Fam),
        1 ≤ finrank (ResAt P) ((L.finiteFibre P).toCC.homology 1) := by
  rcases hI with h0 | hI
  · exact absurd h0 hu
  · intro P _ hP hne
    exact (hI P hP hne).one_le_h1_finiteFibre

-- c02f: S16, the range of the x = 0 clause of the current field: every final family, address 0
example {ℓ : ℕ} (D : RCData ℓ) (h : PrimRegularityInputsHPK D) :
    ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      ∃ u : FractionRing Lambda, IsTExpansion u (D.uPrim F 0) ∧ RegularityInputsHPK u :=
  fun Co Ce F hF => h Co Ce F hF 0

/-- R6: the x = 0 clause asked only under full two-primary Selmer corank one over `K = ℚ(√k)`. -/
def PrimRegularityInputsHPKR6 {ℓ : ℕ} (D : RCData ℓ) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → ∀ x : Addr F.b,
    (x = 0 → SelmerCorankOneOverK ℓ D.kfin) →
    ∃ u : FractionRing Lambda, IsTExpansion u (D.uPrim F x) ∧ RegularityInputsHPK u

-- c02g: R6 is weaker than the current field, and gives it back under the corank hypothesis
theorem primHPKR6_of_HPK {ℓ : ℕ} (D : RCData ℓ) (h : PrimRegularityInputsHPK D) :
    PrimRegularityInputsHPKR6 D := fun Co Ce F hF x _ => h Co Ce F hF x
theorem primHPK_of_R6 {ℓ : ℕ} (D : RCData ℓ) (h : PrimRegularityInputsHPKR6 D)
    (hSel : SelmerCorankOneOverK ℓ D.kfin) : PrimRegularityInputsHPK D :=
  fun Co Ce F hF x => h Co Ce F hF x fun _ => hSel

-- c02h: the consumers against R6. base_zero closes (its target and leaf both carry hSel):
example (P : Prints) (hA : GenusOdd.ArtinFactorization) {ℓ : ℕ} (W : WData ℓ)
    (hq : PostLeaves W) (hR6 : PrimRegularityInputsHPKR6 W.toRCData) : BaseZeroTarget W.toRCData :=
  fun hSel => baseZeroTarget_of_LF P (commonCoordinateInputsLF_of_NF hq.common_coordinate)
      (primRegularityInputs_of_HPK _ (primHPK_of_R6 _ hR6 hSel))
      (baseZeroLeafInputs_of_text hA hq.base_zero) hSel
-- S10's consumer closes too:
example {ℓ : ℕ} {D : RCData ℓ} (h47 : CommonCoordinateTarget D) (hR6 : PrimRegularityInputsHPKR6 D)
    (h : BaseZeroAssembly.BaseZeroLeafInputs D) : BaseZeroInputsCST D :=
  fun hSel => BaseZeroAssembly.baseZeroInputsCST_of_leaf h47
    (heightOneTarget_of_HPK D (primHPK_of_R6 D hR6 hSel) h47) h hSel
-- height_one and clearing close only under the corank hypothesis:
example {ℓ : ℕ} (D : RCData ℓ) (hR6 : PrimRegularityInputsHPKR6 D) (h47 : CommonCoordinateTarget D) :
    SelmerCorankOneOverK ℓ D.kfin → HeightOneTarget D :=
  fun hSel => heightOneTarget_of_HPK D (primHPK_of_R6 D hR6 hSel) h47
example {ℓ : ℕ} (D : RCData ℓ) (hR6 : PrimRegularityInputsHPKR6 D) (h47 : CommonCoordinateTarget D)
    (hc : ClearingInputsG3Q2 D) : SelmerCorankOneOverK ℓ D.kfin → ClearingTarget D :=
  fun hSel => clearingTarget_of_G3Q2 D (heightOneTarget_of_HPK D (primHPK_of_R6 D hR6 hSel) h47) hc
-- and at the address x ≠ 0, R6 gives the regularity unconditionally:
example {ℓ : ℕ} (D : RCData ℓ) (hR6 : PrimRegularityInputsHPKR6 D) (h47 : CommonCoordinateTarget D) :
    ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → ∀ x : Addr F.b, x ≠ 0 →
      InLamHalf (D.uTilde F x) := by
  intro Co Ce F hF x hx
  obtain ⟨u, hT, hu⟩ := hR6 Co Ce F hF x (fun h0 => absurd h0 hx)
  obtain ⟨ε, hε, h⟩ := h47 Co Ce F hF x
  rw [h]
  exact inLamHalf_lamUnit_mul hε (inLamHalf_of_isTExpansion hT hu.mem_lambdaHalf)

#print axioms regularityInputsHPKActual_iff
#print axioms RegularityInputsILP.need

end ZInQ.Manuscript.RC.Wiring
```

Output:

```
'ZInQ.Manuscript.RC.Wiring.regularityInputsHPKActual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZInQ.Manuscript.RC.Wiring.RegularityInputsILP.need' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT 0
```

### c05_dep28.lean

```lean
import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves
import ZInQKernel.Contrib.OneProof.RC.BaseZeroAssembly.Coordinate47
import ZInQKernel.Contrib.OneProof.RC.BaseZeroLimit.Central

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC
open CategoryTheory Matrix

-- c05a: the brief's term, verbatim
example {ℓ : ℕ} {D : RCData ℓ} {Fam : Family} {G : Type} [AddCommGroup G] {P : G}
    (M : BaseZeroCoreText D Fam P) (hSel : SelmerCorankOneOverK ℓ D.kfin) :
    ∃ u₀ : Rings.LambdaT, algebraMap Rings.LambdaT (FractionRing Uniform.Lambda) u₀ = M.uprim ∧
      Central.IsClassFunctionalCoord (M.Dm.map Rings.rhoT) (fun i => Rings.rhoT (M.z i))
        (fun i => Rings.rhoT (BaseZeroLam.rowOf (BaseZeroLam.baseLam M.pd2 M.ψ M.cz) M.e2 i))
        (Rings.rhoT u₀) :=
  BaseZeroAssembly.coord_regular Rings.rhoT Rings.rhoT_maximalIdeal M.Dm
    (BaseZeroLimit.hcentral_of_selmer hSel M.central) M.z
    (BaseZeroLam.rowOf (BaseZeroLam.baseLam M.pd2 M.ψ M.cz) M.e2) M.uprim M.hu

-- c05b: the regularity at (t) from the core's other fields (hprimId unused)
theorem BaseZeroCoreText.uprim_regular {ℓ : ℕ} {D : RCData ℓ} {Fam : Family} {G : Type}
    [AddCommGroup G] {P : G} (M : BaseZeroCoreText D Fam P) (hSel : SelmerCorankOneOverK ℓ D.kfin) :
    ∃ u₀ : Rings.LambdaT, algebraMap Rings.LambdaT (FractionRing Uniform.Lambda) u₀ = M.uprim :=
  (BaseZeroAssembly.coord_regular Rings.rhoT Rings.rhoT_maximalIdeal M.Dm
    (BaseZeroLimit.hcentral_of_selmer hSel M.central) M.z
    (BaseZeroLam.rowOf (BaseZeroLam.baseLam M.pd2 M.ψ M.cz) M.e2) M.uprim M.hu).imp fun _ h => h.1

-- c05c: and the residue of that integral representative is the central coordinate
example {ℓ : ℕ} {D : RCData ℓ} {Fam : Family} {G : Type} [AddCommGroup G] {P : G}
    (M : BaseZeroCoreText D Fam P) (hSel : SelmerCorankOneOverK ℓ D.kfin) : True := by
  have := M.toCore hSel
  trivial

#print axioms BaseZeroCoreText.uprim_regular

end ZInQ.Manuscript.RC.Wiring
```

Output:

```
'ZInQ.Manuscript.RC.Wiring.BaseZeroCoreText.uprim_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT 0
```
