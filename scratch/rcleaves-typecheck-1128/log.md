# rcleaves-typecheck-1128 results log

Base: main b8f901a1d106686d4d7fc9d7c84fbaf2ffadf442, the lane's work branch.

## Inputs

All seven md5s matched the brief. The other six inputs are kept; the plan copy is not, and its row is a citation:

| file | md5 | status |
|---|---|---|
| appendix-plan-1128.md | 5cdd0944bc400feb73986c5c65b637c2 | OK; cited, the copy is no longer kept: this md5 is the roadmap desk's plan as this run read it, an earlier revision that names a host. The hygiene-clean revision to read is docs/research/appendix-plan-1128.md at 0a55d7ae4cf6b7f52634b2babafc1b86b6887274 on the fork's docs/gap-map-1129 branch (blob md5 eef9b520863249c1ca4ec3e2353d5edf), a later revision |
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

Command for every check (from the worktree root): `LEAN_NUM_THREADS=4 systemd-run --user --scope -q -p CPUQuota=1600% -p MemoryMax=60G nice lake env lean FILE`, FILE in a scratch directory outside the repository (written below as `<scratch>/NAME`). Host load stayed below 10 and available memory above 150 GB before every run; no own Lean process was running, except the first c03 run (see Rule breach). That run was started while build 10, which builds the AppE32Fixed.Fixed module that c03 imports, was still running; why that build had not finished is not recorded.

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

### Rule breach: c03_G2E9.lean started during build 10

The first run of c03_G2E9.lean started while build target 10 (ZInQKernel.Contrib.OneProof.RC.AppE32Fixed.Fixed) was
still running in the same worktree. The two Lean processes overlapped. The check stopped at the import, about one
second in:

```
<scratch>/c03_G2E9.lean:1:0: error: object file '<worktree>/.lake/build/lib/lean/ZInQKernel/Contrib/OneProof/RC/AppE32Fixed/Fixed.olean' of module ZInQKernel.Contrib.OneProof.RC.AppE32Fixed.Fixed does not exist
EXIT 1
```

It is rerun below after build 11 completed.

### Build 7: ZInQKernel.Contrib.OneProof.RC.AuxInputs.Assembly

No `error` in the output. Tail:

```
Build completed successfully (11009 jobs).
EXIT 0
```

### Build 8: ZInQKernel.Contrib.OneProof.RC.EvenUpperCubes.Application

No `error` in the output. Tail:

```
Build completed successfully (11033 jobs).
EXIT 0
```

### Build 9: ZInQKernel.Contrib.RC53Assist.EvenUpper.Faithful

No `error` in the output. Tail:

```
Build completed successfully (10670 jobs).
EXIT 0
```

### Build 10: ZInQKernel.Contrib.OneProof.RC.AppE32Fixed.Fixed

No `error` in the output. Tail:

```
Build completed successfully (10680 jobs).
EXIT 0
```

### Build 11: ZInQKernel.Contrib.OneProof.RC.GlueSweep.EvenKato

No `error` in the output. Tail:

```
Build completed successfully (10714 jobs).
EXIT 0
```

### c03_G2E9.lean (rerun after build 11; first run see the breach note above)

```lean
import ZInQKernel.Contrib.OneProof.RC.AuxInputs.Assembly
import ZInQKernel.Contrib.RC53Assist.EvenUpper.Faithful
import ZInQKernel.Contrib.OneProof.RC.AppE32Fixed.Fixed
import ZInQKernel.Contrib.OneProof.RC.GlueSweep.EvenKato
import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves

noncomputable section

namespace ZInQ.Manuscript.RC.AuxInputs
open ZInQ.Manuscript AddressGenuine PrintsAnalytic Symbols Wiring ZInQ.Manuscript.RC.Even
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}

-- c03a: G-2 composition
example (P : SourceFamily W L) (hS : SupportSpec W) (hL : LstarTarget W.toRCData)
    (hReal : ∀ τ h B, (P τ h).BudgetRealization hS B)
    (hpart : ∀ d, partitionCertificate W hS (symbolFamily P hS) d → W.Partitionable d) :
    AuxFactorInputs W :=
  auxFactorInputs_of_compatible_partition P hS hL hReal hpart

-- c03b: the symbols are zero off `HasReference`, the source's symbol on it; no unit seed off it
theorem symbolFamily_eq_zero (P : SourceFamily W L) (hS : SupportSpec W)
    {τ : SqClass (conductor W.S)} (h : ¬ HasReference W τ) : symbolFamily P hS τ = fun _ => 0 := by
  classical
  unfold symbolFamily
  exact dif_neg h
theorem symbolFamily_eq_source (P : SourceFamily W L) (hS : SupportSpec W)
    {τ : SqClass (conductor W.S)} (h : HasReference W τ) :
    symbolFamily P hS τ = (P τ h).symbol hS := by
  classical
  unfold symbolFamily
  exact dif_pos h
theorem no_unitSeed_of_not_hasReference (P : SourceFamily W L) (hS : SupportSpec W)
    {τ : SqClass (conductor W.S)} (h : ¬ HasReference W τ) :
    ¬ ∃ Γ, IsUnitSeed (evenSign W.S) (symbolFamily P hS τ) Γ := by
  rintro ⟨Γ, -, h1⟩
  rw [symbolFamily_eq_zero P hS h] at h1
  exact zero_ne_one h1
-- prepared types have a reference, so the seeds of `AuxFactorInputs` land at `HasReference` types
example (hS : SupportSpec W) (hL : LstarTarget W.toRCData) {τ : SqClass (conductor W.S)}
    (ht : PreparedType W (evenTypes W.S hS.1) τ) : HasReference W τ :=
  prepared_hasReference W hS hL ht
example (P : SourceFamily W L) (hS : SupportSpec W) (hL : LstarTarget W.toRCData)
    (hReal : ∀ τ h B, (P τ h).BudgetRealization hS B) (τ : SqClass (conductor W.S))
    (h : HasReference W τ) : ∃ Γ, IsUnitSeed (evenSign W.S) (symbolFamily P hS τ) Γ := by
  rw [symbolFamily_eq_source P hS h]
  exact ((P τ h).rules_and_seed hS (hReal τ h)).2

end ZInQ.Manuscript.RC.AuxInputs

namespace ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.EvenUpperText (N₀ Scalar32 scalar32_iff_even rc11Inputs_of_fixedLevel
  FixedLevelInputs)

/-- E-9: `EvenUpperRC11Inputs` with `N₀ := N₀ ℓ` (Faithful.lean:43), all else verbatim. -/
def EvenUpperRC11InputsPinned {ℓ : ℕ} (W : WData ℓ) : Prop :=
  ∃ (unitSym : ℤ → Prop) (C₀ : ℤ),
    (∀ p, unitSym p → p ≠ 0 ∧ W.Lstar p ≠ 0 ∧ padicValRat 2 (W.Lstar p) ≤ 2 * omega p + C₀) ∧
    (∀ L : Even.CentralNormalization (Ecurve ℓ), L.Lstar = W.Lstar →
      Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) L) ∧
    (∀ d : ℤ, d ≠ 0 → W.Partitionable d → Z2Corank (selmerTwoPower (Etw ℓ d)) 0 →
      ∀ b : ℕ, ∃ fam : Even.BinaryFamily (N₀ ℓ), b ≤ fam.b ∧ fam.h 0 = d ∧
        ∀ x, x ≠ 0 → unitSym (fam.h x))

-- c03c: pinned → current (∃-introduction); the tree's own pinned form does the same
theorem rc11_of_pinned {ℓ : ℕ} (W : WData ℓ) (h : EvenUpperRC11InputsPinned W) :
    EvenUpperRC11Inputs W := by
  obtain ⟨u, C₀, h1, h2, h3⟩ := h
  exact ⟨u, C₀, N₀ ℓ, h1, h2, h3⟩
example {ℓ : ℕ} (W : WData ℓ) (h : FixedLevelInputs W) : EvenUpperRC11Inputs W :=
  rc11Inputs_of_fixedLevel h

-- c03d: at N = 0, `local_sq` ranges over every prime
example (p : Nat.Primes) : (p : ℕ) ∣ 2 * 0 := by simp

-- c03e: a binary family of level 0 is constant
theorem binaryFamily_const_of_zero (fam : Even.BinaryFamily 0) (x : Fin fam.b → ZMod 2) :
    fam.h x = fam.h 0 := by
  have hne : ∀ y, fam.h y ≠ 0 := fun y h0 => by
    have := Int.odd_iff.mp (fam.odd y)
    rw [h0] at this
    simp at this
  have ha := hne x
  have hb := hne 0
  have hval : ∀ p : ℕ, p.Prime →
      padicValNat p (fam.h x).natAbs = padicValNat p (fam.h 0).natAbs := by
    intro p hp
    haveI := Fact.mk hp
    obtain ⟨r, hr⟩ := fam.local_sq x ⟨p, hp⟩ (by simp)
    have hab : fam.h x * fam.h 0 ≠ 0 := mul_ne_zero ha hb
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hr
      exact hab (by exact_mod_cast hr)
    have h1 := congrArg Padic.valuation hr
    rw [Padic.valuation_intCast, Padic.valuation_mul hr0 hr0] at h1
    have h2 : padicValInt p (fam.h x * fam.h 0) =
        padicValNat p (fam.h x).natAbs + padicValNat p (fam.h 0).natAbs := by
      show padicValNat p (fam.h x * fam.h 0).natAbs = _
      rw [Int.natAbs_mul]
      exact padicValNat.mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)
    have hle : ∀ y, padicValNat p (fam.h y).natAbs ≤ 1 := fun y => by
      have hs := Int.squarefree_natAbs.mpr (fam.sqfree y)
      have := (Nat.squarefree_iff_factorization_le_one (Int.natAbs_ne_zero.mpr (hne y))).mp hs p
      rwa [Nat.factorization_def _ hp] at this
    have := hle x
    have := hle 0
    rw [h2] at h1
    push_cast at h1
    omega
  have habs : (fam.h x).natAbs = (fam.h 0).natAbs :=
    (Nat.eq_iff_prime_padicValNat_eq _ _ (Int.natAbs_ne_zero.mpr ha)
      (Int.natAbs_ne_zero.mpr hb)).mpr hval
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h
  · have := fam.sign x
    rw [h] at this
    omega

-- c03f: the cube clause at N₀ = 0 is exactly "Odd, squarefree, unitSym" at each such d
def binaryFamilyConstAt (b : ℕ) (d : ℤ) (hodd : Odd d) (hsq : Squarefree d) :
    Even.BinaryFamily 0 where
  b := b
  h := fun _ => d
  odd := fun _ => hodd
  sqfree := fun _ => hsq
  sign := fun _ => Iff.rfl
  local_sq := fun _ _ _ => ⟨(d : ℚ_[_]), by push_cast; ring⟩
  hom := fun _ _ => ⟨d * d, by ring⟩

theorem cube0_iff {ℓ : ℕ} (W : WData ℓ) (unitSym : ℤ → Prop) :
    (∀ d : ℤ, d ≠ 0 → W.Partitionable d → Z2Corank (selmerTwoPower (Etw ℓ d)) 0 →
      ∀ b : ℕ, ∃ fam : Even.BinaryFamily 0, b ≤ fam.b ∧ fam.h 0 = d ∧
        ∀ x, x ≠ 0 → unitSym (fam.h x)) ↔
    (∀ d : ℤ, d ≠ 0 → W.Partitionable d → Z2Corank (selmerTwoPower (Etw ℓ d)) 0 →
      Odd d ∧ Squarefree d ∧ unitSym d) := by
  constructor
  · intro h d hd hp hc
    obtain ⟨fam, hb, h0, hu⟩ := h d hd hp hc 1
    have hpos : 0 < fam.b := hb
    let x : Fin fam.b → ZMod 2 := Pi.single ⟨0, hpos⟩ 1
    have hx : x ≠ 0 := fun hx0 => by
      have := congrFun hx0 ⟨0, hpos⟩
      simp [x] at this
    refine ⟨h0 ▸ fam.odd 0, h0 ▸ fam.sqfree 0, ?_⟩
    have := hu x hx
    rwa [binaryFamily_const_of_zero fam x, h0] at this
  · intro h d hd hp hc b
    obtain ⟨hodd, hsq, hu⟩ := h d hd hp hc
    exact ⟨binaryFamilyConstAt b d hodd hsq, le_rfl, rfl, fun _ _ => hu⟩

-- c03g: level-0 families are level-N families; so bullet 2 at N gives bullet 2 at 0, and the cube
-- clause at 0 gives the cube clause at N
def binaryFamilyOfZero (N : ℕ) (fam : Even.BinaryFamily 0) : Even.BinaryFamily N where
  b := fam.b
  h := fam.h
  odd := fam.odd
  sqfree := fam.sqfree
  sign := fam.sign
  local_sq := fun x p _ => fam.local_sq x p (by simp)
  hom := fam.hom
theorem evenScalar32_zero_of {ℓ N : ℕ} {L : Even.CentralNormalization (Ecurve ℓ)}
    (h : Even.EvenScalar32 (Ecurve ℓ) N L) : Even.EvenScalar32 (Ecurve ℓ) 0 L := by
  obtain ⟨Cev, C, H⟩ := h
  exact ⟨Cev, C, fun fam => H (binaryFamilyOfZero N fam)⟩
theorem cubeN_of_cube0 {ℓ N : ℕ} (W : WData ℓ) (unitSym : ℤ → Prop)
    (h : ∀ d : ℤ, d ≠ 0 → W.Partitionable d → Z2Corank (selmerTwoPower (Etw ℓ d)) 0 →
      ∀ b : ℕ, ∃ fam : Even.BinaryFamily 0, b ≤ fam.b ∧ fam.h 0 = d ∧
        ∀ x, x ≠ 0 → unitSym (fam.h x)) :
    ∀ d : ℤ, d ≠ 0 → W.Partitionable d → Z2Corank (selmerTwoPower (Etw ℓ d)) 0 →
      ∀ b : ℕ, ∃ fam : Even.BinaryFamily N, b ≤ fam.b ∧ fam.h 0 = d ∧
        ∀ x, x ≠ 0 → unitSym (fam.h x) := by
  intro d hd hp hc b
  obtain ⟨fam, hb, h0, hu⟩ := h d hd hp hc b
  exact ⟨binaryFamilyOfZero N fam, hb, h0, hu⟩

-- c03h: the alternative routes give bullet 2 (at N₀ ℓ, for every normalization of W.Lstar)
open ZInQ.Manuscript.RC.PrintsArith in
example (hK : KatoZetaLeaf) (hcm : CMjInteger) (hB : PoleS12.BCDTThmA) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {W : WData ℓ} (C : Even.CentralNormalization (Ecurve ℓ)) (hCW : C.Lstar = W.Lstar)
    (hE : @Even.AppEFromKato (Ecurve ℓ) (PoleRC.curve_isElliptic (by exact_mod_cast hℓ.ne'))
      (N₀ ℓ) C) :
    ∀ L : Even.CentralNormalization (Ecurve ℓ), L.Lstar = W.Lstar →
      Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) L :=
  fun L hLW => (scalar32_iff_even L hLW).mp
    (AppE32Fixed.evenScalar32_of_kato_fixed hK hcm hB hℓ C hCW hE).2
open ZInQ.Manuscript.RC.PrintsArith in
example (hK : KatoZetaLeaf) (hcm : CMjInteger) {ℓ : ℕ} (hℓ : 0 < ℓ) {N : ℕ} (hN : N ≠ 0)
    (L : Even.CentralNormalization (Ecurve ℓ))
    (hE : @Even.AppEFromKato (Ecurve ℓ) (ecurve_isElliptic hℓ) N L) :
    Even.EvenScalar32 (Ecurve ℓ) N L :=
  GlueSweep.Even.evenScalar32_of_kato_ecurve hK hcm hℓ hN hE

#print axioms binaryFamily_const_of_zero
#print axioms cube0_iff

end ZInQ.Manuscript.RC.Wiring
```

Output:

```
<scratch>/c03_G2E9.lean:27:8: warning: `dif_neg` has been deprecated: Use `dite_eq_right` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵n̵e̵g̵d̲i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
<scratch>/c03_G2E9.lean:33:8: warning: `dif_pos` has been deprecated: Use `dite_eq_left` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵p̵o̵s̵d̲i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
<scratch>/c03_G2E9.lean:44:53: warning: Variable name `hL` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hL

Note: This linter can be disabled with `set_option linter.unusedVariables false`
<scratch>/c03_G2E9.lean:90:4: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
<scratch>/c03_G2E9.lean:112:4: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≤ -1
  d ≤ -1
  c ≤ -1
  0 ≤ b ≤ 1
  0 ≤ a ≤ 1
  a - b ≤ -1
  a + b ≥ 0
where
 a := ↑(padicValNat p (fam.h x).natAbs)
 b := ↑(padicValNat p (fam.h 0).natAbs)
 c := fam.h x * fam.h 0
 d := fam.h 0
 e := fam.h x
'ZInQ.Manuscript.RC.Wiring.binaryFamily_const_of_zero' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ZInQ.Manuscript.RC.Wiring.cube0_iff' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
EXIT 1
```

### c03b_G2E9.lean

c03 with the final step of the valuation argument replaced by an explicit `have hfin` (and `dite_eq_*` for the deprecated `dif_*`). Diff against c03:

```diff
27c27
<   exact dif_neg h
---
>   exact dite_eq_right h
33c33
<   exact dif_pos h
---
>   exact dite_eq_left h
110,111c110,114
<     rw [h2] at h1
<     push_cast at h1
---
>     have hfin : ((padicValNat p (fam.h x).natAbs : ℤ) + padicValNat p (fam.h 0).natAbs) =
>         2 * r.valuation := by
>       rw [h2] at h1
>       push_cast at h1
>       linarith
```

Output (errors and axioms):

```
<scratch>/c03b_G2E9.lean:114:6: error: linarith failed to find a contradiction
case h1
fam : Even.BinaryFamily 0
x : Fin fam.b → ZMod 2
hne : ∀ (y : Fin fam.b → ZMod 2), fam.h y ≠ 0
ha : fam.h x ≠ 0
hb : fam.h 0 ≠ 0
p : ℕ
hp : Nat.Prime p
this✝¹ : Fact (Nat.Prime p)
r : ℚ_[↑⟨p, hp⟩]
hr : ↑(fam.h x * fam.h 0) = r * r
hab : fam.h x * fam.h 0 ≠ 0
hr0 : r ≠ 0
h2 : padicValInt p (fam.h x * fam.h 0) = padicValNat p (fam.h x).natAbs + padicValNat p (fam.h 0).natAbs
hle : ∀ (y : Fin fam.b → ZMod 2), padicValNat p (fam.h y).natAbs ≤ 1
this✝ : padicValNat p (fam.h x).natAbs ≤ 1
this : padicValNat p (fam.h 0).natAbs ≤ 1
h1 : padicValRat p ↑(fam.h x).natAbs + padicValRat p ↑(fam.h 0).natAbs = r.valuation + r.valuation
a✝ : ↑(padicValNat p (fam.h x).natAbs) + ↑(padicValNat p (fam.h 0).natAbs) < 2 * r.valuation
⊢ False
failed
'ZInQ.Manuscript.RC.Wiring.binaryFamily_const_of_zero' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ZInQ.Manuscript.RC.Wiring.cube0_iff' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
EXIT 1
```

### c03c_G2E9.lean

`push_cast` had turned the natural casts into `padicValRat`; c03c uses `Nat.cast_add` instead. Diff against c03b:

```diff
112,113c112
<       rw [h2] at h1
<       push_cast at h1
---
>       rw [h2, Nat.cast_add] at h1
```

Output:

```
<scratch>/c03c_G2E9.lean:44:53: warning: Variable name `hL` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hL

Note: This linter can be disabled with `set_option linter.unusedVariables false`
<scratch>/c03c_G2E9.lean:90:4: warning: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
'ZInQ.Manuscript.RC.Wiring.binaryFamily_const_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZInQ.Manuscript.RC.Wiring.cube0_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT 0
```

### c04_G3.lean

```lean
import ZInQKernel.Contrib.OneProof.RC.EvenUpperCubes.Application
import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves

noncomputable section
namespace ZInQ.Manuscript.RC.EvenUpperCubes
open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols Wiring
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary ZInQ.Contrib.RC53Assist.AuxFactor

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} {W : WData ℓ} {C : Even.CentralNormalization (Ecurve ℓ)}

-- c04a: with the equality conjunct, both conclusions pass to `W`
example (hS : SupportSpec W) (P : SourceFamily W C) (hCW : C.Lstar = W.Lstar)
    (hRules : SourceRules hS P) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C)
    (hP : W.Partitionable = partitionCertificate W hS (symbolFamily P hS)) :
    EvenUpperRC11Inputs W := by
  have h := rc11Inputs_of_sourceFamily hS P hCW hRules hℓ hM hH hs
  rwa [withPartitionCertificate_eq hS _ hP] at h
example (hS : SupportSpec W) (P : SourceFamily W C) (hCW : C.Lstar = W.Lstar)
    (hRules : SourceRules hS P) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hPrints : Prints) (hAppE : Even.AppEOutputs (Ecurve ℓ) (N₀ ℓ) C)
    (hP : W.Partitionable = partitionCertificate W hS (symbolFamily P hS)) :
    ∃ C₁ : ℤ, EvenUpper33b W C₁ := by
  have h := evenUpper33b_of_sourceFamily hS P hCW hRules hℓ hM hH hPrints hAppE
  rwa [withPartitionCertificate_eq hS _ hP] at h

-- c04b: monotonicity: the reverse inclusion suffices
theorem rc11_of_reverse (hS : SupportSpec W)
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2)
    (hrev : ∀ d, W.Partitionable d → partitionCertificate W hS A d)
    (h : EvenUpperRC11Inputs (withPartitionCertificate W hS A)) : EvenUpperRC11Inputs W := by
  obtain ⟨u, C₀, N, h1, h2, h3⟩ := h
  exact ⟨u, C₀, N, h1, h2, fun d hd hp hc b => h3 d hd (hrev d hp) hc b⟩
example (hS : SupportSpec W) (P : SourceFamily W C) (hCW : C.Lstar = W.Lstar)
    (hRules : SourceRules hS P) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C)
    (hrev : ∀ d, W.Partitionable d → partitionCertificate W hS (symbolFamily P hS) d) :
    EvenUpperRC11Inputs W :=
  rc11_of_reverse hS _ hrev (rc11Inputs_of_sourceFamily hS P hCW hRules hℓ hM hH hs)

end ZInQ.Manuscript.RC.EvenUpperCubes
```

Output:

```
EXIT 0
```

### c04b_G3_forward.lean

```lean
import ZInQKernel.Contrib.OneProof.RC.EvenUpperCubes.Application
import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves

noncomputable section
namespace ZInQ.Manuscript.RC.EvenUpperCubes
open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols Wiring
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary ZInQ.Contrib.RC53Assist.AuxFactor

variable {ℓ : ℕ} {W : WData ℓ}

-- c04c: the plan's forward-only sketch (expected to fail: the cube clause needs the reverse)
example (hS : SupportSpec W)
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2)
    (hfwd : ∀ d, partitionCertificate W hS A d → W.Partitionable d)
    (h : EvenUpperRC11Inputs (withPartitionCertificate W hS A)) : EvenUpperRC11Inputs W := by
  obtain ⟨u, C₀, N, h1, h2, h3⟩ := h
  exact ⟨u, C₀, N, h1, h2, fun d hd hp hc b => h3 d hd hp hc b⟩

end ZInQ.Manuscript.RC.EvenUpperCubes
```

Output:

```
<scratch>/c04b_G3_forward.lean:17:55: error: Application type mismatch: The argument
  hp
has type
  W.Partitionable d
but is expected to have type
  (withPartitionCertificate W hS A).Partitionable d
in the application
  h3 d hd hp
EXIT 1
```

### Build 12: ZInQKernel.Contrib.OneProof.RC.EvenReading.DensityLeaf

Built only after items 1-5 were committed. No `error` in the output. Tail:

```
Build completed successfully (10918 jobs).
EXIT 0
```

### Build 13: ZInQKernel.Contrib.CloudB3RC53.Companion.Leaf

Built only after items 1-5 were committed. No `error` in the output. Tail:

```
Build completed successfully (11554 jobs).
EXIT 0
```

### c06_G1comp.lean

```lean
import ZInQKernel.Contrib.OneProof.RC.EvenReading.DensityLeaf
import ZInQKernel.Contrib.CloudB3RC53.Companion.Leaf

noncomputable section

namespace ZInQ.Manuscript.RC.EvenReading
open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open AddressGenuine AppE ZInQ.Manuscript.RC.Even PrintsAnalytic Wiring

-- c06a: the G-1 bridge as a composition
example {ℓ : ℕ} {W : WData ℓ} (hcomp : CompanionLeaf W) (hbranch : ¬ W.OddEmptyUnit)
    (h : AddressDensityLeafGenuineEven W) : AddressDensityLeaf W :=
  addressDensityLeaf_of_genuineEven hcomp hbranch h

-- c06b: the source of G-1 from the App E prints
example (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel)
    (hB : PoleS12.BCDTThmA) (hH : HasseConvergence) {ℓ : ℕ} {W : WData ℓ} (hℓ : 0 < ℓ)
    (hcomp : CompanionLeaf W) (hbranch : ¬ W.OddEmptyUnit) (hN : LstarNormalized W.toRCData)
    (D : LabelData W) (Sold : Finset ℕ) (hSold : ∀ p ∈ Sold, p.Prime) :
    ∃ (C : CentralNormalization (Ecurve ℓ)) (hk : W.kfin < 0) (S : Finset ℕ),
      C.Lstar = W.Lstar ∧ Sold ⊆ S ∧ W.kfin.natAbs.primeFactors ⊆ S ∧ D.m₂.primeFactors ⊆ S ∧
        Nonempty (GenuineEvenSource C hk S) :=
  genuineEvenSource_for_labels hWN hW hR hB hH hℓ hcomp hbranch hN D Sold hSold

end ZInQ.Manuscript.RC.EvenReading

namespace ZInQ.Contrib.CloudB3RC53.Companion
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Nonvanishing

-- c06c: the companion route: exists_companion gives k; data with kfin := k, the same h_*, and
-- primes(k) ⊆ W.S meet CompanionLeaf
example (hHL : HoffsteinLuo) (hTS : BFHTwistSign) (hBCDT : ZInQ.Manuscript.PoleS12.BCDTThmA)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hw : ZInQ.Contrib.CloudB3RC53.RootNumber (Ecurve ℓ) (-1)) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (hℓS : ∀ p : ℕ, p.Prime → p ∣ ℓ → p ∈ S)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ CST.newformLevel (Ecurve ℓ) → p ∈ S)
    {hstar : ℤ} (hstar0 : hstar ≠ 0) :
    ∃ k : ℤ, (∀ p ∈ S, ¬ (p : ℤ) ∣ k) ∧ ∀ W : WData ℓ, W.hstar = hstar → W.kfin = k →
      LstarTarget W.toRCData → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.kfin → p ∈ W.S) →
      CompanionLeaf W := by
  obtain ⟨k, hk0, hsq, h1, h3', h4, h2N, hcop, hL0, hSk⟩ :=
    exists_companion hHL hTS hBCDT hℓ hw hS h2 h3 hℓS hlevel hstar0
  refine ⟨k, hSk, fun W hh hk hL hWS => ?_⟩
  subst hh hk
  exact companionLeaf_of W hL ⟨hk0, hsq, h1, h3', h4, h2N, hcop, hL0⟩ hWS

end ZInQ.Contrib.CloudB3RC53.Companion
```

Output:

```
EXIT 0
```
