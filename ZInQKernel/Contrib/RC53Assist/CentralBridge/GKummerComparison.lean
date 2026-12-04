import ZInQKernel.Contrib.RC53Assist.CentralBridge.KummerComparison
import ZInQKernel.Contrib.RC53Assist.CentralBridge.GInflation

/-!
# The coefficient comparison from an inflation map, for a general curve `E/ℚ`

The curve-specific part of `CentralBridge/KummerComparison.lean` §Curve (G-C, PR edition at main
49b17cbe), with `Ecurve ℓ` replaced by an arbitrary
elliptic `E : WeierstrassCurve ℚ`, `SelK ℓ k` by `selmerK (sqrtK k) E`, and the output structure
`KummerCoefficientComparison ℓ k S hFull` by `KCC E k S hFull` (its three fields with `E` for
`Ecurve ℓ`; at `E = curve t` these are the fields of `KummerCoefficientComparisonSigned t k S hFull`).
Namespace `…CentralBridge.Gen`; statements and proofs verbatim up to that substitution. The generic
`cycleMap0_comp`, `cycleClass_comp`, `zeroCycles_projG_bijective` are G-C's.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge.Gen

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralKummer ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Manuscript.RC53Assist.QuadraticDescent ZInQ.Manuscript.SelmerTwoPower
open TauCeti.ContCohomology
open scoped ZInQ.Manuscript.RC53Assist.CentralBridge

/-! ### The arithmetic comparison -/

section Curve

open ZInQ.Contrib.CloudB3RC53

/-- The curve `E` over `K = ℚ(√k)`. -/
abbrev curveK (E : WeierstrassCurve ℚ) (k : ℤ) : WeierstrassCurve (QuadraticField k) :=
  E.baseChange (QuadraticField k)

variable (E : WeierstrassCurve ℚ) (k : ℤ) [E.IsElliptic]
  (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k))))
  (hFull : ∀ n : ℕ, FullTorsion (QuadraticField k) S (curveK E k) (2 ^ n))

/-- The continuous cochains of `G_{K,S}` with values in `E(K_S)[2^∞]`. -/
abbrev globalTorsCx : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (natCx (contCochains ℤ (GKS (QuadraticField k) S)
    (twoPowTorsion (QuadraticField k) S (curveK E k)))).toCC

/-- The restriction of a global `1`-cochain to a place of `S`. -/
def resOne (v : Places (QuadraticField k) S) (a : (globalTorsCx E k S).X 1) :
    contCochain ℤ (Gloc (QuadraticField k) v.1)
      (ResMod (locMap (QuadraticField k) S v.1) (twoPowTorsion (QuadraticField k) S (curveK E k))) 1 :=
  ((resCochains (locMap (QuadraticField k) S v.1)).f 1).hom a

variable {E k S hFull}

/-- The composite of the projection of the discrete Kummer complex to its global term with a map
`ψ` out of the global cochains. -/
def discreteInflation
    (ψ : globalTorsCx E k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff E)) :
    discreteKummerComplex S (curveK E k) hFull ⟶
      contCochainCx (galK (sqrtK k)) (TwoPowerCoeff E) :=
  GHom.toCC (projG (discreteKummerSelData S (curveK E k) hFull)) ≫ ψ

open scoped Classical in
/-- **One-cycles of the discrete Kummer complex give Selmer classes**, if `ψ` sends cocycles
satisfying the discrete Kummer conditions into the Selmer group. -/
theorem discreteInflation_mem
    (ψ : globalTorsCx E k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff E))
    (hloc : ∀ a ha, (∀ v : Places (QuadraticField k) S,
        resOne E k S v a ∈ discreteKummerZ (curveK E k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK E k)))) →
        cycleClass ψ a ha ∈ selmerK (sqrtK k) E)
    (x : (discreteKummerComplex S (curveK E k) hFull).X 1)
    (hx : ((discreteKummerComplex S (curveK E k) hFull).d 1 2).hom x = 0) :
    cycleClass (discreteInflation (hFull := hFull) ψ) x hx ∈ selmerK (sqrtK k) E := by
  have hx' := (GCx.toCC_d_hom (selCx (discreteKummerSelData S (curveK E k) hFull)) 1 2 rfl x).symm.trans hx
  obtain ⟨hG, _⟩ := cycle_one_components _ x hx'
  have ha : ((globalTorsCx E k S).d 1 2).hom x.1 = 0 :=
    (GCx.toCC_d_hom (discreteKummerSelData S (curveK E k) hFull).G 1 2 rfl x.1).trans hG
  have key := hloc x.1 ha fun v => cycle_res_mem (k := ℤ) (GS := GKS (QuadraticField k) S)
    (ι := Places (QuadraticField k) S) (Gv := fun v => Gloc (QuadraticField k) v.1)
    (loc := fun v => locMap (QuadraticField k) S v.1)
    (M := twoPowTorsion (QuadraticField k) S (curveK E k))
    (fun v : Places (QuadraticField k) S => discreteKummerZ (curveK E k) hFull v.1)
    (fun v => discreteKummerZ_cocycle (curveK E k) hFull v.1) x hx' v
  exact key

/-- The discrete Kummer complex vanishes in negative degrees. -/
theorem discreteKummerComplex_subsingleton (i : ℤ) (hi : i < 0) :
    Subsingleton ((discreteKummerComplex S (curveK E k) hFull).X i) := by
  obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
  exact ⟨fun a b => Prod.ext (Subsingleton.elim (α := PUnit) a.1 b.1)
    (Prod.ext (funext fun v => Subsingleton.elim (α := PUnit) (a.2.1 v) (b.2.1 v))
      (funext fun v => Subsingleton.elim (α := PUnit) (a.2.2 v) (b.2.2 v)))⟩

open scoped Classical in
/-- The degree-zero, -one and -two facts on the local conditions of the discrete Kummer data. -/
theorem discreteKummer_ι_facts :
    Function.Bijective ((discreteKummerSelData S (curveK E k) hFull).ι.f 0 (1 - 1) (by norm_num)) ∧
    Function.Injective ((discreteKummerSelData S (curveK E k) hFull).ι.f 1 (2 - 1) (by norm_num)) ∧
    Subsingleton ((discreteKummerSelData S (curveK E k) hFull).L.X (0 - 1)) :=
  ⟨cocycleLocalConditions_ι_zero_bijective (k := ℤ) (GS := GKS (QuadraticField k) S)
      (ι := Places (QuadraticField k) S) (Gv := fun v => Gloc (QuadraticField k) v.1)
      (loc := fun v => locMap (QuadraticField k) S v.1)
      (M := twoPowTorsion (QuadraticField k) S (curveK E k))
      (fun v : Places (QuadraticField k) S => discreteKummerZ (curveK E k) hFull v.1)
      (fun v => discreteKummerZ_cocycle (curveK E k) hFull v.1),
    cocycleLocalConditions_ι_one_injective (k := ℤ) (GS := GKS (QuadraticField k) S)
      (ι := Places (QuadraticField k) S) (Gv := fun v => Gloc (QuadraticField k) v.1)
      (loc := fun v => locMap (QuadraticField k) S v.1)
      (M := twoPowTorsion (QuadraticField k) S (curveK E k))
      (fun v : Places (QuadraticField k) S => discreteKummerZ (curveK E k) hFull v.1)
      (fun v => discreteKummerZ_cocycle (curveK E k) hFull v.1),
    cocycleLocalConditions_L_subsingleton (k := ℤ) (GS := GKS (QuadraticField k) S)
      (ι := Places (QuadraticField k) S) (Gv := fun v => Gloc (QuadraticField k) v.1)
      (loc := fun v => locMap (QuadraticField k) S v.1)
      (M := twoPowTorsion (QuadraticField k) S (curveK E k))
      (fun v : Places (QuadraticField k) S => discreteKummerZ (curveK E k) hFull v.1)
      (fun v => discreteKummerZ_cocycle (curveK E k) hFull v.1)⟩

/-- **Zero-cycles**: the composite is bijective on `0`-cocycles if `ψ` is. -/
theorem discreteInflation_cycleMap0_bijective
    (ψ : globalTorsCx E k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff E))
    (hψ0 : Function.Bijective (cycleMap0 ψ)) :
    Function.Bijective (cycleMap0 (discreteInflation (hFull := hFull) ψ)) := by
  obtain ⟨hι0, hι1, hLs⟩ := discreteKummer_ι_facts (E := E) (k := k) (S := S) (hFull := hFull)
  have e : cycleMap0 (discreteInflation (hFull := hFull) ψ) = cycleMap0 ψ ∘
      (fun x : {x : (selCx (discreteKummerSelData S (curveK E k) hFull)).toCC.X 0 //
        ((selCx (discreteKummerSelData S (curveK E k) hFull)).toCC.d 0 1).hom x = 0} =>
      (⟨((GHom.toCC (projG (discreteKummerSelData S (curveK E k) hFull))).f 0).hom x.1, by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          (GHom.toCC (projG (discreteKummerSelData S (curveK E k) hFull))).comm,
          ModuleCat.hom_comp, LinearMap.comp_apply, x.2, map_zero]⟩ :
        {m : (discreteKummerSelData S (curveK E k) hFull).G.toCC.X 0 //
          ((discreteKummerSelData S (curveK E k) hFull).G.toCC.d 0 1).hom m = 0})) :=
    funext fun x => cycleMap0_comp (GHom.toCC (projG (discreteKummerSelData S (curveK E k) hFull))) ψ x
  rw [e]
  exact hψ0.comp (zeroCycles_projG_bijective _ hι0 hι1 hLs)

/-- **One-cycles with zero class are boundaries**, if `ψ` detects coboundaries in degree one. -/
theorem discreteInflation_exists_d
    (ψ : globalTorsCx E k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff E))
    (hψ1 : ∀ a ha, cycleClass ψ a ha = 0 → ∃ m, ((globalTorsCx E k S).d 0 1).hom m = a)
    (x : (discreteKummerComplex S (curveK E k) hFull).X 1)
    (hx : ((discreteKummerComplex S (curveK E k) hFull).d 1 2).hom x = 0)
    (h : cycleClass (discreteInflation (hFull := hFull) ψ) x hx = 0) :
    ∃ y, ((discreteKummerComplex S (curveK E k) hFull).d 0 1).hom y = x := by
  obtain ⟨hι0, hι1, _⟩ := discreteKummer_ι_facts (E := E) (k := k) (S := S) (hFull := hFull)
  have hx' := (GCx.toCC_d_hom (selCx (discreteKummerSelData S (curveK E k) hFull)) 1 2 rfl x).symm.trans hx
  obtain ⟨hG, _⟩ := cycle_one_components _ x hx'
  have ha : ((globalTorsCx E k S).d 1 2).hom x.1 = 0 :=
    (GCx.toCC_d_hom (discreteKummerSelData S (curveK E k) hFull).G 1 2 rfl x.1).trans hG
  obtain ⟨m, hm⟩ := hψ1 x.1 ha h
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycle hι0.2 hι1 x hx' m
    ((GCx.toCC_d_hom (discreteKummerSelData S (curveK E k) hFull).G 0 1 rfl m).symm.trans hm)
  exact ⟨y, (GCx.toCC_d_hom (selCx (discreteKummerSelData S (curveK E k) hFull)) 0 1 rfl y).trans hy⟩

open scoped Classical in
/-- **Every Selmer class is reached by a one-cycle**, if every Selmer class is the image of a
cocycle satisfying the discrete Kummer conditions. -/
theorem discreteInflation_exists_cycle
    (ψ : globalTorsCx E k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff E))
    (hsurj : ∀ s ∈ selmerK (sqrtK k) E, ∃ a ha, (∀ v : Places (QuadraticField k) S,
        resOne E k S v a ∈ discreteKummerZ (curveK E k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK E k)))) ∧ cycleClass ψ a ha = s)
    (s : H1 (galK (sqrtK k)) (TwoPowerCoeff E)) (hs : s ∈ selmerK (sqrtK k) E) :
    ∃ x hx, cycleClass (discreteInflation (hFull := hFull) ψ) x hx = s := by
  obtain ⟨a, ha, hmem, hcl⟩ := hsurj s hs
  obtain ⟨z, hz, hz1⟩ := exists_cycle_of_forall_res_mem (k := ℤ) (GS := GKS (QuadraticField k) S)
    (ι := Places (QuadraticField k) S) (Gv := fun v => Gloc (QuadraticField k) v.1)
    (loc := fun v => locMap (QuadraticField k) S v.1)
    (M := twoPowTorsion (QuadraticField k) S (curveK E k))
    (fun v : Places (QuadraticField k) S => discreteKummerZ (curveK E k) hFull v.1)
    (fun v => discreteKummerZ_cocycle (curveK E k) hFull v.1) a
    ((GCx.toCC_d_hom (natCx (contCochains ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S (curveK E k)))) 1 2 rfl a).symm.trans ha) hmem
  have hzcc : ((discreteKummerComplex S (curveK E k) hFull).d 1 2).hom z = 0 :=
    (GCx.toCC_d_hom (selCx (discreteKummerSelData S (curveK E k) hFull)) 1 2 rfl z).trans hz
  have hz1' : ((globalTorsCx E k S).d 1 2).hom z.1 = 0 := hz1 ▸ ha
  refine ⟨z, hzcc, ?_⟩
  have h1 : cycleClass (discreteInflation (hFull := hFull) ψ) z hzcc = cycleClass ψ z.1 hz1' :=
    cycleClass_comp (GHom.toCC (projG (discreteKummerSelData S (curveK E k) hFull))) ψ z hzcc
  exact h1.trans ((cycleClass_congr ψ hz1' ha hz1).trans hcl)

/-- **The coefficient comparison for a general curve `E/ℚ` over `K = ℚ(√k)`**: the fields of
`KummerCoefficientComparison` (and of `KummerCoefficientComparisonSigned` at `E = curve t`) with
`Ecurve ℓ` replaced by `E`. Kind: definition (a structure of data, no new binder). -/
structure KCC (E : WeierstrassCurve ℚ) (k : ℤ) [E.IsElliptic]
    (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k))))
    (hFull : ∀ n : ℕ, FullTorsion (QuadraticField k) S (curveK E k) (2 ^ n)) where
  finite_support : S.Finite
  comparison : (integerCoefficientComplex (coefficientQuotientComplex
      (compactKummerComplex S (curveK E k) hFull))).truncLE 1 ⟶
    subgroupCocycleComplex (selmerK (sqrtK k) E)
  quasiIso : QuasiIso comparison

open scoped Classical in
/-- **A coefficient comparison from an inflation map.** For finite `S`, a map `ψ` from the
continuous cochains of `G_{K,S}` with values in `E(K_S)[2^∞]` to those of `G_K` with values in
`E(ℚˢ)[2^∞]` which is bijective on `0`-cocycles, detects coboundaries in degree one, sends the
`1`-cocycles satisfying the discrete Kummer condition at the places of `S` into the Selmer group,
and reaches every Selmer class from such cocycles, gives a `KummerCoefficientComparison`. -/
def kummerCoefficientComparisonOfInflation (hS : S.Finite)
    (ψ : globalTorsCx E k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff E))
    (hψ0 : Function.Bijective (cycleMap0 ψ))
    (hψ1 : ∀ a ha, cycleClass ψ a ha = 0 → ∃ m, ((globalTorsCx E k S).d 0 1).hom m = a)
    (hloc : ∀ a ha, (∀ v : Places (QuadraticField k) S,
        resOne E k S v a ∈ discreteKummerZ (curveK E k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK E k)))) →
        cycleClass ψ a ha ∈ selmerK (sqrtK k) E)
    (hsurj : ∀ s ∈ selmerK (sqrtK k) E, ∃ a ha, (∀ v : Places (QuadraticField k) S,
        resOne E k S v a ∈ discreteKummerZ (curveK E k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK E k)))) ∧ cycleClass ψ a ha = s) :
    KCC E k S hFull where
  finite_support := hS
  comparison := HomologicalComplex.truncLEMap (coefficientQuotientKummerIso (curveK E k) hFull hS).hom
      (ComplexShape.embeddingUpIntLE 1) ≫
    truncComparison (discreteInflation (hFull := hFull) ψ) (discreteInflation_mem ψ hloc)
  quasiIso := by
    have : IsIso (HomologicalComplex.truncLEMap
        (coefficientQuotientKummerIso (curveK E k) hFull hS).hom (ComplexShape.embeddingUpIntLE 1)) :=
      ⟨⟨HomologicalComplex.truncLEMap (coefficientQuotientKummerIso (curveK E k) hFull hS).inv
          (ComplexShape.embeddingUpIntLE 1), by
        rw [← HomologicalComplex.truncLEMap_comp, Iso.hom_inv_id, HomologicalComplex.truncLEMap_id],
        by rw [← HomologicalComplex.truncLEMap_comp, Iso.inv_hom_id,
          HomologicalComplex.truncLEMap_id]⟩⟩
    have := quasiIso_truncComparison (discreteInflation (hFull := hFull) ψ)
      (discreteInflation_mem ψ hloc) (fun i hi => discreteKummerComplex_subsingleton i hi)
      (discreteInflation_cycleMap0_bijective ψ hψ0) (discreteInflation_exists_d ψ hψ1)
      (discreteInflation_exists_cycle ψ hsurj)
    infer_instance

end Curve

end ZInQ.Manuscript.RC53Assist.CentralBridge.Gen
