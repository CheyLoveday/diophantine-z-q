import ZInQKernel.Contrib.RC53Assist.CentralBridge.CoefficientQuotientSelmer
import ZInQKernel.Contrib.RC53Assist.CentralBridge.TruncComparison
import ZInQKernel.Contrib.RC53Assist.CentralBridge.SelmerConeChase

/-!
# The coefficient comparison from an inflation map

Let `K = ℚ(√k)`, `E = E_ℓ`, `W = E_K`, `M = E(K_S)[2^∞]` and `M' = E(ℚˢ)[2^∞]`. The coefficient
quotient of the compact Kummer complex is the discrete Kummer complex `D` (finite `S`). Given a map
`ψ` from the continuous cochains of `G_{K,S}` with values in `M` to those of `G_K` with values in
`M'` such that

* `ψ` is bijective on `0`-cocycles,
* a `1`-cocycle whose image is a coboundary is a coboundary,
* the image of a `1`-cocycle satisfying the discrete Kummer condition at every place of `S` lies in
  the Selmer group, and
* every Selmer class is the image of such a cocycle,

the composite of the projection of `D` to its global term with `ψ`, on the truncation in degrees
`≤ 1`, is a quasi-isomorphism onto the Selmer cocycle complex: a `KummerCoefficientComparison`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralKummer ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Manuscript.RC53Assist.QuadraticDescent ZInQ.Manuscript.SelmerTwoPower
open TauCeti.ContCohomology
open scoped ZInQ.Manuscript.RC53Assist.CentralBridge

section Generic

variable {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {M' : Type} [AddCommGroup M'] [DistribMulAction G' M'] [TopologicalSpace M'] [DiscreteTopology M']
  [ContinuousSMul G' M']

/-- The zero-cycle map of a composite. -/
theorem cycleMap0_comp {X Y : CochainComplex (ModuleCat.{0} ℤ) ℤ} (f : X ⟶ Y)
    (ψ : Y ⟶ contCochainCx G' M') (x : {x : X.X 0 // (X.d 0 1).hom x = 0}) :
    cycleMap0 (f ≫ ψ) x = cycleMap0 ψ ⟨(f.f 0).hom x.1, by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, f.comm, ModuleCat.hom_comp,
        LinearMap.comp_apply, x.2, map_zero]⟩ :=
  rfl

/-- The class of a one-cycle under a composite. -/
theorem cycleClass_comp {X Y : CochainComplex (ModuleCat.{0} ℤ) ℤ} (f : X ⟶ Y)
    (ψ : Y ⟶ contCochainCx G' M') (x : X.X 1) (hx : (X.d 1 2).hom x = 0) :
    cycleClass (f ≫ ψ) x hx = cycleClass ψ ((f.f 1).hom x) (by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, f.comm, ModuleCat.hom_comp,
        LinearMap.comp_apply, hx, map_zero]) :=
  rfl

end Generic

/-! ### The cone of the discrete Selmer data -/

section Cone

variable (D : SelData ℤ)

/-- The projection of a Selmer cone to its global term is bijective on `0`-cycles, under the
hypotheses of `zeroCycles_fst_bijective`. -/
theorem zeroCycles_projG_bijective (hι0 : Function.Bijective (D.ι.f 0 (1 - 1) (by norm_num)))
    (hι1 : Function.Injective (D.ι.f 1 (2 - 1) (by norm_num)))
    (hL : Subsingleton (D.L.X (0 - 1))) :
    Function.Bijective (fun x : {x : (selCx D).toCC.X 0 // ((selCx D).toCC.d 0 1).hom x = 0} =>
      (⟨((GHom.toCC (projG D)).f 0).hom x.1, by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, (GHom.toCC (projG D)).comm,
          ModuleCat.hom_comp, LinearMap.comp_apply, x.2, map_zero]⟩ :
        {m : D.G.toCC.X 0 // (D.G.toCC.d 0 1).hom m = 0})) := by
  have e1 : ∀ x : (selCx D).toCC.X 0, ((selCx D).toCC.d 0 1).hom x = (selCx D).d 0 1 rfl x :=
    fun x => GCx.toCC_d_hom (selCx D) 0 1 rfl x
  have e2 : ∀ m : D.G.toCC.X 0, (D.G.toCC.d 0 1).hom m = D.G.d 0 1 rfl m :=
    fun m => GCx.toCC_d_hom D.G 0 1 rfl m
  obtain ⟨hinj, hsurj⟩ := zeroCycles_fst_bijective hι0 hι1 hL
  constructor
  · intro x y h
    have h' := @hinj ⟨x.1, (e1 x.1).symm.trans x.2⟩ ⟨y.1, (e1 y.1).symm.trans y.2⟩
      (Subtype.ext (congrArg Subtype.val h))
    exact Subtype.ext (congrArg Subtype.val h')
  · intro m
    obtain ⟨y, hy⟩ := hsurj ⟨m.1, (e2 m.1).symm.trans m.2⟩
    exact ⟨⟨y.1, (e1 y.1).trans y.2⟩, Subtype.ext (congrArg Subtype.val hy)⟩

end Cone

/-! ### The arithmetic comparison -/

section Curve

open ZInQ.Contrib.CloudB3RC53

/-- The curve `E_ℓ` over `K = ℚ(√k)`. -/
abbrev curveK (ℓ : ℕ) (k : ℤ) : WeierstrassCurve (QuadraticField k) :=
  (Ecurve ℓ).baseChange (QuadraticField k)

variable (ℓ : ℕ) (k : ℤ) [(Ecurve ℓ).IsElliptic]
  (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k))))
  (hFull : ∀ n : ℕ, FullTorsion (QuadraticField k) S (curveK ℓ k) (2 ^ n))

/-- The continuous cochains of `G_{K,S}` with values in `E(K_S)[2^∞]`. -/
abbrev globalTorsCx : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (natCx (contCochains ℤ (GKS (QuadraticField k) S)
    (twoPowTorsion (QuadraticField k) S (curveK ℓ k)))).toCC

/-- The restriction of a global `1`-cochain to a place of `S`. -/
def resOne (v : Places (QuadraticField k) S) (a : (globalTorsCx ℓ k S).X 1) :
    contCochain ℤ (Gloc (QuadraticField k) v.1)
      (ResMod (locMap (QuadraticField k) S v.1) (twoPowTorsion (QuadraticField k) S (curveK ℓ k))) 1 :=
  ((resCochains (locMap (QuadraticField k) S v.1)).f 1).hom a

variable {ℓ k S hFull}

/-- The composite of the projection of the discrete Kummer complex to its global term with a map
`ψ` out of the global cochains. -/
def discreteInflation
    (ψ : globalTorsCx ℓ k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) :
    discreteKummerComplex S (curveK ℓ k) hFull ⟶
      contCochainCx (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)) :=
  GHom.toCC (projG (discreteKummerSelData S (curveK ℓ k) hFull)) ≫ ψ

open scoped Classical in
/-- **One-cycles of the discrete Kummer complex give Selmer classes**, if `ψ` sends cocycles
satisfying the discrete Kummer conditions into the Selmer group. -/
theorem discreteInflation_mem
    (ψ : globalTorsCx ℓ k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hloc : ∀ a ha, (∀ v : Places (QuadraticField k) S,
        resOne ℓ k S v a ∈ discreteKummerZ (curveK ℓ k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK ℓ k)))) →
        cycleClass ψ a ha ∈ SelK ℓ k)
    (x : (discreteKummerComplex S (curveK ℓ k) hFull).X 1)
    (hx : ((discreteKummerComplex S (curveK ℓ k) hFull).d 1 2).hom x = 0) :
    cycleClass (discreteInflation (hFull := hFull) ψ) x hx ∈ SelK ℓ k := by
  have hx' := (GCx.toCC_d_hom (selCx (discreteKummerSelData S (curveK ℓ k) hFull)) 1 2 rfl x).symm.trans hx
  obtain ⟨hG, _⟩ := cycle_one_components _ x hx'
  have ha : ((globalTorsCx ℓ k S).d 1 2).hom x.1 = 0 :=
    (GCx.toCC_d_hom (discreteKummerSelData S (curveK ℓ k) hFull).G 1 2 rfl x.1).trans hG
  have key := hloc x.1 ha fun v => cycle_res_mem (k := ℤ) (GS := GKS (QuadraticField k) S)
    (ι := Places (QuadraticField k) S) (Gv := fun v => Gloc (QuadraticField k) v.1)
    (loc := fun v => locMap (QuadraticField k) S v.1)
    (M := twoPowTorsion (QuadraticField k) S (curveK ℓ k))
    (fun v : Places (QuadraticField k) S => discreteKummerZ (curveK ℓ k) hFull v.1)
    (fun v => discreteKummerZ_cocycle (curveK ℓ k) hFull v.1) x hx' v
  exact key

/-- The discrete Kummer complex vanishes in negative degrees. -/
theorem discreteKummerComplex_subsingleton (i : ℤ) (hi : i < 0) :
    Subsingleton ((discreteKummerComplex S (curveK ℓ k) hFull).X i) := by
  obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
  exact ⟨fun a b => Prod.ext (Subsingleton.elim (α := PUnit) a.1 b.1)
    (Prod.ext (funext fun v => Subsingleton.elim (α := PUnit) (a.2.1 v) (b.2.1 v))
      (funext fun v => Subsingleton.elim (α := PUnit) (a.2.2 v) (b.2.2 v)))⟩

open scoped Classical in
/-- The degree-zero, -one and -two facts on the local conditions of the discrete Kummer data. -/
theorem discreteKummer_ι_facts :
    Function.Bijective ((discreteKummerSelData S (curveK ℓ k) hFull).ι.f 0 (1 - 1) (by norm_num)) ∧
    Function.Injective ((discreteKummerSelData S (curveK ℓ k) hFull).ι.f 1 (2 - 1) (by norm_num)) ∧
    Subsingleton ((discreteKummerSelData S (curveK ℓ k) hFull).L.X (0 - 1)) :=
  ⟨cocycleLocalConditions_ι_zero_bijective (k := ℤ) (GS := GKS (QuadraticField k) S)
      (ι := Places (QuadraticField k) S) (Gv := fun v => Gloc (QuadraticField k) v.1)
      (loc := fun v => locMap (QuadraticField k) S v.1)
      (M := twoPowTorsion (QuadraticField k) S (curveK ℓ k))
      (fun v : Places (QuadraticField k) S => discreteKummerZ (curveK ℓ k) hFull v.1)
      (fun v => discreteKummerZ_cocycle (curveK ℓ k) hFull v.1),
    cocycleLocalConditions_ι_one_injective (k := ℤ) (GS := GKS (QuadraticField k) S)
      (ι := Places (QuadraticField k) S) (Gv := fun v => Gloc (QuadraticField k) v.1)
      (loc := fun v => locMap (QuadraticField k) S v.1)
      (M := twoPowTorsion (QuadraticField k) S (curveK ℓ k))
      (fun v : Places (QuadraticField k) S => discreteKummerZ (curveK ℓ k) hFull v.1)
      (fun v => discreteKummerZ_cocycle (curveK ℓ k) hFull v.1),
    cocycleLocalConditions_L_subsingleton (k := ℤ) (GS := GKS (QuadraticField k) S)
      (ι := Places (QuadraticField k) S) (Gv := fun v => Gloc (QuadraticField k) v.1)
      (loc := fun v => locMap (QuadraticField k) S v.1)
      (M := twoPowTorsion (QuadraticField k) S (curveK ℓ k))
      (fun v : Places (QuadraticField k) S => discreteKummerZ (curveK ℓ k) hFull v.1)
      (fun v => discreteKummerZ_cocycle (curveK ℓ k) hFull v.1)⟩

/-- **Zero-cycles**: the composite is bijective on `0`-cocycles if `ψ` is. -/
theorem discreteInflation_cycleMap0_bijective
    (ψ : globalTorsCx ℓ k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hψ0 : Function.Bijective (cycleMap0 ψ)) :
    Function.Bijective (cycleMap0 (discreteInflation (hFull := hFull) ψ)) := by
  obtain ⟨hι0, hι1, hLs⟩ := discreteKummer_ι_facts (ℓ := ℓ) (k := k) (S := S) (hFull := hFull)
  have e : cycleMap0 (discreteInflation (hFull := hFull) ψ) = cycleMap0 ψ ∘
      (fun x : {x : (selCx (discreteKummerSelData S (curveK ℓ k) hFull)).toCC.X 0 //
        ((selCx (discreteKummerSelData S (curveK ℓ k) hFull)).toCC.d 0 1).hom x = 0} =>
      (⟨((GHom.toCC (projG (discreteKummerSelData S (curveK ℓ k) hFull))).f 0).hom x.1, by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          (GHom.toCC (projG (discreteKummerSelData S (curveK ℓ k) hFull))).comm,
          ModuleCat.hom_comp, LinearMap.comp_apply, x.2, map_zero]⟩ :
        {m : (discreteKummerSelData S (curveK ℓ k) hFull).G.toCC.X 0 //
          ((discreteKummerSelData S (curveK ℓ k) hFull).G.toCC.d 0 1).hom m = 0})) :=
    funext fun x => cycleMap0_comp (GHom.toCC (projG (discreteKummerSelData S (curveK ℓ k) hFull))) ψ x
  rw [e]
  exact hψ0.comp (zeroCycles_projG_bijective _ hι0 hι1 hLs)

/-- **One-cycles with zero class are boundaries**, if `ψ` detects coboundaries in degree one. -/
theorem discreteInflation_exists_d
    (ψ : globalTorsCx ℓ k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hψ1 : ∀ a ha, cycleClass ψ a ha = 0 → ∃ m, ((globalTorsCx ℓ k S).d 0 1).hom m = a)
    (x : (discreteKummerComplex S (curveK ℓ k) hFull).X 1)
    (hx : ((discreteKummerComplex S (curveK ℓ k) hFull).d 1 2).hom x = 0)
    (h : cycleClass (discreteInflation (hFull := hFull) ψ) x hx = 0) :
    ∃ y, ((discreteKummerComplex S (curveK ℓ k) hFull).d 0 1).hom y = x := by
  obtain ⟨hι0, hι1, _⟩ := discreteKummer_ι_facts (ℓ := ℓ) (k := k) (S := S) (hFull := hFull)
  have hx' := (GCx.toCC_d_hom (selCx (discreteKummerSelData S (curveK ℓ k) hFull)) 1 2 rfl x).symm.trans hx
  obtain ⟨hG, _⟩ := cycle_one_components _ x hx'
  have ha : ((globalTorsCx ℓ k S).d 1 2).hom x.1 = 0 :=
    (GCx.toCC_d_hom (discreteKummerSelData S (curveK ℓ k) hFull).G 1 2 rfl x.1).trans hG
  obtain ⟨m, hm⟩ := hψ1 x.1 ha h
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycle hι0.2 hι1 x hx' m
    ((GCx.toCC_d_hom (discreteKummerSelData S (curveK ℓ k) hFull).G 0 1 rfl m).symm.trans hm)
  exact ⟨y, (GCx.toCC_d_hom (selCx (discreteKummerSelData S (curveK ℓ k) hFull)) 0 1 rfl y).trans hy⟩

open scoped Classical in
/-- **Every Selmer class is reached by a one-cycle**, if every Selmer class is the image of a
cocycle satisfying the discrete Kummer conditions. -/
theorem discreteInflation_exists_cycle
    (ψ : globalTorsCx ℓ k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hsurj : ∀ s ∈ SelK ℓ k, ∃ a ha, (∀ v : Places (QuadraticField k) S,
        resOne ℓ k S v a ∈ discreteKummerZ (curveK ℓ k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK ℓ k)))) ∧ cycleClass ψ a ha = s)
    (s : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) (hs : s ∈ SelK ℓ k) :
    ∃ x hx, cycleClass (discreteInflation (hFull := hFull) ψ) x hx = s := by
  obtain ⟨a, ha, hmem, hcl⟩ := hsurj s hs
  obtain ⟨z, hz, hz1⟩ := exists_cycle_of_forall_res_mem (k := ℤ) (GS := GKS (QuadraticField k) S)
    (ι := Places (QuadraticField k) S) (Gv := fun v => Gloc (QuadraticField k) v.1)
    (loc := fun v => locMap (QuadraticField k) S v.1)
    (M := twoPowTorsion (QuadraticField k) S (curveK ℓ k))
    (fun v : Places (QuadraticField k) S => discreteKummerZ (curveK ℓ k) hFull v.1)
    (fun v => discreteKummerZ_cocycle (curveK ℓ k) hFull v.1) a
    ((GCx.toCC_d_hom (natCx (contCochains ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S (curveK ℓ k)))) 1 2 rfl a).symm.trans ha) hmem
  have hzcc : ((discreteKummerComplex S (curveK ℓ k) hFull).d 1 2).hom z = 0 :=
    (GCx.toCC_d_hom (selCx (discreteKummerSelData S (curveK ℓ k) hFull)) 1 2 rfl z).trans hz
  have hz1' : ((globalTorsCx ℓ k S).d 1 2).hom z.1 = 0 := hz1 ▸ ha
  refine ⟨z, hzcc, ?_⟩
  have h1 : cycleClass (discreteInflation (hFull := hFull) ψ) z hzcc = cycleClass ψ z.1 hz1' :=
    cycleClass_comp (GHom.toCC (projG (discreteKummerSelData S (curveK ℓ k) hFull))) ψ z hzcc
  exact h1.trans ((cycleClass_congr ψ hz1' ha hz1).trans hcl)

open scoped Classical in
/-- **A coefficient comparison from an inflation map.** For finite `S`, a map `ψ` from the
continuous cochains of `G_{K,S}` with values in `E(K_S)[2^∞]` to those of `G_K` with values in
`E(ℚˢ)[2^∞]` which is bijective on `0`-cocycles, detects coboundaries in degree one, sends the
`1`-cocycles satisfying the discrete Kummer condition at the places of `S` into the Selmer group,
and reaches every Selmer class from such cocycles, gives a `KummerCoefficientComparison`. -/
def kummerCoefficientComparisonOfInflation (hS : S.Finite)
    (ψ : globalTorsCx ℓ k S ⟶ contCochainCx (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hψ0 : Function.Bijective (cycleMap0 ψ))
    (hψ1 : ∀ a ha, cycleClass ψ a ha = 0 → ∃ m, ((globalTorsCx ℓ k S).d 0 1).hom m = a)
    (hloc : ∀ a ha, (∀ v : Places (QuadraticField k) S,
        resOne ℓ k S v a ∈ discreteKummerZ (curveK ℓ k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK ℓ k)))) →
        cycleClass ψ a ha ∈ SelK ℓ k)
    (hsurj : ∀ s ∈ SelK ℓ k, ∃ a ha, (∀ v : Places (QuadraticField k) S,
        resOne ℓ k S v a ∈ discreteKummerZ (curveK ℓ k) hFull v.1 ⊔
          contB1 ℤ (Gloc (QuadraticField k) v.1) (ResMod (locMap (QuadraticField k) S v.1)
            (twoPowTorsion (QuadraticField k) S (curveK ℓ k)))) ∧ cycleClass ψ a ha = s) :
    KummerCoefficientComparison ℓ k S hFull where
  finite_support := hS
  comparison := HomologicalComplex.truncLEMap (coefficientQuotientKummerIso (curveK ℓ k) hFull hS).hom
      (ComplexShape.embeddingUpIntLE 1) ≫
    truncComparison (discreteInflation (hFull := hFull) ψ) (discreteInflation_mem ψ hloc)
  quasiIso := by
    have : IsIso (HomologicalComplex.truncLEMap
        (coefficientQuotientKummerIso (curveK ℓ k) hFull hS).hom (ComplexShape.embeddingUpIntLE 1)) :=
      ⟨⟨HomologicalComplex.truncLEMap (coefficientQuotientKummerIso (curveK ℓ k) hFull hS).inv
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

end ZInQ.Manuscript.RC53Assist.CentralBridge
