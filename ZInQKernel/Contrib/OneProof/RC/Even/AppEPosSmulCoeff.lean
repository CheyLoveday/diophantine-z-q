import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowTrans

/-!
# The scalar action on positive-complex cohomology, read over `ℤ`

For a discrete `R`-module `M` with a commuting `G`-action and `r : R`, the action of `r` on the
cohomology of the positive complex over `R`, read over `ℤ` through `homologyPosComplexIntAddEquiv`,
is the coefficient map of multiplication by `r` (`homologyPosComplexIntAddEquiv_smul`).

* `posSmulNat r`: multiplication by `r` on the underlying abelian groups of `R`-modules, a natural
  endomorphism of the restriction of scalars to `ℤ`.
* `posSmulCoeff_chain`: on positive complexes, `posSmulNat r` followed by the comparison with the
  positive complex over `ℤ` is that comparison followed by the coefficient map of any additive map
  acting as `r`, through cochains, mapping cones and shifts.
-/

open CategoryTheory Limits

namespace ZInQ.Manuscript.RC.Even.AppE

/-! ### Multiplication by a scalar as a natural transformation -/

section SmulNat

variable {R : Type} [Ring R]

/-- Multiplication by `r` on the underlying abelian groups of `R`-modules, as a natural
endomorphism of the restriction of scalars to `ℤ`. -/
noncomputable def posSmulNat (r : R) :
    ModuleCat.restrictScalars.{0} (algebraMap ℤ R) ⟶ ModuleCat.restrictScalars.{0} (algebraMap ℤ R) where
  app X := @ModuleCat.ofHom ℤ _ X X _ (Module.compHom X (algebraMap ℤ R)) _
    (Module.compHom X (algebraMap ℤ R))
    (@LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) X X _ _ (Module.compHom X (algebraMap ℤ R))
      (Module.compHom X (algebraMap ℤ R)) ⟨fun x => r • x, fun x y => smul_add r x y⟩
      (fun n x => by
        change r • ((algebraMap ℤ R n) • x) = (algebraMap ℤ R n) • (r • x)
        rw [algebraMap_smul, algebraMap_smul]
        exact smul_comm r n x))
  naturality X Y f := ModuleCat.hom_ext (LinearMap.ext fun x => (f.hom.map_smul r x).symm)

/-- PROVED: the class of `r • z` is `r` times the class of `z`. -/
theorem posSmulCoeff_cls_smul (S : ShortComplex (ModuleCat.{0} R)) (r : R)
    (z : LinearMap.ker S.g.hom) : posTrCls S (r • z) = r • posTrCls S z :=
  (congrArg S.homologyπ.hom (map_smul S.moduleCatCyclesIso.inv.hom r z)).trans
    (map_smul S.homologyπ.hom r _)

end SmulNat

/-! ### Shifts and mapping cones under a natural transformation -/

section Generic

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

/-- PROVED: the shift isomorphisms commute with a natural transformation `τ : F₁ ⟶ F₂`. -/
theorem posSmul_natTrans_shift (F₁ F₂ : C ⥤ D) [F₁.Additive] [F₂.Additive] (τ : F₁ ⟶ F₂)
    (K : CochainComplex C ℤ) (n : ℤ) :
    (NatTrans.mapHomologicalComplex τ _).app ((shiftFunctor (CochainComplex C ℤ) n).obj K) ≫
        ((F₂.mapHomologicalComplex _).commShiftIso n).hom.app K =
      ((F₁.mapHomologicalComplex _).commShiftIso n).hom.app K ≫
        (shiftFunctor (CochainComplex D ℤ) n).map ((NatTrans.mapHomologicalComplex τ _).app K) := by
  ext i
  simp [Functor.mapHomologicalComplex_commShiftIso_hom_app_f, CochainComplex.shiftFunctor_map_f']

/-- PROVED: an isomorphism `A` carrying `τ` to `P` carries `τ` on a shift to the shift of `P`,
through the shift comparison of `F`. -/
theorem posSmul_shift_iso (F : C ⥤ D) [F.Additive] (τ : F ⟶ F) (Z : CochainComplex C ℤ)
    {W : CochainComplex D ℤ} (A : (F.mapHomologicalComplex _).obj Z ≅ W) (P : W ⟶ W)
    (hA : (NatTrans.mapHomologicalComplex τ _).app Z ≫ A.hom = A.hom ≫ P) (n : ℤ) :
    (NatTrans.mapHomologicalComplex τ _).app ((shiftFunctor (CochainComplex C ℤ) n).obj Z) ≫
        (((F.mapHomologicalComplex _).commShiftIso n).app Z ≪≫
          (shiftFunctor (CochainComplex D ℤ) n).mapIso A).hom =
      (((F.mapHomologicalComplex _).commShiftIso n).app Z ≪≫
          (shiftFunctor (CochainComplex D ℤ) n).mapIso A).hom ≫
        (shiftFunctor (CochainComplex D ℤ) n).map P := by
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% (posSmul_natTrans_shift F F τ Z n), ← Functor.map_comp, hA, Functor.map_comp]

variable [HasBinaryBiproducts C] [HasBinaryBiproducts D]

open CochainComplex.mappingCone in
/-- PROVED: the comparison of mapping cones under functors commutes with a natural transformation
`τ : F₁ ⟶ F₂`. -/
theorem posSmul_natTrans_cone (F₁ F₂ : C ⥤ D) [F₁.Additive] [F₂.Additive] (τ : F₁ ⟶ F₂)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    (NatTrans.mapHomologicalComplex τ _).app (CochainComplex.mappingCone φ) ≫
        (mapHomologicalComplexIso φ F₂).hom =
      (mapHomologicalComplexIso φ F₁).hom ≫
        CochainComplex.mappingCone.map ((F₁.mapHomologicalComplex _).map φ)
          ((F₂.mapHomologicalComplex _).map φ)
          ((NatTrans.mapHomologicalComplex τ _).app K) ((NatTrans.mapHomologicalComplex τ _).app L)
          ((NatTrans.mapHomologicalComplex τ _).naturality φ) := by
  ext n
  refine ext_to _ n (n + 1) rfl ?_ ?_
  · simp only [HomologicalComplex.comp_f, Category.assoc, posTr_coneIso_fst, posTr_coneMap_fst,
      NatTrans.mapHomologicalComplex_app_f]
    rw [← Category.assoc, posTr_coneIso_fst]
    exact (τ.naturality _).symm
  · simp only [HomologicalComplex.comp_f, Category.assoc, posTr_coneIso_snd, posTr_coneMap_snd,
      NatTrans.mapHomologicalComplex_app_f]
    rw [← Category.assoc, posTr_coneIso_snd]
    exact (τ.naturality _).symm

open CochainComplex.mappingCone in
/-- PROVED: if isomorphisms `a, b` carry `τ : F ⟶ F` to `p, q`, the comparison of the cone of `φ`
under `F` with the cone of `ψ` carries `τ` to the map of cones induced by `p, q`. -/
theorem posSmul_cone_square (F : C ⥤ D) [F.Additive] (τ : F ⟶ F) {K L : CochainComplex C ℤ}
    (φ : K ⟶ L) {K₀ L₀ : CochainComplex D ℤ} (ψ : K₀ ⟶ L₀) (a : (F.mapHomologicalComplex _).obj K ≅ K₀)
    (b : (F.mapHomologicalComplex _).obj L ≅ L₀)
    (hab : (F.mapHomologicalComplex _).map φ ≫ b.hom = a.hom ≫ ψ) (p : K₀ ⟶ K₀) (q : L₀ ⟶ L₀)
    (hpq : ψ ≫ q = p ≫ ψ) (hK : (NatTrans.mapHomologicalComplex τ _).app K ≫ a.hom = a.hom ≫ p)
    (hL : (NatTrans.mapHomologicalComplex τ _).app L ≫ b.hom = b.hom ≫ q) :
    (NatTrans.mapHomologicalComplex τ _).app (CochainComplex.mappingCone φ) ≫
        (mapHomologicalComplexIso φ F ≪≫ mappingConeIsoOfSquare _ ψ a b hab).hom =
      (mapHomologicalComplexIso φ F ≪≫ mappingConeIsoOfSquare _ ψ a b hab).hom ≫
        CochainComplex.mappingCone.map ψ ψ p q hpq := by
  simp only [Iso.trans_hom, mappingConeIsoOfSquare]
  rw [reassoc_of% (posSmul_natTrans_cone F F τ φ), Category.assoc, ← map_comp, ← map_comp]
  exact congrArg ((mapHomologicalComplexIso φ F).hom ≫ ·) (mappingCone_map_congr _ _ hK hL _ _)

end Generic

/-! ### Cochains -/

section Cochains

variable {R : Type} [Ring R] [TopologicalSpace R]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- Multiplication by `r` on the underlying module of a representation. -/
def posSmulV (Y : TopRep.{0} R K) (r : R) (y : Y.V) : Y.V :=
  r • y

variable (X : TopRep.{0} R K) (r : R)
  (c : TopRep.restrictScalarsInt.obj X ⟶ TopRep.restrictScalarsInt.obj X)

/-- PROVED: along the resolutions, an additive map acting as `r` induces multiplication by `r`. -/
theorem posSmulCoeff_resolution (hc : ∀ a : X.V, c.hom a = r • a) :
    ∀ (m : ℕ) (w : (TopRep.resolutionX (TopRep.restrictScalarsInt.obj X) m).V),
      (TopRep.resolutionXRestrictScalarsIntIso X m).hom.hom
          ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id K) c m).hom w) =
        posSmulV (X.resolutionX m) r ((TopRep.resolutionXRestrictScalarsIntIso X m).hom.hom w)
  | 0, w => hc w
  | m + 1, w => by
    refine ContinuousMap.ext fun x => ?_
    have h1 := TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply X m w x
    have h2 := TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply X m
      ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id K) c (m + 1)).hom w) x
    exact h2.trans ((posSmulCoeff_resolution hc m (w x)).trans
      (congrArg (posSmulV (X.resolutionX m) r) h1.symm))

/-- PROVED: on the `ℕ`-indexed cochains, multiplication by `r`, read over `ℤ`, is the coefficient
map of `c`. -/
theorem posSmulCoeff_cochainsN (hc : ∀ a : X.V, c.hom a = r • a) :
    (NatTrans.mapHomologicalComplex (posSmulNat r) _).app (cochainsN X) ≫
        (cochainsNRestrictScalarsIntIso X).hom =
      (cochainsNRestrictScalarsIntIso X).hom ≫
        ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex _).map
          (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id K) c) := by
  rw [← Iso.inv_comp_eq]
  simp only [← Category.assoc]
  rw [← Iso.eq_comp_inv]
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun u => ?_)
  apply Subtype.ext
  have e2 := TopRep.coe_homogeneousCochainsRestrictScalarsIntIso_hom_f X n u
  have e4 := TopRep.coe_homogeneousCochainsRestrictScalarsIntIso_hom_f X n
    ((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id K) c).f n u)
  rw [posTr_cochainsMap_val] at e4
  exact (congrArg (posSmulV (X.resolutionX (n + 1)) r) e2).trans
    ((posSmulCoeff_resolution X r c hc (n + 1) u.1).symm.trans e4.symm)

/-- PROVED: on the `ℤ`-indexed cochains, multiplication by `r`, read over `ℤ`, is the coefficient
map of `c`. -/
theorem posSmulCoeff_cochainsZ (hc : ∀ a : X.V, c.hom a = r • a) :
    (NatTrans.mapHomologicalComplex (posSmulNat r) _).app (cochainsZ X) ≫
        (cochainsZRestrictScalarsIntIso X).hom =
      (cochainsZRestrictScalarsIntIso X).hom ≫ coeffCochainsZ c := by
  dsimp only [cochainsZRestrictScalarsIntIso, coeffCochainsZ, cochainsZMap]
  simp only [Iso.trans_hom, extendIsoOfIso, Category.assoc]
  rw [posTr_mapExtendIso_eq,
    reassoc_of% (posTr_natTrans_extend ComplexShape.embeddingUpNat (posSmulNat r) (cochainsN X)),
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    posSmulCoeff_cochainsN X r c hc]

end Cochains

/-! ### Positive complexes -/

section Chain

variable {R : Type} [Ring R] [TopologicalSpace R]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
variable (X : TopRep.{0} R G) (r : R)
  (c : TopRep.restrictScalarsInt.obj X ⟶ TopRep.restrictScalarsInt.obj X)

/-- PROVED: on positive complexes, multiplication by `r`, read over `ℤ`, is the coefficient map of
any additive map `c` acting as `r`. -/
theorem posSmulCoeff_chain (hc : ∀ a : X.V, c.hom a = r • a) :
    (NatTrans.mapHomologicalComplex (posSmulNat r) _).app (posComplex X H) ≫
        (posComplexRestrictScalarsIntIso H X).hom =
      (posComplexRestrictScalarsIntIso H X).hom ≫ posCoeffMap H c := by
  have hcone := posSmul_cone_square (ModuleCat.restrictScalars (algebraMap ℤ R)) (posSmulNat r)
    (resMap X H) (cochainsZMap (subgroupInclusion H)
      (TopRep.resRestrictScalarsIntMap (subgroupInclusion H : H →* G)
        (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X))))
    (cochainsZRestrictScalarsIntIso X)
    (cochainsZRestrictScalarsIntIso (TopRep.res (subgroupInclusion H : H →* G) X))
    (resMap_comp_cochainsZRestrictScalarsIntIso_hom H X) (coeffCochainsZ c)
    (coeffCochainsZ ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map c))
    (resMap_comp_coeffCochainsZ H c) (posSmulCoeff_cochainsZ X r c hc)
    (posSmulCoeff_cochainsZ (TopRep.res (subgroupInclusion H : H →* G) X) r
      ((TopRep.resFunctor (subgroupInclusion H : H →* G)).map c) fun a => hc a)
  exact posSmul_shift_iso (ModuleCat.restrictScalars (algebraMap ℤ R)) (posSmulNat r)
    (CochainComplex.mappingCone (resMap X H)) _ _ hcone (-1)

end Chain

section Main

variable {R : Type} [Ring R] [TopologicalSpace R]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : Type) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M] (H : Subgroup G)

/-- PROVED: `posSmulCoeff_chain` for a discrete module, with the coefficient map of
multiplication by `r`. -/
theorem posSmulCoeff_chain_disc (r : R) :
    (NatTrans.mapHomologicalComplex (posSmulNat r) _).app
        (posComplex (TauCeti.ofDiscreteModule R G M) H) ≫ (posComplexIntIso (R := R) M H).hom =
      (posComplexIntIso (R := R) M H).hom ≫
        posCoeffMap H (posTrCoeffZ (DistribSMul.toAddMonoidHom M r)
          (fun g m => (smul_comm g r m).symm)) :=
  posSmulCoeff_chain H (TauCeti.ofDiscreteModule R G M) r _ fun _ => rfl

/-- PROVED: **the scalar action on positive-complex cohomology, read over `ℤ`.** The action of `r`
on the cohomology of the positive complex over `R`, read over `ℤ`, is the coefficient map of
multiplication by `r`. -/
theorem homologyPosComplexIntAddEquiv_smul (q : ℤ) (r : R)
    (c : (posComplex (TauCeti.ofDiscreteModule R G M) H).homology q) :
    homologyPosComplexIntAddEquiv M H q (r • c) =
      (HomologicalComplex.homologyMap (posCoeffMap H (posTrCoeffZ (DistribSMul.toAddMonoidHom M r)
        (fun g m => (smul_comm g r m).symm))) q).hom (homologyPosComplexIntAddEquiv M H q c) := by
  obtain ⟨z, rfl⟩ := posTrCls_surjective _ c
  refine (congrArg (homologyPosComplexIntAddEquiv M H q) (posSmulCoeff_cls_smul _ r z).symm).trans ?_
  rw [posTr_intEquiv_cls, posTr_intEquiv_cls, posTrCls_hc']
  exact posTrCls_congr _ (congrArg (fun f => (f.f q).hom z.1) (posSmulCoeff_chain_disc M H r))

end Main

end ZInQ.Manuscript.RC.Even.AppE
