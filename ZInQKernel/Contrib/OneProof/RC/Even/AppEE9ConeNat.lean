import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9ConeCmp

/-! # Naturality of the positive-complex / coinduction-quotient comparison

PROVED: restriction, Shapiro, the unit and the quotient map are natural on `ℤ`-indexed cochains;
`posMap f : C⁺(A) ⟶ C⁺(A')`; and `posCoindIso` is natural in `A` (`posCoindIso_naturality`).
-/

noncomputable section

open CategoryTheory Limits ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT

namespace ZInQ.Manuscript.RC.Even.AppE

section Naturality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
  {A A' : DiscMod G} (f : A ⟶ A')

/-- `f` on `C(G, −)`. -/
abbrev cZ {N N' : DiscMod G} (g : N ⟶ N') :
    cochainsZ ((discModToTopRep G).obj N) ⟶ cochainsZ ((discModToTopRep G).obj N') :=
  HomologicalComplex.extendMap (contCochainsMap ((discModToTopRep G).map g))
    ComplexShape.embeddingUpNat

theorem cZ_comp {N N' N'' : DiscMod G} (g : N ⟶ N') (g' : N' ⟶ N'') :
    cZ (g ≫ g') = cZ g ≫ cZ g' := by
  rw [cZ, cZ, cZ, ← HomologicalComplex.extendMap_comp, contCochainsMap_comp,
    CategoryTheory.Functor.map_comp]

theorem res_resolution_nat : ∀ (i : ℕ)
    (F : (TopRep.resolutionX ((discModToTopRep G).obj A) i).V),
    (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id H)
        ((discModToTopRep H).map ((pullbackDisc (subgroupIncl H)).map f)) i).hom
        ((ContinuousCohomology.resolutionMap (subgroupIncl H)
          (𝟙 (TopRep.res (subgroupIncl H : H →* G) ((discModToTopRep G).obj A))) i).hom F) =
      (ContinuousCohomology.resolutionMap (subgroupIncl H)
          (𝟙 (TopRep.res (subgroupIncl H : H →* G) ((discModToTopRep G).obj A'))) i).hom
        ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
          ((discModToTopRep G).map f) i).hom F)
  | 0, _ => rfl
  | i + 1, _ => by
    ext x
    exact res_resolution_nat i _

/-- `f` on `C(H, res −)`. -/
abbrev cZH {M M' : DiscMod H} (g : M ⟶ M') :
    cochainsZ ((discModToTopRep H).obj M) ⟶ cochainsZ ((discModToTopRep H).obj M') :=
  HomologicalComplex.extendMap (contCochainsMap ((discModToTopRep H).map g))
    ComplexShape.embeddingUpNat

/-- **Restriction is natural.** -/
theorem resMap_naturality :
    resMapD H A ≫ cZH H ((pullbackDisc (subgroupIncl H)).map f) = cZ f ≫ resMapD H A' := by
  dsimp only [resMapD, cochainsZMap, cZ, cZH]
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
  congr 1
  ext i v
  apply Subtype.ext
  exact res_resolution_nat H f (i + 1) v.1

/-- **Shapiro on `ℤ`-cochains is natural.** -/
theorem posShZ_naturality :
    posShZ H A ≫ cZH H ((pullbackDisc (subgroupIncl H)).map f) =
      cZ ((coindFin H).map ((pullbackDisc (subgroupIncl H)).map f)) ≫ posShZ H A' := by
  dsimp only [posShZ, cochainsZMap, cZ, cZH]
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
  congr 1
  exact shapCochains_naturality H ((pullbackDisc (subgroupIncl H)).map f)

theorem posUnitZ_naturality :
    posUnitZ H A ≫ cZ ((coindFin H).map ((pullbackDisc (subgroupIncl H)).map f)) =
      cZ f ≫ posUnitZ H A' := by
  change cZ _ ≫ cZ _ = cZ _ ≫ cZ _
  rw [← cZ_comp, ← cZ_comp, coindUnit_naturality]

theorem posQuotZ_naturality :
    posQuotZ H A ≫ cZ (coindQuotMap H f) =
      cZ ((coindFin H).map ((pullbackDisc (subgroupIncl H)).map f)) ≫ posQuotZ H A' := by
  change cZ _ ≫ cZ _ = cZ _ ≫ cZ _
  rw [← cZ_comp, ← cZ_comp, coindQuotπ_naturality]

/-- `cone(res_A) ⟶ cone(res_{A'})` over `f`. -/
def posConeR : CochainComplex.mappingCone (resMapD H A) ⟶
    CochainComplex.mappingCone (resMapD H A') :=
  CochainComplex.mappingCone.map _ _ (cZ f) (cZH H ((pullbackDisc (subgroupIncl H)).map f))
    (resMap_naturality H f)

/-- **The positive complex is functorial**: `C⁺(A) ⟶ C⁺(A')`. -/
def posMap : mapFiber (resMapD H A) ⟶ mapFiber (resMapD H A') :=
  (shiftFunctor (CochainComplex (ModuleCat ℤ) ℤ) (-1 : ℤ)).map (posConeR H f)

end Naturality

section NatIso

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] (H : Subgroup G) [Finite H] {A A' : DiscMod G} (f : A ⟶ A')

theorem mappingCone_map_congr {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) {a a' : K₁ ⟶ K₂}
    {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b') (h : φ₁ ≫ b = a ≫ φ₂) (h' : φ₁ ≫ b' = a' ≫ φ₂) :
    CochainComplex.mappingCone.map φ₁ φ₂ a b h = CochainComplex.mappingCone.map φ₁ φ₂ a' b' h' := by
  subst ha hb
  rfl

/-- `cone(unit_A) ⟶ cone(unit_{A'})` over `f`. -/
def posConeU : CochainComplex.mappingCone (posUnitZ H A) ⟶ CochainComplex.mappingCone (posUnitZ H A') :=
  CochainComplex.mappingCone.map _ _ (cZ f) (cZ ((coindFin H).map ((pullbackDisc (subgroupIncl H)).map f)))
    (posUnitZ_naturality H f)

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] [Finite H] in
theorem posConeDesc_naturality :
    posConeDesc H A ≫ cZ (coindQuotMap H f) = posConeU H f ≫ posConeDesc H A' := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  have hq := congrArg (fun φ => HomologicalComplex.Hom.f φ n) (posQuotZ_naturality H f)
  simp only [HomologicalComplex.comp_f] at hq
  refine CochainComplex.mappingCone.ext_from (posUnitZ H A) (n + 1) n (by omega) ?_ ?_
  · simp [posConeDesc, posConeU, CochainComplex.mappingCone.map]
  · simp only [posConeDesc, posConeU, CochainComplex.mappingCone.map, HomologicalComplex.comp_f,
      CochainComplex.mappingCone.inr_f_desc_f_assoc, CochainComplex.mappingCone.inr_f_desc_f,
      Category.assoc]
    exact hq

omit [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] [Finite H] in
theorem posConeMap_naturality :
    posConeU H f ≫ posConeMap H A' = posConeMap H A ≫ posConeR H f := by
  rw [posConeU, posConeMap, posConeMap, posConeR, ← CochainComplex.mappingCone.map_comp,
    ← CochainComplex.mappingCone.map_comp]
  exact mappingCone_map_congr _ _ (by rw [Category.comp_id, Category.id_comp])
    (posShZ_naturality H f).symm _ _

theorem mapFiberHomologyIso_inv_naturality {C : Type*} [Category C] [Abelian C]
    {K L K' L' : CochainComplex C ℤ} {φ : K ⟶ L} {φ' : K' ⟶ L'}
    (g : CochainComplex.mappingCone φ ⟶ CochainComplex.mappingCone φ') (q q' : ℤ) (h : q' + 1 = q) :
    (mapFiberHomologyIso φ q q' h).inv ≫
        HomologicalComplex.homologyMap ((shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map g) q =
      HomologicalComplex.homologyMap g q' ≫ (mapFiberHomologyIso φ' q q' h).inv :=
  (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso
    (-1) q q' (by omega)).inv.naturality g).symm

/-- **`posCoindIso` is natural in `A`.** -/
theorem posCoindIso_naturality (q : ℤ) :
    (posCoindIso H A q).hom ≫ HomologicalComplex.homologyMap (posMap H f) (q + 1) =
      HomologicalComplex.homologyMap (cZ (coindQuotMap H f)) q ≫ (posCoindIso H A' q).hom := by
  have := quasiIso_posConeDesc H A
  have := quasiIso_posConeDesc H A'
  have h1 : HomologicalComplex.homologyMap (cZ (coindQuotMap H f)) q ≫
      inv (HomologicalComplex.homologyMap (posConeDesc H A') q) =
      inv (HomologicalComplex.homologyMap (posConeDesc H A) q) ≫
        HomologicalComplex.homologyMap (posConeU H f) q := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
      posConeDesc_naturality, HomologicalComplex.homologyMap_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have h2 : HomologicalComplex.homologyMap (posConeU H f) q ≫
      HomologicalComplex.homologyMap (posConeMap H A') q =
      HomologicalComplex.homologyMap (posConeMap H A) q ≫
        HomologicalComplex.homologyMap (posConeR H f) q := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      posConeMap_naturality]
  have h3 := mapFiberHomologyIso_inv_naturality (posConeR H f) (q + 1) q rfl
  rw [posCoindIso_hom, posCoindIso_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2]
  exact congrArg (fun t => inv (HomologicalComplex.homologyMap (posConeDesc H A) q) ≫
    HomologicalComplex.homologyMap (posConeMap H A) q ≫ t) h3

end NatIso

end ZInQ.Manuscript.RC.Even.AppE
