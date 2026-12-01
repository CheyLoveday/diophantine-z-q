module

public import ZInQKernel.Contrib.OneProof.ProcyclicTorsionResolution
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! # The Frobenius short exact sequence of complexes

Let `G` be a topological group and `F : G` with `HasDivisibleCyclicQuotients F`. For a
discrete `G`-module `J` write `V(J)` for the underlying abelian group and
`F - 1 : V(J) ⟶ V(J)` (`frobSub`). Since `F`-fixed elements of a discrete module are
`G`-invariant (`invariant_of_frob_fixed`), `0 → J^G → V(J) → V(J)` is exact, and it is
short exact when `F - 1` is surjective on `J`.

For a complex `K` of discrete modules, all of whose terms have `F - 1` surjective, and a
quasi-isomorphism `N[0] ⟶ K`, the resulting short exact sequence of complexes
`0 → K^G → V(K) → V(K) → 0` and its long exact homology sequence give

* `H⁰(K^G) ≅ ker(F - 1 : V(N) → V(N))` (`frobKerIso`),
* `H¹(K^G) ≅ coker(F - 1 : V(N) → V(N))` (`frobCokerIso`),

natural in `(K, N)` for chain maps compatible with the quasi-isomorphisms
(`frobKerIso_naturality`, `frobCokerIso_naturality`). This is the two-term computation
of the cohomology of a procyclic group (Serre, *Galois Cohomology*, II.3 and the
procyclic examples of I.2; Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*,
I.1.7 for cyclic groups).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

namespace ZInQ.Contrib.ProcyclicCohomology

section Frobenius

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The underlying abelian group of a discrete module. -/
abbrev forgetV : DiscMod G ⥤ AddCommGrpCat.{u} :=
  DiscMod.ι G ⋙ Action.forget AddCommGrpCat.{u} G

instance forgetV_additive : (forgetV G).Additive := by
  dsimp only [forgetV]
  infer_instance

instance forgetV_preservesHomology : (forgetV G).PreservesHomology := by
  have hιhom := discMod_ι_preservesHomology (G := G)
  exact Functor.preservesHomology_of_map_exact _ (fun S hS =>
    (hS.map (DiscMod.ι G)).map (Action.forget AddCommGrpCat.{u} G))

/-- `F - 1` on the underlying group, as a natural endomorphism of `forgetV`. -/
def frobSub (F : G) : forgetV G ⟶ forgetV G where
  app N := AddCommGrpCat.ofHom ((N.obj.ρ F).asHom.hom - AddMonoidHom.id _)
  naturality M N f := by
    ext (x : M.obj.V)
    change (N.obj.ρ F).asHom.hom (f.hom.hom.hom x) - f.hom.hom.hom x =
      f.hom.hom.hom ((M.obj.ρ F).asHom.hom x - x)
    rw [map_sub, hom_ρ_apply f.hom]

omit [IsTopologicalGroup G] in
lemma frobSub_app_apply (F : G) (N : DiscMod G) (x : N.obj.V) :
    ((frobSub G F).app N).hom x = (N.obj.ρ F).asHom.hom x - x := rfl

/-- The inclusion of the invariants into the underlying group. -/
def invIncl : invariantsTop G ⟶ forgetV G where
  app N := AddCommGrpCat.ofHom (invariants N.obj ⊤).subtype
  naturality M N f := by
    ext x
    rfl

omit [IsTopologicalGroup G] in
lemma invIncl_app_apply (N : DiscMod G) (x : invariants N.obj ⊤) :
    ((invIncl G).app N).hom x = x.1 := rfl

omit [IsTopologicalGroup G] in
lemma invIncl_comp_frobSub (F : G) (J : DiscMod G) :
    (invIncl G).app J ≫ (frobSub G F).app J = 0 := by
  ext (x : invariants J.obj ⊤)
  change (J.obj.ρ F).asHom.hom x.1 - x.1 = 0
  rw [x.2 F (Subgroup.mem_top F), sub_self]

/-- The short complex `J^G → V(J) → V(J)` (inclusion, then `F - 1`). -/
abbrev frobShortComplex (F : G) (J : DiscMod G) : ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk _ _ (invIncl_comp_frobSub G F J)

variable {G}

omit [IsTopologicalGroup G] in
lemma frobShortComplex_shortExact {F : G} (hF : HasDivisibleCyclicQuotients F) (J : DiscMod G)
    (hJ : IsFrobSurj F J) : (frobShortComplex G F J).ShortExact where
  exact := by
    rw [ShortComplex.ab_exact_iff]
    intro (x : J.obj.V) hx
    have hx₀ : (J.obj.ρ F).asHom.hom x - x = 0 := hx
    have hx' : (J.obj.ρ F).asHom.hom x = x := sub_eq_zero.1 hx₀
    exact ⟨⟨x, fun σ _ => invariant_of_frob_fixed hF J x hx' σ⟩, rfl⟩
  mono_f := (AddCommGrpCat.mono_iff_injective _).2 Subtype.val_injective
  epi_g := (AddCommGrpCat.epi_iff_surjective _).2 hJ

variable (G) in
/-- The short complex of complexes `K^G → V(K) → V(K)`. -/
abbrev frobSES (F : G) (K : CochainComplex (DiscMod G) ℤ) :
    ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex (invIncl G) _).app K)
    ((NatTrans.mapHomologicalComplex (frobSub G F) _).app K) (by
      ext n : 1
      exact invIncl_comp_frobSub G F (K.X n))

lemma frobSES_shortExact {F : G} (hF : HasDivisibleCyclicQuotients F)
    (K : CochainComplex (DiscMod G) ℤ) (hK : ∀ n, IsFrobSurj F (K.X n)) :
    (frobSES G F K).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => frobShortComplex_shortExact hF (K.X n) (hK n))

variable (G) in
/-- The morphism of short complexes induced by a chain map. -/
def frobSESMap (F : G) {K K' : CochainComplex (DiscMod G) ℤ} (ψ : K ⟶ K') :
    frobSES G F K ⟶ frobSES G F K' where
  τ₁ := ((invariantsTop G).mapHomologicalComplex _).map ψ
  τ₂ := ((forgetV G).mapHomologicalComplex _).map ψ
  τ₃ := ((forgetV G).mapHomologicalComplex _).map ψ
  comm₁₂ := (NatTrans.mapHomologicalComplex (invIncl G) _).naturality ψ
  comm₂₃ := (NatTrans.mapHomologicalComplex (frobSub G F) _).naturality ψ

end Frobenius

section Degree0

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `H⁰(V(K)) ≅ V(N)` for a quasi-isomorphism `N[0] ⟶ K`. -/
def homologyZeroForgetIso {N : DiscMod G} {K : CochainComplex (DiscMod G) ℤ}
    (ι : (CochainComplex.singleFunctor (DiscMod G) 0).obj N ⟶ K) [QuasiIso ι] :
    (((forgetV G).mapHomologicalComplex _).obj K).homology 0 ≅ (forgetV G).obj N :=
  (asIso (HomologicalComplex.homologyMap (((forgetV G).mapHomologicalComplex _).map ι) 0)).symm ≪≫
    HomologicalComplex.homologyMapIso
      ((HomologicalComplex.singleMapHomologicalComplex (forgetV G) (ComplexShape.up ℤ) 0).app N)
      0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 ((forgetV G).obj N)

lemma isZero_homology_forget_of_ne {N : DiscMod G} {K : CochainComplex (DiscMod G) ℤ}
    (ι : (CochainComplex.singleFunctor (DiscMod G) 0).obj N ⟶ K) [QuasiIso ι] (q : ℤ)
    (hq : q ≠ 0) : IsZero ((((forgetV G).mapHomologicalComplex _).obj K).homology q) :=
  IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hq)
    ((asIso (HomologicalComplex.homologyMap (((forgetV G).mapHomologicalComplex _).map ι) q)).symm ≪≫
    HomologicalComplex.homologyMapIso
      ((HomologicalComplex.singleMapHomologicalComplex (forgetV G) (ComplexShape.up ℤ) 0).app N) q)

/-- `V(single τ)` commutes with the identification of `V(single A)`. -/
lemma singleMap_natTrans (τ : forgetV G ⟶ forgetV G) (A : DiscMod G) :
    (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single (DiscMod G) (ComplexShape.up ℤ) 0).obj A) ≫
      (HomologicalComplex.singleMapHomologicalComplex (forgetV G) (ComplexShape.up ℤ) 0).hom.app A =
    (HomologicalComplex.singleMapHomologicalComplex (forgetV G) (ComplexShape.up ℤ) 0).hom.app A ≫
      (HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.up ℤ) 0).map (τ.app A) := by
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Category.assoc, τ.naturality]

/-- General naturality of `homologyZeroForgetIso`. -/
lemma homologyZeroForgetIso_naturality' (τ : forgetV G ⟶ forgetV G) {N N' : DiscMod G}
    {K K' : CochainComplex (DiscMod G) ℤ}
    (ι : (CochainComplex.singleFunctor (DiscMod G) 0).obj N ⟶ K) [QuasiIso ι]
    (ι' : (CochainComplex.singleFunctor (DiscMod G) 0).obj N' ⟶ K') [QuasiIso ι']
    (ψ : K ⟶ K') (f : N ⟶ N')
    (hψ : ι ≫ ψ = (CochainComplex.singleFunctor (DiscMod G) 0).map f ≫ ι') :
    HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ _).app K ≫
        ((forgetV G).mapHomologicalComplex _).map ψ) 0 ≫ (homologyZeroForgetIso ι').hom =
      (homologyZeroForgetIso ι).hom ≫ τ.app N ≫ (forgetV G).map f := by
  have hkey : ((forgetV G).mapHomologicalComplex _).map ι ≫
      ((NatTrans.mapHomologicalComplex τ _).app K ≫ ((forgetV G).mapHomologicalComplex _).map ψ) =
      ((NatTrans.mapHomologicalComplex τ _).app _ ≫ ((forgetV G).mapHomologicalComplex _).map
        ((CochainComplex.singleFunctor (DiscMod G) 0).map f)) ≫
        ((forgetV G).mapHomologicalComplex _).map ι' := by
    rw [← Category.assoc, (NatTrans.mapHomologicalComplex τ _).naturality ι, Category.assoc,
      ← Functor.map_comp, hψ, Functor.map_comp, Category.assoc]
  have h1 : ((forgetV G).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((CochainComplex.singleFunctor (DiscMod G) 0).map f) ≫
        (HomologicalComplex.singleMapHomologicalComplex (forgetV G) (ComplexShape.up ℤ) 0).hom.app N' =
      (HomologicalComplex.singleMapHomologicalComplex (forgetV G) (ComplexShape.up ℤ) 0).hom.app N ≫
        (HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.up ℤ) 0).map ((forgetV G).map f) :=
    (HomologicalComplex.singleMapHomologicalComplex (forgetV G) (ComplexShape.up ℤ) 0).hom.naturality f
  have hkey2 : (NatTrans.mapHomologicalComplex τ _).app
        ((CochainComplex.singleFunctor (DiscMod G) 0).obj N) ≫
      ((forgetV G).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((CochainComplex.singleFunctor (DiscMod G) 0).map f) ≫
        (HomologicalComplex.singleMapHomologicalComplex (forgetV G) (ComplexShape.up ℤ) 0).hom.app N' =
      (HomologicalComplex.singleMapHomologicalComplex (forgetV G) (ComplexShape.up ℤ) 0).hom.app N ≫
        (HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.up ℤ) 0).map
          (τ.app N ≫ (forgetV G).map f) := by
    rw [h1, ← Category.assoc, singleMap_natTrans τ N, Category.assoc, ← Functor.map_comp]
  rw [← cancel_epi (HomologicalComplex.homologyMap (((forgetV G).mapHomologicalComplex _).map ι) 0)]
  simp only [homologyZeroForgetIso, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    HomologicalComplex.homologyMapIso_hom, Iso.app_hom]
  rw [← HomologicalComplex.homologyMap_comp_assoc, hkey, HomologicalComplex.homologyMap_comp_assoc,
    IsIso.hom_inv_id_assoc, ← HomologicalComplex.homologyMap_comp_assoc, Category.assoc, hkey2,
    HomologicalComplex.homologyMap_comp_assoc,
    HomologicalComplex.singleObjHomologySelfIso_hom_naturality]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

lemma homologyZeroForgetIso_frob (F : G) {N : DiscMod G} {K : CochainComplex (DiscMod G) ℤ}
    (ι : (CochainComplex.singleFunctor (DiscMod G) 0).obj N ⟶ K) [QuasiIso ι] :
    HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex (frobSub G F) _).app K) 0 ≫
        (homologyZeroForgetIso ι).hom =
      (homologyZeroForgetIso ι).hom ≫ (frobSub G F).app N := by
  have := homologyZeroForgetIso_naturality' (frobSub G F) ι ι (𝟙 K) (𝟙 N)
    (by rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp])
  rwa [CategoryTheory.Functor.map_id, Category.comp_id, CategoryTheory.Functor.map_id,
    Category.comp_id] at this

lemma homologyZeroForgetIso_naturality {N N' : DiscMod G} {K K' : CochainComplex (DiscMod G) ℤ}
    (ι : (CochainComplex.singleFunctor (DiscMod G) 0).obj N ⟶ K) [QuasiIso ι]
    (ι' : (CochainComplex.singleFunctor (DiscMod G) 0).obj N' ⟶ K') [QuasiIso ι']
    (ψ : K ⟶ K') (f : N ⟶ N')
    (hψ : ι ≫ ψ = (CochainComplex.singleFunctor (DiscMod G) 0).map f ≫ ι') :
    HomologicalComplex.homologyMap (((forgetV G).mapHomologicalComplex _).map ψ) 0 ≫
        (homologyZeroForgetIso ι').hom =
      (homologyZeroForgetIso ι).hom ≫ (forgetV G).map f := by
  have := homologyZeroForgetIso_naturality' (𝟙 _) ι ι' ψ f hψ
  rwa [NatTrans.mapHomologicalComplex_id, NatTrans.id_app, Category.id_comp, NatTrans.id_app,
    Category.id_comp] at this

end Degree0

section TwoTerm

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (F : G)
  (hF : HasDivisibleCyclicQuotients F) {N : DiscMod G} {K : CochainComplex (DiscMod G) ℤ}
  (hK : ∀ n, IsFrobSurj F (K.X n))
  (ι : (CochainComplex.singleFunctor (DiscMod G) 0).obj N ⟶ K) [QuasiIso ι]

/-- The short complex `H⁰(K^G) → V(N) → V(N)`, exact with mono first map. -/
abbrev frobKerSC : ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk (HomologicalComplex.homologyMap (frobSES G F K).f 0 ≫ (homologyZeroForgetIso ι).hom)
    ((frobSub G F).app N) (by
      rw [Category.assoc, ← homologyZeroForgetIso_frob, ← Category.assoc,
        ← HomologicalComplex.homologyMap_comp]
      change HomologicalComplex.homologyMap ((frobSES G F K).f ≫ (frobSES G F K).g) 0 ≫ _ = 0
      rw [(frobSES G F K).zero, HomologicalComplex.homologyMap_zero, zero_comp])

include hF hK in
lemma frobKerSC_exact : (frobKerSC F ι).Exact := by
  have hS := frobSES_shortExact hF K hK
  refine ShortComplex.exact_of_iso ?_ (hS.homology_exact₂ 0)
  refine ShortComplex.isoMk (Iso.refl _) (homologyZeroForgetIso ι) (homologyZeroForgetIso ι) ?_ ?_
  · simp
  · exact (homologyZeroForgetIso_frob F ι).symm

include hF hK in
lemma frobKerSC_mono : Mono (frobKerSC F ι).f := by
  have hS := frobSES_shortExact hF K hK
  have h := hS.homology_exact₁ (-1) 0 (by simp)
  have hfmono : Mono (HomologicalComplex.homologyMap (frobSES G F K).f 0) :=
    h.mono_g ((isZero_homology_forget_of_ne ι (-1) (by lia)).eq_of_src _ _)
  dsimp only [frobKerSC]
  infer_instance

/-- **`H⁰(K^G) ≅ ker(F - 1 : V(N) → V(N))`.** -/
def frobKerIso :
    (frobSES G F K).X₁.homology 0 ≅ kernel ((frobSub G F).app N) :=
  have _hmono := frobKerSC_mono F hF hK ι
  IsLimit.conePointUniqueUpToIso (frobKerSC_exact F hF hK ι).fIsKernel (limit.isLimit _)

@[reassoc]
lemma frobKerIso_hom_ι :
    (frobKerIso F hF hK ι).hom ≫ kernel.ι ((frobSub G F).app N) =
      HomologicalComplex.homologyMap (frobSES G F K).f 0 ≫ (homologyZeroForgetIso ι).hom := by
  have hmono := frobKerSC_mono F hF hK ι
  exact IsLimit.conePointUniqueUpToIso_hom_comp (frobKerSC_exact F hF hK ι).fIsKernel
    (limit.isLimit _) WalkingParallelPair.zero

/-- The short complex `V(N) → V(N) → H¹(K^G)`, exact with epi second map. -/
abbrev frobCokerSC (hK : ∀ n, IsFrobSurj F (K.X n)) : ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk ((frobSub G F).app N)
    ((homologyZeroForgetIso ι).inv ≫ (frobSES_shortExact hF K hK).δ 0 1 (by simp)) (by
      have h : (frobSub G F).app N ≫ (homologyZeroForgetIso ι).inv =
          (homologyZeroForgetIso ι).inv ≫ HomologicalComplex.homologyMap (frobSES G F K).g 0 := by
        rw [Iso.comp_inv_eq, Category.assoc, homologyZeroForgetIso_frob, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, h, Category.assoc, (frobSES_shortExact hF K hK).comp_δ, comp_zero])

lemma frobCokerSC_exact : (frobCokerSC F hF ι hK).Exact := by
  have hS := frobSES_shortExact hF K hK
  refine ShortComplex.exact_of_iso ?_ (hS.homology_exact₃ 0 1 (by simp))
  refine ShortComplex.isoMk (homologyZeroForgetIso ι) (homologyZeroForgetIso ι) (Iso.refl _) ?_ ?_
  · exact (homologyZeroForgetIso_frob F ι).symm
  · simp

lemma frobCokerSC_epi : Epi (frobCokerSC F hF ι hK).g := by
  have hS := frobSES_shortExact hF K hK
  have hδepi : Epi (hS.δ 0 1 (by simp)) := hS.epi_δ 0 1 (by simp)
    (isZero_homology_forget_of_ne ι 1 (by lia))
  dsimp only [frobCokerSC]
  infer_instance

/-- **`H¹(K^G) ≅ coker(F - 1 : V(N) → V(N))`.** -/
def frobCokerIso :
    cokernel ((frobSub G F).app N) ≅ (frobSES G F K).X₁.homology 1 :=
  have _hepi := frobCokerSC_epi F hF hK ι
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (frobCokerSC_exact F hF hK ι).gIsCokernel

@[reassoc]
lemma π_frobCokerIso_hom :
    cokernel.π ((frobSub G F).app N) ≫ (frobCokerIso F hF hK ι).hom =
      (homologyZeroForgetIso ι).inv ≫ (frobSES_shortExact hF K hK).δ 0 1 (by simp) := by
  have hepi := frobCokerSC_epi F hF hK ι
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (frobCokerSC_exact F hF hK ι).gIsCokernel WalkingParallelPair.one

variable {N' : DiscMod G} {K' : CochainComplex (DiscMod G) ℤ}
  (hK' : ∀ n, IsFrobSurj F (K'.X n))
  (ι' : (CochainComplex.singleFunctor (DiscMod G) 0).obj N' ⟶ K') [QuasiIso ι']
  (ψ : K ⟶ K') (f : N ⟶ N')
  (hψ : ι ≫ ψ = (CochainComplex.singleFunctor (DiscMod G) 0).map f ≫ ι')

include hψ in
/-- Naturality of `frobKerIso`. -/
lemma frobKerIso_naturality :
    HomologicalComplex.homologyMap (((invariantsTop G).mapHomologicalComplex _).map ψ) 0 ≫
        (frobKerIso F hF hK' ι').hom =
      (frobKerIso F hF hK ι).hom ≫ kernel.map _ _ ((forgetV G).map f) ((forgetV G).map f)
        ((frobSub G F).naturality f).symm := by
  apply (cancel_mono (kernel.ι ((frobSub G F).app N'))).1
  have h : ((invariantsTop G).mapHomologicalComplex _).map ψ ≫ (frobSES G F K').f =
      (frobSES G F K).f ≫ ((forgetV G).mapHomologicalComplex _).map ψ :=
    (NatTrans.mapHomologicalComplex (invIncl G) _).naturality ψ
  simp only [Category.assoc, frobKerIso_hom_ι, kernel.lift_ι, frobKerIso_hom_ι_assoc]
  rw [← HomologicalComplex.homologyMap_comp_assoc, h, HomologicalComplex.homologyMap_comp_assoc,
    homologyZeroForgetIso_naturality ι ι' ψ f hψ]

include hψ in
/-- Naturality of `frobCokerIso`. -/
lemma frobCokerIso_naturality :
    cokernel.map _ _ ((forgetV G).map f) ((forgetV G).map f) ((frobSub G F).naturality f).symm ≫
        (frobCokerIso F hF hK' ι').hom =
      (frobCokerIso F hF hK ι).hom ≫
        HomologicalComplex.homologyMap (((invariantsTop G).mapHomologicalComplex _).map ψ) 1 := by
  apply (cancel_epi (cokernel.π ((frobSub G F).app N))).1
  have hδ := HomologicalComplex.HomologySequence.δ_naturality (frobSESMap G F ψ)
    (frobSES_shortExact hF K hK) (frobSES_shortExact hF K' hK') 0 1 (by simp)
  dsimp only [frobSESMap] at hδ
  have hn : (homologyZeroForgetIso ι).inv ≫
      HomologicalComplex.homologyMap (((forgetV G).mapHomologicalComplex _).map ψ) 0 =
      (forgetV G).map f ≫ (homologyZeroForgetIso ι').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← homologyZeroForgetIso_naturality ι ι' ψ f hψ,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [cokernel.π_desc_assoc, Category.assoc, π_frobCokerIso_hom, π_frobCokerIso_hom_assoc]
  rw [hδ, ← Category.assoc (homologyZeroForgetIso ι).inv, hn, Category.assoc]

end TwoTerm

end ZInQ.Contrib.ProcyclicCohomology
