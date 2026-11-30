module

public import ZInQKernel.Contrib.OneProof.HochschildSerreRestrictionDerived

/-! # Subgroup cohomology as cohomology of the subgroup; transport along isomorphisms

Setting: `D` a topological group, `I` a normal subgroup (subspace topology).

* `subgroupCohForgetIso I hres q`: the underlying abelian group of the discrete
  `D ⧸ I`-module `subgroupCoh I q M = H^q(R(−)^I(M[0]))` is naturally isomorphic to
  `groupCoh I q (M|_I)`, assuming `hres`: restriction takes injective discrete
  `D`-modules to injective discrete `I`-modules (Serre, *Galois Cohomology*, I.2.2,
  I.2.5; Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, I.3, I.5–I.6, II.4).
  Proof: `forget ∘ (−)^I ≅ (−)^I ∘ res`; `(−)^I` and `res` preserve injectives and
  `forget`, `res` are exact, so both sides are `H^q` of `R((−)^I ∘ res)(M[0])`.
* `groupCohTransportIso e q M : groupCoh G' q (e^* M) ≅ groupCoh G q M` for a
  topological-group isomorphism `e : G' ≃ₜ* G`; pulling back along `e` is an exact
  equivalence of discrete-module categories.
-/

@[expose] public noncomputable section

universe w u

open CategoryTheory Limits DerivedCategory ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.HochschildSerre

section Subgroup

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]

/-- `M^I` (as an abelian group) is the group of `I`-invariants of the restriction. -/
def invariantsResEquiv (M : DiscMod D) :
    invariants M.obj I ≃+ invariants ((resFunctor I).obj M).obj ⊤ where
  toFun x := ⟨x.1, fun i _ => x.2 i.1 i.2⟩
  invFun y := ⟨y.1, fun i hi => y.2 ⟨i, hi⟩ (Subgroup.mem_top _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `forget ∘ (−)^I ≅ (−)^I ∘ res` as functors `DiscMod D ⥤ AddCommGrpCat`. -/
def invariantsForgetIso :
    invariantsFunctor I ⋙ forgetDisc (D ⧸ I) ≅ resFunctor I ⋙ invariantsTop I :=
  NatIso.ofComponents (fun M => (invariantsResEquiv I M).toAddCommGrpIso) (fun f => by
    ext x
    rfl)

variable (hres : ∀ J : DiscMod D, Injective J → Injective ((resFunctor I).obj J))

/-- **The underlying group of `H^q(I, M) ∈ DiscMod (D ⧸ I)` is the cohomology of the
group `I` with coefficients in `M|_I`**, naturally in `M`, given that restriction
preserves injectives. -/
def subgroupCohForgetIso (q : ℤ) :
    DerivedCategory.Plus.singleFunctor (DiscMod D) 0 ⋙ derivedInvariantsSub I ⋙
        DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (DiscMod (D ⧸ I)) q ⋙
          forgetDisc (D ⧸ I) ≅
      resFunctor I ⋙ DerivedCategory.Plus.singleFunctor (DiscMod I) 0 ⋙ derivedInvariants I ⋙
        DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} q :=
  Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor (DiscMod D) 0 ⋙
      derivedInvariantsSub I)
      (rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) q).symm ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor (DiscMod D) 0)
      (Functor.isoWhiskerRight
        (ZInQ.Manuscript.RC.KatoSupport.rightDerivedPlusCompIsoOfInjective (invariantsFunctor I)
          (forgetDisc (D ⧸ I)) (invariantsFunctor_injective I)).symm
        (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} q)) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor (DiscMod D) 0)
      (Functor.isoWhiskerRight (rightDerivedFunctorPlusIsoOfIso (invariantsForgetIso I))
        (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} q)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (singleRightDerivedCompIso (resFunctor I) hres (invariantsTop I))
      (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} q)

/-- Objectwise form: `forget (subgroupCoh I q M) ≅ groupCoh I q (M|_I)`. -/
def subgroupCohForgetIsoApp (q : ℤ) (M : DiscMod D) :
    (forgetDisc (D ⧸ I)).obj (subgroupCoh I q M) ≅ groupCoh I q ((resFunctor I).obj M) :=
  (subgroupCohForgetIso I hres q).app M

end Subgroup

section Transport

variable {G G' : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

/-- Pullback of discrete modules along a topological-group isomorphism `e : G' ≃ₜ* G`. -/
def transportFunctor (e : G' ≃ₜ* G) : DiscMod G ⥤ DiscMod G' :=
  comapFunctor e.toMulEquiv.toMonoidHom e.continuous_toFun

instance (e : G' ≃ₜ* G) : (transportFunctor e).Additive :=
  comapFunctor_additive e.toMulEquiv.toMonoidHom e.continuous_toFun

instance transportFunctor_preservesHomology (e : G' ≃ₜ* G) :
    (transportFunctor e).PreservesHomology :=
  comapFunctor_preservesHomology e.toMulEquiv.toMonoidHom e.continuous_toFun

instance (e : G' ≃ₜ* G) : PreservesFiniteLimits (transportFunctor e) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance (e : G' ≃ₜ* G) : PreservesFiniteColimits (transportFunctor e) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- `e^* (e⁻¹)^* N ≅ N`: the identity of the underlying group. -/
def transportCounitApp (e : G' ≃ₜ* G) (N : DiscMod G') :
    (transportFunctor e).obj ((transportFunctor e.symm).obj N) ≅ N where
  hom := DiscMod.homMk
    { hom := 𝟙 _
      comm := fun g => by
        ext x
        change (N.obj.ρ (e.symm (e g))).asHom.hom x = (N.obj.ρ g).asHom.hom x
        rw [e.symm_apply_apply] }
  inv := DiscMod.homMk
    { hom := 𝟙 _
      comm := fun g => by
        ext x
        change (N.obj.ρ g).asHom.hom x = (N.obj.ρ (e.symm (e g))).asHom.hom x
        rw [e.symm_apply_apply] }
  hom_inv_id := by
    ext x
    rfl
  inv_hom_id := by
    ext x
    rfl

/-- `M ≅ (e⁻¹)^* e^* M`: the identity of the underlying group. -/
def transportUnitApp (e : G' ≃ₜ* G) (M : DiscMod G) :
    M ≅ (transportFunctor e.symm).obj ((transportFunctor e).obj M) where
  hom := DiscMod.homMk
    { hom := 𝟙 _
      comm := fun g => by
        ext x
        change (M.obj.ρ g).asHom.hom x = (M.obj.ρ (e (e.symm g))).asHom.hom x
        rw [e.apply_symm_apply] }
  inv := DiscMod.homMk
    { hom := 𝟙 _
      comm := fun g => by
        ext x
        change (M.obj.ρ (e (e.symm g))).asHom.hom x = (M.obj.ρ g).asHom.hom x
        rw [e.apply_symm_apply] }
  hom_inv_id := by
    ext x
    rfl
  inv_hom_id := by
    ext x
    rfl

/-- Pulling back along a topological-group isomorphism is an equivalence. -/
def transportEquivalence (e : G' ≃ₜ* G) : DiscMod G ≌ DiscMod G' :=
  CategoryTheory.Equivalence.mk (transportFunctor e) (transportFunctor e.symm)
    (NatIso.ofComponents (transportUnitApp e) (fun f => by
      ext x
      rfl))
    (NatIso.ofComponents (transportCounitApp e) (fun f => by
      ext x
      rfl))

/-- Pulling back along a topological-group isomorphism preserves injectives. -/
theorem transportFunctor_injective (e : G' ≃ₜ* G) (J : DiscMod G) (hJ : Injective J) :
    Injective ((transportFunctor e).obj J) := by
  have : (transportFunctor e).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (transportEquivalence e).symm.toAdjunction
  exact Functor.PreservesInjectiveObjects.injective_obj hJ

/-- Invariants of the pullback: `(e^* M)^{G'} = M^G`. -/
def invariantsTransportEquiv (e : G' ≃ₜ* G) (M : DiscMod G) :
    invariants ((transportFunctor e).obj M).obj ⊤ ≃+ invariants M.obj ⊤ where
  toFun x := ⟨x.1, fun g _ => by
    have h := x.2 (e.symm g) (Subgroup.mem_top _)
    change (M.obj.ρ (e (e.symm g))).asHom.hom x.1 = x.1 at h
    rwa [e.apply_symm_apply] at h⟩
  invFun y := ⟨y.1, fun g _ => y.2 (e g) (Subgroup.mem_top _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `(−)^{G'} ∘ e^* ≅ (−)^G`. -/
def invariantsTransportIso (e : G' ≃ₜ* G) :
    transportFunctor e ⋙ invariantsTop G' ≅ invariantsTop G :=
  NatIso.ofComponents (fun M => (invariantsTransportEquiv e M).toAddCommGrpIso) (fun f => by
    ext x
    rfl)

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **Transport of group cohomology along a topological-group isomorphism**
`e : G' ≃ₜ* G`: `H^q(G', e^* M) ≅ H^q(G, M)`, naturally in `M`. -/
def groupCohTransportNatIso (e : G' ≃ₜ* G) (q : ℤ) :
    transportFunctor e ⋙ DerivedCategory.Plus.singleFunctor (DiscMod G') 0 ⋙
        derivedInvariants G' ⋙ DerivedCategory.Plus.ι ⋙
          DerivedCategory.homologyFunctor AddCommGrpCat.{u} q ≅
      DerivedCategory.Plus.singleFunctor (DiscMod G) 0 ⋙ derivedInvariants G ⋙
        DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (singleRightDerivedCompIso (transportFunctor e) (transportFunctor_injective e)
        (invariantsTop G')).symm
      (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} q) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor (DiscMod G) 0)
      (Functor.isoWhiskerRight (rightDerivedFunctorPlusIsoOfIso (invariantsTransportIso e))
        (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} q))

/-- Objectwise form: `groupCoh G' q (e^* M) ≅ groupCoh G q M`. -/
def groupCohTransportIso (e : G' ≃ₜ* G) (q : ℤ) (M : DiscMod G) :
    groupCoh G' q ((transportFunctor e).obj M) ≅ groupCoh G q M :=
  (groupCohTransportNatIso e q).app M

end Transport

end ZInQ.Contrib.HochschildSerre
