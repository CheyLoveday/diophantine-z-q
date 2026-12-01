module

public import ZInQKernel.Contrib.OneProof.HochschildSerreDiscrete
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.CategoryTheory.Abelian.Exact

/-! # Invariants under a closed normal subgroup and inflation

Let `D` be a topological group (in the application a profinite decomposition
group), `I` a normal subgroup (the inertia group, closed in the application) and
`Q = D ⧸ I` with the quotient topology. Following Neukirch–Schmidt–Wingberg,
*Cohomology of Number Fields*, I.6 (and II.4 for profinite groups) and Serre,
*Galois Cohomology*, I.2.6, we construct

* the invariants functor `invariantsFunctor I : DiscMod D ⥤ DiscMod (D ⧸ I)`,
  `M ↦ M^I`, with the induced action of `D ⧸ I` (NSW I.6; for a discrete
  `D`-module the `I`-invariants are a discrete `D ⧸ I`-module);
* inflation `inflationFunctor I : DiscMod (D ⧸ I) ⥤ DiscMod D`, regarding a
  `D ⧸ I`-module as a `D`-module through `D → D ⧸ I`;
* the adjunction `inflation ⊣ (−)^I`, exactness of inflation, and hence that
  `(−)^I` preserves injective objects (the input of the Grothendieck spectral
  sequence, NSW Thm. 2.4.1 / Serre I.2.6(b));
* global invariants `invariantsTop G : DiscMod G ⥤ AddCommGrpCat`, `M ↦ M^G`,
  right adjoint to the trivial-module functor, and the composition
  isomorphism `(−)^D ≅ (−)^{D/I} ∘ (−)^I`.

No hypotheses beyond `IsTopologicalGroup D` and normality of `I` are needed for
these constructions. -/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.HochschildSerre

section Invariants

variable {D : Type u} [Group D]

omit [Group D] in
lemma invariants_map {G : Type u} [Group G] {M N : Action AddCommGrpCat.{u} G} (f : M ⟶ N)
    (H : Subgroup G) {x : M.V} (hx : x ∈ invariants M H) : f.hom.hom x ∈ invariants N H := by
  intro σ hσ
  rw [← hom_ρ_apply, hx σ hσ]

lemma smul_mem_invariants (I : Subgroup D) [I.Normal] (M : Action AddCommGrpCat.{u} D) (d : D)
    {x : M.V} (hx : x ∈ invariants M I) : (M.ρ d).asHom.hom x ∈ invariants M I := by
  intro i hi
  have hc : d⁻¹ * i * d ∈ I := by
    simpa using (inferInstance : I.Normal).conj_mem i hi d⁻¹
  have he : i * d = d * (d⁻¹ * i * d) := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [← rho_mul_apply, he, rho_mul_apply, hx _ hc]

/-- The `D`-module `M^I` of `I`-invariants (`I` normal). -/
abbrev invariantsAction (I : Subgroup D) [I.Normal] (M : Action AddCommGrpCat.{u} D) :
    Action AddCommGrpCat.{u} D :=
  subAction M (invariants M I) (fun d _ hx => smul_mem_invariants I M d hx)

lemma invariantsAction_ρ_eq_one (I : Subgroup D) [I.Normal] (M : Action AddCommGrpCat.{u} D)
    (i : D) (hi : i ∈ I) : (invariantsAction I M).ρ i = 1 := by
  ext x
  exact Subtype.ext (x.2 i hi)

/-- A `D`-module on which `I` acts trivially, as a `D ⧸ I`-module. -/
abbrev descend (I : Subgroup D) [I.Normal] (M : Action AddCommGrpCat.{u} D)
    (hM : ∀ i ∈ I, M.ρ i = 1) : Action AddCommGrpCat.{u} (D ⧸ I) where
  V := M.V
  ρ := QuotientGroup.lift I M.ρ (fun i hi => (MonoidHom.mem_ker).2 (hM i hi))

lemma descend_ρ_mk (I : Subgroup D) [I.Normal] (M : Action AddCommGrpCat.{u} D) (hM) (d : D) :
    (descend I M hM).ρ (d : D ⧸ I) = M.ρ d := rfl

/-- The inclusion `M^I ⟶ M`. -/
def invariantsι (I : Subgroup D) [I.Normal] (M : Action AddCommGrpCat.{u} D) :
    invariantsAction I M ⟶ M := subActionι _ _ _

/-- A morphism with image in the `I`-invariants factors through `M^I`. -/
def invariantsLift (I : Subgroup D) [I.Normal] {N M : Action AddCommGrpCat.{u} D} (f : N ⟶ M)
    (hf : ∀ x, f.hom.hom x ∈ invariants M I) : N ⟶ invariantsAction I M :=
  subActionLift f _ _ hf

/-- Functoriality of `M ↦ M^I` on `D`-modules. -/
def invariantsMap (I : Subgroup D) [I.Normal] {M N : Action AddCommGrpCat.{u} D} (f : M ⟶ N) :
    invariantsAction I M ⟶ invariantsAction I N :=
  invariantsLift I (invariantsι I M ≫ f) (fun x => invariants_map f I x.2)

/-- A morphism of `D`-modules on which `I` acts trivially, as a morphism of
`D ⧸ I`-modules. -/
def descendMap (I : Subgroup D) [I.Normal] {M N : Action AddCommGrpCat.{u} D} (hM) (hN)
    (f : M ⟶ N) : descend I M hM ⟶ descend I N hN where
  hom := f.hom
  comm q := by
    induction q using QuotientGroup.induction_on with
    | H d => exact f.comm d

/-- A `D`-morphism out of an inflated module into a module with trivial
`I`-action, as a `D ⧸ I`-morphism. -/
def descendHom (I : Subgroup D) [I.Normal] {N : Action AddCommGrpCat.{u} (D ⧸ I)}
    {M : Action AddCommGrpCat.{u} D} (hM)
    (f : (Action.res AddCommGrpCat.{u} (QuotientGroup.mk' I)).obj N ⟶ M) : N ⟶ descend I M hM where
  hom := f.hom
  comm q := by
    induction q using QuotientGroup.induction_on with
    | H d => exact f.comm d

/-- The inverse construction of `descendHom`. -/
def descendHom' (I : Subgroup D) [I.Normal] {N : Action AddCommGrpCat.{u} (D ⧸ I)}
    {M : Action AddCommGrpCat.{u} D} (hM) (g : N ⟶ descend I M hM) :
    (Action.res AddCommGrpCat.{u} (QuotientGroup.mk' I)).obj N ⟶ M where
  hom := g.hom
  comm d := g.comm (d : D ⧸ I)

variable [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]

omit [I.Normal] in
lemma isOpen_quotient_of_isOpen_preimage {s : Set (D ⧸ I)}
    (hs : IsOpen ((QuotientGroup.mk : D → D ⧸ I) ⁻¹' s)) : IsOpen s := by
  have := QuotientGroup.isOpenMap_coe (N := I) _ hs
  rwa [Set.image_preimage_eq _ QuotientGroup.mk_surjective] at this

lemma descend_invariants_isDiscrete (M : DiscMod D) :
    IsDiscreteAction (D ⧸ I) (descend I (invariantsAction I M.obj)
      (invariantsAction_ρ_eq_one I M.obj)) := by
  intro x
  apply isOpen_quotient_of_isOpen_preimage I
  have h : IsOpen {d : D | (M.obj.ρ d).asHom.hom x.1 = x.1} := M.isOpen_stab x.1
  convert h using 1
  ext d
  exact Subtype.ext_iff

/-- The `I`-invariants functor `DiscMod D ⥤ DiscMod (D ⧸ I)`, `M ↦ M^I`
(NSW I.6, II.4; Serre I.2.6). -/
abbrev invariantsFunctor : DiscMod D ⥤ DiscMod (D ⧸ I) where
  obj M := DiscMod.mk _ (descend_invariants_isDiscrete I M)
  map {M N} f := DiscMod.homMk (descendMap I (invariantsAction_ρ_eq_one I M.obj)
    (invariantsAction_ρ_eq_one I N.obj) (invariantsMap I f.hom))
  map_id M := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

instance : (invariantsFunctor I).Additive := ⟨fun {_ _ _ _} => by ext x; exact Subtype.ext rfl⟩

omit [IsTopologicalGroup D] in
lemma inflation_isDiscrete (N : DiscMod (D ⧸ I)) :
    IsDiscreteAction D ((Action.res AddCommGrpCat.{u} (QuotientGroup.mk' I)).obj N.obj) := by
  intro x
  exact (N.isOpen_stab x).preimage QuotientGroup.continuous_mk

/-- Inflation `DiscMod (D ⧸ I) ⥤ DiscMod D`: a `D ⧸ I`-module viewed as a
`D`-module through `D → D ⧸ I`. -/
abbrev inflationFunctor : DiscMod (D ⧸ I) ⥤ DiscMod D where
  obj N := DiscMod.mk _ (inflation_isDiscrete I N)
  map {M N} f := DiscMod.homMk ((Action.res AddCommGrpCat.{u} (QuotientGroup.mk' I)).map f.hom)
  map_id M := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

instance : (inflationFunctor I).Additive := ⟨fun {_ _ _ _} => by ext x; rfl⟩

omit [IsTopologicalGroup D] in
lemma inflation_hom_mem_invariants {N : DiscMod (D ⧸ I)} {M : DiscMod D}
    (f : (inflationFunctor I).obj N ⟶ M) (x : N.obj.V) : f.hom.hom.hom x ∈ invariants M.obj I := by
  intro i hi
  refine (hom_ρ_apply f.hom i x).symm.trans (congrArg f.hom.hom.hom ?_)
  change (N.obj.ρ (QuotientGroup.mk' I i)).asHom.hom x = x
  rw [show QuotientGroup.mk' I i = 1 from (QuotientGroup.eq_one_iff i).2 hi, rho_one_apply]

/-- **Inflation is left adjoint to `I`-invariants**: a `D`-morphism from a
module on which `I` acts trivially lands in the `I`-invariants. -/
def inflationAdjunction : inflationFunctor I ⊣ invariantsFunctor I :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N M =>
        { toFun := fun f => DiscMod.homMk (descendHom I (invariantsAction_ρ_eq_one I M.obj)
            (invariantsLift I f.hom (inflation_hom_mem_invariants I f)))
          invFun := fun g => DiscMod.homMk
            (descendHom' I (invariantsAction_ρ_eq_one I M.obj) g.hom ≫ invariantsι I M.obj)
          left_inv := fun f => by
            ext x
            rfl
          right_inv := fun g => by
            ext x
            rfl }
      homEquiv_naturality_left_symm := fun f g => by
        ext x
        rfl
      homEquiv_naturality_right := fun f g => by
        ext x
        rfl }

instance : (inflationFunctor I).PreservesMonomorphisms where
  preserves {M N} f _ := by
    have hinj : Function.Injective f.hom.hom.hom :=
      injective_of_mono ((DiscMod.ι (D ⧸ I)).map f)
    have : Mono ((DiscMod.ι D).map ((inflationFunctor I).map f)) := mono_of_injective _ hinj
    exact (DiscMod.ι D).mono_of_mono_map this

instance : (inflationFunctor I).IsLeftAdjoint := (inflationAdjunction I).isLeftAdjoint

instance : (invariantsFunctor I).IsRightAdjoint := (inflationAdjunction I).isRightAdjoint

instance : PreservesFiniteColimits (inflationFunctor I) :=
  have := (inflationAdjunction I).leftAdjoint_preservesColimits.{0, 0}
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

instance : PreservesFiniteLimits (invariantsFunctor I) :=
  have := (inflationAdjunction I).rightAdjoint_preservesLimits.{0, 0}
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

instance : (inflationFunctor I).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- **Inflation is exact.** -/
instance : PreservesFiniteLimits (inflationFunctor I) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance : (invariantsFunctor I).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (inflationAdjunction I)

/-- **`(−)^I` takes injective discrete `D`-modules to injective discrete
`D ⧸ I`-modules** (NSW, proof of Thm. 2.4.1; Serre I.2.6). -/
theorem invariantsFunctor_injective (J : DiscMod D) (hJ : Injective J) :
    Injective ((invariantsFunctor I).obj J) :=
  Functor.PreservesInjectiveObjects.injective_obj hJ

end Invariants

section Global

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Global invariants `M ↦ M^G` on discrete `G`-modules. -/
abbrev invariantsTop : DiscMod G ⥤ AddCommGrpCat.{u} where
  obj M := AddCommGrpCat.of (invariants M.obj ⊤)
  map {M N} f := AddCommGrpCat.ofHom ((f.hom.hom.hom.comp (invariants M.obj ⊤).subtype).codRestrict
    _ (fun x => invariants_map f.hom ⊤ x.2))
  map_id M := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

instance : (invariantsTop G).Additive := ⟨fun {_ _ _ _} => by ext x; rfl⟩

omit [IsTopologicalGroup G] in
lemma trivial_isDiscrete (A : AddCommGrpCat.{u}) : IsDiscreteAction G (Action.trivial G A) := by
  intro x
  convert isOpen_univ
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rfl

/-- The trivial discrete `G`-module on an abelian group. -/
def trivialFunctor : AddCommGrpCat.{u} ⥤ DiscMod G where
  obj A := DiscMod.mk _ (trivial_isDiscrete G A)
  map f := DiscMod.homMk { hom := f }
  map_id A := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

/-- Global invariants are right adjoint to the trivial-module functor. -/
def invariantsTopAdjunction : trivialFunctor G ⊣ invariantsTop G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A M =>
        { toFun := fun f => AddCommGrpCat.ofHom (f.hom.hom.hom.codRestrict _ (fun x σ _ => by
            rw [← hom_ρ_apply]
            rfl))
          invFun := fun g => DiscMod.homMk
            { hom := g ≫ AddCommGrpCat.ofHom (invariants M.obj ⊤).subtype
              comm := fun σ => by
                ext x
                exact ((g x).2 σ (Subgroup.mem_top σ)).symm }
          left_inv := fun f => by
            ext x
            rfl
          right_inv := fun g => by
            ext x
            rfl }
      homEquiv_naturality_left_symm := fun f g => by
        ext x
        rfl
      homEquiv_naturality_right := fun f g => by
        ext x
        rfl }

instance : (invariantsTop G).IsRightAdjoint := (invariantsTopAdjunction G).isRightAdjoint

instance : PreservesFiniteLimits (invariantsTop G) :=
  have := (invariantsTopAdjunction G).rightAdjoint_preservesLimits.{0, 0}
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

end Global

section Composition

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]

/-- `M^D = (M^I)^{D/I}` as abelian groups. -/
def invariantsTopCompEquiv (M : DiscMod D) :
    invariants M.obj ⊤ ≃+ invariants ((invariantsFunctor I).obj M).obj ⊤ where
  toFun x := ⟨(⟨x.1, fun i _ => x.2 i (Subgroup.mem_top i)⟩ : invariants M.obj I), fun q _ => by
    induction q using QuotientGroup.induction_on with
    | H d => exact Subtype.ext (x.2 d (Subgroup.mem_top d))⟩
  invFun y := ⟨(y.1 : invariants M.obj I).1, fun d _ =>
    congrArg Subtype.val (y.2 (d : D ⧸ I) (Subgroup.mem_top _))⟩
  left_inv x := rfl
  right_inv y := rfl
  map_add' x y := rfl

/-- **`(−)^D ≅ (−)^{D/I} ∘ (−)^I`** (NSW I.6; Serre I.2.6). -/
def invariantsTopCompIso :
    invariantsTop D ≅ invariantsFunctor I ⋙ invariantsTop (D ⧸ I) :=
  NatIso.ofComponents (fun M => (invariantsTopCompEquiv I M).toAddCommGrpIso) (fun f => by
    ext x
    exact Subtype.ext (Subtype.ext rfl))

end Composition

end ZInQ.Contrib.HochschildSerre
