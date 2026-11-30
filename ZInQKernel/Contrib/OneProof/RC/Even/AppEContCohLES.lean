import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohInjective
import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohExtSide

/-!
# The long exact sequence of continuous cohomology for discrete modules

For a compact group `G` and a short exact sequence `0 → A → B → C → 0` of discrete `G`-modules,
the homogeneous continuous cochains form a short exact sequence of complexes of `ℤ`-modules
(`contSC_shortExact`; surjectivity lifts an invariant cochain `F` through `F(1)` and the smooth
action). Mathlib's homology sequence then gives the connecting maps. PROVED:

* `ses_injective`, `ses_surjective`, `ses_exact`: elementwise exactness in `DiscMod G`;
* `resolutionMap_exact`, `resolutionMap_surjective`, `cochainsMap_f_surjective`: exactness on the
  coinduced resolutions and on cochains;
* `contCochains`, `contSC`, **`contSC_shortExact`**;
* `contHomologyIso`, `contHomologyIso_naturality`: the homology of `contCochains X` is
  `continuousCohomology r X`, naturally;
* for the fixed sequences `injSES N`: `contδ`, `contδ_surjective`, `contδ_eq_zero_iff`,
  `contδ_naturality`.

No local instances (`TopRep.distribMulAction` is a local attribute in one proof).
-/

noncomputable section

universe u

open CategoryTheory Limits ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Manuscript.RC.Even.AppE

section SESElements

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {S : ShortComplex (DiscMod G)} (hS : S.ShortExact)
include hS

theorem ses_injective : Function.Injective S.f.hom.hom.hom := by
  have := hS.mono_f
  exact injective_of_mono ((DiscMod.ι G).map S.f)

theorem ses_surjective : Function.Surjective S.g.hom.hom.hom := by
  have := hS.epi_g
  have : (DiscMod.ι G).PreservesEpimorphisms :=
    haveI := isDiscreteAction_containsZero G
    haveI := isDiscreteAction_isClosedUnderQuotients G
    (IsDiscreteAction.{u} G).preservesEpimorphisms_ι_of_isNormalMonoCategory
  exact surjective_of_epi ((DiscMod.ι G).map S.g)

theorem ses_exact (b : S.X₂.obj.V) (hb : S.g.hom.hom.hom b = 0) :
    ∃ a : S.X₁.obj.V, S.f.hom.hom.hom a = b := by
  have := hS.mono_f
  let T : AddSubgroup S.X₂.obj.V := S.g.hom.hom.hom.ker
  have hT : ∀ (g : G) (x : S.X₂.obj.V), x ∈ T → (S.X₂.obj.ρ g).asHom.hom x ∈ T := by
    intro g x hx
    change S.g.hom.hom.hom _ = 0
    rw [hom_ρ_apply S.g.hom g x, show S.g.hom.hom.hom x = 0 from hx, map_zero]
  let Kb : DiscMod G := DiscMod.mk (subAction S.X₂.obj T hT) fun x => by
    have h := S.X₂.isOpen_stab x.1
    convert h using 1
    ext g
    exact Subtype.ext_iff
  let j : Kb ⟶ S.X₂ := DiscMod.homMk (subActionι S.X₂.obj T hT)
  have hj : j ≫ S.g = 0 := by
    ext x
    exact x.2
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hS.exact.fIsKernel j hj
  refine ⟨l.hom.hom.hom ⟨b, hb⟩, ?_⟩
  have := congrArg (fun φ : Kb ⟶ S.X₂ => φ.hom.hom.hom ⟨b, hb⟩) hl
  exact this

end SESElements

section Resolution

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem resolutionMap_exact {A B C : TopRep.{u} ℤ G} [DiscreteTopology A.V] [DiscreteTopology B.V]
    (f : A ⟶ B) (g : B ⟶ C) (hinj : Function.Injective f.hom)
    (hex : ∀ b, g.hom b = 0 → ∃ a, f.hom a = b) :
    ∀ (k : ℕ) (F : (TopRep.resolutionX B k).V),
      (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) g k).hom F = 0 →
        ∃ F', (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) f k).hom F' = F
  | 0 => hex
  | k + 1 => fun F hF => by
    have h1 : ∀ x : G, ∃ a,
        (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) f k).hom a =
        (F : C(G, (TopRep.resolutionX B k).V)) x := fun x =>
      resolutionMap_exact f g hinj hex k _
        (congrArg (fun H : C(G, (TopRep.resolutionX C k).V) => H x) hF)
    choose F'' hF'' using h1
    have hinjk := TauCeti.ContinuousCohomology.resolutionMap_injective (ContinuousMonoidHom.id G) f
      (fun x => ⟨x, rfl⟩) hinj k
    refine ⟨(⟨F'', continuous_discrete_rng.2 fun a => ?_⟩ : C(G, (TopRep.resolutionX A k).V)),
      ContinuousMap.ext fun x => hF'' x⟩
    have he : F'' ⁻¹' {a} = (F : C(G, (TopRep.resolutionX B k).V)) ⁻¹'
        {(ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) f k).hom a} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro rfl
        exact (hF'' x).symm
      · intro h
        exact hinjk ((hF'' x).trans h)
    rw [he]
    exact (isOpen_discrete _).preimage (F : C(G, (TopRep.resolutionX B k).V)).continuous

theorem resolutionMap_surjective {B C : TopRep.{u} ℤ G} [DiscreteTopology C.V] (g : B ⟶ C)
    (hs : Function.Surjective g.hom) :
    ∀ k : ℕ, Function.Surjective
      (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) g k).hom
  | 0 => hs
  | k + 1 => fun F =>
    ⟨(⟨fun x => Function.surjInv (resolutionMap_surjective g hs k)
        ((F : C(G, (TopRep.resolutionX C k).V)) x),
      (continuous_of_discreteTopology (α := (TopRep.resolutionX C k).V)
        (f := Function.surjInv (resolutionMap_surjective g hs k))).comp
          (F : C(G, (TopRep.resolutionX C k).V)).continuous⟩ :
        C(G, (TopRep.resolutionX B k).V)),
      ContinuousMap.ext fun _ => Function.surjInv_eq _ _⟩

attribute [local instance] TopRep.distribMulAction in
theorem cochainsMap_f_surjective {B C : TopRep.{u} ℤ G} [DiscreteTopology C.V]
    (hB : TauCeti.IsSmoothDiscrete ℤ B) (g : B ⟶ C) (hs : Function.Surjective g.hom) (n : ℕ) :
    Function.Surjective ((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) g).f n) := by
  intro F
  obtain ⟨w, hw⟩ : ∃ w : (TopRep.resolutionX B n).V,
      (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) g n).hom w =
        (F.1 : C(G, (TopRep.resolutionX C n).V)) 1 :=
    resolutionMap_surjective g hs n ((F.1 : C(G, (TopRep.resolutionX C n).V)) 1)
  have hR := TauCeti.IsSmoothDiscrete.resolutionX hB n
  have := hR.continuousSMul
  have hc : Continuous fun x : G => (TopRep.resolutionX B n).ρ x w := by
    have : Continuous fun x : G => x • w := continuous_id.smul continuous_const
    simpa only [TopRep.distribMulAction_smul] using this
  have hFinv : ∀ x : G, (F.1 : C(G, (TopRep.resolutionX C n).V)) x =
      (TopRep.resolutionX C n).ρ x ((F.1 : C(G, (TopRep.resolutionX C n).V)) 1) := by
    intro x
    have h := congrArg (fun H : C(G, (TopRep.resolutionX C n).V) => H x) (F.2 x)
    simp only at h
    rw [← h]
    change (TopRep.resolutionX C n).ρ x ((F.1 : C(G, (TopRep.resolutionX C n).V)) (x⁻¹ * x)) = _
    rw [inv_mul_cancel]
  let F' : C(G, (TopRep.resolutionX B n).V) := ⟨fun x => (TopRep.resolutionX B n).ρ x w, hc⟩
  refine ⟨⟨F', fun g => ContinuousMap.ext fun x => ?_⟩, Subtype.ext (ContinuousMap.ext fun x => ?_)⟩
  · change (TopRep.resolutionX B n).ρ g ((TopRep.resolutionX B n).ρ (g⁻¹ * x) w) =
      (TopRep.resolutionX B n).ρ x w
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  · change (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) g n).hom
      ((TopRep.resolutionX B n).ρ x w) = (F.1 : C(G, (TopRep.resolutionX C n).V)) x
    rw [TauCeti.ContinuousCohomology.resolutionMap_ρ_apply, hw, ← hFinv]

end Resolution

section Cochains

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The homogeneous continuous cochains of `X`, as a complex of `ℤ`-modules. -/
abbrev contCochains (X : TopRep.{u} ℤ G) : CochainComplex (ModuleCat.{u} ℤ) ℕ :=
  ((forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)).mapHomologicalComplex _).obj
    (TopRep.homogeneousCochains X)

/-- The cochain map induced by a morphism of topological representations. -/
abbrev contCochainsMap {X Y : TopRep.{u} ℤ G} (f : X ⟶ Y) : contCochains X ⟶ contCochains Y :=
  ((forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)).mapHomologicalComplex _).map
    (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f)

theorem contCochainsMap_comp {X Y Z : TopRep.{u} ℤ G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    contCochainsMap f ≫ contCochainsMap g = contCochainsMap (f ≫ g) := by
  ext n x
  exact TauCeti.ContinuousCohomology.cochainsMap_id_apply_of_comp_eq f g rfl n x

theorem resolutionMap_zero_apply {X Y : TopRep.{u} ℤ G} :
    ∀ (k : ℕ) (F : (TopRep.resolutionX X k).V),
      (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (0 : X ⟶ Y) k).hom F = 0
  | 0, _ => rfl
  | k + 1, F => ContinuousMap.ext fun x => resolutionMap_zero_apply k
      ((F : C(G, (TopRep.resolutionX X k).V)) x)

theorem contCochainsMap_zero {X Y : TopRep.{u} ℤ G} : contCochainsMap (0 : X ⟶ Y) = 0 := by
  ext n x
  exact Subtype.ext (resolutionMap_zero_apply (n + 1) x.1)

theorem discModToTopRep_map_zero {N N' : DiscMod G} :
    (discModToTopRep G).map (0 : N ⟶ N') = 0 := by
  apply TopRep.hom_ext
  ext x
  rfl

theorem resolution_invariant_of_injective {A B : TopRep.{u} ℤ G} (f : A ⟶ B)
    (hinj : Function.Injective f.hom) (k : ℕ) (F : (TopRep.resolutionX A k).V)
    (h : ∀ g : G, (TopRep.resolutionX B k).ρ g
      ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) f k).hom F) =
        (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) f k).hom F) (g : G) :
    (TopRep.resolutionX A k).ρ g F = F := by
  apply TauCeti.ContinuousCohomology.resolutionMap_injective (ContinuousMonoidHom.id G) f
    (fun x => ⟨x, rfl⟩) hinj k
  rw [TauCeti.ContinuousCohomology.resolutionMap_ρ_apply]
  exact h g

theorem cochainsMap_f_injective_id {A B : TopRep.{u} ℤ G} (f : A ⟶ B)
    (hinj : Function.Injective f.hom) (n : ℕ) :
    Function.Injective ((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f).f n) :=
  TauCeti.ContinuousCohomology.cochainsMap_f_injective (ContinuousMonoidHom.id G) f
    (fun x => ⟨x, rfl⟩) hinj n

/-- The short complex of cochain complexes attached to a short complex of discrete modules. -/
def contSC (S : ShortComplex (DiscMod G)) : ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (contCochainsMap ((discModToTopRep G).map S.f))
    (contCochainsMap ((discModToTopRep G).map S.g)) (by
      rw [contCochainsMap_comp, ← CategoryTheory.Functor.map_comp, S.zero,
        discModToTopRep_map_zero, contCochainsMap_zero])

/-- **Short exact sequences of discrete modules give short exact sequences of continuous
cochains** (PROVED; `G` compact). -/
theorem contSC_shortExact [CompactSpace G] {S : ShortComplex (DiscMod G)} (hS : S.ShortExact) :
    (contSC S).ShortExact := by
  have h1 := (discModToTopRep_isSmoothDiscrete G S.X₁).discreteTopology
  have h2 := (discModToTopRep_isSmoothDiscrete G S.X₂).discreteTopology
  have h3 := (discModToTopRep_isSmoothDiscrete G S.X₃).discreteTopology
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx => ?_
      mono_f := (ModuleCat.mono_iff_injective _).2 ?_
      epi_g := (ModuleCat.epi_iff_surjective _).2 ?_ }
  · have hx' : (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
        ((discModToTopRep G).map S.g) (n + 1)).hom x.1 = 0 := congrArg Subtype.val hx
    obtain ⟨F', hF'⟩ := resolutionMap_exact ((discModToTopRep G).map S.f)
      ((discModToTopRep G).map S.g) (fun a b h => ses_injective hS h) (ses_exact hS) (n + 1)
      x.1 hx'
    refine ⟨⟨F', fun g => resolution_invariant_of_injective ((discModToTopRep G).map S.f)
      (fun a b h => ses_injective hS h) (n + 1) F' (fun g' => ?_) g⟩, Subtype.ext hF'⟩
    rw [hF']
    exact x.2 g'
  · have hi : Function.Injective ((discModToTopRep G).map S.f).hom :=
      fun a b h => ses_injective hS h
    have hc := cochainsMap_f_injective_id ((discModToTopRep G).map S.f) hi n
    intro a b h
    exact hc h
  · have hs : Function.Surjective ((discModToTopRep G).map S.g).hom := fun c => ses_surjective hS c
    have hsm := discModToTopRep_isSmoothDiscrete G S.X₂
    have hsurj := @cochainsMap_f_surjective G _ _ _ _ ((discModToTopRep G).obj S.X₂)
      ((discModToTopRep G).obj S.X₃) h3 hsm ((discModToTopRep G).map S.g) hs n
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, hx⟩

/-- The homology of `contCochains X` is the continuous cohomology of `X` (forgetting the
topology). -/
def contHomologyIso (X : TopRep.{u} ℤ G) (r : ℕ) :
    (contCochains X).homology r ≅
      (forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)).obj (continuousCohomology r X) :=
  ((TopRep.homogeneousCochains X).sc r).mapHomologyIso
    (forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ))

theorem contHomologyIso_naturality {X Y : TopRep.{u} ℤ G} (f : X ⟶ Y) (r : ℕ) :
    HomologicalComplex.homologyMap (contCochainsMap f) r ≫ (contHomologyIso Y r).hom =
      (contHomologyIso X r).hom ≫ (forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)).map
        (ContinuousCohomology.map (ContinuousMonoidHom.id G) f r) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ r).map
      (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f))
    (forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ))

theorem contHomologyIso_naturality_apply {X Y : TopRep.{u} ℤ G} (f : X ⟶ Y) (r : ℕ)
    (x : (contCochains X).homology r) :
    (contHomologyIso Y r).hom (HomologicalComplex.homologyMap (contCochainsMap f) r x) =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) f r ((contHomologyIso X r).hom x) :=
  ConcreteCategory.congr_hom (contHomologyIso_naturality f r) x

end Cochains

section LES

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `contSC` on morphisms of short complexes. -/
def contSCMap {S S' : ShortComplex (DiscMod G)} (φ : S ⟶ S') : contSC S ⟶ contSC S' where
  τ₁ := contCochainsMap ((discModToTopRep G).map φ.τ₁)
  τ₂ := contCochainsMap ((discModToTopRep G).map φ.τ₂)
  τ₃ := contCochainsMap ((discModToTopRep G).map φ.τ₃)
  comm₁₂ := by
    change _ ≫ contCochainsMap _ = contCochainsMap _ ≫ _
    rw [contCochainsMap_comp, contCochainsMap_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, φ.comm₁₂]
  comm₂₃ := by
    change _ ≫ contCochainsMap _ = contCochainsMap _ ≫ _
    rw [contCochainsMap_comp, contCochainsMap_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, φ.comm₂₃]

/-- `H^r` of a discrete module, computed in `ModuleCat ℤ`. -/
abbrev contH (r : ℕ) (N : DiscMod G) : ModuleCat.{u} ℤ :=
  (contCochains ((discModToTopRep G).obj N)).homology r

/-- `H^r` on morphisms. -/
def contHm (r : ℕ) {N N' : DiscMod G} (f : N ⟶ N') : contH r N →+ contH r N' :=
  (HomologicalComplex.homologyMap (contCochainsMap ((discModToTopRep G).map f)) r).hom
    |>.toAddMonoidHom

theorem contHm_apply (r : ℕ) {N N' : DiscMod G} (f : N ⟶ N') (x : contH r N) :
    contHm r f x =
      HomologicalComplex.homologyMap (contCochainsMap ((discModToTopRep G).map f)) r x := rfl

variable [CompactSpace G]

/-- The connecting map `H^r(K N) → H^{r+1}(N)` of `injSES N`. -/
def contδ (r : ℕ) (N : DiscMod G) : contH r (cokernel (Injective.ι N)) →+ contH (r + 1) N :=
  ((contSC_shortExact (injSES_shortExact N)).δ r (r + 1) rfl).hom.toAddMonoidHom

theorem subsingleton_contH_of_injective (N : DiscMod G) [Injective N] (r : ℕ) :
    Subsingleton (contH (r + 1) N) := by
  have := subsingleton_continuousCohomology_of_injective N r
  exact (contHomologyIso ((discModToTopRep G).obj N) (r + 1)).toLinearEquiv.toEquiv.subsingleton

theorem contδ_surjective (r : ℕ) (N : DiscMod G) : Function.Surjective (contδ r N) := by
  have hex := (contSC_shortExact (injSES_shortExact N)).homology_exact₁ r (r + 1) rfl
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have hsub := subsingleton_contH_of_injective (Injective.under N) r
  intro y
  exact hex y (@Subsingleton.elim _ hsub _ _)

theorem contδ_eq_zero_iff (r : ℕ) (N : DiscMod G) (x : contH r (cokernel (Injective.ι N))) :
    contδ r N x = 0 ↔ x ∈ Set.range (contHm r (cokernel.π (Injective.ι N))) := by
  have hS := contSC_shortExact (injSES_shortExact N)
  have hex := hS.homology_exact₃ r (r + 1) rfl
  rw [ShortComplex.moduleCat_exact_iff] at hex
  constructor
  · intro h
    exact hex x h
  · rintro ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom (hS.comp_δ r (r + 1) rfl) y

theorem contδ_naturality (r : ℕ) {N N' : DiscMod G} (f : N ⟶ N')
    (x : contH r (cokernel (Injective.ι N))) :
    contδ r N' (contHm r (injSESMap f).τ₃ x) = contHm (r + 1) f (contδ r N x) :=
  (ConcreteCategory.congr_hom (HomologicalComplex.HomologySequence.δ_naturality
    (contSCMap (injSESMap f)) (contSC_shortExact (injSES_shortExact N))
    (contSC_shortExact (injSES_shortExact N')) r (r + 1) rfl) x).symm

end LES

end ZInQ.Manuscript.RC.Even.AppE
