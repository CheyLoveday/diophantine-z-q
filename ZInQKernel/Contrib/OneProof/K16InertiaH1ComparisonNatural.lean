import ZInQKernel.Contrib.OneProof.K16InertiaH1Comparison

/-!
# Naturality of the continuous `H¹` / `Ext¹` comparison

For a morphism `φ : M ⟶ N` of discrete `G`-modules, the comparison
`contH1EquivExt : contH1 G M ≃+ Ext¹_{DiscMod G}(ℤ, M)` is natural: it intertwines
post-composition of cocycles with `φ` (`contH1Map`) and post-composition of `Ext` classes
with `φ` (`contH1EquivExt_naturality`). The proof extends `φ` to a morphism of the chosen
injective presentations and uses the naturality of the extension class of a short exact
sequence (`ShortComplex.ShortExact.extClass_naturality`).
-/

universe u w'

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

section Map

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Post-composition of continuous cocycles with an equivariant homomorphism. -/
def contCocycles1Map {M N : Action AddCommGrpCat.{u} G} (φ : M ⟶ N) :
    contCocycles1 G M.V →+ contCocycles1 G N.V where
  toFun f := ⟨fun g => φ.hom.hom ((f : G → M.V) g), f.2.1.comp _, fun g h => by
    show φ.hom.hom ((f : G → M.V) (g * h)) =
      φ.hom.hom ((f : G → M.V) g) + g • φ.hom.hom ((f : G → M.V) h)
    rw [f.2.2, map_add, hom_smul]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero φ.hom.hom)
  map_add' f f' := Subtype.ext (funext fun _ => map_add φ.hom.hom _ _)

lemma contCocycles1Map_mem {M N : Action AddCommGrpCat.{u} G} (φ : M ⟶ N)
    {f : contCocycles1 G M.V} (hf : f ∈ contCoboundaries1 G M.V) :
    contCocycles1Map φ f ∈ contCoboundaries1 G N.V := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨φ.hom.hom m, fun g => ?_⟩
  show φ.hom.hom ((f : G → M.V) g) = _
  rw [hm, map_sub, hom_smul]

/-- Functoriality of continuous `H¹` in the module. -/
def contH1Map {M N : Action AddCommGrpCat.{u} G} (φ : M ⟶ N) :
    contH1 G M.V →+ contH1 G N.V :=
  QuotientAddGroup.map _ _ (contCocycles1Map φ) (fun _ hf => contCocycles1Map_mem φ hf)

lemma contH1Map_mk {M N : Action AddCommGrpCat.{u} G} (φ : M ⟶ N) (f : contCocycles1 G M.V) :
    contH1Map φ (QuotientAddGroup.mk f) = QuotientAddGroup.mk (contCocycles1Map φ f) := rfl

end Map

section ShortExactNaturality

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {S S' : ShortComplex (DiscMod G)} (hS : S.ShortExact) (hS' : S'.ShortExact) (τ : S ⟶ S')

/-- A morphism of short complexes maps `P(S)` to `P(S')`. -/
def liftMap : liftSubgroup S →+ liftSubgroup S' :=
  AddMonoidHom.mk' (fun j => ⟨τ.τ₂.hom.hom.hom j, (mem_liftSubgroup S').2 (fun g => by
      have h := congrArg (fun φ : S.X₂ ⟶ S'.X₃ => φ.hom.hom.hom (j : S.X₂.obj.V)) τ.comm₂₃
      change S'.g.hom.hom.hom (τ.τ₂.hom.hom.hom j) = τ.τ₃.hom.hom.hom (S.g.hom.hom.hom j) at h
      rw [h, ← hom_smul, (mem_liftSubgroup S).1 j.2 g])⟩)
    (fun j k => Subtype.ext (map_add τ.τ₂.hom.hom.hom (j : S.X₂.obj.V) k))

lemma alphaMap_liftMap (j : liftSubgroup S) :
    alphaMap S' hS' (liftMap τ j) = contH1Map τ.τ₁.hom (alphaMap S hS j) := by
  show QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  congr 1
  apply Subtype.ext
  funext g
  apply sf_injective S' hS'
  have h := congrArg (fun φ : S.X₁ ⟶ S'.X₂ => φ.hom.hom.hom (cobFun S hS j g)) τ.comm₁₂
  change S'.f.hom.hom.hom (τ.τ₁.hom.hom.hom (cobFun S hS j g)) =
    τ.τ₂.hom.hom.hom (S.f.hom.hom.hom (cobFun S hS j g)) at h
  show S'.f.hom.hom.hom (cobFun S' hS' (liftMap τ j) g) =
    S'.f.hom.hom.hom (τ.τ₁.hom.hom.hom (cobFun S hS j g))
  rw [sf_cobFun, h, sf_cobFun, map_sub, hom_smul]
  rfl

lemma liftHom_liftMap (j : liftSubgroup S) :
    liftHom S' (liftMap τ j) = liftHom S j ≫ τ.τ₃ := by
  apply hom_ext_trivialZ
  rw [evalOne_liftHom]
  change _ = τ.τ₃.hom.hom.hom ((liftHom S j).hom.hom.hom (ULift.up 1))
  rw [evalOne_liftHom]
  exact congrArg (fun φ : S.X₂ ⟶ S'.X₃ => φ.hom.hom.hom (j : S.X₂.obj.V)) τ.comm₂₃

variable [HasExt.{w'} (DiscMod G)]

lemma betaMap_liftMap (j : liftSubgroup S) :
    betaMap.{u, w'} S' hS' (liftMap τ j) =
      (betaMap.{u, w'} S hS j).comp (Ext.mk₀ τ.τ₁) (add_zero 1) := by
  show (Ext.mk₀ (liftHom S' (liftMap τ j))).comp hS'.extClass (zero_add 1) =
    ((Ext.mk₀ (liftHom S j)).comp hS.extClass (zero_add 1)).comp (Ext.mk₀ τ.τ₁) (add_zero 1)
  rw [liftHom_liftMap, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    ← hS.extClass_naturality hS' τ, Ext.comp_assoc_of_third_deg_zero]

/-- **Naturality of dimension shifting** with respect to a morphism of short exact
sequences with injective middle terms. -/
theorem contH1EquivExtOfShortExact_naturality [Injective S.X₂] [Injective S'.X₂]
    (x : contH1 G S.X₁.obj.V) :
    contH1EquivExtOfShortExact.{u, w'} S' hS' (contH1Map τ.τ₁.hom x) =
      (contH1EquivExtOfShortExact.{u, w'} S hS x).comp (Ext.mk₀ τ.τ₁) (add_zero 1) := by
  obtain ⟨j, rfl⟩ := alphaMap_surjective S hS x
  rw [← alphaMap_liftMap hS hS' τ j, contH1EquivExtOfShortExact_alphaMap,
    contH1EquivExtOfShortExact_alphaMap, betaMap_liftMap]

end ShortExactNaturality

section Main

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

instance injective_ι_mono (M : DiscMod G) : Mono (Injective.ι M) :=
  (injHullShortComplex_shortExact M).mono_f

/-- Extension of `φ : M ⟶ N` to the chosen injective hulls. -/
def hullExt {M N : DiscMod G} (φ : M ⟶ N) : Injective.under M ⟶ Injective.under N :=
  Injective.factorThru (φ ≫ Injective.ι N) (Injective.ι M)

lemma ι_hullExt {M N : DiscMod G} (φ : M ⟶ N) :
    Injective.ι M ≫ hullExt φ = φ ≫ Injective.ι N :=
  Injective.comp_factorThru _ _

/-- Extension of `φ : M ⟶ N` to the chosen injective presentations. -/
def injHullMap {M N : DiscMod G} (φ : M ⟶ N) :
    injHullShortComplex M ⟶ injHullShortComplex N where
  τ₁ := φ
  τ₂ := hullExt φ
  τ₃ := cokernel.desc (Injective.ι M) (hullExt φ ≫ cokernel.π (Injective.ι N))
    (by erw [← Category.assoc, ι_hullExt, Category.assoc, cokernel.condition, comp_zero])
  comm₁₂ := (ι_hullExt φ).symm
  comm₂₃ := (cokernel.π_desc _ _ _).symm

variable [HasExt.{w'} (DiscMod G)]

/-- **Naturality of `contH1 ≃+ Ext¹(ℤ, −)`** in the discrete module. -/
theorem contH1EquivExt_naturality {M N : DiscMod G} (φ : M ⟶ N) (x : contH1 G M.obj.V) :
    contH1EquivExt.{u, w'} N (contH1Map φ.hom x) =
      (contH1EquivExt.{u, w'} M x).comp (Ext.mk₀ φ) (add_zero 1) :=
  contH1EquivExtOfShortExact_naturality (injHullShortComplex_shortExact M)
    (injHullShortComplex_shortExact N) (injHullMap φ) x

end Main

end ZInQ.Contrib.K16LocalCone
