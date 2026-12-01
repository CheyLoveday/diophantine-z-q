import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlDiscBridge
import ZInQKernel.Contrib.OneProof.EtaleGaloisDecompGvS

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the restriction bridge

The six-term restriction `resExt φ A q` (`Ext` in `DiscMod`) and the étale–Galois package's inflation
`inflationExt π hπ` (`Ext` in `DiscreteModCat` / `DiscreteGMod`) are the same map under the identity-equivalence
`Ext` bridges (`discCqExt` on the source, `galoisExtEquiv` on the target), when `π` is the homomorphism underlying
`φ`:

* `resExt_bridge` (PROVED).
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.EtaleGaloisComparison

attribute [local instance] discCqEquiv_functor_additive discCqEquiv_inverse_additive

section Bridge

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]
  [HasExt.{0} (DiscMod Gal(Ω/K))]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [HasExt.{0} (DiscMod G)]

/-- The Galois-side bridge, as `x ↦ x` mapped along the identity functor (PROVED). -/
theorem galoisExtEquiv_symm_eq (M : DiscMod Gal(Ω/K)) (n : ℕ)
    (x : Ext.{0} (trivialZDisc Gal(Ω/K)) M n) :
    (galoisExtEquiv K Ω M n).symm x = x.mapExactFunctor (toFieldDiscreteGMod K Ω).functor := by
  change (x.mapExactFunctor (toFieldDiscreteGMod K Ω).functor).comp
    (Ext.mk₀ ((toFieldDiscreteGMod K Ω).toAdjunction.counit.app _)) (add_zero n) = _
  exact Ext.comp_mk₀_id _

/-- The `G`-side bridge, as `x ↦ x` mapped along the identity functor (PROVED). -/
theorem discCqExt_eq {X Y : DiscMod G} (n : ℕ) (x : Ext.{0} X Y n) :
    discCqExt G n x = x.mapExactFunctor (discCqEquiv G).functor := by
  change (x.mapExactFunctor (discCqEquiv G).functor).comp
    (Ext.mk₀ ((discCqEquiv G).toAdjunction.counit.app _)) (add_zero n) = _
  exact Ext.comp_mk₀_id _

/-- Mapping a restricted class along a further exact functor (PROVED; generic). -/
theorem ext_mk₀_comp_map_map {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C]
    [Abelian D] [Abelian E] [HasExt.{0} C] [HasExt.{0} D] [HasExt.{0} E]
    (P : C ⥤ D) (F : D ⥤ E) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : C} {T : D} (i : T ⟶ P.obj X) {n : ℕ} (x : Ext.{0} X Y n) :
    ((Ext.mk₀ i).comp (x.mapExactFunctor P) (zero_add n)).mapExactFunctor F =
      (Ext.mk₀ (F.map i)).comp (x.mapExactFunctor (P ⋙ F)) (zero_add n) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_mapExactFunctor]

/-- **The restriction bridge** (PROVED): under the identity-equivalence `Ext` bridges, the six-term
restriction along `φ` is the étale–Galois package's inflation along the underlying homomorphism. -/
theorem resExt_bridge (φ : Gal(Ω/K) →ₜ* G) (A : DiscMod G) (x : Ext.{0} (trivialZDisc G) A 1) :
    (galoisExtEquiv K Ω ((pullbackDisc φ).obj A) 1).symm (resExt φ A 1 x) =
      inflationExt φ.toMonoidHom φ.continuous ((discCqEquiv G).functor.obj A) 1
        (discCqExt G 1 x) := by
  have h1 := galoisExtEquiv_symm_eq K Ω ((pullbackDisc φ).obj A) 1 (resExt φ A 1 x)
  have h2 := congrArg (fun e => Ext.mapExactFunctor (toFieldDiscreteGMod K Ω).functor e)
    (resExt_apply φ A 1 x)
  have h3 := ext_mk₀_comp_map_map (pullbackDisc φ) (toFieldDiscreteGMod K Ω).functor
    (pullbackTrivialIso φ).inv x
  have h4 := inflationExt_apply φ.toMonoidHom φ.continuous ((discCqEquiv G).functor.obj A) 1
    (discCqExt G 1 x)
  have h5 := congrArg (fun e => (Ext.mk₀ (inflationTrivialIso φ.toMonoidHom φ.continuous).inv).comp
    (Ext.mapExactFunctor (inflation φ.toMonoidHom φ.continuous) e) (zero_add 1)) (discCqExt_eq 1 x)
  have h6 := congrArg (fun e => (Ext.mk₀ (inflationTrivialIso φ.toMonoidHom φ.continuous).inv).comp e
    (zero_add 1)) (Ext.comp_mapExactFunctor x (discCqEquiv G).functor
      (inflation φ.toMonoidHom φ.continuous))
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6.symm)).symm))

end Bridge

end ZInQ.Manuscript.RC.Even.ExpStar
