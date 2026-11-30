import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalFam
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlSixBridge

/-! # Bridge (ii): the chosen `Ext ≃ H_cts` commutes with the change of `Ext` universe

For the identity equivalence `sixToCqEquiv S : DiscMod (G_S) ≌ DiscreteModCat (G_S)`, the transport
`sixCqExt : Ext.{0} → Ext.{1}` (Mathlib's `Adjunction.extEquiv`) is `Ext.mapExactFunctor` of the identity functor, so
it commutes with composition, with `Ext.mk₀` and with the extension classes of short exact sequences. Since lane (a)'s
`extContEquiv` is built by dimension shifting from degree `0` along the injective short exact sequences
(`extContEquiv_extδ`), induction on the degree gives:

* **`extContEquiv_sixCqExt`**: `extContEquiv.{1} r N (sixCqExt S r ξ) = extContEquiv.{0} r N ξ` (with the
  `DiscreteModCat` `HasExt.{1}` structure on the left);
* **`e9ExtCont_sixCqExt`**: `e9ExtCont N (sixCqExt S 1 ξ) = extContCohEquiv.{0} N 1 ξ`.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.Even.ExpStar

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] sixToCqEquiv_functor_additive sixToCqEquiv_inverse_additive

variable (S : Finset ℕ)

/-- PROVED: the transport is `Ext.mapExactFunctor` of the identity functor. -/
theorem sixCqExt_eq_map {X Y : DiscMod (GS S)} (n : ℕ) (e : Ext.{0} X Y n) :
    sixCqExt S n e = Ext.mapExactFunctor (sixToCqEquiv S).functor e := by
  have h := Adjunction.extEquiv_symm_apply (sixToCqEquiv S).toAdjunction (X := X)
    (Y := (sixToCqEquiv S).functor.obj Y) (n := n) e
  exact h.trans (Ext.comp_mk₀_id _)

/-- PROVED: the transport commutes with composition. -/
theorem sixCqExt_comp {X Y Z : DiscMod (GS S)} {a b c : ℕ} (α : Ext.{0} X Y a) (β : Ext.{0} Y Z b)
    (h : a + b = c) : sixCqExt S c (α.comp β h) = (sixCqExt S a α).comp (sixCqExt S b β) h := by
  rw [sixCqExt_eq_map, sixCqExt_eq_map, sixCqExt_eq_map, Ext.mapExactFunctor_comp]

/-- PROVED: the transport of `Ext.mk₀`. -/
theorem sixCqExt_mk₀ {X Y : DiscMod (GS S)} (f : X ⟶ Y) :
    sixCqExt S 0 (Ext.mk₀ f) = Ext.mk₀ ((sixToCqEquiv S).functor.map f) := by
  rw [sixCqExt_eq_map, Ext.mapExactFunctor_mk₀]

/-- PROVED: the transport of an extension class. -/
theorem sixCqExt_extClass {T : ShortComplex (DiscMod (GS S))} (hT : T.ShortExact) :
    sixCqExt S 1 hT.extClass = (hT.map_of_exact (sixToCqEquiv S).functor).extClass := by
  rw [sixCqExt_eq_map, Ext.mapExactFunctor_extClass]

section Pure

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [HasExt.{0} (DiscMod G)] [HasExt.{1} (DiscMod G)]

omit [CompactSpace G] in
/-- PROVED: the change of universe commutes with the dimension shift `extδ`. -/
theorem mapId_extδ (r : ℕ) (N : DiscMod G) (t : Abelian.Ext.{0} (trivialZDisc G) (cokernel (Injective.ι N)) r) :
    Abelian.Ext.mapExactFunctor.{0, 1} (𝟭 (DiscMod G)) (extδ.{0} (trivialZDisc G) r N t) =
      extδ.{1} (trivialZDisc G) r N (Abelian.Ext.mapExactFunctor.{0, 1} (𝟭 (DiscMod G)) t) := by
  have h1 : extδ.{0} (trivialZDisc G) r N t =
      t.comp (ShortComplex.ShortExact.extClass.{0} (injSES_shortExact N)) rfl := extδ_apply _ r N t
  have h2 : extδ.{1} (trivialZDisc G) r N (Abelian.Ext.mapExactFunctor.{0, 1} (𝟭 (DiscMod G)) t) =
      (Abelian.Ext.mapExactFunctor.{0, 1} (𝟭 (DiscMod G)) t).comp
        (ShortComplex.ShortExact.extClass.{1} (injSES_shortExact N)) rfl := extδ_apply _ r N _
  have hc : Abelian.Ext.mapExactFunctor.{0, 1} (𝟭 (DiscMod G))
      (ShortComplex.ShortExact.extClass.{0} (injSES_shortExact N)) =
      ShortComplex.ShortExact.extClass.{1} (injSES_shortExact N) :=
    Abelian.Ext.mapExactFunctor_extClass.{0, 1} (𝟭 (DiscMod G)) (injSES_shortExact N)
  rw [h1, h2, Abelian.Ext.mapExactFunctor_comp.{0, 1}, hc]

omit [CompactSpace G] in
/-- PROVED: the change of universe on `Ext⁰` is the identity on morphisms. -/
theorem mapId_addEquiv₀ {X Y : DiscMod G} (ξ : Abelian.Ext.{0} X Y 0) :
    Abelian.Ext.addEquiv₀.{1} (Abelian.Ext.mapExactFunctor.{0, 1} (𝟭 (DiscMod G)) ξ) =
      Abelian.Ext.addEquiv₀.{0} ξ := by
  obtain ⟨f, rfl⟩ : ∃ f, ξ = Abelian.Ext.mk₀ f := ⟨Abelian.Ext.addEquiv₀ ξ, (Abelian.Ext.mk₀_addEquiv₀_apply ξ).symm⟩
  rw [Abelian.Ext.mapExactFunctor_mk₀.{0, 1}, ← Abelian.Ext.addEquiv₀_symm_apply.{1}, AddEquiv.apply_symm_apply,
    ← Abelian.Ext.addEquiv₀_symm_apply.{0}, AddEquiv.apply_symm_apply]
  rfl

/-- PROVED: **the chosen `Ext ≃ contH` is invariant under the change of `Ext` universe** along the identity functor
(any `HasExt` structures of universes `0` and `1` on `DiscMod G`; all degrees). -/
theorem extContEquiv_mapId (r : ℕ) (N : DiscMod G) (ξ : Abelian.Ext.{0} (trivialZDisc G) N r) :
    extContEquiv.{1} r N (Abelian.Ext.mapExactFunctor.{0, 1} (𝟭 (DiscMod G)) ξ) = extContEquiv.{0} r N ξ := by
  induction r generalizing N with
  | zero =>
    exact congrArg (fun z => (contHomologyIso ((discModToTopRep G).obj N) 0).toLinearEquiv.toAddEquiv.symm
      ((contCohZeroAddEquivInvariants G N).symm (((coyonedaTrivialIsoInvariantsTop G).app N).addCommGroupIsoToAddEquiv z)))
      (mapId_addEquiv₀ ξ)
  | succ r ih =>
    obtain ⟨t, rfl⟩ := extδ_surjective (trivialZDisc G) r N ξ
    refine (congrArg (extContEquiv.{1} (r + 1) N) (mapId_extδ r N t)).trans ?_
    refine (extContEquiv_extδ.{1} r N _).trans ?_
    refine Eq.trans ?_ (extContEquiv_extδ.{0} r N t).symm
    exact congrArg (contδ r N) (ih _ t)

end Pure

/-- PROVED: **bridge (ii)**: `e9ExtCont` after the transport `sixCqExt` is the chosen `Ext.{0} ≃ H_cts`. -/
theorem e9ExtCont_sixCqExt {M : ℕ} (N : DiscMod (GS (k16S M)))
    (ξ : Abelian.Ext.{0} (trivialZDisc (GS (k16S M))) N 1) :
    e9ExtCont ((sixToCqEquiv (k16S M)).functor.obj N) (sixCqExt (k16S M) 1 ξ) = extContCohEquiv.{0} N 1 ξ := by
  let _ : HasExt.{1} (DiscMod (GS (k16S M))) := DiscreteModCat.instHasExt (GS (k16S M))
  have h := extContEquiv_mapId (G := GS (k16S M)) 1 N ξ
  change (contHomologyIso _ 1).hom (extContEquiv.{1} 1 N (sixCqExt (k16S M) 1 ξ)) =
    (contHomologyIso _ 1).hom (extContEquiv.{0} 1 N ξ)
  exact (congrArg (fun z => (contHomologyIso ((discModToTopRep (GS (k16S M))).obj N) 1).hom
    (extContEquiv.{1} 1 N z)) (sixCqExt_eq_map (k16S M) 1 ξ)).trans (congrArg _ h)

end ZInQ.Manuscript.RC.Even.AppE
