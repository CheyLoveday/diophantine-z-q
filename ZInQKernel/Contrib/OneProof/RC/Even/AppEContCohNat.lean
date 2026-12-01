import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohLES
import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohDimShift

/-!
# Milne's `Ext^r_G(ℤ, N) = H^r(G, N)`, natural in `N` (PROVED)

`milneADTExtContCohNat_holds` proves `MilneADTExtContCohNat G` for every profinite `G` (compact,
totally disconnected): there are additive isomorphisms
`Ext^r_{DiscMod G}(ℤ, N) ≃+ continuousCohomology r ((discModToTopRep G).obj N)`, natural in `N`.

The isomorphisms come from `exists_natural_addEquiv_of_dimShift` applied along the fixed short
exact sequences `injSES N : 0 → N → I(N) → K(N) → 0` (`I(N) = Injective.under N`):

* the `Ext` side: `extTm`, `extδ` (`AppEContCohExtSide`);
* the continuous side, computed in `ModuleCat ℤ`: `contHm`, `contδ` (`AppEContCohLES`), whose
  connecting maps are surjective because `H^{r+1}` vanishes on injectives
  (`AppEContCohInjective`, `AppEContCohShapiro`);
* degree zero: both sides are the invariants `N^G` (`extZeroAddEquivInvariants`,
  `contCohZeroAddEquivInvariants`), naturally (`extZero_val_naturality`, `contH0_val_naturality`).

The result is moved from the `ModuleCat ℤ` homology to `continuousCohomology` by
`contHomologyIso`, natural by `contHomologyIso_naturality_apply`. Total disconnectedness is not
used: the proof works for every compact `G`.

No local instances.
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian ZInQ.Contrib.HochschildSerre

namespace ZInQ.Manuscript.RC.Even.AppE

section DegreeZeroNat

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem extZero_val_naturality [HasExt.{w} (DiscMod G)] {N N' : DiscMod G} (f : N ⟶ N')
    (ξ : Ext.{w} (trivialZDisc G) N 0) :
    ((extZeroAddEquivInvariants.{w} G N' (ξ.comp (Ext.mk₀ f) (add_zero 0)) : N'.obj.V)) =
      f.hom.hom.hom (extZeroAddEquivInvariants.{w} G N ξ : N.obj.V) := by
  set ψ := Ext.addEquiv₀ ξ with hψ
  have hξ : ξ = Ext.mk₀ ψ := (Ext.mk₀_addEquiv₀_apply ξ).symm
  have h0 : ∀ φ : trivialZDisc G ⟶ N', Ext.addEquiv₀ (Ext.mk₀ φ) = φ := fun φ =>
    (Ext.mk₀_bijective _ _).1 (Ext.mk₀_addEquiv₀_apply (Ext.mk₀ φ))
  have hc : Ext.addEquiv₀ (ξ.comp (Ext.mk₀ f) (add_zero 0)) = ψ ≫ f := by
    rw [hξ, Ext.mk₀_comp_mk₀, h0]
  have hn := ConcreteCategory.congr_hom ((coyonedaTrivialIsoInvariantsTop G).hom.naturality f) ψ
  change (((coyonedaTrivialIsoInvariantsTop G).app N').hom
      (Ext.addEquiv₀ (ξ.comp (Ext.mk₀ f) (add_zero 0))) : N'.obj.V) = _
  rw [hc]
  exact congrArg Subtype.val hn

/-- The value in `N` of a degree-zero class of `contH 0 N`. -/
def contH0Val (N : DiscMod G) (x : contH 0 N) : N.obj.V :=
  (contCohZeroAddEquivInvariants G N ((contHomologyIso ((discModToTopRep G).obj N) 0).hom x) :
    N.obj.V)

theorem contH0Val_injective (N : DiscMod G) : Function.Injective (contH0Val N) := by
  intro x y h
  apply (contHomologyIso ((discModToTopRep G).obj N) 0).toLinearEquiv.injective
  exact (contCohZeroAddEquivInvariants G N).injective (Subtype.ext h)

theorem contH0_val_naturality {N N' : DiscMod G} (f : N ⟶ N') (x : contH 0 N) :
    contH0Val N' (contHm 0 f x) = f.hom.hom.hom (contH0Val N x) := by
  unfold contH0Val
  rw [contHm_apply, contHomologyIso_naturality_apply]
  have h := ConcreteCategory.congr_hom
    (TauCeti.ContinuousCohomology.coeffMap_comp_zeroIso_hom ((discModToTopRep G).map f))
    ((contHomologyIso ((discModToTopRep G).obj N) 0).hom x)
  exact congrArg Subtype.val h

/-- Degree zero: `Ext^0(ℤ, N) ≃+ H^0`, both sides being `N^G`. -/
def extContH0AddEquiv [HasExt.{w} (DiscMod G)] (N : DiscMod G) :
    Ext.{w} (trivialZDisc G) N 0 ≃+ contH 0 N :=
  (extZeroAddEquivInvariants.{w} G N).trans ((contCohZeroAddEquivInvariants G N).symm.trans
    (contHomologyIso ((discModToTopRep G).obj N) 0).toLinearEquiv.toAddEquiv.symm)

theorem contH0Val_extContH0AddEquiv [HasExt.{w} (DiscMod G)] (N : DiscMod G)
    (ξ : Ext.{w} (trivialZDisc G) N 0) :
    contH0Val N (extContH0AddEquiv.{w} N ξ) = (extZeroAddEquivInvariants.{w} G N ξ : N.obj.V) := by
  simp [contH0Val, extContH0AddEquiv]

theorem extContH0AddEquiv_naturality [HasExt.{w} (DiscMod G)] {N N' : DiscMod G} (f : N ⟶ N')
    (ξ : Ext.{w} (trivialZDisc G) N 0) :
    extContH0AddEquiv.{w} N' (extTm (trivialZDisc G) 0 f ξ) =
      contHm 0 f (extContH0AddEquiv.{w} N ξ) := by
  apply contH0Val_injective N'
  rw [contH0_val_naturality, contH0Val_extContH0AddEquiv, contH0Val_extContH0AddEquiv,
    extTm_apply, extZero_val_naturality]

end DegreeZeroNat

section Main

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Milne's `Ext^r_G(ℤ, N) = H^r(G, N)`, natural in `N`** (PROVED; Milne, *Arithmetic Duality
Theorems*, I §0, p. 4, with the naturality). For a profinite `G` there are additive isomorphisms
`Ext^r_{DiscMod G}(ℤ, N) ≃+ continuousCohomology r ((discModToTopRep G).obj N)`, compatible with
every morphism of discrete modules. -/
theorem milneADTExtContCohNat_holds [CompactSpace G] [TotallyDisconnectedSpace G]
    [HasExt.{w} (DiscMod G)] : MilneADTExtContCohNat.{w} G := by
  obtain ⟨e, he⟩ := exists_natural_addEquiv_of_dimShift (C := DiscMod G)
    (fun r N => Ext.{w} (trivialZDisc G) N r) (fun r N => contH r N)
    (fun r _ _ f => extTm (trivialZDisc G) r f) (fun r _ _ f => contHm r f)
    (fun N => Injective.under N) (fun N => cokernel (Injective.ι N))
    (fun N => cokernel.π (Injective.ι N))
    (fun r N => extδ (trivialZDisc G) r N) (fun r N => contδ r N)
    (extδ_surjective (trivialZDisc G)) contδ_surjective (extδ_eq_zero_iff (trivialZDisc G))
    contδ_eq_zero_iff
    (fun f => ⟨(injSESMap f).τ₃, fun r t => extδ_naturality (trivialZDisc G) r f t,
      fun r h => contδ_naturality r f h⟩)
    (fun N => extContH0AddEquiv.{w} N) (fun f ξ => extContH0AddEquiv_naturality f ξ)
  refine ⟨fun N r => (e r N).trans
    (contHomologyIso ((discModToTopRep G).obj N) r).toLinearEquiv.toAddEquiv, fun f r ξ => ?_⟩
  change (contHomologyIso _ r).hom (e r _ (extTm (trivialZDisc G) r f ξ)) = _
  rw [he r f ξ]
  exact contHomologyIso_naturality_apply ((discModToTopRep G).map f) r (e r _ ξ)

/-- The PRINTED leaf follows. -/
theorem milneADTExtContCoh_holds [CompactSpace G] [TotallyDisconnectedSpace G]
    [HasExt.{w} (DiscMod G)] : MilneADTExtContCoh.{w} G :=
  milneADTExtContCoh_of_nat G (milneADTExtContCohNat_holds.{w} G)

end Main

end ZInQ.Manuscript.RC.Even.AppE
