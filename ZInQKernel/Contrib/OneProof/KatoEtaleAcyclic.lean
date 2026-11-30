module

public import ZInQKernel.Contrib.OneProof.KatoEtaleCechInjective
public import ZInQKernel.Contrib.OneProof.KatoEtaleCechAugmentation
public import ZInQKernel.Contrib.OneProof.KatoEtaleCartan
public import ZInQKernel.Contrib.OneProof.KatoEtaleCechGeometry
public import ZInQKernel.Contrib.OneProof.KatoEtaleCechSurjective
public import ZInQKernel.Contrib.OneProof.KatoEtaleCechTransfer
public import ZInQKernel.Contrib.OneProof.KatoEtaleCechFunctoriality
public import ZInQKernel.Contrib.OneProof.KatoEtaleCechColimit
public import Mathlib.Algebra.Category.Grp.Zero

/-! Acyclicity of pro-étale inverse images of injectives (the input to Stacks 03Q6 in all
degrees). Let `p : Y ⟶ X` with `Y` presented as the limit of a cofiltered diagram of affine étale
`X`-schemes and `Y` affine. For every injective abelian sheaf `J` on `X_et` and every `q ≥ 1`,
`H^q(Y_et, p^*J) = 0` (`etaleInverseImage_injective_subsingleton_H`).

Proof (Stacks 03F7, 03Q6): Čech complexes of `p^*J` on finite affine families over affine étale
`Y`-schemes are exact in positive degrees (`etaleCechAcyclic_inverseImage_of_injective`); this
class of sheaves is stable under cokernels of embeddings into injectives, which are moreover
surjective on affine sections (`etaleCechAcyclic_shortExact`); the abstract dimension shift
(Cartan's criterion) then kills `Ext^q(ℤ[W], -)` for affine `W`, in particular for `W = Y`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe w u

/-- `Y` itself (via the identity) is a terminal object of its small étale site. -/
def etaleIdIsTerminal (Y : Scheme.{u}) : IsTerminal (Scheme.Etale.mk (𝟙 Y)) :=
  IsTerminal.ofUniqueHom (fun V => MorphismProperty.Over.homMk V.hom (Category.comp_id _) trivial)
    (fun V f => by
      apply MorphismProperty.Over.Hom.ext
      have h := f.w
      dsimp at h
      exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _)))

/-- Čech complexes of an injective sheaf, restricted to an étale `W`, are exact in positive
degrees, for every family. -/
theorem etaleCech_exactAt_of_injective {Y : Scheme.{u}} (W : Y.Etale) {ι : Type u}
    (U : ι → W.left.Etale) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) [Injective F]
    (n : ℕ) (hn : 1 ≤ n) : (etaleCech W U F).ExactAt n := by
  have : Injective ((etaleOrdinaryRestriction W.hom AddCommGrpCat.{u}).obj F) :=
    etaleOrdinaryRestriction_injective W.hom F inferInstance
  have := injective_sheaf_obj ((etaleOrdinaryRestriction W.hom AddCommGrpCat.{u}).obj F)
  exact cechComplex_exactAt_of_injective U _ n hn

/-- Stacks 03F7, inductive step: for `0 → F → I → Q → 0` with `I` injective and `F` Čech-acyclic,
`I → Q` is surjective on affine sections and `Q` is Čech-acyclic. -/
theorem etaleCechAcyclic_shortExact {Y : Scheme.{u}}
    {S : ShortComplex (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact)
    [Injective S.X₂] (h₁ : EtaleCechAcyclic S.X₁) :
    (∀ W : Y.Etale, IsAffine W.left → Function.Surjective (S.g.hom.app (op W))) ∧
      EtaleCechAcyclic S.X₃ := by
  have hs := etale_surjective_of_cechAcyclic hS h₁
    (fun W _ S hS => etale_exists_finite_affine_refinement W S hS)
    (fun W _ U hU F => cechAugmentation_exact U terminalIsTerminal hU F)
  exact ⟨hs, etaleCechAcyclic_X₃_of_surjective hS h₁ hs
    (fun W _ U n hn => etaleCech_exactAt_of_injective W U S.X₂ n hn)
    (fun V hV => etale_isAffine_piObj V hV)⟩

/-- Stacks 03Q6 proof: Čech complexes of `p^*J` on finite affine families over affines are filtered
colimits of exact Čech complexes, hence exact in positive degrees. -/
theorem etaleCechAcyclic_inverseImage_of_injective {X Y : Scheme.{u}} {p : Y ⟶ X}
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    (J : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective J] :
    EtaleCechAcyclic ((etaleInverseImage p).obj J) :=
  etaleCechAcyclic_inverseImage_of_injective_of PY J
    (fun _ _ U P _ n hn => cechComplex_exactAt_of_injective U P n hn)
    (fun _ F _ => injective_sheaf_obj F)
    (fun e P => ⟨cechComplexIsoOfIso e P⟩)
    (fun Φ _ _ U P => ⟨cechComplexCompIso Φ U P⟩)
    (fun U _ _ _ Q c hc n h => cechComplex_exactAt_of_isColimit U Q c hc n h)
    (fun U _ _ φ h => cechComplex_isIso_map U φ h)
    (fun V hV => etale_isAffine_piObj V hV)

/-- Čech-acyclic sheaves embed into injectives with Čech-acyclic cokernel, surjectively on affine
sections (the hypothesis of the abstract dimension shift). -/
theorem etaleCechAcyclic_dimensionShift {Y : Scheme.{u}}
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (hF : EtaleCechAcyclic F) :
    ∃ (S : ShortComplex (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})) (_ : S.ShortExact)
      (_ : S.X₁ ≅ F), Injective S.X₂ ∧ EtaleCechAcyclic S.X₃ ∧
        ∀ W : Y.Etale, IsAffine W.left → Function.Surjective (S.g.hom.app (op W)) := by
  let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  obtain ⟨hs, h₃⟩ := etaleCechAcyclic_shortExact hS hF
  exact ⟨S, hS, Iso.refl _, inferInstanceAs (Injective (Injective.under F)), h₃, hs⟩

/-- **Acyclicity lemma** (Stacks 03Q6, input for all degrees): for `Y` affine and presented as a
cofiltered limit of affine étale `X`-schemes, the inverse image of an injective abelian étale
sheaf on `X` has vanishing cohomology on `Y_et` in every degree `q ≥ 1`. -/
theorem etaleInverseImage_injective_subsingleton_H {X Y : Scheme.{u}} {p : Y ⟶ X}
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y))) [IsAffine Y]
    [HasExt.{w} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    (J : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective J] (q : ℕ) (hq : 1 ≤ q) :
    Subsingleton (Sheaf.H ((etaleInverseImage p).obj J) q) := by
  have h := isZero_cohomologyPresheaf_of_dimensionShift (fun W : Y.Etale => IsAffine W.left)
    EtaleCechAcyclic (fun F hF => etaleCechAcyclic_dimensionShift F hF)
    ((etaleInverseImage p).obj J) (etaleCechAcyclic_inverseImage_of_injective PY J)
    (Scheme.Etale.mk (𝟙 Y)) (inferInstanceAs (IsAffine Y)) q hq
  have : Subsingleton (((etaleInverseImage p).obj J).H' q (Scheme.Etale.mk (𝟙 Y))) :=
    AddCommGrpCat.subsingleton_of_isZero h
  exact (sheafHAddEquivH' _ (etaleIdIsTerminal Y) q).toEquiv.subsingleton

/-- The same vanishing, elementwise. -/
theorem etaleInverseImage_injective_H_eq_zero {X Y : Scheme.{u}} {p : Y ⟶ X}
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y))) [IsAffine Y]
    [HasExt.{w} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    (J : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective J] (q : ℕ) (hq : 1 ≤ q)
    (x : Sheaf.H ((etaleInverseImage p).obj J) q) : x = 0 :=
  haveI := etaleInverseImage_injective_subsingleton_H PY J q hq
  Subsingleton.elim _ _

end ZInQ.Manuscript.RC.KatoSupport
