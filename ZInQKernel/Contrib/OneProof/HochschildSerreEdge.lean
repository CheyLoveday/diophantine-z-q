module

public import ZInQKernel.Contrib.OneProof.HochschildSerreDerived

/-! # Hochschild–Serre in low degrees: the edge isomorphism and five terms

Let `D` be a topological group, `I` a normal subgroup, `Q = D ⧸ I`, and `M` a
discrete `D`-module. Write `X := R(−)^I(M[0])`, so `H^q(X) = H^q(I, M)` as
discrete `Q`-modules (`subgroupCoh`), and `RΓ(D, M) ≅ RΓ(Q, X)`
(`derivedInvariantsCompIso`). Cutting `X` by its canonical truncation triangle
and applying `RΓ(Q, −)` gives (NSW, *Cohomology of Number Fields*, (2.1.5),
Prop. 1.6.7 and Thm. 2.4.1 / II.4; Serre, *Galois Cohomology*, I.2.6(b)):

* if `H^q(I, M) = 0` for `q ≥ 2` (hypothesis `hI`), the exact sequence
  `0 → H¹(Q, M^I) → H¹(D, M) → H¹(I, M)^Q → H²(Q, M^I)`
  (inflation, restriction, transgression);
* if moreover `H^q(Q, N) = 0` for all discrete `Q`-modules `N` and `q ≥ 2`
  (hypothesis `hQ`; cohomological dimension `≤ 1`), the edge isomorphism
  `H²(D, M) ≅ H¹(Q, H¹(I, M))`, and restriction `H¹(D, M) → H¹(I, M)^Q` is onto.

In the odd-place application `Q ≅ Gal(κˢ/κ)` has cohomological dimension `≤ 1`
for the coefficients used; no specific groups are assumed here.
-/

@[expose] public noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated DerivedCategory

namespace ZInQ.Contrib.HochschildSerre

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]
  (M : DiscMod D)

/-- `X = R(−)^I(M[0])`. -/
abbrev hsComplex : Plus (DiscMod (D ⧸ I)) :=
  (derivedInvariantsSub I).obj ((Plus.singleFunctor _ 0).obj M)

instance : (hsComplex I M).IsGE 0 := rightDerivedFunctorPlus_single_isGE _ M

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
lemma hsComplex_isLE (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q M)) :
    (hsComplex I M).IsLE 1 := by
  rw [← Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  exact fun i hi => hI i (by lia)

/-- The truncation triangle of `X` after `RΓ(Q, −)`, in `D(Ab)`:
`RΓ(Q, τ_{<1}X) → RΓ(Q, X) → RΓ(Q, τ_{≥1}X) →`. -/
abbrev hsTriangle : Triangle (DerivedCategory AddCommGrpCat.{u}) :=
  lowTruncTriangleF (derivedInvariants (D ⧸ I)) (hsComplex I M)

lemma hsTriangle_distinguished : hsTriangle I M ∈ distTriang _ :=
  lowTruncTriangleF_distinguished _ _

/-- `H^q(RΓ(Q, τ_{<1}X)) ≅ H^q(Q, M^I)`. -/
def hsIso₁ (q : ℤ) :
    (homologyFunctor AddCommGrpCat.{u} q).obj (hsTriangle I M).obj₁ ≅
      groupCoh (D ⧸ I) q ((invariantsFunctor I).obj M) :=
  (homologyFunctor AddCommGrpCat.{u} q).mapIso (Plus.ι.mapIso ((derivedInvariants (D ⧸ I)).mapIso
    (lowTruncObj₁Iso (hsComplex I M) ≪≫
      (Plus.singleFunctor _ 0).mapIso (subgroupCohZeroIso I M))))

/-- `H^q(RΓ(Q, X)) ≅ H^q(D, M)`. -/
def hsIso₂ (q : ℤ) :
    (homologyFunctor AddCommGrpCat.{u} q).obj (hsTriangle I M).obj₂ ≅ groupCoh D q M :=
  (groupCohCompIso I q M).symm

/-- `H^{m+1}(RΓ(Q, τ_{≥1}X)) ≅ H^m(Q, H¹(I, M))` when `H^q(I, M) = 0` for `q ≥ 2`. -/
def hsIso₃ (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q M)) (q m : ℤ) (h : m + 1 = q) :
    (homologyFunctor AddCommGrpCat.{u} q).obj (hsTriangle I M).obj₃ ≅
      groupCoh (D ⧸ I) m (subgroupCoh I 1 M) :=
  haveI := hsComplex_isLE I M hI
  (homologyFunctor AddCommGrpCat.{u} q).mapIso (Plus.ι.mapIso ((derivedInvariants (D ⧸ I)).mapIso
    (lowTruncObj₃Iso (hsComplex I M)))) ≪≫
    homologySingleOneIso (derivedInvariants (D ⧸ I)) (subgroupCoh I 1 M) q m h

/-- `H¹(RΓ(Q, τ_{≥1}X)) ≅ H¹(I, M)^Q`. -/
def hsIso₃' (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q M)) :
    (homologyFunctor AddCommGrpCat.{u} 1).obj (hsTriangle I M).obj₃ ≅
      (invariantsTop (D ⧸ I)).obj (subgroupCoh I 1 M) :=
  hsIso₃ I M hI 1 0 (by lia) ≪≫ groupCohZeroIso (D ⧸ I) _

section EdgeIso

/-- **Edge isomorphism** `H²(D, M) ≅ H¹(D ⧸ I, H¹(I, M))` when `H^q(I, M) = 0`
for `q ≥ 2` and `D ⧸ I` has cohomological dimension `≤ 1`
(NSW Thm. 2.4.1 with a two-column `E₂`-page; Serre I.2.6(b)). -/
def h2EdgeIso (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q M))
    (hQ : ∀ (N : DiscMod (D ⧸ I)) (q : ℤ), 2 ≤ q → IsZero (groupCoh (D ⧸ I) q N)) :
    groupCoh D 2 M ≅ groupCoh (D ⧸ I) 1 (subgroupCoh I 1 M) :=
  (hsIso₂ I M 2).symm ≪≫
    @asIso _ _ _ _ ((homologyFunctor AddCommGrpCat.{u} 2).map (hsTriangle I M).mor₂)
      (isIso_H2_lowTruncF_mor₂ _ _ (IsZero.of_iso (hQ _ 2 le_rfl) (hsIso₁ I M 2))
        (IsZero.of_iso (hQ _ 3 (by lia)) (hsIso₁ I M 3))) ≪≫
    hsIso₃ I M hI 2 1 (by lia)

lemma h2EdgeIso_hom (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q M))
    (hQ : ∀ (N : DiscMod (D ⧸ I)) (q : ℤ), 2 ≤ q → IsZero (groupCoh (D ⧸ I) q N)) :
    (h2EdgeIso I M hI hQ).hom = (hsIso₂ I M 2).inv ≫
      (homologyFunctor AddCommGrpCat.{u} 2).map (hsTriangle I M).mor₂ ≫
        (hsIso₃ I M hI 2 1 (by lia)).hom := rfl

end EdgeIso

section FiveTerm

variable (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q M))

/-- Inflation `H¹(Q, M^I) ⟶ H¹(D, M)`. -/
def hsInflation : groupCoh (D ⧸ I) 1 ((invariantsFunctor I).obj M) ⟶ groupCoh D 1 M :=
  (hsIso₁ I M 1).inv ≫ (homologyFunctor AddCommGrpCat.{u} 1).map (hsTriangle I M).mor₁ ≫
    (hsIso₂ I M 1).hom

/-- Restriction `H¹(D, M) ⟶ H¹(I, M)^Q`. -/
def hsRestriction : groupCoh D 1 M ⟶ (invariantsTop (D ⧸ I)).obj (subgroupCoh I 1 M) :=
  (hsIso₂ I M 1).inv ≫ (homologyFunctor AddCommGrpCat.{u} 1).map (hsTriangle I M).mor₂ ≫
    (hsIso₃' I M hI).hom

/-- Transgression `H¹(I, M)^Q ⟶ H²(Q, M^I)`. -/
def hsTransgression :
    (invariantsTop (D ⧸ I)).obj (subgroupCoh I 1 M) ⟶ groupCoh (D ⧸ I) 2 ((invariantsFunctor I).obj M) :=
  (hsIso₃' I M hI).inv ≫ HomologySequence.δ (hsTriangle I M) 1 2 ≫ (hsIso₁ I M 2).hom

include hI in
/-- Inflation is injective in degree one. -/
theorem hsInflation_mono : Mono (hsInflation I M) := by
  have h₀ : IsZero ((homologyFunctor AddCommGrpCat.{u} 0).obj (hsTriangle I M).obj₃) :=
    IsZero.of_iso (groupCoh_isZero_of_neg _ _ (-1) (by lia)) (hsIso₃ I M hI 0 (-1) (by lia))
  have := mono_H1_lowTruncF_mor₁ (derivedInvariants (D ⧸ I)) (hsComplex I M) h₀
  dsimp only [hsInflation]
  infer_instance

lemma hsInflation_comp_restriction : hsInflation I M ≫ hsRestriction I M hI = 0 := by
  simp only [hsInflation, hsRestriction, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, comp_distTriang_mor_zero₁₂ _ (hsTriangle_distinguished I M),
    Functor.map_zero, zero_comp, comp_zero]

lemma hsRestriction_comp_transgression : hsRestriction I M hI ≫ hsTransgression I M hI = 0 := by
  simp only [hsRestriction, hsTransgression, Category.assoc, Iso.hom_inv_id_assoc]
  rw [HomologySequence.comp_δ_assoc _ (hsTriangle_distinguished I M) 1 2, zero_comp, comp_zero]

/-- Exactness at `H¹(D, M)`: `ker(restriction) = im(inflation)`. -/
theorem hsExact_at_H1 :
    (ShortComplex.mk _ _ (hsInflation_comp_restriction I M hI)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (exact_H1_lowTruncF (derivedInvariants (D ⧸ I)) (hsComplex I M))
  refine ShortComplex.isoMk (hsIso₁ I M 1) (hsIso₂ I M 1) (hsIso₃' I M hI) ?_ ?_
  · simp [hsInflation]
  · simp [hsRestriction]

/-- Exactness at `H¹(I, M)^Q`: `ker(transgression) = im(restriction)`. -/
theorem hsExact_at_invariants :
    (ShortComplex.mk _ _ (hsRestriction_comp_transgression I M hI)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (exact_H1_lowTruncF_δ (derivedInvariants (D ⧸ I)) (hsComplex I M))
  refine ShortComplex.isoMk (hsIso₂ I M 1) (hsIso₃' I M hI) (hsIso₁ I M 2) ?_ ?_
  · simp [hsRestriction]
  · simp [hsTransgression]

/-- If `H²(Q, M^I) = 0` (e.g. `cd Q ≤ 1`), restriction `H¹(D, M) → H¹(I, M)^Q` is onto. -/
theorem hsRestriction_epi
    (h2 : IsZero (groupCoh (D ⧸ I) 2 ((invariantsFunctor I).obj M))) :
    Epi (hsRestriction I M hI) :=
  (hsExact_at_invariants I M hI).epi_f (h2.eq_of_tgt _ _)

end FiveTerm

end ZInQ.Contrib.HochschildSerre
