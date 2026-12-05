import ZInQKernel.Contrib.TorsionDensity.Bridges
import ZInQKernel.Contrib.TorsionDensity.Vendor.AnthropicFLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_forall_mem_of_isClosed_of_forall_torsion_mem
import ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_jacobsonSpace_of_locallyOfFiniteType
import ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_exists_over_hom_base_closedPoint_eq_of_isClosed_singleton
import ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq

/-!
# Milne's Theorem 12.5 for false elliptic curves (the row `milneThm125Pts`)

`ZInQ.Contrib.TorsionDensity.milneThm125Pts_proof : Y3Buzzard.MilneThm125Pts`: for a false elliptic curve `A` over
`Spec k`, `k` algebraically closed, a prime `ℓ` invertible in `k`, and monoid endomorphisms `f g` of `A` that agree on
every `ℓ`-power torsion point over `k`, `f = g` (Milne, *Abelian varieties* (1986), Theorem 12.5, on points).

1. The `k`-points on which `f` and `g` agree form a subgroup of `A(k)`, cut out on `k`-points by the closed set
   `agreeSet f g` (the preimage of the diagonal; `Bridges.lean`). It contains the `ℓ`-power torsion, so by the
   vendored density theorem
   `GoodReductionJacobian.AbelianSchemePropertyBundle.forall_mem_of_isClosed_of_forall_torsion_mem` (ℓ-power torsion
   is dense in an abelian variety over an algebraically closed field) it is all of `A(k)`.
2. Every closed point of `A` is a `k`-point and the closed points are dense (`A` is of finite type over a field, hence
   Jacobson), so the coproduct of all `k`-points is dominant. As `A` is reduced and separated over `k`, two morphisms
   over `k` that agree on all `k`-points are equal (`AlgebraicGeometry.ext_of_isDominant_of_isSeparated`).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj

namespace ZInQ.Contrib.TorsionDensity

open Y3Buzzard GoodReductionJacobian RelativeGroupLaw

attribute [local instance] FEC.grp isAbelianVariety

variable {k : Type} [Field k] [IsAlgClosed k] {A : FEC (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] in
/-- The fibres of `A` over `Spec k` have dimension `2`. -/
theorem dim_fibre (s : Spec (CommRingCat.of k)) :
    topologicalKrullDim ↥(A.F.hom.base ⁻¹' {s}) = ((2 : ℕ) : WithBot ℕ∞) := by
  have : SmoothOfRelativeDimension 2 A.F.hom := A.smooth
  refine SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq A.F.hom 2 s ⟨(η[A.F]).left.base s, ?_⟩
  exact congrArg (fun φ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) => φ.base s) (Over.w η[A.F])

variable (f g : A.F ⟶ A.F)

/-- The subgroup `eqLocus f g` is cut out on `k`-points by the closed set `agreeSet f g`. -/
theorem mem_eqLocus_iff (hf : IsMonHom f) (hg : IsMonHom g) (Q : Pts A) :
    Q ∈ eqLocus f g hf hg ↔ (AlgPoints.toPoint Q).1.base (IsLocalRing.closedPoint k) ∈ agreeSet f g := by
  rw [mem_eqLocus, ← comp_eq_iff_mem_agreeSet f g _ ((AlgPoints.toPoint Q).2.trans t₀_eq)]
  constructor
  · intro h
    exact congrArg Over.Hom.left h
  · intro h
    exact Over.OverMorphism.ext h

/-- Milne's Theorem 12.5 on `k`-points: monoid endomorphisms of `A` that agree on the `ℓ`-power torsion agree on
every `k`-point. -/
theorem comp_eq_of_forall_torsion (l : ℕ) (hl : l.Prime) (hl0 : (l : k) ≠ 0) (hf : IsMonHom f) (hg : IsMonHom g)
    (hfg : ∀ (n : ℕ) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.F), x ^ l ^ n = 1 → x ≫ f = x ≫ g)
    (z : Spec (CommRingCat.of k) ⟶ A.F.left) (hz : z ≫ A.F.hom = 𝟙 _) : z ≫ f.left = z ≫ g.left := by
  have : Fact l.Prime := ⟨hl⟩
  have htors : ∀ (t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)), t = 𝟙 _ → ∀ (n : ℕ)
      (x : Over.mk t ⟶ A.F), x ^ l ^ n = 1 → x ≫ f = x ≫ g := by
    intro t ht n x hx
    subst ht
    exact hfg n x hx
  have key := GoodReductionJacobian.AbelianSchemePropertyBundle.forall_mem_of_isClosed_of_forall_torsion_mem k
    A.F.hom (law A) (law_commutative A) (ZInQ.Contrib.CloudB3W16Torsion.abelianSchemePropertyBundle (grpOf A))
    2 dim_fibre l hl0 (agreeSet f g) (isClosed_agreeSet f g) (eqLocus f g hf hg) (mem_eqLocus_iff f g hf hg)
    (fun n Q hQ => by
      rw [mem_eqLocus]
      refine htors t₀ t₀_eq n _ ?_
      rw [← toOverHom_nsmul, hQ, toOverHom_zero])
    (AlgPoints.ofPoint ⟨z, hz.trans t₀_eq.symm⟩)
  exact congrArg Over.Hom.left key

/-- The `k`-points of `A`. -/
abbrev KPt (A : FEC (Spec (CommRingCat.of k))) : Type :=
  {z : Spec (CommRingCat.of k) ⟶ A.F.left // z ≫ A.F.hom = 𝟙 _}

/-- All `k`-points of `A` at once, as a morphism from a coproduct of copies of `Spec k`. -/
def allPoints (A : FEC (Spec (CommRingCat.of k))) :
    ∐ (fun _ : KPt A => Spec (CommRingCat.of k)) ⟶ A.F.left :=
  Sigma.desc fun z => z.1

/-- The `k`-points of `A` are dense: they contain the closed points, which are dense as `A` is Jacobson. -/
theorem isDominant_allPoints : IsDominant (allPoints A) := by
  have : LocallyOfFiniteType A.F.hom := by
    have : IsProper A.F.hom := A.proper
    infer_instance
  have : JacobsonSpace A.F.left := jacobsonSpace_of_locallyOfFiniteType A.F.hom
  have hsub : closedPoints A.F.left ⊆ Set.range (allPoints A).base := by
    intro x hx
    obtain ⟨z, hz⟩ := exists_over_hom_base_closedPoint_eq_of_isClosed_singleton k A.F.hom x hx
    have hz1 : z.left ≫ A.F.hom = 𝟙 _ := Over.w z
    refine ⟨(Sigma.ι (fun _ : KPt A => Spec (CommRingCat.of k)) ⟨z.left, hz1⟩).base
      (IsLocalRing.closedPoint k), ?_⟩
    refine Eq.trans ?_ hz
    exact congrArg (fun φ : Spec (CommRingCat.of k) ⟶ A.F.left => φ.base (IsLocalRing.closedPoint k))
      (Sigma.ι_comp_desc (fun z : KPt A => z.1) ⟨z.left, hz1⟩)
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset ?_)⟩
  rw [← closure_closedPoints]
  exact closure_mono hsub

/-- Two monoid endomorphisms of `A` that agree on the `ℓ`-power torsion are equal. -/
theorem eq_of_forall_torsion (l : ℕ) (hl : l.Prime) (hl0 : (l : k) ≠ 0) (hf : IsMonHom f) (hg : IsMonHom g)
    (hfg : ∀ (n : ℕ) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.F), x ^ l ^ n = 1 → x ≫ f = x ≫ g) :
    f = g := by
  have := isIntegral_left A
  have : IsSeparated A.F.hom := by
    have : IsProper A.F.hom := A.proper
    infer_instance
  have := isDominant_allPoints (A := A)
  apply Over.OverMorphism.ext
  refine ext_of_isDominant_of_isSeparated A.F.hom (by rw [Over.w f, Over.w g]) (allPoints A) ?_
  apply Sigma.hom_ext
  intro z
  rw [allPoints, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
  exact comp_eq_of_forall_torsion f g l hl hl0 hf hg hfg z.1 z.2

/-- Milne, *Abelian varieties* (1986), Theorem 12.5, on points, for false elliptic curves over an algebraically
closed field. -/
theorem milneThm125Pts_proof : Y3Buzzard.MilneThm125Pts := by
  intro k _ _ A l hl hl0 f g hf hg hfg
  exact eq_of_forall_torsion f g l hl hl0 hf hg hfg

end ZInQ.Contrib.TorsionDensity

end
