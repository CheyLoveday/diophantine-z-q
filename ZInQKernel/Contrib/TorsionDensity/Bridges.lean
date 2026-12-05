import ZInQKernel.Contrib.TorsionDensity.Vendor.AnthropicFLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawAlgPointsV2
import ZInQKernel.Contrib.CloudB3W16Torsion.RelativeBridges
import ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_isIntegral_of_smooth_of_geometricallyConnected
import ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_geometricallyIntegral_of_isAlgClosed
import ZInQKernel.Contrib.OneProof.SerreRigidityZ30.Leaves

/-!
# Bridges for Milne's Theorem 12.5 (`Y3Buzzard.MilneThm125Pts`)

A false elliptic curve `A` over `Spec k`, `k` algebraically closed, is an abelian variety in the sense of
`PkgI2.IsAbelianVariety` (as in Milne's Remark 8.4 for its geometric fibres), so it carries the relative group law
`ZInQ.Contrib.CloudB3W16Torsion.relativeLaw`. This file identifies the `k`-points of that law, the vendored
`GoodReductionJacobian.RelativeGroupLaw.AlgPoints` (an additive group), with the points `Over.mk t ⟶ A.F` of the group
object `A.F` (a multiplicative group), and shows that the points on which two monoid endomorphisms `f g` of `A.F` agree
form an additive subgroup, cut out on `k`-points by a closed subset of `A`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj

namespace ZInQ.Contrib.TorsionDensity

open Y3Buzzard GoodReductionJacobian RelativeGroupLaw

attribute [local instance] FEC.grp

variable {k : Type} [Field k] [IsAlgClosed k] (A : FEC (Spec (CommRingCat.of k)))

/-- `A` as a group object over `Spec k`. -/
abbrev grpOf : Grp (Over (Spec (CommRingCat.of k))) := Grp.mk A.F

/-- `A` is integral: smooth, geometrically connected, with the unit section, over an algebraically closed field. -/
theorem isIntegral_left : IsIntegral A.F.left := by
  have : SmoothOfRelativeDimension 2 A.F.hom := A.smooth
  have hsm : Smooth A.F.hom := SmoothOfRelativeDimension.smooth 2 _
  have : GeometricallyConnected A.F.hom := A.geomConn
  exact AlgebraicGeometry.isIntegral_of_smooth_of_geometricallyConnected k A.F.hom hsm inferInstance
    (η[A.F]).left (Over.w η[A.F])

/-- `A` is an abelian variety over `k`: proper, smooth and geometrically integral. -/
theorem isAbelianVariety : PkgI2.IsAbelianVariety (grpOf A) := by
  have : SmoothOfRelativeDimension 2 A.F.hom := A.smooth
  have hsm : Smooth A.F.hom := SmoothOfRelativeDimension.smooth 2 _
  have := isIntegral_left A
  exact ⟨A.proper, hsm, AlgebraicGeometry.geometricallyIntegral_of_isAlgClosed A.F.hom⟩

attribute [local instance] isAbelianVariety

/-- The relative group law of `A`. -/
abbrev law : RelativeGroupLaw k A.F.hom := ZInQ.Contrib.CloudB3W16Torsion.relativeLaw (grpOf A)

theorem law_commutative : (law A).IsCommutative :=
  ZInQ.Contrib.CloudB3W16Torsion.relativeLaw_commutative (grpOf A)

/-- The structure map of the `k`-points of the vendored point group. -/
abbrev t₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k))

omit [IsAlgClosed k] in
theorem t₀_eq : (t₀ : Spec (CommRingCat.of k) ⟶ _) = 𝟙 _ := by
  rw [t₀, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- The `k`-points of the relative group law of `A`, an additive group. -/
abbrev Pts : Type := (law A).AlgPoints (law_commutative A) k

/-- A `k`-point as a point `Over.mk t₀ ⟶ A.F` of the group object. -/
def toOverHom (Q : Pts A) : Over.mk (t₀ (k := k)) ⟶ A.F :=
  (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (grpOf A) t₀).symm (AlgPoints.toPoint Q)

theorem toOverHom_add (Q₁ Q₂ : Pts A) : toOverHom A (Q₁ + Q₂) = toOverHom A Q₁ * toOverHom A Q₂ := by
  unfold toOverHom
  rw [AlgPoints.toPoint_add]
  exact (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (grpOf A) t₀).symm_apply_apply _

theorem toOverHom_zero : toOverHom A 0 = 1 := by
  unfold toOverHom
  rw [AlgPoints.toPoint_zero]
  exact (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (grpOf A) t₀).symm_apply_apply _

theorem toOverHom_neg (Q : Pts A) : toOverHom A (-Q) = (toOverHom A Q)⁻¹ := by
  unfold toOverHom
  rw [AlgPoints.toPoint_neg]
  exact (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (grpOf A) t₀).symm_apply_apply _

theorem toOverHom_nsmul (n : ℕ) (Q : Pts A) : toOverHom A (n • Q) = toOverHom A Q ^ n := by
  induction n with
  | zero => rw [zero_nsmul, pow_zero, toOverHom_zero]
  | succ n ih => rw [succ_nsmul, pow_succ, toOverHom_add, ih]

theorem toOverHom_injective : Function.Injective (toOverHom A) :=
  (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (grpOf A) t₀).symm.injective.comp AlgPoints.toPoint_injective

theorem toOverHom_left (Q : Pts A) : (toOverHom A Q).left = (AlgPoints.toPoint Q).1 := rfl

variable {A} (f g : A.F ⟶ A.F)

/-- The `k`-points on which `f` and `g` agree; an additive subgroup when `f` and `g` are monoid morphisms. -/
def eqLocus (hf : IsMonHom f) (hg : IsMonHom g) : AddSubgroup (Pts A) where
  carrier := {Q | toOverHom A Q ≫ f = toOverHom A Q ≫ g}
  add_mem' {a b} ha hb := by
    change toOverHom A (a + b) ≫ f = toOverHom A (a + b) ≫ g
    rw [toOverHom_add, ← IsMonHom.monoidHom_apply f, ← IsMonHom.monoidHom_apply g, map_mul, map_mul,
      IsMonHom.monoidHom_apply, IsMonHom.monoidHom_apply, IsMonHom.monoidHom_apply, IsMonHom.monoidHom_apply,
      ha, hb]
  zero_mem' := by
    change toOverHom A 0 ≫ f = toOverHom A 0 ≫ g
    rw [toOverHom_zero, ← IsMonHom.monoidHom_apply f, ← IsMonHom.monoidHom_apply g, map_one, map_one]
  neg_mem' {a} ha := by
    change toOverHom A (-a) ≫ f = toOverHom A (-a) ≫ g
    rw [toOverHom_neg, ← IsMonHom.monoidHom_apply f, ← IsMonHom.monoidHom_apply g, map_inv, map_inv,
      IsMonHom.monoidHom_apply, IsMonHom.monoidHom_apply]
    exact congrArg (·⁻¹) ha

theorem mem_eqLocus (hf : IsMonHom f) (hg : IsMonHom g) (Q : Pts A) :
    Q ∈ eqLocus f g hf hg ↔ toOverHom A Q ≫ f = toOverHom A Q ≫ g := Iff.rfl

/-- The map `A ⟶ A ×_k A` given by `f` and `g`. -/
abbrev pairMap : A.F.left ⟶ pullback A.F.hom A.F.hom :=
  pullback.lift f.left g.left (by rw [Over.w f, Over.w g])

/-- The closed subset of `A` on which `f` and `g` agree: the preimage of the diagonal. -/
abbrev agreeSet : Set A.F.left := (pairMap f g) ⁻¹' Set.range (pullback.diagonal A.F.hom)

omit [IsAlgClosed k] in
theorem isClosed_agreeSet : IsClosed (agreeSet f g) := by
  have : IsProper A.F.hom := A.proper
  exact ((pullback.diagonal A.F.hom).isClosedEmbedding.isClosed_range).preimage (pairMap f g).continuous

/-- On a `k`-point `x`, `f` and `g` agree exactly when `x` lies in `agreeSet f g`. -/
theorem comp_eq_iff_mem_agreeSet (x : Spec (CommRingCat.of k) ⟶ A.F.left) (hx : x ≫ A.F.hom = 𝟙 _) :
    x ≫ f.left = x ≫ g.left ↔ x.base (IsLocalRing.closedPoint k) ∈ agreeSet f g := by
  have hw : f.left ≫ A.F.hom = g.left ≫ A.F.hom := by rw [Over.w f, Over.w g]
  constructor
  · intro h
    refine ⟨(x ≫ f.left).base (IsLocalRing.closedPoint k), ?_⟩
    have e : x ≫ f.left ≫ pullback.diagonal A.F.hom = x ≫ pairMap f g := by
      apply pullback.hom_ext
      · simp
      · simp [h]
    exact congrArg (fun φ : Spec (CommRingCat.of k) ⟶ pullback A.F.hom A.F.hom =>
      φ.base (IsLocalRing.closedPoint k)) e
  · rintro ⟨a, ha⟩
    have hfst : (pullback.fst A.F.hom A.F.hom).base ((pullback.diagonal A.F.hom).base a) = a :=
      congrArg (fun φ : A.F.left ⟶ A.F.left => φ.base a) (pullback.diagonal_fst A.F.hom)
    have hsnd : (pullback.snd A.F.hom A.F.hom).base ((pullback.diagonal A.F.hom).base a) = a :=
      congrArg (fun φ : A.F.left ⟶ A.F.left => φ.base a) (pullback.diagonal_snd A.F.hom)
    have h1 : (x ≫ f.left).base (IsLocalRing.closedPoint k) = a := by
      have e1 := congrArg (fun φ : A.F.left ⟶ A.F.left => (x ≫ φ).base (IsLocalRing.closedPoint k))
        (pullback.lift_fst f.left g.left hw)
      refine e1.symm.trans ?_
      refine Eq.trans ?_ hfst
      exact congrArg (pullback.fst A.F.hom A.F.hom).base ha.symm
    have h2 : (x ≫ g.left).base (IsLocalRing.closedPoint k) = a := by
      have e2 := congrArg (fun φ : A.F.left ⟶ A.F.left => (x ≫ φ).base (IsLocalRing.closedPoint k))
        (pullback.lift_snd f.left g.left hw)
      refine e2.symm.trans ?_
      refine Eq.trans ?_ hsnd
      exact congrArg (pullback.snd A.F.hom A.F.hom).base ha.symm
    have : LocallyOfFiniteType A.F.hom := by
      have : IsProper A.F.hom := A.proper
      infer_instance
    exact ext_of_apply_closedPoint_eq A.F.hom (by rw [Category.assoc, Over.w f, hx])
      (by rw [Category.assoc, Over.w g, hx]) (h1.trans h2.symm)

end ZInQ.Contrib.TorsionDensity

end
