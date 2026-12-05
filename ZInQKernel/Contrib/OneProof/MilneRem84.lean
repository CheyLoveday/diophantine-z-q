import ZInQKernel.Contrib.OneProof.BuzzardFrameRepTorsor5.Defs
import ZInQKernel.Contrib.OneProof.Y3FullThreeRepZ30.FECPullback
import ZInQKernel.Contrib.OneProof.MumfordTorsionAlgClosed

/-!
# Milne's Remark 8.4 for false elliptic curves (the row `milneTorsionCount`)

`Y3Buzzard.Rem84.milneRem84_proof : Y3Buzzard.MilneRem84`: Milne, Abelian varieties (1986),
Remark 8.4 with Theorem 8.2 at `g = 2`, on the geometric fibres of a false elliptic curve over a
`Z[1/30]`-scheme. It uses no hypothesis of `ZInQ.OneProof.frozenTarget`.

At a geometric point `s : Spec k ⟶ S`, the base change `A.pullback s` is a false elliptic curve
over `Spec k`. With its group law it is an abelian variety over `k` in the sense of
`PkgI2.IsAbelianVariety`: it is proper and smooth, and it is geometrically integral because it is
smooth, geometrically connected and has a rational point, over an algebraically closed field
(`AlgebraicGeometry.isIntegral_of_smooth_of_geometricallyConnected` and
`AlgebraicGeometry.geometricallyIntegral_of_isAlgClosed`, vendored).
The number of its `n`-torsion points is the vendored theorem
`GoodReductionJacobian.RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero`, read
through the existing bridges `ZInQ.Contrib.CloudB3W16Torsion.relativeLaw`,
`relativeLaw_commutative` and `abelianSchemePropertyBundle`. The `n`-torsion of the fibre over
the identity is the `n`-torsion of `A` over `s` by `Y3Buzzard.fibreMap`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj

namespace Y3Buzzard.Rem84

attribute [local instance] FEC.grp

variable {S : Scheme.{0}} (A : FEC S) {k : Type} [Field k] (s : Spec (CommRingCat.of k) ⟶ S)

/-- The fibre of `A` at `s`, as a group object over `Spec k`. -/
abbrev fibre : Grp (Over (Spec (CommRingCat.of k))) := Grp.mk (A.pullback s).F

variable [IsAlgClosed k]

/-- The fibre is an abelian variety: proper, smooth, and geometrically integral. It is integral
because it is smooth, geometrically connected and has the unit section, and an integral scheme of
finite type over an algebraically closed field is geometrically integral. -/
theorem fibre_isAbelianVariety : PkgI2.IsAbelianVariety (fibre A s) := by
  have : SmoothOfRelativeDimension 2 (A.pullback s).F.hom := (A.pullback s).smooth
  have hsm : Smooth (A.pullback s).F.hom := SmoothOfRelativeDimension.smooth 2 _
  have : GeometricallyConnected (A.pullback s).F.hom := (A.pullback s).geomConn
  have : IsIntegral (A.pullback s).F.left :=
    AlgebraicGeometry.isIntegral_of_smooth_of_geometricallyConnected k (A.pullback s).F.hom hsm
      inferInstance (η[(A.pullback s).F]).left (Over.w η[(A.pullback s).F])
  exact ⟨(A.pullback s).proper, hsm,
    AlgebraicGeometry.geometricallyIntegral_of_isAlgClosed (A.pullback s).F.hom⟩

attribute [local instance] fibre_isAbelianVariety

/-- The `n`-torsion of the fibre over the identity is the `n`-torsion of `A` over `s`. -/
def torsionFibreEquiv (n : ℕ) :
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ (A.pullback s).F // x ^ n = 1} ≃
      {x : Over.mk s ⟶ A.F // x ^ n = 1} :=
  Equiv.subtypeEquiv
    (Equiv.ofBijective (fibreMap (A.pullback_isPullback s) (Category.id_comp s))
      (fibreMap_bijective (A.pullback_isPullback s) (Category.id_comp s)))
    (fun x => by
      simp only [Equiv.ofBijective_apply]
      rw [← fibreMap_pow (A.pullback_isPullback s) (A.pullback_iota_fst s) (Category.id_comp s),
        fibreMap_eq_one_iff (A.pullback_isPullback s) (A.pullback_iota_fst s)
          (Category.id_comp s)])

theorem pointOverEquiv_one :
    ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (fibre A s) (𝟙 _) 1 =
      (ZInQ.Contrib.CloudB3W16Torsion.relativeLaw (fibre A s)).one (𝟙 _) := rfl

theorem pointOverEquiv_pow (n : ℕ)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ (fibre A s).X) :
    ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (fibre A s) (𝟙 _) (x ^ n) =
      (ZInQ.Contrib.CloudB3W16Torsion.relativeLaw (fibre A s)).nsmul (𝟙 _) n
        (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (fibre A s) (𝟙 _) x) := by
  induction n with
  | zero =>
    rw [pow_zero, GoodReductionJacobian.RelativeGroupLaw.nsmul_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, GoodReductionJacobian.RelativeGroupLaw.nsmul_succ, ← ih]
    change _ = ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (fibre A s) (𝟙 _)
      ((ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (fibre A s) (𝟙 _)).symm
          (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (fibre A s) (𝟙 _) (x ^ n)) *
        (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (fibre A s) (𝟙 _)).symm
          (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (fibre A s) (𝟙 _) x))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The `n`-torsion of the fibre over the identity, as torsion points of the relative group law. -/
def torsionRelativeEquiv (n : ℕ) :
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ (A.pullback s).F // x ^ n = 1} ≃
      {x : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (fibre A s).X.hom //
        (ZInQ.Contrib.CloudB3W16Torsion.relativeLaw (fibre A s)).IsTorsionPoint (𝟙 _) n x} :=
  Equiv.subtypeEquiv (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (fibre A s) (𝟙 _))
    fun x => by
      change x ^ n = 1 ↔
        (ZInQ.Contrib.CloudB3W16Torsion.relativeLaw (fibre A s)).nsmul (𝟙 _) n
            (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (fibre A s) (𝟙 _) x) =
          (ZInQ.Contrib.CloudB3W16Torsion.relativeLaw (fibre A s)).one (𝟙 _)
      rw [← pointOverEquiv_pow, ← pointOverEquiv_one,
        (ZInQ.Contrib.CloudB3W16Torsion.pointOverEquiv (fibre A s) (𝟙 _)).injective.eq_iff]

/-- Milne's count at one geometric point. -/
theorem card_torsion_fibre (n : ℕ) (hn : (n : k) ≠ 0) :
    Nat.card {x : Over.mk s ⟶ A.F // x ^ n = 1} = n ^ 4 := by
  have : SmoothOfRelativeDimension 2 (fibre A s).X.hom := (A.pullback s).smooth
  calc Nat.card {x : Over.mk s ⟶ A.F // x ^ n = 1}
      = Nat.card {x : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of k)))
            (fibre A s).X.hom //
          (ZInQ.Contrib.CloudB3W16Torsion.relativeLaw (fibre A s)).IsTorsionPoint (𝟙 _) n x} :=
        Nat.card_congr ((torsionFibreEquiv A s n).symm.trans (torsionRelativeEquiv A s n))
    _ = n ^ (2 * 2) :=
        GoodReductionJacobian.RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero
          k (fibre A s).X.hom (ZInQ.Contrib.CloudB3W16Torsion.relativeLaw (fibre A s))
          (ZInQ.Contrib.CloudB3W16Torsion.relativeLaw_commutative (fibre A s))
          (ZInQ.Contrib.CloudB3W16Torsion.abelianSchemePropertyBundle (fibre A s)) 2 n hn
    _ = n ^ 4 := by norm_num

/-- Milne, Abelian Varieties (1986), Remark 8.4, for the geometric fibres of a false elliptic
curve over a `Z[1/30]`-scheme. -/
theorem milneRem84_proof : MilneRem84 := by
  intro S A k _ _ s n hn
  exact card_torsion_fibre A s n hn

end Y3Buzzard.Rem84

end
