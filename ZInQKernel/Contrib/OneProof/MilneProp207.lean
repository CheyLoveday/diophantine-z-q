import ZInQKernel.Contrib.OneProof.Y3FullThreeRepZ30.TorsionRep
import ZInQKernel.Contrib.OneProof.Y3FullThreeRepZ30.FECPullback
import ZInQKernel.Contrib.MulEtale.Direct.AllBase
import Mathlib.Tactic.Algebraize

/-!
# Milne's Proposition 20.7 for false elliptic curves, at `n = 3` and `n = 5`

`Y3Buzzard.Prop207.milneProp207_three : Y3Buzzard.MilneProp207 3` and
`Y3Buzzard.Prop207.milneProp207_five : Y3Buzzard.MilneProp207 5`, the rows `milneProp207At3` and
`milneProp207At5`: Milne, Abelian varieties (1986), Proposition 20.7 at `g = 2`, for multiplication
by `3` and by `5`. They use no hypothesis of `ZInQ.OneProof.frozenTarget`.

Multiplication by `n` on a false elliptic curve `A` over a `Z[1/30]`-scheme `S` is `A.iota ↑n`.
Over each chart `Spec R` of an affine open cover of `S`, the base change `A.pullback` with its
group law is an abelian scheme in the sense of `PkgI2.IsAbelianScheme`, `n` is a unit in `R`, and
multiplication by `n` is étale by `H101DirectFieldRoute.multiplication_etale`. The base change of
`A.iota ↑n` along the chart is `(A.pullback _).iota ↑n` (a cartesian square), so `A.iota ↑n` is
étale, étaleness being local on the target. It is proper, being a morphism of proper schemes over
`S`, and étale morphisms are locally quasi-finite, so it is finite.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj

namespace Y3Buzzard.Prop207

attribute [local instance] FEC.grp

/-- The base change of the action along `g` is the action on the base change: a cartesian
square. -/
theorem isPullback_iota {S S' : Scheme.{0}} (A : FEC S) (g : S' ⟶ S) (a : LeafQM.O) :
    IsPullback (A.pullbackFst g) ((A.pullback g).iota a) (A.iota a) (A.pullbackFst g) := by
  refine IsPullback.of_bot ?_ (A.pullback_iota_fst g a).symm (A.pullback_isPullback g)
  rw [(A.pullback g).iota_over a, A.iota_over a]
  exact A.pullback_isPullback g

/-- A natural number that is a unit in `Z[1/30]` is a unit in every ring over `Z[1/30]`. -/
theorem isUnit_natCast_of_hom (n : ℕ) (hn : IsUnit ((n : ℕ) : Y3RouteA.Z30)) {R : CommRingCat.{0}}
    (φ : Spec R ⟶ Z30Base) : IsUnit ((n : ℕ) : R) := by
  have h := hn.map (Spec.preimage φ).hom
  simpa using h

/-- Over an affine base, multiplication by a unit is étale. -/
theorem etale_iota_of_affine (n : ℕ) {R : CommRingCat.{0}} (B : FEC (Spec R))
    (hn : IsUnit ((n : ℕ) : R)) : Etale (B.iota ↑n) := by
  have : SmoothOfRelativeDimension 2 B.F.hom := B.smooth
  have hsm : Smooth B.F.hom := SmoothOfRelativeDimension.smooth 2 _
  have : IsProper B.F.hom := B.proper
  have : GeometricallyConnected B.F.hom := B.geomConn
  have hab : PkgI2.IsAbelianScheme (Grp.mk B.F : Grp (Over (Spec (CommRingCat.of R)))) :=
    ⟨B.proper, hsm, B.geomConn⟩
  have h := H101DirectFieldRoute.multiplication_etale R
    (Grp.mk B.F : Grp (Over (Spec (CommRingCat.of R)))) n hn
  rw [show B.iota ↑n = (𝟙 B.F ^ n).left from congrArg Over.Hom.left (iotaHom_natCast B n)]
  exact h

/-- Multiplication by a unit of `Z[1/30]` is étale. -/
theorem etale_iota (n : ℕ) (hn : IsUnit ((n : ℕ) : Y3RouteA.Z30)) (S : Over Z30Base)
    (A : FEC S.left) : Etale (A.iota ↑n) := by
  let 𝒲 := S.left.affineOpenCover
  have : IsZariskiLocalAtTarget @Etale := HasRingHomProperty.instIsZariskiLocalAtTarget @Etale
  refine IsZariskiLocalAtTarget.of_openCover
    (Precoverage.ZeroHypercover.pullback₁ A.F.hom 𝒲.openCover) (fun i => ?_)
  have sq := isPullback_iota A (𝒲.f i) (↑n : LeafQM.O)
  have hB : Etale ((A.pullback (𝒲.f i)).iota ↑n) :=
    etale_iota_of_affine n (A.pullback (𝒲.f i))
      (isUnit_natCast_of_hom n hn (𝒲.f i ≫ S.hom))
  have e : pullback.snd (A.iota ↑n) (A.pullbackFst (𝒲.f i)) =
      sq.isoPullback.inv ≫ (A.pullback (𝒲.f i)).iota ↑n := by
    rw [Iso.eq_inv_comp, sq.isoPullback_hom_snd]
  change Etale (pullback.snd (A.iota ↑n) (A.pullbackFst (𝒲.f i)))
  rw [e]
  have := hB
  infer_instance

/-- Étale morphisms are locally quasi-finite. -/
theorem locallyQuasiFinite_of_etale {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  have h := f.etale_appLE hU hV e
  algebraize [(f.appLE U V e).hom]
  have : Algebra.Etale Γ(Y, U) Γ(X, V) := h
  change Algebra.QuasiFinite Γ(Y, U) Γ(X, V)
  infer_instance

/-- Multiplication by a unit of `Z[1/30]` is finite: it is proper and étale. -/
theorem isFinite_iota (n : ℕ) (hn : IsUnit ((n : ℕ) : Y3RouteA.Z30)) (S : Over Z30Base)
    (A : FEC S.left) : IsFinite (A.iota ↑n) := by
  have : Etale (A.iota ↑n) := etale_iota n hn S A
  have : LocallyQuasiFinite (A.iota ↑n) := locallyQuasiFinite_of_etale _
  have : IsProper A.F.hom := A.proper
  have : IsProper (A.iota ↑n ≫ A.F.hom) := by
    rw [A.iota_over]
    infer_instance
  have : IsProper (A.iota ↑n) := IsProper.of_comp _ A.F.hom
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

theorem milneProp207_of_isUnit (n : ℕ) (hn : IsUnit ((n : ℕ) : Y3RouteA.Z30)) :
    MilneProp207 n :=
  fun S A => ⟨isFinite_iota n hn S A, etale_iota n hn S A⟩

/-- A divisor of `30` is a unit of `Z[1/30]`. -/
theorem isUnit_natCast_Z30 {p : ℕ} (hp : p ∣ 30) : IsUnit ((p : ℕ) : Y3RouteA.Z30) := by
  obtain ⟨q, hq⟩ := hp
  have h30 : IsUnit (algebraMap ℤ Y3RouteA.Z30 30) :=
    IsLocalization.Away.algebraMap_isUnit (30 : ℤ)
  have h : algebraMap ℤ Y3RouteA.Z30 30 = ((p : ℕ) : Y3RouteA.Z30) * ((q : ℕ) : Y3RouteA.Z30) := by
    rw [← Nat.cast_mul, ← hq]
    simp
  rw [h] at h30
  exact isUnit_of_mul_isUnit_left h30

/-- Milne, Abelian Varieties (1986), Prop. 20.7, multiplication by `3`. -/
theorem milneProp207_three : MilneProp207 3 :=
  milneProp207_of_isUnit 3 (isUnit_natCast_Z30 (by norm_num))

/-- Milne, Abelian Varieties (1986), Prop. 20.7, multiplication by `5`. -/
theorem milneProp207_five : MilneProp207 5 :=
  milneProp207_of_isUnit 5 (isUnit_natCast_Z30 (by norm_num))

end Y3Buzzard.Prop207

end
