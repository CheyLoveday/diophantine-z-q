import ZInQKernel.Contrib.OneProof.K16IwasawaGlueSystem
import ZInQKernel.Contrib.OneProof.K16BadPlaceFrobTLevel
import ZInQKernel.Contrib.OneProof.K16PlaceInvLiftTrans

/-! # The L4 place data from a `2`-adic lattice at every deleted odd place

At every deleted odd place `v`, with `D = D_v`, `I = I_v`: a finite free `ℤ₂`-module `T_v` with a
`ℤ₂`-linear `D_v`-action through `ρT v` (with `K16CurveInputs`, giving continuity and rank `2`), and
level reductions `red v k : T_v →+ res A_k` (the coefficient system's `A`-part restricted to `D_v`),
`I_v`-equivariant, surjective with kernel `2ᵏ T_v` (`hr`), compatible with the transitions (`hπr`)
and with the Frobenius lift `Φ_v = k16PlaceFrobLift` (`hred`). Then (L4's T-level route):

* `W_v := invNSub N' T_v ⧸ frobRangeSub N' F T_v` (`katoK16CurveW`), `N' = k16PlaceN'`,
  `F = k16PlaceF`; finite over `ℤ₂` (`katoK16CurveW_finite`);
* `h1 v n := badLevelCohZ2Equiv` (`InvLift` from `k16Place_invLift`, discreteness from
  `k16Tate_isDiscreteAction`, no `2`-torsion from `k16Tate_two_torsion_free`);
* `FrW v := badFrobW` for `FrT = frobTOfAction Φ_v` (`IsTwoAdicDiscrete` from
  `isTwoAdicDiscrete_of_basis`, tame relation `k16Place_htame`, `q = #κ(v)` odd);
* `hFrob := badLevelCohZ2Equiv_hFrob`, `hh1 := badLevelCohZ2Equiv_hh1`;
* `hrank := finrank_badFree_le_two_of_submodule` from `rank`.

`katoK16ConeDataOfCurve` is `katoK16ConeDataOfSystem` with these.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Curve

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {Ω : oddClosedSupport K M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing K v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  {Ω' : oddClosedSupport K M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing K v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict K v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict K v (Ω v)) (FractionRing (katoOddPlaceStrict K v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]
  (T : oddClosedSupport K M → Type) [∀ v, AddCommGroup (T v)] [∀ v, Module ℤ_[2] (T v)]
  [∀ v, Module.Free ℤ_[2] (T v)] [∀ v, Module.Finite ℤ_[2] (T v)]
  [∀ v, DistribMulAction (katoOddPlaceD K v (Ω v) (Ω' v)) (T v)]
  [∀ v, SMulCommClass (katoOddPlaceD K v (Ω v) (Ω' v)) ℤ_[2] (T v)]

/-- `W_v = invNSub N' T_v ⧸ frobRangeSub N' F T_v`. -/
abbrev katoK16CurveW (v : oddClosedSupport K M) : Type :=
  invNSub (k16PlaceN' K v (Ω v) (Ω' v)) (T v) ⧸
    frobRangeSub (k16PlaceN' K v (Ω v) (Ω' v)) (k16PlaceF K v (Ω v) (Ω' v)) (T v)

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)] [∀ v, Module.Free ℤ_[2] (T v)] in
theorem katoK16CurveW_finite (v : oddClosedSupport K M) :
    Module.Finite ℤ_[2] (katoK16CurveW (Ω := Ω) (Ω' := Ω') T v) := by
  have : IsNoetherian ℤ_[2] (T v) := inferInstance
  infer_instance

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)] [∀ v, Module.Free ℤ_[2] (T v)] in
/-- `finrank W̄_v ≤ 2` when `T_v` has rank `2`. -/
theorem katoK16CurveW_rank (v : oddClosedSupport K M)
    (hrk : Module.finrank ℤ_[2] (T v) = 2) :
    letI := katoK16CurveW_finite (Ω := Ω) (Ω' := Ω') T v
    Module.finrank ℤ_[2] (badFree (katoK16CurveW (Ω := Ω) (Ω' := Ω') T v)) ≤ 2 :=
  letI := katoK16CurveW_finite (Ω := Ω) (Ω' := Ω') T v
  finrank_badFree_le_two_of_submodule _ hrk _ (Submodule.mkQ _) (Submodule.mkQ_surjective _)

variable {ΩK : Type} [Field ΩK] [Algebra K ΩK] [IsSepClosed ΩK] [Algebra.IsSeparable K ΩK]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (ΩK ≃ₐ[K] ΩK) →* H) (hπ : Continuous π)
  (A : ℕ → DiscMod H) (τA : ∀ n, A (n + 1) ⟶ A n)
  (red : ∀ v k, T v →+ (katoK16SysN (Ω := Ω) (Ω' := Ω') (M := M) (ΩK := ΩK) π hπ A v k).obj.V)
  (hr : ∀ v k, IsLevelReduction (G := katoOddPlaceI K v (Ω v) (Ω' v)) k (red v k))
  (hπr : ∀ v k t, ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map
      (τA k)).hom.hom.hom (red v (k + 1) t) = red v k t)
  (hred : ∀ v k t, red v k (k16PlaceFrobLift K v (Ω v) (Ω' v) • t) =
    ((katoK16SysN π hπ A v k).obj.ρ (k16PlaceFrobLift K v (Ω v) (Ω' v))).asHom.hom (red v k t))
  (hψN : ∀ v, ∀ m ∈ k16PlaceN' K v (Ω v) (Ω' v),
    conjInv (katoOddPlaceI K v (Ω v) (Ω' v)) (k16PlaceFrobLift K v (Ω v) (Ω' v)) m ∈
      k16PlaceN' K v (Ω v) (Ω' v))

/-- The basis of `T_v`. -/
abbrev katoK16CurveBasis (v : oddClosedSupport K M) :
    Module.Basis (Module.Free.ChooseBasisIndex ℤ_[2] (T v)) ℤ_[2] (T v) :=
  Module.Free.chooseBasis ℤ_[2] (T v)

/-- **`h1 v n`**: `H¹(I_v, res A_n) ≃+ W_v ⧸ 2ⁿ W_v` (`badLevelCohZ2Equiv`, `InvLift` discharged). -/
abbrev katoK16CurveH1 (ρT : ∀ v, katoOddPlaceD K v (Ω v) (Ω' v) →* AddMonoid.End (T v))
    (hcont : ∀ v, IsTwoAdicContinuous (ρT v))
    (hρ : ∀ v (g : katoOddPlaceD K v (Ω v) (Ω' v)) (t : T v), g • t = ρT v g t)
    (v : oddClosedSupport K M) (n : ℕ) :
    (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1 (katoK16SysN π hπ A v n)).obj.V ≃+
      katoK16CurveW (Ω := Ω) (Ω' := Ω') T v ⧸ pw (katoK16CurveW (Ω := Ω) (Ω' := Ω') T v) n :=
  badLevelCohZ2Equiv (katoOddPlaceI K v (Ω v) (Ω' v)) (k16Place_hq K v (Ω v) (Ω' v))
    (katoK16SysN π hπ A v n) (hr v n) (k16Tate_isDiscreteAction _ _)
    (k16Tate_two_torsion_free (katoK16CurveBasis T v))
    (k16Place_invLift K v (Ω v) (Ω' v) (ρT v) (hcont v) (hρ v) (katoK16CurveBasis T v) (hr v n))

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, Module.Finite ℤ_[2] (T v)] [∀ v, SMulCommClass (katoOddPlaceD K v (Ω v) (Ω' v)) ℤ_[2] (T v)]
  [IsTopologicalGroup H] in
include red hr in
/-- `T_v` is `2`-adically discrete for `I_v`. -/
theorem katoK16Curve_twoAdicDiscrete (v : oddClosedSupport K M) :
    IsTwoAdicDiscrete (katoOddPlaceI K v (Ω v) (Ω' v)) (T v) :=
  isTwoAdicDiscrete_of_basis (katoK16CurveBasis T v)
    (fun k => (katoK16SysN π hπ A v k).obj.V) (red v) (hr v) (fun _ => k16Tate_isDiscreteAction _ _)

/-- **`FrW v`** (`badFrobW` for `FrT = frobTOfAction Φ_v`). -/
abbrev katoK16CurveFrW (v : oddClosedSupport K M) :
    katoK16CurveW (Ω := Ω) (Ω' := Ω') T v →ₗ[ℤ_[2]] katoK16CurveW (Ω := Ω) (Ω' := Ω') T v :=
  badFrobW (katoOddPlaceI K v (Ω v) (Ω' v)) (k16Place_hq K v (Ω v) (Ω' v))
    (katoK16Curve_twoAdicDiscrete T π hπ A red hr v) (k16PlaceFrobLift K v (Ω v) (Ω' v)) (hψN v)
    (Nat.card (ResidueField (katoOddPlaceLocalRing K v))) (k16Place_q_odd K v (Ω v) (Ω' v))
    (k16Place_htame K v (Ω v) (Ω' v) _ (k16PlaceFrobLift_mk K v (Ω v) (Ω' v)))
    (frobTOfAction (T := T v) (k16PlaceFrobLift K v (Ω v) (Ω' v)))
    (frobTOfAction_equivariant (katoOddPlaceI K v (Ω v) (Ω' v)) _)

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [IsTopologicalGroup H] in
include hred in
/-- **`hFrob`** for `katoK16CurveH1`, `katoK16CurveFrW`. -/
theorem katoK16Curve_hFrob (ρT : ∀ v, katoOddPlaceD K v (Ω v) (Ω' v) →* AddMonoid.End (T v))
    (hcont : ∀ v, IsTwoAdicContinuous (ρT v))
    (hρ : ∀ v (g : katoOddPlaceD K v (Ω v) (Ω' v)) (t : T v), g • t = ρT v g t)
    (v : oddClosedSupport K M) (n : ℕ)
    (w : (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1 (katoK16SysN π hπ A v n)).obj.V) :
    katoK16CurveH1 T π hπ A red hr ρT hcont hρ v n
        (((subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1 (katoK16SysN π hπ A v n)).obj.ρ
          (k16PlaceFrobLift K v (Ω v) (Ω' v) :
            katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom w) =
      pwEndo (katoK16CurveFrW T π hπ A red hr hψN v).toAddMonoidHom n
        (katoK16CurveH1 T π hπ A red hr ρT hcont hρ v n w) :=
  badLevelCohZ2Equiv_frobW (katoOddPlaceI K v (Ω v) (Ω' v)) (k16Place_hq K v (Ω v) (Ω' v))
    (katoK16SysN π hπ A v n) (hr v n) (k16Tate_isDiscreteAction _ _)
    (k16Tate_two_torsion_free (katoK16CurveBasis T v))
    (k16Place_invLift K v (Ω v) (Ω' v) (ρT v) (hcont v) (hρ v) (katoK16CurveBasis T v) (hr v n))
    (katoK16Curve_twoAdicDiscrete T π hπ A red hr v) (k16PlaceFrobLift K v (Ω v) (Ω' v)) (hψN v)
    (Nat.card (ResidueField (katoOddPlaceLocalRing K v))) (k16Place_q_odd K v (Ω v) (Ω' v))
    (k16Place_htame K v (Ω v) (Ω' v) _ (k16PlaceFrobLift_mk K v (Ω v) (Ω' v)))
    (frobTOfAction (T := T v) (k16PlaceFrobLift K v (Ω v) (Ω' v)))
    (frobTOfAction_equivariant (katoOddPlaceI K v (Ω v) (Ω' v)) _) (hred v n) w

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [IsTopologicalGroup H] in
include hπr in
/-- **`hh1`** for `katoK16CurveH1`. -/
theorem katoK16Curve_hh1 (ρT : ∀ v, katoOddPlaceD K v (Ω v) (Ω' v) →* AddMonoid.End (T v))
    (hcont : ∀ v, IsTwoAdicContinuous (ρT v))
    (hρ : ∀ v (g : katoOddPlaceD K v (Ω v) (Ω' v)) (t : T v), g • t = ρT v g t)
    (v : oddClosedSupport K M) (n : ℕ) (w) :
    katoK16CurveH1 T π hπ A red hr ρT hcont hρ v n
        (((subgroupCohFunctor (katoOddPlaceI K v (Ω v) (Ω' v)) 1).map
          ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map (τA n))).hom.hom.hom w) =
      pwTrans (katoK16CurveW (Ω := Ω) (Ω' := Ω') T v) n
        (katoK16CurveH1 T π hπ A red hr ρT hcont hρ v (n + 1) w) :=
  badLevelCohZ2Equiv_trans (katoOddPlaceI K v (Ω v) (Ω' v)) (k16Place_hq K v (Ω v) (Ω' v))
    ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map (τA n)) (hr v (n + 1)) (hr v n)
    (k16Tate_isDiscreteAction _ _) (k16Tate_isDiscreteAction _ _)
    (k16Tate_two_torsion_free (katoK16CurveBasis T v))
    (k16Place_invLift K v (Ω v) (Ω' v) (ρT v) (hcont v) (hρ v) (katoK16CurveBasis T v) (hr v (n + 1)))
    (k16Place_invLift K v (Ω v) (Ω' v) (ρT v) (hcont v) (hρ v) (katoK16CurveBasis T v) (hr v n))
    (hπr v n) w

variable (Pc : ℕ → DiscMod H) (τPc : ∀ n, Pc (n + 1) ⟶ Pc n)
  (actS : ∀ n, cycLevel n →+* End (show DiscreteModCat H from tensObj (A n) (Pc n)))
  (compat : IsCompatAction cycTransition
    (fun n => (show DiscreteModCat H from tensObj (A n) (Pc n)))
    (fun n => tensMap (τA n) (Pc (n + 1)) ≫ tensMapRight (A n) (τPc n)) actS)
  (tors : ∀ n, (2 ^ n : ℕ) • 𝟙 (show DiscreteModCat H from tensObj (A n) (Pc n)) = 0)
  (hPI : ∀ v n, ∀ i ∈ katoOddPlaceI K v (Ω v) (Ω' v),
    (DiscMod.obj ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).obj (Pc n))).ρ i = 1)

/-- **The K16 cone data from `2`-adic lattices at the deleted odd places**: the L4 place data
`W`, `h1`, `FrW`, `hFrob`, `hh1`, `hrank` of `katoK16ConeDataOfSystem` derived by L4's T-level
route. -/
def katoK16ConeDataOfCurve
    [∀ n, Finite (ObjectProperty.FullSubcategory.obj
      ((katoK16Sys A Pc τA τPc actS compat tors).mod n)).V]
    [∀ v n, Module.Free ℤ (katoK16SysP π hπ Pc hPI v n).obj.V]
    [∀ v n, Module.Finite ℤ (katoK16SysP π hπ Pc hPI v n).obj.V]
    (rG : ∀ n, CycGroup n → (Pc n ⟶ Pc n))
    (hact : ∀ n (g : CycGroup n), (actS n (MonoidAlgebra.single g 1)).asHom =
      tensMapRight (A n) (rG n g))
    (ρT : ∀ v, katoOddPlaceD K v (Ω v) (Ω' v) →* AddMonoid.End (T v))
    (hρ : ∀ v (g : katoOddPlaceD K v (Ω v) (Ω' v)) (t : T v), g • t = ρT v g t)
    {Fr₀ : ∀ v, T v →ₗ[ℤ_[2]] T v} {a : oddClosedSupport K M → ℤ} {qq : oddClosedSupport K M → ℕ}
    {Φc : ∀ v, katoOddPlaceD K v (Ω v) (Ω' v)} {good active : oddClosedSupport K M → Prop}
    {ε : ∀ v, katoOddPlaceD K v (Ω v) (Ω' v) →* ℤˣ}
    (hcurve : ∀ v, K16CurveInputs K v (Ω v) (Ω' v) (ρT v) (Fr₀ v) (a v) (qq v) (Φc v) (good v)
      (active v) (ε v))
    (eP : ∀ v n, (katoK16SysP π hπ Pc hPI v n).obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (hP : ∀ v n (p : (katoK16SysP π hπ Pc hPI v n).obj.V), intToLevel n (eP v n
        (((katoK16SysP π hπ Pc hPI v n).obj.ρ (k16PlaceFrobLift K v (Ω v) (Ω' v) :
          katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom p)) =
      seqRingLimProj cycTransition n (((cycFrobUnit (katoK16PlaceQ K v)
          (katoK16PlaceQ_odd K v (Ω v) (Ω' v)))⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP v n p))
    (hcP : ∀ v n p, eP v n ((descendDiscMap (katoOddPlaceI K v (Ω v) (Ω' v)) (hPI v (n + 1))
        (hPI v n) ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map
          (τPc n))).hom.hom.hom p) = intGroupReduction n (eP v (n + 1) p))
    (hrmul : ∀ v n g p, eP v n ((descendDiscMap (katoOddPlaceI K v (Ω v) (Ω' v)) (hPI v n)
        (hPI v n) ((coeffLocRes (coeffEmbedding v (Ω v) (Ω' v) ΩK) π hπ).map
          (rG n g))).hom.hom.hom p) = eP v n p * MonoidAlgebra.single g 1)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R)) :
    K16ConeData R :=
  haveI := fun v => katoK16CurveW_finite (Ω := Ω) (Ω' := Ω') T v
  katoK16ConeDataOfSystem π hπ A Pc τA τPc actS compat tors hPI rG hact
    (fun v => katoK16CurveW (Ω := Ω) (Ω' := Ω') T v)
    (katoK16CurveH1 T π hπ A red hr ρT (fun v => (hcurve v).cont) hρ) eP
    (katoK16CurveFrW T π hπ A red hr hψN)
    (katoK16Curve_hFrob T π hπ A red hr hred hψN ρT (fun v => (hcurve v).cont) hρ)
    hP
    (katoK16Curve_hh1 T π hπ A τA red hr hπr ρT (fun v => (hcurve v).cont) hρ)
    hcP hrmul
    (fun v => katoK16CurveW_rank (Ω := Ω) (Ω' := Ω') T v (hcurve v).rank) R hR h2

end Curve

end ZInQ.Manuscript.RC.KatoSupport
