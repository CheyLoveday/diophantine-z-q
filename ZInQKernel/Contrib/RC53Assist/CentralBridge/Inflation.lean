import ZInQKernel.Contrib.RC53Assist.CentralBridge.CoefficientQuotient
import ZInQKernel.Contrib.RC53Assist.CentralUniversal.GenuineObjects

/-!
# Inflation from `G_{K,S}` to `G_K` for `K = ℚ(√k)`

Let `K = ℚ(√k) ⊆ ℚˢ`, let `S` be a set of finite places of `K` and let `K_S ⊆ K̄` be the maximal
extension of `K` unramified outside `S`, with Galois group `G_{K,S}`. The group
`G_K = galK (sqrtK k) ≤ G_ℚ`, the subgroup fixing `K`, maps onto `G_{K,S}`: identify an algebraic
closure of `K` with `ℚˢ` over `K` and restrict to `K_S`. For `W = E_K` with full two-power torsion
over `K_S`, the points of `E(K_S)[2^∞]` are carried along the embedding `K_S → ℚˢ` onto
`E(ℚˢ)[2^∞]`, equivariantly. Together these give the inflation map of continuous cochains
`C^•(G_{K,S}, E(K_S)[2^∞]) → C^•(G_K, E(ℚˢ)[2^∞])`.

## Main definitions

* `algClosureEquiv k`: an isomorphism `K̄ ≃ ℚˢ` over `K`.
* `galKEquiv k`: the isomorphism of topological groups `galK (sqrtK k) ≃ₜ* G_K`, with `G_K`
  taken at an algebraic closure of `K`.
* `inflGroupHom k S`: the continuous surjection `galK (sqrtK k) → G_{K,S}`.
* `ksEmb k S`: the embedding `K_S → ℚˢ` over `K`, through `algClosureEquiv k`.
* `inflCoeff k S ℓ hFull`: the isomorphism `E(K_S)[2^∞] ≃ E(ℚˢ)[2^∞]` along `ksEmb k S`.
* `inflCochains`, `inflHom`: the inflation map of continuous cochains, `c ↦ inflCoeff ∘ c ∘ φⁿ`
  for `φ = inflGroupHom k S`, and its extension by zero to `ℤ`-indexed complexes.

## Main results

* `ksEmb_galS`, `inflCoeff_smul`: equivariance of the embedding and of the coefficient map.
* `inflGroupHom_surjective`, `inflHom_apply`.
* `mem_contB1_of_inflHom`: a `1`-cochain of `G_{K,S}` whose inflation is a coboundary is a
  coboundary.
* `mem_invariantsSub_iff_inflCoeff_mem`: invariants correspond under `inflCoeff`.
* `smul_eq_self_of_inflGroupHom_eq_one`: the kernel of `inflGroupHom k S` acts trivially on
  `E(ℚˢ)[2^∞]`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open NumberField IsDedekindDomain WeierstrassCurve TauCeti
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.RC53Assist.Finiteness ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC53Assist.QuadraticDescent

/-! ### Generic facts -/

/-- Equal subgroups of a topological group are isomorphic as topological groups. -/
private def subgroupCongrCont {G : Type*} [Group G] [TopologicalSpace G] {H H' : Subgroup G}
    (h : H = H') : H ≃ₜ* H' where
  toMulEquiv := MulEquiv.subgroupCongr h
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- For a perfect field the separable closure is all of the algebraic closure. -/
private def sepTopEquiv (F : Type) [Field F] [PerfectField F] :
    SeparableClosure F ≃ₐ[F] AlgebraicClosure F :=
  (IntermediateField.equivOfEq ((separableClosure.eq_top_iff F _).2 inferInstance)).trans
    IntermediateField.topEquiv

/-- The identification `Lˢ ≃ Fˢ` extending `σ : L → Fˢ`, as an `L`-algebra isomorphism. -/
private def sepAlgEquiv (F L : Type) [Field F] [Field L] [Algebra F L]
    [Algebra L (SeparableClosure F)] (σ : L →ₐ[F] SeparableClosure F)
    (hσ : ∀ x, σ x = algebraMap L (SeparableClosure F) x) :
    SeparableClosure L ≃ₐ[L] SeparableClosure F :=
  AlgEquiv.ofRingEquiv (f := separableClosureRingEquiv F L σ) fun x =>
    (separableClosureRingEquiv_algebraMap F L σ x).trans (hσ x)

/-- An algebraic closure of a perfect field `L` embedded in `Fˢ` by `σ` is `Fˢ`, over `L`. -/
private def algClosureEquivOf (F L : Type) [Field F] [Field L] [Algebra F L] [PerfectField L]
    [Algebra L (SeparableClosure F)] (σ : L →ₐ[F] SeparableClosure F)
    (hσ : ∀ x, σ x = algebraMap L (SeparableClosure F) x) :
    AlgebraicClosure L ≃ₐ[L] SeparableClosure F :=
  (sepTopEquiv L).symm.trans (sepAlgEquiv F L σ hσ)

private theorem algClosureEquivOf_coe (F L : Type) [Field F] [Field L] [Algebra F L]
    [PerfectField L] [Algebra L (SeparableClosure F)] (σ : L →ₐ[F] SeparableClosure F)
    (hσ : ∀ x, σ x = algebraMap L (SeparableClosure F) x) (y : SeparableClosure L) :
    algClosureEquivOf F L σ hσ (y : AlgebraicClosure L) = separableClosureRingEquiv F L σ y := by
  change sepAlgEquiv F L σ hσ ((sepTopEquiv L).symm (sepTopEquiv L y)) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

/-- `algClosureEquivOf` carries the action of `G_L` on `L̄` to its action on `Lˢ`, transported
to `Fˢ`. -/
private theorem algClosureEquivOf_galois (F L : Type) [Field F] [Field L] [Algebra F L]
    [PerfectField L] [Algebra L (SeparableClosure F)] (σ : L →ₐ[F] SeparableClosure F)
    (hσ : ∀ x, σ x = algebraMap L (SeparableClosure F) x) (g : Field.absoluteGaloisGroup L)
    (x : AlgebraicClosure L) :
    algClosureEquivOf F L σ hσ (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g x) =
      separableClosureRingEquiv F L σ
        (absoluteGaloisGroupRestrictEquiv L g ((sepTopEquiv L).symm x)) := by
  obtain ⟨y, rfl⟩ := (sepTopEquiv L).surjective x
  rw [AlgEquiv.symm_apply_apply, ← algClosureEquivOf_coe F L σ hσ]
  congr 1
  exact (coe_absoluteGaloisGroupRestrictEquiv_apply L g y).symm

/-- Restriction `Gal(K̄/K) → G_{K,S}` is surjective. -/
theorem resAbs_surjective (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective (resAbs K S) :=
  AlgEquiv.restrictNormalHom_surjective _

/-- The restriction of `g ∈ G_K` to `K_S` acts as `g` does. -/
theorem inclS_galS_resAbsCont (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (g : Field.absoluteGaloisGroup K) (x : KS K S) :
    inclS K S (galS K S (resAbsCont K S g) x) =
      DFunLike.coe (F := Gal(AlgebraicClosure K/K)) g (inclS K S x) :=
  AlgEquiv.restrictNormal_commutes g _ x

/-- Two affine points with equal coordinates are equal. -/
private theorem some_eq_some {F : Type} [Field F] [DecidableEq F] {W' : WeierstrassCurve.Affine F}
    {x y x' y' : F} (h : W'.Nonsingular x y) (h' : W'.Nonsingular x' y') (hx : x = x')
    (hy : y = y') : (Affine.Point.some x y h : W'.Point) = Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

/-! ### The groups -/

section Groups

variable (k : ℤ)

/-- **An algebraic closure of `K = ℚ(√k)` is `ℚˢ`**, over `K`: the separable closure of `K` (all of
`K̄`, as `K` is perfect) identified with `ℚˢ` along the inclusion `K ⊆ ℚˢ`. -/
def algClosureEquiv : AlgebraicClosure (QuadraticField k) ≃ₐ[QuadraticField k] SeparableClosure ℚ :=
  algClosureEquivOf ℚ (QuadraticField k) (IntermediateField.adjoin ℚ {sqrtK k}).val fun _ => rfl

theorem galK_eq_fixingSubgroup_fieldRange :
    galK (sqrtK k) = (IntermediateField.adjoin ℚ {sqrtK k}).val.fieldRange.fixingSubgroup := by
  rw [IntermediateField.fieldRange_val]
  exact quadraticField_fixingSubgroup k

/-- **`G_K` as the subgroup of `G_ℚ` fixing `K`**: `galK (sqrtK k) ≃ₜ* G_K`, with `G_K` taken at an
algebraic closure of `K`. -/
def galKEquiv : galK (sqrtK k) ≃ₜ* Field.absoluteGaloisGroup (QuadraticField k) :=
  (subgroupCongrCont (galK_eq_fixingSubgroup_fieldRange k)).trans
    ((absoluteGaloisGroupEquivFixingSubgroup ℚ (QuadraticField k)
      (IntermediateField.adjoin ℚ {sqrtK k}).val).symm.trans
      (absoluteGaloisGroupRestrictEquiv (QuadraticField k)).symm)

theorem galKEquiv_apply (σ : galK (sqrtK k)) (y : SeparableClosure (QuadraticField k)) :
    absoluteGaloisGroupRestrictEquiv (QuadraticField k) (galKEquiv k σ) y =
      (separableClosureRingEquiv ℚ (QuadraticField k)
        (IntermediateField.adjoin ℚ {sqrtK k}).val).symm ((σ : AbsoluteGaloisGroup ℚ)
          (separableClosureRingEquiv ℚ (QuadraticField k)
            (IntermediateField.adjoin ℚ {sqrtK k}).val y)) := by
  have h : absoluteGaloisGroupRestrictEquiv (QuadraticField k) (galKEquiv k σ) =
      (absoluteGaloisGroupEquivFixingSubgroup ℚ (QuadraticField k)
        (IntermediateField.adjoin ℚ {sqrtK k}).val).symm
        (subgroupCongrCont (galK_eq_fixingSubgroup_fieldRange k) σ) :=
    ContinuousMulEquiv.apply_symm_apply _ _
  rw [h, absoluteGaloisGroupEquivFixingSubgroup_symm_apply]
  rfl

/-- **`algClosureEquiv` intertwines `galKEquiv`**: the image of `σ` in `G_K` acts on `K̄` as `σ`
acts on `ℚˢ`. -/
theorem algClosureEquiv_galKEquiv (σ : galK (sqrtK k)) (x : AlgebraicClosure (QuadraticField k)) :
    algClosureEquiv k (DFunLike.coe (F := Gal(AlgebraicClosure (QuadraticField k)/QuadraticField k))
      (galKEquiv k σ) x) = (σ : AbsoluteGaloisGroup ℚ) (algClosureEquiv k x) := by
  refine (algClosureEquivOf_galois ℚ (QuadraticField k) _ _ (galKEquiv k σ) x).trans ?_
  rw [galKEquiv_apply, RingEquiv.apply_symm_apply]
  rfl

variable (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k))))

/-- The `K`-algebra structure of `K_S`, named directly. -/
local instance inflAlgKS : Algebra (QuadraticField k) (KS (QuadraticField k) S) :=
  (unramifiedOutside _ S).algebra'

local instance inflSMulKS : SMul (QuadraticField k) (KS (QuadraticField k) S) := Algebra.toSMul

local instance inflModuleKS : Module (QuadraticField k) (KS (QuadraticField k) S) :=
  Algebra.toModule

local instance inflTowerKS :
    IsScalarTower (QuadraticField k) (QuadraticField k) (KS (QuadraticField k) S) :=
  IntermediateField.isScalarTower _

/-- **The map `G_K → G_{K,S}`**: `galKEquiv` followed by restriction to `K_S`. -/
def inflGroupHom : galK (sqrtK k) →ₜ* GKS (QuadraticField k) S where
  toMonoidHom := (resAbsCont _ S).toMonoidHom.comp (galKEquiv k).toMulEquiv.toMonoidHom
  continuous_toFun := (resAbsCont _ S).continuous.comp (galKEquiv k).continuous

theorem inflGroupHom_surjective : Function.Surjective (inflGroupHom k S) :=
  (resAbs_surjective _ S).comp (galKEquiv k).surjective

/-- **The embedding `K_S → ℚˢ`** over `K`: the inclusion into `K̄` followed by `algClosureEquiv`. -/
def ksEmb : KS (QuadraticField k) S →ₐ[QuadraticField k] SeparableClosure ℚ :=
  (algClosureEquiv k).toAlgHom.comp (inclS _ S)

/-- **`ksEmb` is equivariant**: `σ` acts on the image of `x ∈ K_S` as its image in `G_{K,S}` acts
on `x`. -/
theorem ksEmb_galS (σ : galK (sqrtK k)) (x : KS (QuadraticField k) S) :
    ksEmb k S (galS _ S (inflGroupHom k S σ) x) = (σ : AbsoluteGaloisGroup ℚ) (ksEmb k S x) := by
  change algClosureEquiv k (inclS _ S (galS _ S (resAbsCont _ S (galKEquiv k σ)) x)) = _
  rw [inclS_galS_resAbsCont]
  exact algClosureEquiv_galKEquiv k σ _

variable (ℓ : ℕ)

/-- Equality in `ℚ̄` is decided classically, as for the points of `E(ℚˢ)`. -/
local instance (priority := high) inflDecEqAlgQ : DecidableEq (AlgebraicClosure ℚ) :=
  fun a b => Classical.propDecidable (a = b)

open scoped Classical in
/-- The point map along `ksEmb k S`, for the curve `W = E_K` over `K`. -/
def ksPtMap : Pt (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)) →+
    (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (SeparableClosure ℚ)).toAffine.Point :=
  Affine.Point.map (W' := ((Ecurve ℓ).baseChange (QuadraticField k)).toAffine) (ksEmb k S)

open scoped Classical in
theorem ksPtMap_injective : Function.Injective (ksPtMap k S ℓ) :=
  Affine.Point.map_injective (W' := ((Ecurve ℓ).baseChange (QuadraticField k)).toAffine) (ksEmb k S)

open scoped Classical in
/-- **Points of `W = E_K` over `K_S`, sent to `E(ℚˢ)`** along `ksEmb k S` (the curve
`(E_K)_{ℚˢ}` is `E_{ℚˢ}`). -/
def inflPt : Pt (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)) →+
    (Ecurve ℓ).PointCoeff :=
  ((Ecurve ℓ).pointCoeffEquiv : ((Ecurve ℓ).baseChange (SeparableClosure ℚ)).toAffine.Point →+
    (Ecurve ℓ).PointCoeff).comp (ksPtMap k S ℓ)

open scoped Classical in
theorem inflPt_apply (P : Pt (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) :
    inflPt k S ℓ P = (Ecurve ℓ).pointCoeffEquiv (ksPtMap k S ℓ P) :=
  rfl

open scoped Classical in
/-- **`inflPt` is equivariant.** -/
theorem inflPt_galS (σ : galK (sqrtK k))
    (P : Pt (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) :
    inflPt k S ℓ (Affine.Point.map (galS _ S (inflGroupHom k S σ)).toAlgHom P) =
      (σ : AbsoluteGaloisGroup ℚ) • inflPt k S ℓ P := by
  rw [inflPt_apply, inflPt_apply]
  refine (congrArg (Ecurve ℓ).pointCoeffEquiv ?_).trans
    (WeierstrassCurve.smul_pointCoeffEquiv (Ecurve ℓ) (σ : AbsoluteGaloisGroup ℚ)
      (ksPtMap k S ℓ P)).symm
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exact some_eq_some _ _ (ksEmb_galS k S σ x) (ksEmb_galS k S σ y)

open scoped Classical in
theorem inflPt_mem
    (P : twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) :
    inflPt k S ℓ P ∈ AddCommGroup.primaryComponent (Ecurve ℓ).PointCoeff 2 := by
  obtain ⟨n, hn⟩ := P.2
  exact AddCommGroup.mem_primaryComponent.mpr ⟨n, by rw [← map_nsmul, hn, map_zero]⟩

/-- `E(K_S)[2^∞] → E(ℚˢ)[2^∞]` along `ksEmb k S`. -/
def inflCoeffHom : twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)) →+
    TwoPowerCoeff (Ecurve ℓ) :=
  ((inflPt k S ℓ).comp (twoPowTorsion _ S _).subtype).codRestrict _ (inflPt_mem k S ℓ)

theorem inflCoeffHom_injective : Function.Injective (inflCoeffHom k S ℓ) := by
  classical
  intro P Q h
  exact Subtype.ext (ksPtMap_injective k S ℓ
    ((Ecurve ℓ).pointCoeffEquiv.injective (congrArg Subtype.val h)))

open scoped Classical in
/-- **Counting at level `2^n`**: with full `2^n`-torsion over `K_S`, every point of `E(ℚˢ)[2^n]`
comes from `E(K_S)[2^n]`; both have `4^n` points. -/
theorem exists_map_ksEmb_eq [((Ecurve ℓ).baseChange (QuadraticField k)).IsElliptic]
    (hFull : ∀ n : ℕ,
      FullTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)) (2 ^ n))
    (n : ℕ) (Q : ((Ecurve ℓ).baseChange (SeparableClosure ℚ)).toAffine.Point)
    (hQ : (2 ^ n : ℕ) • Q = 0) :
    ∃ P : Pt (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)),
      (2 ^ n : ℕ) • P = 0 ∧ ksPtMap k S ℓ P = Q := by
  have : ((Ecurve ℓ).baseChange (SeparableClosure ℚ)).IsElliptic :=
    inferInstanceAs
      (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (SeparableClosure ℚ)).IsElliptic
  have hcard : Nat.card (AddSubgroup.torsionBy
      ((Ecurve ℓ).baseChange (SeparableClosure ℚ)).toAffine.Point ((2 ^ n : ℕ) : ℤ)) =
      (2 ^ n) ^ 2 := by
    have h := WeierstrassCurve.Affine.natCard_torsionBy
      ((Ecurve ℓ).baseChange (SeparableClosure ℚ)).toAffine (n := ((2 ^ n : ℕ) : ℤ)) (by simp)
    rw [Int.natAbs_natCast] at h
    exact h
  have : Finite (AddSubgroup.torsionBy
      ((Ecurve ℓ).baseChange (SeparableClosure ℚ)).toAffine.Point ((2 ^ n : ℕ) : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hbij : Function.Bijective fun P : TorsS (QuadraticField k) S
      ((Ecurve ℓ).baseChange (QuadraticField k)) ((2 ^ n : ℕ) : ℤ) =>
      (⟨ksPtMap k S ℓ P.1, AddSubgroup.torsionBy.nsmul_iff.mpr
        ((map_nsmul (ksPtMap k S ℓ) (2 ^ n) P.1).symm.trans ((congrArg (ksPtMap k S ℓ)
          (AddSubgroup.torsionBy.nsmul_iff.mp P.2)).trans (map_zero _)))⟩ :
        AddSubgroup.torsionBy ((Ecurve ℓ).baseChange (SeparableClosure ℚ)).toAffine.Point
          ((2 ^ n : ℕ) : ℤ)) :=
    Function.Injective.bijective_of_nat_card_le
      (fun P P' h => Subtype.ext (ksPtMap_injective k S ℓ (congrArg Subtype.val h)))
      (by rw [hcard]; exact (hFull n).ge)
  obtain ⟨P, hP⟩ := hbij.2 ⟨Q, AddSubgroup.torsionBy.nsmul_iff.mpr hQ⟩
  exact ⟨P.1, AddSubgroup.torsionBy.nsmul_iff.mp P.2, congrArg Subtype.val hP⟩

theorem inflCoeffHom_surjective [((Ecurve ℓ).baseChange (QuadraticField k)).IsElliptic]
    (hFull : ∀ n : ℕ,
      FullTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)) (2 ^ n)) :
    Function.Surjective (inflCoeffHom k S ℓ) := by
  classical
  intro m
  obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp m.2
  obtain ⟨P, hP, hPQ⟩ := exists_map_ksEmb_eq k S ℓ hFull n ((Ecurve ℓ).pointCoeffEquiv.symm m)
    (by rw [← map_nsmul, hn, map_zero])
  refine ⟨⟨P, n, hP⟩, Subtype.ext ?_⟩
  change (Ecurve ℓ).pointCoeffEquiv (ksPtMap k S ℓ P) = m
  rw [hPQ, AddEquiv.apply_symm_apply]

variable [((Ecurve ℓ).baseChange (QuadraticField k)).IsElliptic]
  (hFull : ∀ n : ℕ,
    FullTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)) (2 ^ n))

/-- **`E(K_S)[2^∞] ≃ E(ℚˢ)[2^∞]`** along `ksEmb k S`, for `E` with full two-power torsion over
`K_S`. -/
def inflCoeff : twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)) ≃+
    TwoPowerCoeff (Ecurve ℓ) :=
  AddEquiv.ofBijective (inflCoeffHom k S ℓ)
    ⟨inflCoeffHom_injective k S ℓ, inflCoeffHom_surjective k S ℓ hFull⟩

/-- **`inflCoeff` is equivariant** along `inflGroupHom k S`. -/
theorem inflCoeff_smul (σ : galK (sqrtK k))
    (m : twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) :
    inflCoeff k S ℓ hFull (inflGroupHom k S σ • m) = σ • inflCoeff k S ℓ hFull m := by
  apply Subtype.ext
  rw [Subgroup.smul_def, coe_smul_twoPowerCoeff]
  exact inflPt_galS k S ℓ σ m.1

/-- **Inflation** `C^•(G_{K,S}, E(K_S)[2^∞]) → C^•(G_K, E(ℚˢ)[2^∞])`, `c ↦ inflCoeff ∘ c ∘ φⁿ`
for `φ = inflGroupHom k S`. -/
def inflCochains :
    contCochains ℤ (GKS (QuadraticField k) S)
        (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) ⟶
      contCochains ℤ (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)) :=
  contCochainsMap (inflGroupHom k S) (inflCoeff k S ℓ hFull).toAddMonoidHom.toIntLinearMap
    continuous_of_discreteTopology fun σ m => inflCoeff_smul k S ℓ hFull σ m

/-- **Inflation on the complexes extended by zero**. -/
def inflHom :
    (natCx (contCochains ℤ (GKS (QuadraticField k) S)
        (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))))).toCC ⟶
      (natCx (contCochains ℤ (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))).toCC :=
  GHom.toCC (natHom (inflCochains k S ℓ hFull))

theorem inflHom_apply (j : ℕ)
    (c : (contCochains ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)))).X j)
    (x : Fin j → galK (sqrtK k)) :
    cochainFun (k := ℤ) (G := galK (sqrtK k)) (M := TwoPowerCoeff (Ecurve ℓ)) (j := j)
        (((inflHom k S ℓ hFull).f (Int.ofNat j)).hom c) x =
      inflCoeff k S ℓ hFull (cochainFun c fun i => inflGroupHom k S (x i)) :=
  rfl

/-- The degree-`j` component of `inflHom` is that of `inflCochains`. -/
theorem inflHom_f_ofNat (j : ℕ)
    (c : (contCochains ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)))).X j) :
    ((inflHom k S ℓ hFull).f (Int.ofNat j)).hom c = ((inflCochains k S ℓ hFull).f j).hom c :=
  rfl

/-- **A `1`-cochain whose inflation is a coboundary is a coboundary**: `G_K → G_{K,S}` is
surjective and `inflCoeff` is an equivariant bijection. -/
theorem mem_contB1_of_inflCochains
    (a : contCochain ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) 1)
    (h : ((inflCochains k S ℓ hFull).f 1).hom a ∈
      contB1 ℤ (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) :
    a ∈ contB1 ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) := by
  have h' := h
  simp only [contB1] at h'
  obtain ⟨c, hc⟩ := h'
  simp only [contB1, LinearMap.mem_range]
  refine ⟨constCochain ((inflCoeff k S ℓ hFull).symm (cfun c default)), ?_⟩
  apply Subtype.ext
  funext g
  change cfun (contD ℤ _ _ 0 (constCochain _)) g = cfun a g
  rw [cfun_contD_constCochain]
  obtain ⟨σ, hσ⟩ := inflGroupHom_surjective k S (g 0)
  have hg : (fun _ : Fin 1 => inflGroupHom k S σ) = g := by
    funext i
    rw [Subsingleton.elim i 0, hσ]
  have h2 : inflCoeff k S ℓ hFull (cfun a g) = σ • cfun c default - cfun c default := by
    rw [← hg]
    exact (congrArg (fun b => cfun b fun _ => σ) hc).symm.trans (contD_zero_apply c _)
  apply (inflCoeff k S ℓ hFull).injective
  rw [h2, map_sub, ← hσ, inflCoeff_smul, AddEquiv.apply_symm_apply]

/-- `mem_contB1_of_inflCochains`, for the degree-one component of `inflHom`. -/
theorem mem_contB1_of_inflHom
    (a : contCochain ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) 1)
    (h : ((inflHom k S ℓ hFull).f (Int.ofNat 1)).hom a ∈
      contB1 ℤ (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) :
    a ∈ contB1 ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) :=
  mem_contB1_of_inflCochains k S ℓ hFull a (inflHom_f_ofNat k S ℓ hFull 1 a ▸ h)

/-- **Invariants correspond under `inflCoeff`.** -/
theorem mem_invariantsSub_iff_inflCoeff_mem
    (m : twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) :
    m ∈ invariantsSub ℤ (GKS (QuadraticField k) S)
        (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) ↔
      inflCoeff k S ℓ hFull m ∈ invariantsSub ℤ (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)) := by
  rw [mem_invariantsSub, mem_invariantsSub]
  constructor
  · intro hm σ
    rw [← inflCoeff_smul, hm]
  · intro hm g
    obtain ⟨σ, rfl⟩ := inflGroupHom_surjective k S g
    apply (inflCoeff k S ℓ hFull).injective
    rw [inflCoeff_smul, hm]

include hFull in
/-- **The kernel of `G_K → G_{K,S}` acts trivially on `E(ℚˢ)[2^∞]`.** -/
theorem smul_eq_self_of_inflGroupHom_eq_one {σ : galK (sqrtK k)} (hσ : inflGroupHom k S σ = 1)
    (m : TwoPowerCoeff (Ecurve ℓ)) : σ • m = m := by
  obtain ⟨m, rfl⟩ := (inflCoeff k S ℓ hFull).surjective m
  rw [← inflCoeff_smul, hσ, one_smul]

end Groups

end ZInQ.Manuscript.RC53Assist.CentralBridge
