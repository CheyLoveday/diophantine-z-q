import ZInQKernel.Contrib.OneProof.RC.ModelGeneric7.Y0Points
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric7.Lift
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric2.DetectorPair
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.R4

/-! **Descent of the level reading to the special fibre** (rc-model-generic8, item 2 (e1)(ii)-(iii)).

Let `A` be a valuation subring of an algebraically closed field `L`, with algebraically closed
residue field, and `LocalIntegers ell`-algebra structures on `L` and `A` (any: ring maps out of
`LocalIntegers ell` are unique, generic7's `localIntegers_ringHom_ext`).

* `coverCoord i`: the five coordinates `a₄, a₆, x, y, Δ⁻¹` of the universal exact-order cover
  (`exactOrderShortCoordinates`); `cover_algHom_ext`: cover points agreeing on them are equal, and
  `cover_mem_of_coord`: a cover point over `L` whose coordinates lie in `A` takes all its values in
  `A` (both from `exactOrderShortPresentation_surjective`).
* `coverPoint W P`: the cover point of a short curve `W` with a generator `P`
  (`exactOrderPointOfGenerator`); `coverPair_coverPoint` (`shortCoverPair_marked`) and
  `coverPoint_coord` (its coordinates are `a₄, a₆, x(P), y(P), Δ⁻¹`; the private
  `markedReading_coordinates` of `RC/ModelGeneric2/DetectorPair.lean`, reached with
  `open private`).
* `Y0LevelPoints_residue` (**the descent**, (ii)+(iii) by the direct route of (ii) and the
  injectivity route of (iv)): let `y` be an `A`-point of the pinned level algebra and `V` a short
  Weierstrass curve over `A` with good reduction, with a generator `P` of order `N` on `V_L`. If
  `Y0LevelPoints (y_L)` is the class of `(V_L, ⟨P⟩)`, then `Y0LevelPoints (y_res)` is the class of
  `(V_res, ⟨reduce P⟩)`. Proof: the cover point of `(V_L, P)` has its five coordinates in `A`
  (`P` is prime-to-residue torsion, `Δ` a unit), so it is an `A`-point `F`; its restriction is `y`
  because `Y0LevelPoints` over `L` is an `Equiv` and `A → L` is injective; its reduction is the
  cover point of `(V_res, reduce P)`, compared on the five coordinates.

Provenance: on the spot (c). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

noncomputable section

namespace ZInQ.Manuscript.RC.ModelGeneric8

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.ModelLevels
  WeierstrassCurve.ModelTorsion IsLocalRing
open ZInQ.Manuscript.RC.ModelGeneric7 (coverPair coverLevel_isUnit Y0LevelPoints_comp_inclusion
  localIntegers_ringHom_ext Red resL resL_of_mem red_resL mem_of_torsion)

open private markedReading_coordinates from
  ZInQKernel.Contrib.OneProof.RC.ModelGeneric2.DetectorPair

variable {ell : ℕ} [Fact ell.Prime] {n : ℕ} [NeZero (n + 2)] (h₅ : 5 ≤ ell)
  (htame : ¬ ell ∣ (n + 2) * (n + 2).totient)

section Cover

/-- The five coordinates `a₄, a₆, x, y, Δ⁻¹` of the universal exact-order cover. -/
def coverCoord (i : Fin 5) : UniversalExactOrderAlgebra ell (n + 2) h₅ htame :=
  letI : Algebra (LocalIntegers ell)
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (Algebra (LocalIntegers ell) (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  letI : IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  exactOrderShortCoordinates (coverLevel_isUnit h₅ htame) i

/-- Every element of the cover is a polynomial in the five coordinates. -/
theorem cover_surjective (s : UniversalExactOrderAlgebra ell (n + 2) h₅ htame) :
    ∃ p : MvPolynomial (Fin 5) (LocalIntegers ell),
      MvPolynomial.aeval (R := LocalIntegers ell) (coverCoord h₅ htame) p = s := by
  letI : Algebra (LocalIntegers ell)
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (Algebra (LocalIntegers ell) (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  letI : IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  exact exactOrderShortPresentation_surjective (coverLevel_isUnit h₅ htame) s

variable {B : Type*} [CommRing B] [Algebra (LocalIntegers ell) B]

/-- Cover points agreeing on the five coordinates are equal. -/
theorem cover_algHom_ext (f g : UniversalExactOrderAlgebra ell (n + 2) h₅ htame →ₐ[LocalIntegers ell] B)
    (h : ∀ i, f (coverCoord h₅ htame i) = g (coverCoord h₅ htame i)) : f = g := by
  ext s
  obtain ⟨p, rfl⟩ := cover_surjective h₅ htame s
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, f.commutes, g.commutes]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, h i]

/-- A cover point whose five coordinates lie in a subring containing the image of
`LocalIntegers ell` takes all its values there. -/
theorem cover_mem_of_coord {S : Type*} [SetLike S B] [SubringClass S B] (T : S)
    (hT : ∀ r, algebraMap (LocalIntegers ell) B r ∈ T)
    (f : UniversalExactOrderAlgebra ell (n + 2) h₅ htame →ₐ[LocalIntegers ell] B)
    (h : ∀ i, f (coverCoord h₅ htame i) ∈ T) (s : UniversalExactOrderAlgebra ell (n + 2) h₅ htame) :
    f s ∈ T := by
  obtain ⟨p, rfl⟩ := cover_surjective h₅ htame s
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, f.commutes]; exact hT a
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)

variable {k : Type*} [Field k] [Algebra (LocalIntegers ell) k] [DecidableEq k]

/-- The cover point of a short curve with a generator (`exactOrderPointOfGenerator`). -/
def coverPoint (W : WeierstrassCurve k) [W.IsElliptic] [W.IsShortNF]
    (P : Generators W.toAffine.Point (n + 2)) :
    UniversalExactOrderAlgebra ell (n + 2) h₅ htame →ₐ[LocalIntegers ell] k :=
  letI : Algebra (LocalIntegers ell)
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (Algebra (LocalIntegers ell) (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  letI : IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  exactOrderPointOfGenerator (coverLevel_isUnit h₅ htame) W P

theorem coverPair_coverPoint [IsAlgClosed k] (W : WeierstrassCurve k) [W.IsElliptic]
    [W.IsShortNF] (P : Generators W.toAffine.Point (n + 2)) :
    coverPair h₅ htame (coverPoint h₅ htame W P) = ⟨W, inferInstance, subgroupOfGenerator P⟩ := by
  letI : Algebra (LocalIntegers ell)
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (Algebra (LocalIntegers ell) (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  letI : IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  exact shortCoverPair_marked (coverLevel_isUnit h₅ htame) W P

theorem coverPoint_coord (W : WeierstrassCurve k) [W.IsElliptic] [W.IsShortNF] {x y : k}
    (hs : W.toAffine.Nonsingular x y) (ho : addOrderOf (Point.some x y hs) = n + 2) (i : Fin 5) :
    coverPoint h₅ htame W ⟨Point.some x y hs, ho⟩ (coverCoord h₅ htame i) =
      ![W.a₄, W.a₆, x, y, W.Δ⁻¹] i := by
  letI : Algebra (LocalIntegers ell)
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (Algebra (LocalIntegers ell) (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  letI : IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  exact markedReading_coordinates (coverLevel_isUnit h₅ htame) W hs ho i

end Cover

section Descent

variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Algebra (LocalIntegers ell) L]
  (A : ValuationSubring L) [DecidableEq (ResidueField A)] [IsAlgClosed (ResidueField A)]
  [Algebra (LocalIntegers ell) A]

/-- The inclusion `A → L` as a `LocalIntegers ell`-algebra map. -/
def subtypeAlg : A →ₐ[LocalIntegers ell] L :=
  { A.subtype with
    commutes' := fun r => RingHom.congr_fun
      (localIntegers_ringHom_ext ell (A.subtype.comp (algebraMap (LocalIntegers ell) A))
        (algebraMap (LocalIntegers ell) L)) r }

/-- The residue map as a `LocalIntegers ell`-algebra map. -/
def residueAlg : A →ₐ[LocalIntegers ell] ResidueField A :=
  { residue A with
    commutes' := fun r => RingHom.congr_fun
      (localIntegers_ringHom_ext ell ((residue A).comp (algebraMap (LocalIntegers ell) A))
        (algebraMap (LocalIntegers ell) (ResidueField A))) r }

theorem subtypeAlg_injective : Function.Injective (subtypeAlg A (ell := ell)) :=
  Subtype.val_injective

/-- A short curve over `A` has short fibres. -/
theorem isShortNF_map {R S : Type*} [CommRing R] [CommRing S] (V : WeierstrassCurve R)
    [V.IsShortNF] (φ : R →+* S) : (V.map φ).IsShortNF :=
  ⟨by simp [a₁_of_isShortNF], by simp [a₂_of_isShortNF], by simp [a₃_of_isShortNF]⟩

/-- The reduction of a generator of prime-to-residue order is a generator. -/
theorem addOrderOf_reduceHom {V : WeierstrassCurve A} (hΔ : (V.map (residue A)).Δ ≠ 0) {N : ℕ}
    (hN : (N : ResidueField A) ≠ 0) (P : (V.map A.subtype).toAffine.Point) (hP : addOrderOf P = N) :
    addOrderOf (reduceHom hΔ P) = N := by
  have hNP : N • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; exact absurd Nat.cast_zero hN
    exact Nat.le_of_dvd hpos (addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul, hNP, map_zero]))
  · rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; exact absurd Nat.cast_zero hN
    have hm : addOrderOf (reduceHom hΔ P) • P = 0 := by
      apply ZInQ.Contrib.CloudB3RC53.ModularWeil.reduceHom_injOn_torsion hΔ hN
      · show N • (addOrderOf (reduceHom hΔ P) • P) = 0
        rw [smul_comm, hNP, smul_zero]
      · show N • (0 : (V.map A.subtype).toAffine.Point) = 0
        exact smul_zero N
      · rw [map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
    rw [← hP]
    exact Nat.le_of_dvd (addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨N, hpos, by rw [← map_nsmul, hNP, map_zero]⟩)) (addOrderOf_dvd_of_nsmul_eq_zero hm)

/-- A `LocalIntegers ell`-algebra map into `L` with values in `A`, as a map into `A`. -/
def codRestrictAlg {S : Type*} [CommRing S] [Algebra (LocalIntegers ell) S]
    (f : S →ₐ[LocalIntegers ell] L) (h : ∀ s, f s ∈ A) : S →ₐ[LocalIntegers ell] A :=
  { (f : S →+* L).codRestrict A h with
    commutes' := fun r => RingHom.congr_fun (localIntegers_ringHom_ext ell
      (((f : S →+* L).codRestrict A h).comp (algebraMap (LocalIntegers ell) S))
      (algebraMap (LocalIntegers ell) A)) r }

theorem subtypeAlg_comp_codRestrictAlg {S : Type*} [CommRing S] [Algebra (LocalIntegers ell) S]
    (f : S →ₐ[LocalIntegers ell] L) (h : ∀ s, f s ∈ A) :
    (subtypeAlg A).comp (codRestrictAlg A f h) = f := by
  ext s; rfl

theorem residueAlg_codRestrictAlg_apply {S : Type*} [CommRing S] [Algebra (LocalIntegers ell) S]
    (f : S →ₐ[LocalIntegers ell] L) (h : ∀ s, f s ∈ A) (s : S) :
    (residueAlg A).comp (codRestrictAlg A f h) s = residue A ⟨f s, h s⟩ := rfl

/-- An `A`-point whose `L`-point has the same level reading as `y_L` restricts to `y`. -/
theorem restrict_eq_of_reading (h₂ : 2 ≤ n + 2)
    (y : Pinned.Y0LevelAlgebra h₅ htame h₂ →ₐ[LocalIntegers ell] A)
    (F : UniversalExactOrderAlgebra ell (n + 2) h₅ htame →ₐ[LocalIntegers ell] A)
    (h : Pinned.Y0LevelPoints h₅ htame h₂
        (((subtypeAlg A).comp F).comp (Pinned.Y0LevelInclusion h₅ htame h₂)) =
      Pinned.Y0LevelPoints h₅ htame h₂ ((subtypeAlg A).comp y)) :
    F.comp (Pinned.Y0LevelInclusion h₅ htame h₂) = y := by
  apply AlgHom.ext
  intro a
  apply subtypeAlg_injective (ell := ell) A
  have h3 := AlgHom.congr_fun ((Pinned.Y0LevelPoints h₅ htame h₂).injective h) a
  exact h3

set_option maxHeartbeats 4000000 in
/-- **The descent of the level reading to the special fibre.** -/
theorem Y0LevelPoints_residue (h₂ : 2 ≤ n + 2) (hN : ((n + 2 : ℕ) : ResidueField A) ≠ 0)
    (y : Pinned.Y0LevelAlgebra h₅ htame h₂ →ₐ[LocalIntegers ell] A)
    (V : WeierstrassCurve A) [V.IsShortNF] (hΔ : (V.map (residue A)).Δ ≠ 0)
    (P : (V.map A.subtype).toAffine.Point) (hP : addOrderOf P = n + 2)
    (hy : haveI := isElliptic_map_subtype V hΔ
      Pinned.Y0LevelPoints h₅ htame h₂ ((subtypeAlg A).comp y) =
        Quot.mk _ ⟨V.map A.subtype, inferInstance, subgroupOfGenerator ⟨P, hP⟩⟩) :
    haveI := isElliptic_map_residue V hΔ
    Pinned.Y0LevelPoints h₅ htame h₂ ((residueAlg A).comp y) =
      Quot.mk _ ⟨V.map (residue A), inferInstance,
        subgroupOfGenerator ⟨reduceHom hΔ P, addOrderOf_reduceHom A hΔ hN P hP⟩⟩ := by
  haveI := isElliptic_map_subtype V hΔ
  haveI := isElliptic_map_residue V hΔ
  haveI := isShortNF_map V A.subtype
  haveI := isShortNF_map V (residue A)
  -- the generator has integral coordinates
  have hP0 : P ≠ 0 := by
    rintro rfl; rw [addOrderOf_zero] at hP; omega
  obtain ⟨x, yP, hs, rfl⟩ : ∃ x yP hs, P = Point.some x yP hs := by
    rcases P with _ | ⟨x, yP, hs⟩
    · exact absurd rfl hP0
    · exact ⟨x, yP, hs, rfl⟩
  have hNP : (n + 2) • (Point.some x yP hs : (V.map A.subtype).toAffine.Point) = 0 :=
    hP ▸ addOrderOf_nsmul_eq_zero _
  obtain ⟨hx, hyA⟩ := mem_of_torsion hΔ hN hs hNP
  -- the discriminant is a unit of `A`
  have hΔu : IsUnit V.Δ := (residue_ne_zero_iff_isUnit _).mp (by rwa [map_Δ] at hΔ)
  -- the cover point over `L`
  let FL := coverPoint h₅ htame (V.map A.subtype) ⟨Point.some x yP hs, hP⟩
  have hcoordL := coverPoint_coord h₅ htame (V.map A.subtype) hs hP
  have hmem : ∀ s, FL s ∈ A := by
    apply cover_mem_of_coord h₅ htame A
    · intro r
      rw [← (subtypeAlg A).commutes r]
      exact (algebraMap (LocalIntegers ell) A r).2
    · intro i
      rw [hcoordL]
      fin_cases i
      · exact V.a₄.2
      · exact V.a₆.2
      · exact hx
      · exact hyA
      · change (V.map A.subtype).Δ⁻¹ ∈ A
        rw [map_Δ]
        obtain ⟨u, hu⟩ := hΔu
        have : ((u⁻¹ : Aˣ) : A).1 = (A.subtype V.Δ)⁻¹ := by
          rw [← hu]
          apply eq_inv_of_mul_eq_one_left
          change (((u⁻¹ * u : Aˣ) : A) : L) = 1
          rw [inv_mul_cancel, Units.val_one]; rfl
        rw [← this]
        exact ((u⁻¹ : Aˣ) : A).2
  -- the cover point over `A`, and its restriction is `y`
  have hrestr : (codRestrictAlg A FL hmem).comp (Pinned.Y0LevelInclusion h₅ htame h₂) = y := by
    apply restrict_eq_of_reading h₅ htame A h₂ y
    rw [subtypeAlg_comp_codRestrictAlg, Y0LevelPoints_comp_inclusion, hy, coverPair_coverPoint]
  -- its reduction is the cover point of the reduced pair
  have hns' : (V.map (residue A)).toAffine.Nonsingular (resL (A := A) x) (resL (A := A) yP) := by
    rw [resL_of_mem hx, resL_of_mem hyA]
    exact Affine.nonsingular_residue V hΔ (x := ⟨x, hx⟩) (y := ⟨yP, hyA⟩) hs.1
  have hred : reduceHom hΔ (Point.some x yP hs) =
      Point.some (resL (A := A) x) (resL (A := A) yP) hns' :=
    (reducePoint_some_of_mem hΔ hs hx).trans (by congr 1 <;> rw [resL_of_mem])
  have hoR : addOrderOf (Point.some (resL (A := A) x) (resL (A := A) yP) hns' :
      (V.map (residue A)).toAffine.Point) = n + 2 := by
    rw [← hred]; exact addOrderOf_reduceHom A hΔ hN _ hP
  have hR : (residueAlg A).comp (codRestrictAlg A FL hmem) =
      coverPoint h₅ htame (V.map (residue A)) ⟨Point.some _ _ hns', hoR⟩ := by
    apply cover_algHom_ext h₅ htame
    intro i
    rw [coverPoint_coord h₅ htame (V.map (residue A)) hns' hoR i]
    rw [residueAlg_codRestrictAlg_apply]
    have hc := hcoordL i
    fin_cases i
    · change residue A ⟨_, _⟩ = (V.map (residue A)).a₄
      congr 1; exact Subtype.ext hc
    · change residue A ⟨_, _⟩ = (V.map (residue A)).a₆
      congr 1; exact Subtype.ext hc
    · change residue A ⟨_, _⟩ = resL (A := A) x
      rw [resL_of_mem hx]; congr 1; exact Subtype.ext hc
    · change residue A ⟨_, _⟩ = resL (A := A) yP
      rw [resL_of_mem hyA]; congr 1; exact Subtype.ext hc
    · change residue A ⟨_, _⟩ = (V.map (residue A)).Δ⁻¹
      rw [map_Δ]
      obtain ⟨u, hu⟩ := hΔu
      rw [← hu, ← map_units_inv]
      congr 1
      apply Subtype.ext
      refine hc.trans ?_
      change (V.map A.subtype).Δ⁻¹ = _
      rw [map_Δ, ← hu]
      apply inv_eq_of_mul_eq_one_left
      change (((u⁻¹ * u : Aˣ) : A) : L) = 1
      rw [inv_mul_cancel, Units.val_one]; rfl
  -- conclude
  rw [← hrestr, ← AlgHom.comp_assoc, hR, Y0LevelPoints_comp_inclusion, coverPair_coverPoint]
  congr 3
  exact Subtype.ext hred.symm

end Descent

end ZInQ.Manuscript.RC.ModelGeneric8

#print axioms ZInQ.Manuscript.RC.ModelGeneric8.cover_algHom_ext
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.cover_mem_of_coord
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.coverPair_coverPoint
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.coverPoint_coord
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.addOrderOf_reduceHom
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.Y0LevelPoints_residue
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.cover_surjective
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.subtypeAlg_injective
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.isShortNF_map
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.subtypeAlg_comp_codRestrictAlg
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.residueAlg_codRestrictAlg_apply
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.restrict_eq_of_reading
