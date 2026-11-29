import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.DescentGeneral
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.ChangeSeam

/-! **Helpers for the assembly** (rc-model-generic8, item 2 (g)).

* `exists_coverPoint`: every cover point over a field is `coverPoint W ⟨(x, y)⟩` for a short
  elliptic `W` and a point `(x, y)` of order `N` (the private `short_specialized` and
  `exactOrderPointOfGenerator_specialized` of `RC/ModelLevels3/CoverPairs.lean`, reached with
  `open private`).
* `quot_mk_eq_of_ptRel`, `mem_map_iff_of_ptRel`: equality of pair classes read through `PtRel`
  (equal curves, corresponding subgroups).
* `atkinSum_le_torsion`, `map_atkinSum_reduceHom`: `E[Q] ⊔ C` is `N`-torsion, and reduction maps it
  onto `Ẽ[Q] ⊔ C̃` (generic7's `reduceHom_bijOn_torsion` setting: algebraically closed `L` of
  characteristic 0).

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
open ZInQ.Manuscript.RC.ModelGeneric7 (PtRel coverLevel_isUnit)
open ZInQ.Manuscript.RC.ModelGeneric6 (smulSubgroup atkinSum mem_torsionBy_iff)

open private short_specialized exactOrderPointOfGenerator_specialized from
  ZInQKernel.Contrib.OneProof.RC.ModelLevels3.CoverPairs

section CoverPoint

variable {ell : ℕ} [Fact ell.Prime] {n : ℕ} [NeZero (n + 2)] (h₅ : 5 ≤ ell)
  (htame : ¬ ell ∣ (n + 2) * (n + 2).totient)
  {k : Type*} [Field k] [Algebra (LocalIntegers ell) k] [DecidableEq k]

set_option maxHeartbeats 4000000 in
/-- Every cover point over a field is the cover point of a short curve with a marked point. -/
theorem exists_coverPoint
    (f : UniversalExactOrderAlgebra ell (n + 2) h₅ htame →ₐ[LocalIntegers ell] k) :
    ∃ (W : WeierstrassCurve k) (_ : W.IsElliptic) (_ : W.IsShortNF) (x y : k)
      (hs : W.toAffine.Nonsingular x y) (ho : addOrderOf (Point.some x y hs) = n + 2),
      f = coverPoint h₅ htame W ⟨Point.some x y hs, ho⟩ := by
  letI : Algebra (LocalIntegers ell)
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (Algebra (LocalIntegers ell) (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  letI : IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (ExactOrderAlgebra (shortFamily (LocalIntegers ell)) (coverLevel_isUnit h₅ htame)) :=
    inferInstanceAs (IsScalarTower (LocalIntegers ell) (ShortBase (LocalIntegers ell))
      (UniversalExactOrderAlgebra ell (n + 2) h₅ htame))
  obtain ⟨⟨c, P⟩, hf⟩ := (shortExactOrderPoints (coverLevel_isUnit h₅ htame)).symm.surjective f
  letI : ((shortFamily (LocalIntegers ell)).map c.toRingHom).IsShortNF := short_specialized c
  have hspec := exactOrderPointOfGenerator_specialized (coverLevel_isUnit h₅ htame) c P
  have hP0 : P.1 ≠ 0 := by
    intro h0; have := P.2; rw [h0, addOrderOf_zero] at this; omega
  obtain ⟨x, y, hs, hPxy⟩ : ∃ x y hs, P.1 = Point.some x y hs := by
    rcases hP : P.1 with _ | ⟨x, y, hs⟩
    · exact absurd hP hP0
    · exact ⟨x, y, hs, rfl⟩
  have ho : addOrderOf (Point.some x y hs) = n + 2 := hPxy ▸ P.2
  refine ⟨(shortFamily (LocalIntegers ell)).map c.toRingHom, inferInstance, inferInstance, x, y,
    hs, ho, ?_⟩
  rw [← hf]
  have hPeq : P = ⟨Point.some x y hs, ho⟩ := Subtype.ext hPxy
  subst hPeq
  exact hspec.symm

end CoverPoint

section Classes

variable {K : Type*} [Field K] [DecidableEq K]

/-- Pair classes with equal curves and subgroups corresponding through `PtRel` are equal. -/
theorem quot_mk_eq_of_ptRel {N : ℕ} {E₁ E₂ : WeierstrassCurve K} (h : E₁ = E₂)
    (hE₁ : E₁.IsElliptic) (hE₂ : E₂.IsElliptic) (C₁ : CyclicSubgroups E₁.toAffine.Point N)
    (C₂ : CyclicSubgroups E₂.toAffine.Point N)
    (hs : ∀ (P₁ : E₁.toAffine.Point) (P₂ : E₂.toAffine.Point), PtRel P₁ P₂ →
      (P₁ ∈ C₁.1 ↔ P₂ ∈ C₂.1)) :
    (Quot.mk _ ⟨E₁, hE₁, C₁⟩ : PairClasses K N) = Quot.mk _ ⟨E₂, hE₂, C₂⟩ := by
  subst h
  have : C₁ = C₂ := Subtype.ext (AddSubgroup.ext fun P => hs P P (ModelGeneric7.PtRel.refl P))
  subst this
  rfl

/-- Images of a subgroup under two maps related through `PtRel` correspond through `PtRel`. -/
theorem mem_map_iff_of_ptRel {E₁ E₂ : WeierstrassCurve K} {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] (T : AddSubgroup X) (r : X →+ Y) (g₁ : X →+ E₁.toAffine.Point)
    (g₂ : Y →+ E₂.toAffine.Point) (hrel : ∀ t ∈ T, PtRel (g₂ (r t)) (g₁ t))
    (P₁ : E₁.toAffine.Point) (P₂ : E₂.toAffine.Point) (hP : PtRel P₁ P₂) :
    P₁ ∈ T.map g₁ ↔ P₂ ∈ (T.map r).map g₂ := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨r t, ⟨t, ht, rfl⟩, ((hrel t ht).trans hP).eq⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, hP₂⟩
    refine ⟨t, ht, ?_⟩
    have h1 := hrel t ht
    rw [hP₂] at h1
    exact (hP.trans h1).eq.symm

end Classes

section Torsion

/-- `E[Q] ⊔ C` is `N`-torsion when `Q ∣ N` and `C` is. -/
theorem atkinSum_le_torsion {X : Type*} [AddCommGroup X] {Q N : ℕ} (hQN : Q ∣ N)
    (C : AddSubgroup X) (hC : ∀ c ∈ C, N • c = 0) : ∀ t ∈ atkinSum Q C, N • t = 0 := by
  intro t ht
  have hle : atkinSum Q C ≤ (Submodule.torsionBy ℤ X (N : ℤ)).toAddSubgroup := by
    refine sup_le (fun a ha => ?_) (fun c hc => ?_)
    · rw [mem_torsionBy_iff] at ha ⊢
      obtain ⟨m, rfl⟩ := hQN
      rw [mul_comm, mul_smul, ha, smul_zero]
    · rw [mem_torsionBy_iff]; exact hC c hc
  have := hle ht
  rwa [mem_torsionBy_iff] at this

variable {L : Type} [Field L] [DecidableEq L] {A : ValuationSubring L}
  [DecidableEq (ResidueField A)]

/-- Reduction maps `E[Q] ⊔ C` onto `Ẽ[Q] ⊔ C̃` (algebraically closed `L` of characteristic 0). -/
theorem map_atkinSum_reduceHom [IsAlgClosed L] [CharZero L] (W : WeierstrassCurve A)
    (hΔ : (W.map (residue A)).Δ ≠ 0) {Q : ℕ} (hQ : (Q : ResidueField A) ≠ 0)
    (C : AddSubgroup (W.map A.subtype).toAffine.Point) :
    (atkinSum Q C).map (reduceHom hΔ) = atkinSum Q (C.map (reduceHom hΔ)) := by
  rw [atkinSum, atkinSum, AddSubgroup.map_sup]
  congr 1
  ext P
  rw [AddSubgroup.mem_map, mem_torsionBy_iff]
  constructor
  · rintro ⟨R, hR, rfl⟩
    rw [mem_torsionBy_iff] at hR
    rw [← map_nsmul, hR, map_zero]
  · intro hP
    obtain ⟨R, hR, hRP⟩ :=
      (ZInQ.Contrib.CloudB3RC53.ModularWeil.reduceHom_bijOn_torsion hΔ hQ).2.2 hP
    exact ⟨R, (mem_torsionBy_iff Q R).mpr hR, hRP⟩

end Torsion

end ZInQ.Manuscript.RC.ModelGeneric8

#print axioms ZInQ.Manuscript.RC.ModelGeneric8.exists_coverPoint
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.quot_mk_eq_of_ptRel
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.mem_map_iff_of_ptRel
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.atkinSum_le_torsion
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.map_atkinSum_reduceHom
