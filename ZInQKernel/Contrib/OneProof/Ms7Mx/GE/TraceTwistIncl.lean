import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.TraceTwistRes
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreClass

/-!
# G-E, E4.5 (D), part 2: `E(H_h) → E(K_S)` and its comparison in `E(K̄)`

The Kummer map of the twisted fibre stage needs the points of `E(H_h)` (where `P^χ` and the
twisted stage's `W` live) read in `E(K_S)`. As main's `compQ` (`H20Transport`), the map is a
point map along `H_h ⊆ K_S` (main's `ringClassField_le_KS`) after a cast along the base-change
equality `(E_K)_{H_h} = E_{H_h}`.

* `cast_some` (PROVED): casting a point along an equality of curves keeps its coordinates;
* `bcH_eq` (PROVED); `ψH` (definition: `H_h →ₐ[K] K_S`); **`inclH`** (definition);
* **`incS_inclH`** (PROVED): `E(H_h) → E(K_S) → E(K̄)` is `E(H_h) → E(F) → E(ℚ̄) → E(K̄)`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Contrib.CloudB3RC53.RankCounts (unramifiedOutside)
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields ZInQ.Contrib.CloudB3RC53.CST
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine
open Classical

/-! ### Casting points along an equality of curves -/

section Cast

variable {F : Type} [Field F] [DecidableEq F]

/-- **A cast along an equality of curves keeps the coordinates** (PROVED). -/
theorem cast_some {V V' : WeierstrassCurve F} (e : V = V') {x y : F}
    (h : V.toAffine.Nonsingular x y) :
    AddEquiv.cast (M := fun V : WeierstrassCurve F => V.toAffine.Point) e (Point.some x y h) =
      Point.some x y (e ▸ h) := by
  subst e
  rfl

end Cast

/-! ### `E(H_h) → E(K_S)` -/

section Incl

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve ℚ)

/-- `(E_K)_H = E_H` (PROVED; as main's `bc_eq`). -/
theorem bcH_eq (H : Type) [Field H] [Algebra K H] [Algebra ℚ H] [IsScalarTower ℚ K H] :
    (E.baseChange K).baseChange H = E.baseChange H := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq]

variable (S : Set (HeightOneSpectrum (𝓞 K))) (c : ℕ) [NeZero c]
  (hS : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ (conductorOrder K c).conductor → v ∈ S)

/-- **`H_h ⊆ K_S`** (definition; main's `ringClassField_le_KS`). -/
def ψH : ringField K c →ₐ[K] KS K S :=
  ((separableClosure K (AlgebraicClosure K)).val.comp (ringField K c).val).codRestrict
    (unramifiedOutside K S).toSubalgebra
    (fun z => ringClassField_le_KS _ S hS ((IntermediateField.mem_map _).2 ⟨_, z.2, rfl⟩))

theorem ψH_apply (z : ringField K c) :
    ((ψH S c hS z : KS K S) : AlgebraicClosure K) = sepIncl K (z : SeparableClosure K) :=
  rfl

/-- **`E(H_h) → E(K_S)`** (definition): the cast `E_{H_h} = (E_K)_{H_h}` then the point map
along `H_h ⊆ K_S`. -/
def inclH : (E.baseChange (ringField K c)).toAffine.Point →+ PtS K S (E.baseChange K) :=
  (Point.map (W' := (E.baseChange K).toAffine) (ψH S c hS)).comp
    (AddEquiv.cast (M := fun V : WeierstrassCurve (ringField K c) => V.toAffine.Point)
      (bcH_eq (K := K) E (ringField K c)).symm).toAddMonoidHom

open Classical in
/-- **`E(H_h) → E(K_S) → E(K̄)` is `E(H_h) → E(F) → E(ℚ̄) → E(K̄)`** (PROVED). -/
theorem incS_inclH (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure K) (r : ℕ)
    [NeZero r] (X : (E.baseChange (ringField K c)).toAffine.Point) :
    incS S (E.baseChange K) (inclH E S c hS X) =
      compQ E κ.toAlgHom (Point.map (W' := E.toAffine) (embQ κ (stageFieldAt K c r))
        (inclPt E c r X)) := by
  rcases X with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, map_zero, map_zero, map_zero, map_zero]
    erw [map_zero]
  · obtain ⟨h₁, hl⟩ : ∃ h₁, inclH E S c hS (Point.some x y h) =
        Point.map (W' := (E.baseChange K).toAffine) (ψH S c hS) (Point.some x y h₁) := by
      refine ⟨show ((E.baseChange K).baseChange (ringField K c)).toAffine.Nonsingular x y from
        (bcH_eq (K := K) E (ringField K c)) ▸ h, ?_⟩
      change Point.map (W' := (E.baseChange K).toAffine) (ψH S c hS)
        (AddEquiv.cast (M := fun V : WeierstrassCurve (ringField K c) => V.toAffine.Point)
          (bcH_eq (K := K) E (ringField K c)).symm (Point.some x y h)) = _
      rw [cast_some]
    rw [hl, inclPt]
    simp only [incS, Point.map_some]
    obtain ⟨h', hc⟩ := compQ_some E κ.toAlgHom
      ((E.toAffine.baseChange_nonsingular (embQ κ (stageFieldAt K c r)).injective _ _).2
        ((E.toAffine.baseChange_nonsingular
          ((inclh K c r).restrictScalars ℚ).injective _ _).2 h))
    rw [hc]
    simp only [Point.some.injEq]
    constructor
    · simp [embQ_apply, ψH_apply]
      rfl
    · simp [embQ_apply, ψH_apply]
      rfl

/-- **Division points of `E(H_h)` in `E(K_S)`** (PROVED from main's
`exists_supportPoint_ringClassField`): for `m` with the primes above `m` and the conductor of
`H_h` in `S₀ ⊆ S`, and good reduction outside `S₀`. -/
theorem hdivH [(E.baseChange K).IsElliptic] {S₀ : Set (HeightOneSpectrum (𝓞 K))}
    (hS0 : S₀ ⊆ S)
    (hcond0 : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ (conductorOrder K c).conductor → v ∈ S₀)
    {m : ℕ} (hm : m ≠ 0) (hmS : ∀ v : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S₀ →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt (E.baseChange K) v)
    (X : (E.baseChange (ringField K c)).toAffine.Point) :
    ∃ Y : PtS K S (E.baseChange K), (m : ℤ) • Y = inclH E S c hS X := by
  set F' := toAlgClosure (ringClassField (conductorOrder K c))
  let e : ringField K c →ₐ[K] F' :=
    (IntermediateField.equivMap (ringClassField (conductorOrder K c))
      (separableClosure K (AlgebraicClosure K)).val).toAlgHom
  set Xc := AddEquiv.cast (M := fun V : WeierstrassCurve (ringField K c) => V.toAffine.Point)
    (bcH_eq (K := K) E (ringField K c)).symm X
  set P₀ := Point.map (W' := (E.baseChange K).toAffine) e Xc
  have hm' : (m : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.2 hm
  obtain ⟨R, hR⟩ := (((E.baseChange K).baseChange (AlgebraicClosure K)).toAffine.nsmul_surjective
    hm') (ZInQ.Contrib.CloudB3E2.DivisionPointsF.basePt (E.baseChange K) F' P₀)
  obtain ⟨Q, hQ⟩ := ZInQ.Contrib.CloudB3E2.DivisionPointsF.exists_supportPoint_ringClassField
    (E.baseChange K) (conductorOrder K c) hcond0 hm hmS hgood P₀ R hR
  refine ⟨ptMap hS0 _ Q, incS_injective S (E.baseChange K) ?_⟩
  rw [map_zsmul, incS_ptMap hS0 Q]
  change (m : ℤ) • Point.map (W' := (E.baseChange K).toAffine) (unramifiedOutside K S₀).val Q = _
  rw [hQ, natCast_zsmul, show m • R = _ from hR]
  have hφ : F'.val.comp e = (unramifiedOutside K S).val.comp (ψH S c hS) := AlgHom.ext fun _ => rfl
  change Point.map (W' := (E.baseChange K).toAffine) F'.val
      (Point.map (W' := (E.baseChange K).toAffine) e Xc) =
    Point.map (W' := (E.baseChange K).toAffine) (unramifiedOutside K S).val
      (Point.map (W' := (E.baseChange K).toAffine) (ψH S c hS) Xc)
  rw [Point.map_map, Point.map_map, hφ]

end Incl

end ZInQ.Contrib.OneProof.Ms7Mx.GE
