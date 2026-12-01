import ZInQKernel.Contrib.OneProof.GaloisSixTermWitness
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Surjective

/-!
# `2·E(ℝ)` has finite index in `E(ℝ)`

For an elliptic curve `W` over `ℝ`, the subgroup `2·W(ℝ)` has finite index in `W(ℝ)`: this is the
finite-index half of `MilneRealIndex`, proved here by the Kummer argument for `Gal(ℂ/ℝ)`.

For `P ∈ W(ℝ)` choose `Q ∈ W(ℂ)` with `2Q = P` (multiplication by `2` is onto over `ℂ`). Then
`σQ − Q` is a point of order dividing `2` for complex conjugation `σ`, since `σP = P`. If two real
points give the same value, the difference `D` of their halves is fixed by `σ`, hence real, and the
two points differ by `2D ∈ 2·W(ℝ)`. So `W(ℝ)/2·W(ℝ)` injects into the finite group `W(ℂ)[2]`.

* `realTwo_finiteIndex` (PROVED): `(2·W(ℝ)).FiniteIndex`.
* `milneRealIndex_of_le` (PROVED): `MilneRealIndex W U` for every `U ⊇ 2·W(ℝ)`.
* `milneReal_of_identity` (PROVED): the real-place hypothesis of the six-term construction
  (`MilneRealIdentity W U ∧ MilneRealIndex W U` for some `U`) from `MilneRealIdentity W U` and
  `2·W(ℝ) ⊆ U` alone.
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open WeierstrassCurve WeierstrassCurve.Affine

section RealTwo

variable (W : WeierstrassCurve ℝ) [W.IsElliptic]

/-- Complex conjugation on `W(ℂ)`. -/
abbrev realTwoConj : (W.baseChange ℂ).toAffine.Point →+ (W.baseChange ℂ).toAffine.Point :=
  Point.map (W' := W) Complex.conjAe.toAlgHom

/-- `W(ℝ) → W(ℂ)`. -/
abbrev realTwoIncl : (W.baseChange ℝ).toAffine.Point →+ (W.baseChange ℂ).toAffine.Point :=
  Point.map (W' := W) (Algebra.ofId ℝ ℂ)

omit [W.IsElliptic] in
theorem realTwoIncl_injective : Function.Injective (realTwoIncl W) :=
  Point.map_injective (W' := W) (Algebra.ofId ℝ ℂ)

omit [W.IsElliptic] in
theorem realTwoConj_incl (P : (W.baseChange ℝ).toAffine.Point) :
    realTwoConj W (realTwoIncl W P) = realTwoIncl W P := by
  rw [realTwoConj, realTwoIncl, Point.map_map,
    Subsingleton.elim (Complex.conjAe.toAlgHom.comp (Algebra.ofId ℝ ℂ)) (Algebra.ofId ℝ ℂ)]

omit [W.IsElliptic] in
/-- **Points of `W(ℂ)` fixed by conjugation are real.** -/
theorem realTwo_mem_range_of_fixed (Q : (W.baseChange ℂ).toAffine.Point)
    (hQ : realTwoConj W Q = Q) : Q ∈ Set.range (realTwoIncl W) := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · have hxy := hQ
    simp only [realTwoConj, Point.map_some, Point.some.injEq] at hxy
    have hx : (starRingEnd ℂ) x = x := hxy.1
    have hy : (starRingEnd ℂ) y = y := hxy.2
    obtain ⟨a, rfl⟩ : ∃ a : ℝ, (a : ℂ) = x := ⟨x.re, Complex.conj_eq_iff_re.mp hx⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℝ, (b : ℂ) = y := ⟨y.re, Complex.conj_eq_iff_re.mp hy⟩
    have h' : (W.baseChange ℝ).toAffine.Nonsingular a b :=
      (baseChange_nonsingular W (f := Algebra.ofId ℝ ℂ) (algebraMap ℝ ℂ).injective a b).1 h
    exact ⟨Point.some a b h', by rw [realTwoIncl, Point.map_some]; rfl⟩

/-- A chosen half in `W(ℂ)` of a real point. -/
def realTwoHalf (P : (W.baseChange ℝ).toAffine.Point) : (W.baseChange ℂ).toAffine.Point :=
  Classical.choose (nsmul_surjective (W := (W.baseChange ℂ).toAffine) (n := 2)
    (by norm_num) (realTwoIncl W P))

theorem two_nsmul_realTwoHalf (P : (W.baseChange ℝ).toAffine.Point) :
    2 • realTwoHalf W P = realTwoIncl W P :=
  Classical.choose_spec (nsmul_surjective (W := (W.baseChange ℂ).toAffine) (n := 2)
    (by norm_num) (realTwoIncl W P))

/-- The Kummer value `σQ − Q ∈ W(ℂ)[2]` of a real point. -/
def realTwoVal (P : (W.baseChange ℝ).toAffine.Point) :
    AddSubgroup.torsionBy (W.baseChange ℂ).toAffine.Point 2 :=
  ⟨realTwoConj W (realTwoHalf W P) - realTwoHalf W P, by
    refine (Submodule.mem_torsionBy_iff _ _).mpr ?_
    rw [two_zsmul, ← two_nsmul, nsmul_sub, ← map_nsmul, two_nsmul_realTwoHalf, realTwoConj_incl,
      sub_self]⟩

/-- **Equal Kummer values give points congruent modulo `2·W(ℝ)`.** -/
theorem realTwoVal_eq (P₁ P₂ : (W.baseChange ℝ).toAffine.Point)
    (h : realTwoVal W P₁ = realTwoVal W P₂) :
    ∃ R : (W.baseChange ℝ).toAffine.Point, 2 • R = P₁ - P₂ := by
  have h' := congrArg Subtype.val h
  simp only [realTwoVal] at h'
  have hfix : realTwoConj W (realTwoHalf W P₁ - realTwoHalf W P₂) =
      realTwoHalf W P₁ - realTwoHalf W P₂ := by
    rw [map_sub]
    rw [sub_eq_sub_iff_sub_eq_sub] at h'
    exact h'
  obtain ⟨R, hR⟩ := realTwo_mem_range_of_fixed W _ hfix
  refine ⟨R, realTwoIncl_injective W ?_⟩
  rw [map_nsmul, hR, nsmul_sub, two_nsmul_realTwoHalf, two_nsmul_realTwoHalf, map_sub]

/-- **`2·W(ℝ)` has finite index in `W(ℝ)`**, for `W(ℝ)` read as the trivial base change. -/
theorem realTwo_finiteIndex_baseChange :
    (AddMonoidHom.range (nsmulAddMonoidHom (α := (W.baseChange ℝ).toAffine.Point) 2)).FiniteIndex := by
  set N := AddMonoidHom.range (nsmulAddMonoidHom (α := (W.baseChange ℝ).toAffine.Point) 2)
  have hfin : Finite (AddSubgroup.torsionBy (W.baseChange ℂ).toAffine.Point 2) :=
    (W.baseChange ℂ).finite_torsionBy (n := 2) two_ne_zero
  have hinj : Function.Injective fun q : (W.baseChange ℝ).toAffine.Point ⧸ N =>
      realTwoVal W (Quotient.out q) := by
    intro q₁ q₂ hq
    obtain ⟨R, hR⟩ := realTwoVal_eq W _ _ hq
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    apply QuotientAddGroup.eq.2
    refine ⟨-R, ?_⟩
    change (nsmulAddMonoidHom 2) (-R) = _
    have e : -Quotient.out q₁ + Quotient.out q₂ = -(Quotient.out q₁ - Quotient.out q₂) := by abel
    rw [e, ← hR]
    exact map_neg (nsmulAddMonoidHom 2) R
  have : Finite ((W.baseChange ℝ).toAffine.Point ⧸ N) := Finite.of_injective _ hinj
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- **`2·W(ℝ)` has finite index in `W(ℝ)`** (PROVED). -/
theorem realTwo_finiteIndex :
    (AddMonoidHom.range (nsmulAddMonoidHom (α := W.toAffine.Point) 2)).FiniteIndex := by
  have h := realTwo_finiteIndex_baseChange W
  rwa [Affine.baseChange_self] at h

/-- **`MilneRealIndex W U` for every `U ⊇ 2·W(ℝ)`** (PROVED). -/
theorem milneRealIndex_of_le (U : AddSubgroup W.toAffine.Point) (hU : ∀ P, (2 : ℕ) • P ∈ U) :
    MilneRealIndex W U :=
  ⟨hU, realTwo_finiteIndex W⟩

end RealTwo

/-- **The real-place hypothesis without the finite-index clause** (PROVED): Milne's Remark 3.7 is
needed only for `MilneRealIdentity` and `2·W(ℝ) ⊆ U`; the finite index of `2·W(ℝ)` is
`realTwo_finiteIndex`. -/
theorem milneReal_of_identity (h : ∀ W : WeierstrassCurve ℝ, W.IsElliptic →
      ∃ U : AddSubgroup W.toAffine.Point, MilneRealIdentity W U ∧ ∀ P : W.toAffine.Point, (2 : ℕ) • P ∈ U) :
    ∀ W : WeierstrassCurve ℝ, W.IsElliptic →
      ∃ U : AddSubgroup W.toAffine.Point, MilneRealIdentity W U ∧ MilneRealIndex W U := by
  intro W hW
  obtain ⟨U, h1, h2⟩ := h W hW
  exact ⟨U, h1, milneRealIndex_of_le W U h2⟩

end ZInQ.Contrib.GaloisPT

end
