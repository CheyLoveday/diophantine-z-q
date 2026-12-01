import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.MattuckPrint

/-!
# Full rational `2`-torsion: `#E(F)[2] = 4`

Manuscript `diophantine_zq.tex` (tex 1765–1767, 4551–4556): for `E : y² = (x − r₁)(x − r₂)(x − r₃)` with
distinct roots over a field of characteristic zero, `E(F)[2] = {O, (r₁, 0), (r₂, 0), (r₃, 0)}` has four
elements. This is the factor `#E(K_w)[2] = 4` of the local count `2^{2+d_w}`.

* `nonsingular_of_root` (PROVED): `(r_i, 0)` is a nonsingular point;
* `two_nsmul_eq_zero_iff` (PROVED): `2P = 0` iff `P = O` or `P = (r_i, 0)`;
* **`card_torsTwo_eq_four`** (PROVED);
* `isElliptic_of_roots` (PROVED): distinct roots give `Δ = 16 ((r₁ − r₂)(r₁ − r₃)(r₂ − r₃))² ≠ 0`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount

open WeierstrassCurve

/-- The roots `r₁, r₂, r₃` as a family. Kind: definition. -/
def rootFam {F : Type*} (r₁ r₂ r₃ : F) : Fin 3 → F := ![r₁, r₂, r₃]

/-- The roots are distinct. Kind: definition (a proposition). -/
def DistinctRoots {F : Type*} (r₁ r₂ r₃ : F) : Prop := r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃

/-- Distinct roots give an injective family. Kind: PROVED. -/
theorem rootFam_injective {F : Type*} {r₁ r₂ r₃ : F} (hd : DistinctRoots r₁ r₂ r₃) : Function.Injective (rootFam r₁ r₂ r₃) := by
  obtain ⟨d12, d13, d23⟩ := hd
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rootFam]


variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] (W : WeierstrassCurve F)
  {r₁ r₂ r₃ : F} (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (h2 : W.a₂ = -(r₁ + r₂ + r₃))
  (h4 : W.a₄ = r₁ * r₂ + r₁ * r₃ + r₂ * r₃) (h6 : W.a₆ = -(r₁ * r₂ * r₃))

include h1 h3 h2 h4 h6

omit [CharZero F] [DecidableEq F] in
/-- **A simple root gives a nonsingular point `(x, 0)`.** Kind: PROVED. -/
theorem nonsingular_of_root {x : F} (heq : (x - r₁) * (x - r₂) * (x - r₃) = 0)
    (hd : (x - r₁) * (x - r₂) + (x - r₁) * (x - r₃) + (x - r₂) * (x - r₃) ≠ 0) :
    W.toAffine.Nonsingular x 0 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff, h1, h3, h2, h4, h6]
  refine ⟨by linear_combination -heq, Or.inl fun h => hd ?_⟩
  linear_combination -h

omit [CharZero F] [DecidableEq F] in
/-- Each root is a simple root. Kind: PROVED. -/
theorem nonsingular_rootFam (hd : DistinctRoots r₁ r₂ r₃) (i : Fin 3) :
    W.toAffine.Nonsingular (rootFam r₁ r₂ r₃ i) 0 := by
  obtain ⟨d12, d13, d23⟩ := hd
  have s12 := sub_ne_zero.2 d12
  have s13 := sub_ne_zero.2 d13
  have s23 := sub_ne_zero.2 d23
  fin_cases i
  · refine nonsingular_of_root W h1 h3 h2 h4 h6 (by simp [rootFam]) ?_
    have e : (r₁ - r₁) * (r₁ - r₂) + (r₁ - r₁) * (r₁ - r₃) + (r₁ - r₂) * (r₁ - r₃) =
      (r₁ - r₂) * (r₁ - r₃) := by ring
    simpa [rootFam, e] using mul_ne_zero s12 s13
  · refine nonsingular_of_root W h1 h3 h2 h4 h6 (by simp [rootFam]) ?_
    simpa [rootFam] using mul_ne_zero (sub_ne_zero.2 (Ne.symm d12)) s23
  · refine nonsingular_of_root W h1 h3 h2 h4 h6 (by simp [rootFam]) ?_
    simpa [rootFam] using mul_ne_zero (sub_ne_zero.2 (Ne.symm d13)) (sub_ne_zero.2 (Ne.symm d23))

/-- The points `O, (r₁, 0), (r₂, 0), (r₃, 0)`. Kind: definition. -/
def twoTorsPt (hd : DistinctRoots r₁ r₂ r₃) : Option (Fin 3) → W.toAffine.Point
  | none => 0
  | some i => Affine.Point.some _ _ (nonsingular_rootFam W h1 h3 h2 h4 h6 hd i)

omit [CharZero F] h2 h4 h6 in
/-- A point `(x, 0)` has order dividing two. Kind: PROVED. -/
theorem two_nsmul_some_zero {x : F} (h : W.toAffine.Nonsingular x 0) :
    2 • (Affine.Point.some x 0 h : W.toAffine.Point) = 0 := by
  have hn : -(Affine.Point.some x 0 h : W.toAffine.Point) = Affine.Point.some x 0 h := by
    rw [Affine.Point.neg_some]
    congr 1
    rw [Affine.negY, h1, h3]
    ring
  rw [two_nsmul]
  nth_rewrite 2 [← hn]
  exact add_neg_cancel _

/-- **The points of order dividing two** are `O` and the `(r_i, 0)`. Kind: PROVED. -/
theorem mem_range_twoTorsPt (hd : DistinctRoots r₁ r₂ r₃) (P : W.toAffine.Point)
    (hP : 2 • P = 0) : P ∈ Set.range (twoTorsPt W h1 h3 h2 h4 h6 hd) := by
  rcases P with _ | ⟨X, Y, h⟩
  · exact ⟨none, rfl⟩
  · have hneg : (Affine.Point.some X Y h : W.toAffine.Point) = -Affine.Point.some X Y h :=
      eq_neg_of_add_eq_zero_left (by rw [← two_nsmul]; exact hP)
    rw [Affine.Point.neg_some] at hneg
    have hY : Y = W.toAffine.negY X Y := by
      simp only [Affine.Point.some.injEq] at hneg
      exact hneg.2
    have hY0 : Y = 0 := by
      rw [Affine.negY, h1, h3] at hY
      have : (2 : F) * Y = 0 := by linear_combination hY
      rcases mul_eq_zero.1 this with h2' | h2'
      · exact absurd h2' two_ne_zero
      · exact h2'
    have heq := h.1
    rw [Affine.equation_iff, hY0, h1, h3, h2, h4, h6] at heq
    have hroot : (X - r₁) * (X - r₂) * (X - r₃) = 0 := by linear_combination -heq
    have hX : ∃ i, rootFam r₁ r₂ r₃ i = X := by
      rcases mul_eq_zero.1 hroot with h12 | h3'
      · rcases mul_eq_zero.1 h12 with h1' | h2'
        · exact ⟨0, by simp [rootFam, (sub_eq_zero.1 h1').symm]⟩
        · exact ⟨1, by simp [rootFam, (sub_eq_zero.1 h2').symm]⟩
      · exact ⟨2, by simp [rootFam, (sub_eq_zero.1 h3').symm]⟩
    obtain ⟨i, hi⟩ := hX
    refine ⟨some i, ?_⟩
    change Affine.Point.some _ _ _ = _
    simp only [Affine.Point.some.injEq]
    exact ⟨hi, hY0.symm⟩

omit [CharZero F] [DecidableEq F] in
/-- `twoTorsPt` is injective. Kind: PROVED. -/
theorem twoTorsPt_injective (hd : DistinctRoots r₁ r₂ r₃) :
    Function.Injective (twoTorsPt W h1 h3 h2 h4 h6 hd) := by
  intro a b hab
  rcases a with _ | i <;> rcases b with _ | j
  · rfl
  · exact absurd hab.symm (by simp [twoTorsPt])
  · exact absurd hab (by simp [twoTorsPt])
  · simp only [twoTorsPt, Affine.Point.some.injEq] at hab
    rw [rootFam_injective hd hab.1]

/-- **`#E(F)[2] = 4`** for a split cubic with distinct roots. Kind: PROVED. -/
theorem card_torsTwo_eq_four (hd : DistinctRoots r₁ r₂ r₃) :
    Nat.card (torsTwo W.toAffine.Point) = 4 := by
  let g : Option (Fin 3) → torsTwo W.toAffine.Point := fun a =>
    ⟨twoTorsPt W h1 h3 h2 h4 h6 hd a, by
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
      rcases a with _ | i
      · exact nsmul_zero 2
      · exact two_nsmul_some_zero W h1 h3 _⟩
  have hg : Function.Bijective g := by
    refine ⟨fun a b hab => twoTorsPt_injective W h1 h3 h2 h4 h6 hd (congrArg Subtype.val hab),
      fun P => ?_⟩
    obtain ⟨a, ha⟩ := mem_range_twoTorsPt W h1 h3 h2 h4 h6 hd P.1 P.2
    exact ⟨a, Subtype.ext ha⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_fin]

omit [DecidableEq F] in
/-- **Distinct roots give an elliptic curve**: `Δ = 16 ((r₁ − r₂)(r₁ − r₃)(r₂ − r₃))²`. Kind: PROVED. -/
theorem isElliptic_of_roots (hd : DistinctRoots r₁ r₂ r₃) : W.IsElliptic := by
  obtain ⟨d12, d13, d23⟩ := hd
  refine ⟨?_⟩
  have hΔ : W.Δ = 16 * ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, h1, h2, h3, h4, h6]
    ring
  rw [hΔ, isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 d12)
    (sub_ne_zero.2 d13)) (sub_ne_zero.2 d23)))

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount
