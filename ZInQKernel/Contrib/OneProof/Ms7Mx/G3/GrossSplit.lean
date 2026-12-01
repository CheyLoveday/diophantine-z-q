import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.Gross
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.GKZ

/-!
# The orientation statement from the form classification and the Galois action on classes

Manuscript `diophantine_zq.tex`, the fixed orientations at `N` (tex 2914–2936).

The narrowed orientation statement `GrossHeegnerOrbitOrientationOdd K E p ι κ` is derived from one
input, the Galois action on the classes of Heegner points, and the form classification, which is
proved.

* `GKZOrientationClassification N Δ ϱ` (`GKZ.lean`, PROVED there as
  `gkzOrientationClassification`; Gross–Kohnen–Zagier, Math. Ann. 278 (1987), Ch. I §1, the
  injectivity half of the Proposition on p. 505): for `(N, Δ) = 1`, two forms of `𝒬⁰_{N,Δ,ϱ}` that
  are `SL₂(ℤ)`-equivalent are `Γ₀(N)`-equivalent.
* `GrossGaloisClassActionOdd K E p ι κ` (hypothesis predicate): for an imaginary quadratic field `K`
  of odd discriminant, `D_K` prime to `N`, Heegner forms `Q₀ = [A₀, B₀, C₀]` and `Q = [A, B, C]` of
  discriminant `D_K` with `B ≡ B₀ (mod 2N)`, and `y₀ ∈ E(ℚ̄)` with `ι(y₀) = φ(τ_{Q₀})`, some
  `g ∈ G_ℚ` fixing `K` and some Heegner form `Q₁` of discriminant `D_K`, with `B₁ ≡ B₀ (mod 2N)`
  and `Q₁` `SL₂(ℤ)`-equivalent to `Q`, have `ι(g y₀) = φ(τ_{Q₁})`. This is the action of
  `Gal(H/K)` on the Heegner points by ideal classes, trivial on the orientation: Gross–Zagier,
  Invent. Math. 84 (1986), Ch. II §1, p. 235, as background, with the proof referred to Gross,
  *Heegner points on X₀(N)*, 1984, pp. 87–106. These page readings are AI readings.

## Main results

* `GrossGaloisClassAction`, `GrossGaloisClassActionOdd` (definitions; the second is the input).
* `gkzForm_of_isHeegnerForm`, `sq_modEq_of_isHeegnerForm` (PROVED): a Heegner form with
  `B ≡ ϱ (mod 2N)` lies in `𝒬⁰_{N,Δ,ϱ}`, and `B₀² ≡ Δ (mod 4N)`.
* `cmPoint_formAct` (PROVED): for `A > 0`, `Δ < 0`, `B² − 4AC = Δ`, `γ ∈ SL₂(ℤ)` and `Q ∘ γ` with
  positive first coefficient, `τ_{Q∘γ} = γ⁻¹ τ_Q`.
* `weierPt_add_mem`, `phiAn_smul` (PROVED): the analytic parametrization is `Γ₀(N)`-invariant
  under `IsParamScale`.
* **`grossOdd_of_gkz`** (PROVED): the Galois action gives
  `GrossHeegnerOrbitOrientationOdd K E p ι κ`.

The proofs unfold `IsHeegnerForm`, `cmPoint`, `phiAn`, `weierPt` and `IsParamScale`.

Kinds: definitions and PROVED; one hypothesis predicate (`GrossGaloisClassActionOdd`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3

open NumberField WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixGroups UpperHalfPlane
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms2Heegner (GrossHeegnerOrbitOrientation)

/-! ### The Galois action on the classes of Heegner forms -/

section Rows

variable (K : Type) [Field K] [NumberField K]

/-- **The Galois action on the oriented Heegner points by classes** (Gross–Zagier, Invent. Math.
84 (1986), Ch. II §1, p. 235; Gross, *Heegner points on X₀(N)*, 1984): for `D_K` prime to `N`, if
`ι(y₀) = φ(τ_{A₀,B₀})` for a Heegner form `[A₀, B₀, C₀]` of discriminant `D_K`, then for every
Heegner form `[A, B, C]` of discriminant `D_K` with `B ≡ B₀ mod 2N` some `g ∈ G_ℚ` fixing `K` and
some Heegner form `[A₁, B₁, C₁]` of discriminant `D_K` with `B₁ ≡ B₀ mod 2N`, `SL₂(ℤ)`-equivalent
to `[A, B, C]`, have `ι(g y₀) = φ(τ_{A₁,B₁})`. Definition. -/
def GrossGaloisClassAction (E : WeierstrassCurve ℚ) (p : CSTParam E) (ι : Qbar →ₐ[ℚ] ℂ)
    (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K) : Prop :=
  Nat.Coprime (newformLevel E) (discr K).natAbs →
  ∀ (A B C' A₀ B₀ C₀ : ℤ),
    IsHeegnerForm (newformLevel E) (discr K * (1 : ℕ) ^ 2) A B C' →
    IsHeegnerForm (newformLevel E) (discr K * (1 : ℕ) ^ 2) A₀ B₀ C₀ →
    B ≡ B₀ [ZMOD 2 * (newformLevel E : ℤ)] →
    ∀ y₀ : (E.baseChange Qbar).toAffine.Point,
      Point.map (W' := E.toAffine) ι y₀ =
        phiAn E p.f p.Lat p.κ (cmPoint A₀ B₀ (discr K * (1 : ℕ) ^ 2)) →
      ∃ g : GalQ, FixesK κ g ∧ ∃ A₁ B₁ C₁ : ℤ,
        IsHeegnerForm (newformLevel E) (discr K * (1 : ℕ) ^ 2) A₁ B₁ C₁ ∧
        B₁ ≡ B₀ [ZMOD 2 * (newformLevel E : ℤ)] ∧
        (∃ γ : SL(2, ℤ), (A₁, B₁, C₁) = formAct (A, B, C') γ) ∧
        Point.map (W' := E.toAffine) ι (Point.map (W' := E.toAffine) (g : Qbar →ₐ[ℚ] Qbar) y₀) =
          phiAn E p.f p.Lat p.κ (cmPoint A₁ B₁ (discr K * (1 : ℕ) ^ 2))

/-- Hypothesis predicate (Gross–Zagier, Invent. Math. 84 (1986), Ch. II §1, p. 235, background;
proof in Gross, *Heegner points on X₀(N)*, 1984, pp. 87–106). **The Galois action on the classes
of oriented Heegner points, for an imaginary quadratic field of odd discriminant.** -/
def GrossGaloisClassActionOdd (E : WeierstrassCurve ℚ) (p : CSTParam E) (ι : Qbar →ₐ[ℚ] ℂ)
    (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K) : Prop :=
  GrossOddField K → GrossGaloisClassAction K E p ι κ

end Rows

/-! ### Heegner forms as forms of `𝒬⁰_{N,Δ,ϱ}` -/

section Forms

/-- **A Heegner form with `B ≡ ϱ (mod 2N)` lies in `𝒬⁰_{N,Δ,ϱ}`.** PROVED. -/
theorem gkzForm_of_isHeegnerForm {N : ℕ} {Δ A B C ϱ : ℤ} (h : IsHeegnerForm N Δ A B C)
    (hB : B ≡ ϱ [ZMOD 2 * N]) : GKZForm N Δ ϱ (A, B, C) := by
  obtain ⟨_, hNA, hD, hg⟩ := h
  refine ⟨hNA, hB, hD, ?_⟩
  obtain ⟨k, hk⟩ := hNA
  have hkA : A / (N : ℤ) ∣ A := by
    by_cases h0 : (N : ℤ) = 0
    · rw [hk, h0, zero_mul]
      exact dvd_zero _
    · rw [hk, Int.mul_ediv_cancel_left k h0]
      exact dvd_mul_left k _
  have h1 : (Int.gcd (Int.gcd (A / N) B) C : ℤ) ∣ A :=
    ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)).trans hkA
  have h2 : (Int.gcd (Int.gcd (A / N) B) C : ℤ) ∣ B :=
    (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)
  have h3 : (Int.gcd (Int.gcd (A / N) B) C : ℤ) ∣ C := Int.gcd_dvd_right _ _
  have h4 : Int.gcd (Int.gcd (A / N) B) C ∣ Int.gcd (Int.gcd A B) C :=
    Int.dvd_gcd (Int.natCast_dvd_natCast.2 (Int.dvd_gcd h1 h2)) h3
  rw [hg] at h4
  exact Nat.dvd_one.1 h4

/-- **`B₀² ≡ Δ (mod 4N)` for a Heegner form `[A₀, B₀, C₀]` of level `N` and discriminant `Δ`.**
PROVED. -/
theorem sq_modEq_of_isHeegnerForm {N : ℕ} {Δ A B C : ℤ} (h : IsHeegnerForm N Δ A B C) :
    B ^ 2 ≡ Δ [ZMOD 4 * N] := by
  obtain ⟨_, ⟨k, hk⟩, hD, _⟩ := h
  refine (Int.modEq_iff_dvd).2 ⟨-(k * C), ?_⟩
  rw [← hD, hk]
  ring

end Forms

/-! ### The CM point of a transformed form -/

section CMPoint

/-- The CM point as a complex number. PROVED. -/
theorem coe_cmPoint {A B Δ : ℤ} (hA : 0 < A) (hΔ : Δ < 0) :
    ((cmPoint A B Δ : ℍ) : ℂ) =
      (-(B : ℂ) + Complex.I * (Real.sqrt (-(Δ : ℝ)) : ℂ)) / (2 * (A : ℂ)) := by
  have hs : 0 < Real.sqrt (-(Δ : ℝ)) := Real.sqrt_pos.2 (by exact_mod_cast neg_pos.2 hΔ)
  have hA' : (0 : ℝ) < 2 * A := by exact_mod_cast mul_pos two_pos hA
  have him : 0 < ((-(B : ℂ) + Complex.I * (Real.sqrt (-(Δ : ℝ)) : ℂ)) / (2 * (A : ℂ))).im := by
    have e : (2 * (A : ℂ)) = ((2 * A : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.neg_im, Complex.intCast_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, neg_zero, zero_add]
    exact div_pos hs hA'
  unfold cmPoint
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd him h

/-- **The CM point of `Q ∘ γ` is `γ⁻¹` applied to the CM point of `Q`**: for `A > 0`, `Δ < 0`,
`B² − 4AC = Δ`, `γ ∈ SL₂(ℤ)` and `Q ∘ γ = [A', B', C']` with `A' > 0`,
`τ_{A',B'} = γ⁻¹ τ_{A,B}`. PROVED. -/
theorem cmPoint_formAct {A B C Δ : ℤ} (hA : 0 < A) (hΔ : Δ < 0) (hD : B ^ 2 - 4 * A * C = Δ)
    (γ : SL(2, ℤ)) (hA' : 0 < (formAct (A, B, C) γ).1) :
    cmPoint (formAct (A, B, C) γ).1 (formAct (A, B, C) γ).2.1 Δ = γ⁻¹ • cmPoint A B Δ := by
  rw [eq_inv_smul_iff]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_cmPoint hA' hΔ, coe_cmPoint hA hΔ]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  set S : ℂ := Complex.I * (Real.sqrt (-(Δ : ℝ)) : ℂ) with hSdef
  have hS : S ^ 2 = (B : ℂ) ^ 2 - 4 * A * C := by
    have h0 : (0 : ℝ) ≤ -(Δ : ℝ) := by exact_mod_cast (neg_pos.2 hΔ).le
    have e : ((Real.sqrt (-(Δ : ℝ)) : ℂ)) ^ 2 = ((-(Δ : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h0]
    rw [hSdef, mul_pow, Complex.I_sq, e, ← hD]
    push_cast
    ring
  have hdet : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hA0 : (2 * (A : ℂ)) ≠ 0 := by
    have : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    exact mul_ne_zero two_ne_zero this
  have hA'0 : (2 * ((formAct (A, B, C) γ).1 : ℂ)) ≠ 0 := by
    have : ((formAct (A, B, C) γ).1 : ℂ) ≠ 0 := by exact_mod_cast hA'.ne'
    exact mul_ne_zero two_ne_zero this
  set τ' : ℂ := (-((formAct (A, B, C) γ).2.1 : ℂ) + S) / (2 * ((formAct (A, B, C) γ).1 : ℂ))
    with hτ'def
  have hτ' : τ' * (2 * ((formAct (A, B, C) γ).1 : ℂ)) = -((formAct (A, B, C) γ).2.1 : ℂ) + S := by
    rw [hτ'def, div_mul_cancel₀ _ hA'0]
  have hden : (γ 1 0 : ℂ) * τ' + γ 1 1 ≠ 0 := by
    have hτim : 0 < τ'.im := by
      have := (cmPoint (formAct (A, B, C) γ).1 (formAct (A, B, C) γ).2.1 Δ).im_pos
      rwa [← UpperHalfPlane.coe_im, coe_cmPoint hA' hΔ] at this
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, Complex.zero_im] at him
    have hc : (γ 1 0 : ℝ) = 0 := by
      rcases mul_eq_zero.1 him with h | h
      · exact h
      · exact absurd h hτim.ne'
    have hc' : γ 1 0 = 0 := by exact_mod_cast hc
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, hc,
      zero_mul, sub_zero, zero_add, Complex.zero_re] at hre
    have hd' : γ 1 1 = 0 := by exact_mod_cast hre
    have h := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two, hc', hd', mul_zero, mul_zero, sub_zero] at h
    exact zero_ne_one h
  rw [div_eq_div_iff hden hA0]
  apply mul_left_cancel₀ hA'0
  simp only [formAct] at hτ' hA'0 ⊢
  push_cast at hτ' hA'0 ⊢
  linear_combination
    (2 * (A : ℂ) * (γ 0 0 : ℂ) - (-(B : ℂ) + S) * (γ 1 0 : ℂ)) * hτ' -
      (S * (2 * (A : ℂ) * (γ 0 0 : ℂ) + (B : ℂ) * (γ 1 0 : ℂ)) +
        (γ 1 0 : ℂ) * (4 * (A : ℂ) * (C : ℂ) - (B : ℂ) ^ 2)) * hdet -
      (γ 1 0 : ℂ) * hS

end CMPoint

/-! ### The analytic parametrization is `Γ₀(N)`-invariant -/

section Invariance

/-- **The Weierstrass point is periodic.** PROVED. -/
theorem weierPt_add_mem (E : WeierstrassCurve ℚ) {Lat : PeriodPair} (z : ℂ) {l : ℂ}
    (hl : l ∈ Lat.lattice) : weierPt E Lat (z + l) = weierPt E Lat z := by
  have h1 : Lat.weierstrassP (z + l) = Lat.weierstrassP z :=
    Lat.weierstrassP_add_coe z ⟨l, hl⟩
  have h2 : Lat.derivWeierstrassP (z + l) = Lat.derivWeierstrassP z :=
    Lat.derivWeierstrassP_add_coe z ⟨l, hl⟩
  have h3 : z + l ∈ Lat.lattice ↔ z ∈ Lat.lattice := add_mem_cancel_right hl
  unfold weierPt
  rw [h1, h2, h3]

/-- **The analytic parametrization is `Γ₀(N)`-invariant** under `IsParamScale`. PROVED. -/
theorem phiAn_smul {E : WeierstrassCurve ℚ} {N : ℕ} {f : ℍ → ℂ} {Lat : PeriodPair} {κ : ℂ}
    (h : IsParamScale N f Lat κ) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (τ : ℍ) :
    phiAn E f Lat κ (γ • τ) = phiAn E f Lat κ τ := by
  unfold phiAn
  have e : κ * eichlerPotential f (γ • τ) =
      κ * eichlerPotential f τ + κ * (eichlerPotential f (γ • τ) - eichlerPotential f τ) := by
    ring
  rw [e, weierPt_add_mem E _ (h.2 γ hγ τ)]

end Invariance

/-! ### The adapter -/

section Adapter

variable {K : Type} [Field K] [NumberField K]

/-- **The orientation statement from the Galois action on classes.** For `K` imaginary quadratic
of odd discriminant, the Galois action gives `g` and a form `Q₁` `SL₂(ℤ)`-equivalent to `Q` with
the orientation of `Q₀`; the form classification (`gkzOrientationClassification`, PROVED) makes
`Q₁` `Γ₀(N)`-equivalent to `Q`, `Q₁ = Q ∘ γ` with `γ ∈ Γ₀(N)`; then `τ_{Q₁} = γ⁻¹ τ_Q` and
`φ(τ_{Q₁}) = φ(τ_Q)`. PROVED. -/
theorem grossOdd_of_gkz {E : WeierstrassCurve ℚ} {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} (hG : GrossGaloisClassActionOdd K E p ι κ) :
    GrossHeegnerOrbitOrientationOdd K E p ι κ := by
  intro hK hcop A B C' A₀ B₀ C₀ hH hH₀ hB y₀ hy₀
  obtain ⟨g, hg, A₁, B₁, C₁, hH₁, hB₁, hγ, hy₁⟩ := hG hK hcop A B C' A₀ B₀ C₀ hH hH₀ hB y₀ hy₀
  refine ⟨g, hg, hy₁.trans ?_⟩
  have hΔ : discr K * (1 : ℕ) ^ 2 = discr K := by simp
  have hN0 : 0 < newformLevel E := by
    rcases Nat.eq_zero_or_pos (newformLevel E) with h0 | h0
    · exfalso
      have hd := hH.2.1
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hd
      exact hH.1.ne' hd
    · exact h0
  have hcop' : Nat.Coprime (newformLevel E) (discr K * (1 : ℕ) ^ 2).natAbs := by
    rw [hΔ]
    exact hcop
  have hΔ0 : discr K * (1 : ℕ) ^ 2 < 0 := by
    rw [hΔ]
    exact hK.2.1
  obtain ⟨γ', hγ'0, hQ⟩ := gkzOrientationClassification (newformLevel E) (discr K * (1 : ℕ) ^ 2)
    B₀ hN0 hcop' (sq_modEq_of_isHeegnerForm hH₀) (A, B, C') (A₁, B₁, C₁)
    (gkzForm_of_isHeegnerForm hH hB) (gkzForm_of_isHeegnerForm hH₁ hB₁) hγ
  have hA₁ : 0 < (formAct (A, B, C') γ').1 := by
    rw [← hQ]
    exact hH₁.1
  have hτ := cmPoint_formAct hH.1 hΔ0 hH.2.2.1 γ' hA₁
  rw [← hQ] at hτ
  change cmPoint A₁ B₁ (discr K * (1 : ℕ) ^ 2) = γ'⁻¹ • cmPoint A B (discr K * (1 : ℕ) ^ 2) at hτ
  rw [hτ, phiAn_smul p.hκ (Subgroup.inv_mem _ hγ'0)]

end Adapter

end ZInQ.Contrib.OneProof.Ms7Mx.G3
