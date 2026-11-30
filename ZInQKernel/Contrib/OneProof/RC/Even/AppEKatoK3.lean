import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoExpStar
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarK3
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Module.Rat

/-!
# App E, lane (d): the value identity behind (K3), from Kato's Theorems 9.7 and 6.6

Tex 7108–7204 (paragraph 6, "Central trace and period normalization"). With the retained class `z` and
its dual exponential `x = exp* (loc₂ z)` in the basis `f₀ ⊗ √h e_χ`:

* (E.1) at `t = 0` and the corestriction/twist compatibility of `exp*` give
  `x = 2^{-c_E} · F_E(0) · ∏_{q unused} (N_q / q) · κ`, where `κ` is the coordinate of
  `Σ_b χ(b) σ_b (exp*_f z_D)` in the basis `f₀ ⊗ √h` (tex 7109–7124, (K12), 7163–7168);
* Theorem 9.7 identifies `exp*_f z_D` with the de Rham zeta element `z_D^{dR}`;
* Theorem 6.6 evaluates `Σ_b χ(b) per_f(σ_b z_D^{dR})^ε = L_S(f, χ, 1) · γ^ε` (K13);
* the period normalization `per_f(f₀)^ε = Ω^ε e_B^ε`, `δ(f, 1, ξ)^ε = b_ε e_B^ε` (tex 7128–7139) and the
  value normalization `L_S(f, χ, 1) / (Ω^ε √h) = (L_*(h)/h) · ℓ_h` (tex 7144–7153, 7175–7186) give (K14).

`k3Value_eq_of_kato` (PROVED from the hypotheses below): `x = k3Value c_E F_E(0) unused N s_F b_ε ℓ_h L_*(h) h`,
so `valuation_value_eq`, `value_eq_zero_iff` and `abs_epsRec_le` give (K3), the zero assertion and `recBd`.

Hypotheses and their classification:
* `KatoThm9_7 Z`, `KatoThm6_6 Z` — PRINTED (verbatim in their docstrings);
* `hcor` — the coordinate link: (E.1) at `t = 0` (lane (b)) and "Dual exponential commutes with
  corestriction, whose de Rham map is field trace" (tex 7119–7121). The Galois-side content is PROVED
  natively in abstract form (`Transversal.expStar_corH1`, `Twist.cor0Fun_of`): `exp*` is defined as in
  Kato §9.3 as `(ℓ ∪ −)⁻¹ ∘ ι_*`, the bijectivity of the cup product with `log χ_cyclo` being Berger,
  Documenta Math. Extra Volume Kato (2003), Prop. II.5, p. 116 ("If V is a de Rham representation, then
  the map from D_dR(V) to H¹(K, B_dR ⊗_{ℚ_p} V) defined by x ↦ [g ↦ log(χ(ḡ))x] is an isomorphism, and
  the dual exponential map exp*_{V*(1)} : H¹(K, V) → D_dR(V) is equal to the composition of the map
  H¹(K, V) → H¹(K, B_dR ⊗_{ℚ_p} V) with the inverse of this isomorphism", "valid for any field K").
  TRANSCRIPTION (ours): the identification of Kato's semilocal `H¹(ℚ(ζ_D) ⊗ ℚ₂, V)` with the group
  cohomology of the abstract model, of `H⁰(G_L, B_dR ⊗ V)` with `S(f) ⊗ L` (Kato §9.4) on which the
  corestriction `Σ_{g ∈ G/G'} g` is the field trace, and of the `χ`-component with the coefficient of `e_χ`;
* `hper`, `hδ` — the period normalization (data choices of tex 7128–7139: `e_B^ε`, `b_ε`, `f₀`);
* `hLval` — the value normalization `L_S(f, χ, 1) = Ω^ε ι(√h) (L_*(h)/h) ℓ_h` (tex 7175–7186, with
  `L_S` for `S = prime(2Nd)`, the omitted factors at `2N` collected in `ℓ_h` and those at `d` trivial for
  the chosen smoothing): TRANSCRIPTION / OPEN (complex-analytic normalization, not formalized);
* `hsF` — the smoothing factor of Theorem 6.6 at the quadratic character is the rational `s_F`.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular TensorProduct

/-! ## Linear algebra over `ℚ` -/

/-- A nonzero vector has a nonzero coordinate (PROVED). -/
theorem exists_repr_ne_zero {ι X : Type u} [AddCommGroup X] [Module ℚ X] (b : Module.Basis ι ℚ X)
    {v : X} (hv : v ≠ 0) : ∃ i, b.repr v i ≠ 0 := by
  by_contra hcon
  apply hv
  apply b.ext_elem
  intro i
  rw [map_zero, Finsupp.zero_apply]
  by_contra hi
  exact hcon ⟨i, hi⟩

/-- In `ℚ₂ ⊗ X`, if `κ • (1 ⊗ v) = 1 ⊗ w` with `v ≠ 0`, then `κ` is rational and `w = κ v`
(PROVED). -/
theorem exists_rat_of_smul_tmul {X : Type u} [AddCommGroup X] [Module ℚ X] {v w : X} (hv : v ≠ 0)
    {κ : ℚ_[2]} (h : κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] v) = (1 : ℚ_[2]) ⊗ₜ[ℚ] w) :
    ∃ q : ℚ, (q : ℚ_[2]) = κ ∧ w = q • v := by
  classical
  set b := Module.Free.chooseBasis ℚ X
  set B := Algebra.TensorProduct.basis ℚ_[2] b
  have hr := congrArg B.repr h
  rw [map_smul, Algebra.TensorProduct.basis_repr_tmul, Algebra.TensorProduct.basis_repr_tmul,
    one_smul, one_smul] at hr
  have hcoord : ∀ j, κ * ((b.repr v j : ℚ) : ℚ_[2]) = ((b.repr w j : ℚ) : ℚ_[2]) := by
    intro j
    have := congrArg (fun f => f j) hr
    simpa [Finsupp.mapRange_apply] using this
  obtain ⟨i, hi⟩ := exists_repr_ne_zero b hv
  refine ⟨b.repr w i / b.repr v i, ?_, ?_⟩
  · have hi' : ((b.repr v i : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hi
    rw [Rat.cast_div, ← hcoord i, mul_div_assoc, div_self hi', mul_one]
  · apply b.ext_elem
    intro j
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    apply Rat.cast_injective (α := ℚ_[2])
    have hi' : ((b.repr v i : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hi
    have hκ : κ = ((b.repr w i : ℚ) : ℚ_[2]) / ((b.repr v i : ℚ) : ℚ_[2]) := by
      rw [← hcoord i, mul_div_assoc, div_self hi', mul_one]
    push_cast
    rw [← hcoord j, hκ]

/-- `1 ⊗ v ≠ 0` in `ℂ ⊗ V` for `v ≠ 0` (PROVED). -/
theorem one_tmul_ne_zero {V : Type u} [AddCommGroup V] [Module ℚ V] {v : V} (hv : v ≠ 0) :
    (1 : ℂ) ⊗ₜ[ℚ] v ≠ 0 := by
  classical
  set b := Module.Free.chooseBasis ℚ V
  obtain ⟨i, hi⟩ := exists_repr_ne_zero b hv
  intro h0
  have := congrArg (fun y => (Algebra.TensorProduct.basis ℂ b).repr y i) h0
  simp only [Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply, map_zero,
    Finsupp.zero_apply] at this
  exact hi ((map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp this)

/-- `x ⊗ y ≠ 0` in `X ⊗ Y` for nonzero `x, y` (PROVED). -/
theorem tmul_ne_zero_of_ne_zero {X Y : Type u} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y]
    [Module ℚ Y] {x : X} {y : Y} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[ℚ] y ≠ 0 := by
  classical
  set b := Module.Free.chooseBasis ℚ X
  set c := Module.Free.chooseBasis ℚ Y
  obtain ⟨i, hi⟩ := exists_repr_ne_zero b hx
  obtain ⟨j, hj⟩ := exists_repr_ne_zero c hy
  intro h0
  have := congrArg (fun t => (b.tensorProduct c).repr t (i, j)) h0
  simp only [Module.Basis.tensorProduct_repr_tmul_apply, map_zero, Finsupp.zero_apply,
    smul_eq_mul] at this
  exact mul_ne_zero hj hi this

section System

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- `per_f` of `f₀ ⊗ s` is `ι(s) · per_f(f₀)`. -/
theorem perC_tmul (Z : KatoZetaSystem W M) (m : ℕ) (ι : CyclotomicField m ℚ →ₐ[ℚ] ℂ)
    (x : Z.Sf) (y : CyclotomicField m ℚ) : perC Z m ι (x ⊗ₜ[ℚ] y) = (ι y) • Z.perf x := by
  simp [perC]

/-- **The value identity behind (K3)** (PROVED from Kato's Theorems 9.7 and 6.6 and the named
links; see the module docstring for the classification). -/
theorem k3Value_eq_of_kato (Z : KatoZetaSystem W M) (h97 : KatoThm9_7 Z) (h66 : KatoThm6_6 Z)
    (D : ℕ) [NeZero D] (c d : ℤ) (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ)
    (hS : SideS W D S) (h2S : 2 ∈ S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (hcd6 : Int.gcd (c * d) 6 = 1) (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N])
    (hdN' : d ≡ 1 [ZMOD W.N])
    (χ : DirichletCharacter ℂ D) (χℚ : (ZMod D)ˣ → ℚ) (hχ : ∀ b : (ZMod D)ˣ, χ b = (χℚ b : ℂ))
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (h : ℤ) (s : CyclotomicField D ℚ) (hs : s ≠ 0)
    (σ : Bool) (bε : ℚ)
    (hper : pmPart Z (χ (-1)) (Z.perf Z.f₀) = Z.Ωper σ • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (hδ : pmPart Z (χ (-1)) ((1 : ℂ) ⊗ₜ[ℚ] Z.δ ξ) = (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (heB : Z.eB σ ≠ 0) (hΩ : Z.Ωper σ ≠ 0)
    (sF : ℚ) (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) = (sF : ℂ))
    (Lst lh : ℚ) (hLval : Z.LS S D χ = Z.Ωper σ * ι s * ((Lst / h * lh : ℚ) : ℂ))
    (x : ℚ_[2]) (cE : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (κ : ℚ_[2])
    (hcor : κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s)) =
      ∑ b : (ZMod D)ˣ, χℚ b • (LinearMap.lTensor ℚ_[2]
        (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (Z.expStarF D (Z.zloc D c d ξ S)))
    (hE1 : x = ((2 : ℚ_[2]) ^ cE)⁻¹ * FE0 * (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) * κ) :
    x = k3Value cE FE0 unused N sF bε lh Lst h := by
  -- Theorem 9.7 at level `D`
  have h97D := h97 D c d ξ S (Nat.one_le_iff_ne_zero.mpr (NeZero.ne D)) hS h2S hcdS hcd6 hdN
  set βχ : TensorProduct ℚ Z.Sf (CyclotomicField D ℚ) :=
    ∑ b : (ZMod D)ˣ, χℚ b • LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap (Z.zdR D c d ξ S)
    with hβχ
  have hcor' : κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s)) = (1 : ℚ_[2]) ⊗ₜ[ℚ] βχ := by
    rw [hcor, h97D, hβχ, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.lTensor_tmul, TensorProduct.tmul_smul]
  -- `κ` is rational and `βχ = κ · (f₀ ⊗ s)`
  obtain ⟨q, hqκ, hβ⟩ := exists_rat_of_smul_tmul (tmul_ne_zero_of_ne_zero Z.f₀_ne hs) hcor'
  -- Theorem 6.6 at level `D`
  have h66D := h66 D ξ S c d χ ι hι hS hcdS hdN hcN hdN'
  -- the left side of 6.6 is `pmPart (per βχ)`
  have hterm : ∀ b : (ZMod D)ˣ, χ b • pmPart Z (χ (-1))
      (perC Z D ι (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap (Z.zdR D c d ξ S))) =
      pmPart Z (χ (-1)) (perC Z D ι
        (χℚ b • LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap (Z.zdR D c d ξ S))) := by
    intro b
    rw [hχ b, map_smul (perC Z D ι), ← map_smul (pmPart Z (χ (-1))), Rat.cast_smul_eq_qsmul]
  have hLHS : ∑ b : (ZMod D)ˣ, χ b • pmPart Z (χ (-1))
      (perC Z D ι (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap (Z.zdR D c d ξ S))) =
      pmPart Z (χ (-1)) (perC Z D ι βχ) := by
    rw [Finset.sum_congr rfl fun b _ => hterm b, hβχ, map_sum, map_sum]
  have hβq : perC Z D ι βχ = ((q : ℂ) * ι s) • Z.perf Z.f₀ := by
    rw [hβ, map_smul, perC_tmul, ← Rat.cast_smul_eq_qsmul ℂ, smul_smul]
  have h66' := h66D
  rw [hLHS, hβq, map_smul, hper, smul_smul, map_smul, hδ, smul_smul, smul_smul, hsF] at h66'
  have hsc := smul_left_injective ℂ (one_tmul_ne_zero heB) h66'
  have hιs : ι s ≠ 0 := (map_ne_zero ι).mpr hs
  rw [hLval] at hsc
  have hq1 : (q : ℂ) * (ι s * Z.Ωper σ) =
      (((Lst / h * lh : ℚ) : ℂ) * ((sF : ℂ) * (bε : ℂ))) * (ι s * Z.Ωper σ) := by
    linear_combination hsc
  have hq2 := mul_right_cancel₀ (mul_ne_zero hιs hΩ) hq1
  have hq3 : q = sF * bε * lh * (Lst / h) := by
    have : ((q : ℚ) : ℂ) = ((sF * bε * lh * (Lst / h) : ℚ) : ℂ) := by
      rw [hq2]; push_cast; ring
    exact_mod_cast this
  rw [hE1, ← hqκ, hq3]
  rfl

/-- **The dual exponential at the retained class vanishes exactly when `L_*(h) = 0`** (PROVED from
`k3Value_eq_of_kato` and `value_eq_zero_iff`; the hypotheses are those of `k3Value_eq_of_kato` together
with the nonvanishing of the fixed factors). This is the zero assertion of (K3). -/
theorem dexp_eq_zero_iff_of_kato (Z : KatoZetaSystem W M) (h97 : KatoThm9_7 Z) (h66 : KatoThm6_6 Z)
    (D : ℕ) [NeZero D] (c d : ℤ) (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ)
    (hS : SideS W D S) (h2S : 2 ∈ S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (hcd6 : Int.gcd (c * d) 6 = 1) (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N])
    (hdN' : d ≡ 1 [ZMOD W.N])
    (χ : DirichletCharacter ℂ D) (χℚ : (ZMod D)ˣ → ℚ) (hχ : ∀ b : (ZMod D)ˣ, χ b = (χℚ b : ℂ))
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (h : ℤ) (s : CyclotomicField D ℚ) (hs : s ≠ 0)
    (σ : Bool) (bε : ℚ)
    (hper : pmPart Z (χ (-1)) (Z.perf Z.f₀) = Z.Ωper σ • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (hδ : pmPart Z (χ (-1)) ((1 : ℂ) ⊗ₜ[ℚ] Z.δ ξ) = (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (heB : Z.eB σ ≠ 0) (hΩ : Z.Ωper σ ≠ 0)
    (sF : ℚ) (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) = (sF : ℂ))
    (Lst lh : ℚ) (hLval : Z.LS S D χ = Z.Ωper σ * ι s * ((Lst / h * lh : ℚ) : ℂ))
    (x : ℚ_[2]) (cE : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (κ : ℚ_[2])
    (hcor : κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s)) =
      ∑ b : (ZMod D)ˣ, χℚ b • (LinearMap.lTensor ℚ_[2]
        (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (Z.expStarF D (Z.zloc D c d ξ S)))
    (hE1 : x = ((2 : ℚ_[2]) ^ cE)⁻¹ * FE0 * (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) * κ)
    (hFE0 : FE0 ≠ 0) (hN : ∀ q ∈ unused, N q ≠ 0) (hq : ∀ q ∈ unused, q ≠ 0) (hsF0 : sF ≠ 0)
    (hbε : bε ≠ 0) (hlh : lh ≠ 0) (hh : h ≠ 0) :
    x = 0 ↔ Lst = 0 := by
  rw [k3Value_eq_of_kato Z h97 h66 D c d ξ S hS h2S hcdS hcd6 hdN hcN hdN' χ χℚ hχ ι hι h s hs σ bε
    hper hδ heB hΩ sF hsF Lst lh hLval x cE FE0 unused N κ hcor hE1]
  exact value_eq_zero_iff cE FE0 unused N sF bε lh Lst h hFE0 hN hq hsF0 hbε hlh hh

end System

end ZInQ.Manuscript.RC.Even.ExpStar
