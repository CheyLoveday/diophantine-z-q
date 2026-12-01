import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoExpStarZD
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoLFun

/-!
# App E, lane (d): the (K3) value identity on the data-only zeta node `KatoZetaData`

The theorems of `AppEKatoK3`, `AppEKatoK3Anchor` and `AppEKatoLFun`, restated on lane (b)'s data-only
`KatoZetaData W M` (sub-namespace `ZD`). They take the shape facts as the hypothesis
`hDR : KatoDeRhamFacts Z` (a conjunct of lane (d)'s `P_d`; `f₀ ≠ 0` is its second component) instead of
fields of the node; the proofs are unchanged. All named links keep the classification of the earlier
editions (`KatoThm9_7`, `KatoThm6_6` PRINTED; `hcor` from `KatoTwistLinkAt` via `hcor_of_twistLink`;
`hE1` from lane (b)'s `katoZDE1_hE1`; `hper`, `hδ`, `heB`, `hΩ`, `KatoPeriodCompat` TRANSCRIPTION;
`KatoLFunIdentity` OPEN; `hsF` from `smoothing_eq_rat`).
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar.ZD

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular TensorProduct

section System

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- `per_f` of `f₀ ⊗ s` is `ι(s) · per_f(f₀)`. -/
theorem perC_tmul (Z : KatoZetaData W M) (m : ℕ) (ι : CyclotomicField m ℚ →ₐ[ℚ] ℂ)
    (x : Z.Sf) (y : CyclotomicField m ℚ) : perC Z m ι (x ⊗ₜ[ℚ] y) = (ι y) • Z.perf x := by
  simp [perC]

/-- **The value identity behind (K3)** (PROVED from Kato's Theorems 9.7 and 6.6 and the named
links; see the module docstring for the classification). -/
theorem k3Value_eq_of_kato (Z : KatoZetaData W M) (hDR : KatoDeRhamFacts Z) (h97 : KatoThm9_7 Z)
    (h66 : KatoThm6_6 Z)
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
  obtain ⟨q, hqκ, hβ⟩ := exists_rat_of_smul_tmul (tmul_ne_zero_of_ne_zero hDR.2.1 hs) hcor'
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
theorem dexp_eq_zero_iff_of_kato (Z : KatoZetaData W M) (hDR : KatoDeRhamFacts Z) (h97 : KatoThm9_7 Z)
    (h66 : KatoThm6_6 Z)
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
  rw [k3Value_eq_of_kato Z hDR h97 h66 D c d ξ S hS h2S hcdS hcd6 hdN hcN hdN' χ χℚ hχ ι hι h s hs σ bε
    hper hδ heB hΩ sF hsF Lst lh hLval x cE FE0 unused N κ hcor hE1]
  exact value_eq_zero_iff cE FE0 unused N sF bε lh Lst h hFE0 hN hq hsF0 hbε hlh hh

end System

section System2

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The value identity behind (K3), with the value normalization derived** (PROVED). It holds
under Kato's Theorems 9.7 and 6.6, the coordinate links `hcor` and `hE1`, the period data `hper`,
`hδ`, `heB`, `hΩ`, the anchor `hanchor`, the `L`-function identity `hLfun` and the period comparison
`hperL`: for some sign `ε = ±1`, `x = k3Value c_E F_E(0) unused N s_F b_ε (P / (r ε)) L_*(h) h`. -/
theorem k3Value_eq_of_kato_anchor (Z : KatoZetaData W M) (hDR : KatoDeRhamFacts Z) (h97 : KatoThm9_7 Z)
    (h66 : KatoThm6_6 Z)
    (D : ℕ) [NeZero D] (c d : ℤ) (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ)
    (hS : SideS W D S) (h2S : 2 ∈ S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (hcd6 : Int.gcd (c * d) 6 = 1) (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N])
    (hdN' : d ≡ 1 [ZMOD W.N])
    (χ : DirichletCharacter ℂ D) (χℚ : (ZMod D)ˣ → ℚ) (hχ : ∀ b : (ZMod D)ˣ, χ b = (χℚ b : ℂ))
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (h : ℤ) (hh : h ≠ 0) (s : CyclotomicField D ℚ) (hs : s ≠ 0)
    (hs2 : s ^ 2 = (h : CyclotomicField D ℚ))
    (σ : Bool) (bε : ℚ)
    (hper : pmPart Z (χ (-1)) (Z.perf Z.f₀) = Z.Ωper σ • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (hδ : pmPart Z (χ (-1)) ((1 : ℂ) ⊗ₜ[ℚ] Z.δ ξ) = (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (heB : Z.eB σ ≠ 0) (hΩ : Z.Ωper σ ≠ 0)
    (sF : ℚ) (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) = (sF : ℂ))
    (Lst : ℚ) (F1 : ℂ) (ΩL : ℝ) (hΩL : ΩL ≠ 0) (P r : ℚ) (hr : r ≠ 0)
    (hanchor : ((Lst : ℚ) : ℂ) = (Real.sqrt |(h : ℝ)| : ℂ) * F1 / (ΩL : ℂ))
    (hLfun : Z.LS S D χ = F1 * (P : ℂ))
    (hperL : Z.Ωper σ = (r : ℂ) * (ΩL : ℂ) * (if 0 < h then 1 else Complex.I))
    (x : ℚ_[2]) (cE : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (κ : ℚ_[2])
    (hcor : κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s)) =
      ∑ b : (ZMod D)ˣ, χℚ b • (LinearMap.lTensor ℚ_[2]
        (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (Z.expStarF D (Z.zloc D c d ξ S)))
    (hE1 : x = ((2 : ℚ_[2]) ^ cE)⁻¹ * FE0 * (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) * κ) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ x = k3Value cE FE0 unused N sF bε (P / (r * ε)) Lst h := by
  have hιs2 : (ι s) ^ 2 = (h : ℂ) := by
    rw [← map_pow, hs2, map_intCast]
  obtain ⟨ε, hε, hL⟩ := lval_of_anchor (Z.LS S D χ) (Z.Ωper σ) (ι s) F1 ΩL Lst P r h hh hr hΩL
    hanchor hLfun hperL hιs2
  refine ⟨ε, hε, ?_⟩
  exact k3Value_eq_of_kato Z hDR h97 h66 D c d ξ S hS h2S hcdS hcd6 hdN hcN hdN' χ χℚ hχ ι hι h s hs σ bε
    hper hδ heB hΩ sF hsF Lst (P / (r * ε)) hL x cE FE0 unused N κ hcor hE1

/-- **`KatoPeriodCompat`**: Kato's periods `Ω_K^±` are fixed nonzero rational multiples of the
central normalization's periods `Ω_p, Ω_m > 0`, namely `Ω_K^+ = r₊ · Ω_p` and `Ω_K^- = r₋ · Ω_m · i`.
`r₊, r₋` are quantified before the twist parameter. This is TRANSCRIPTION: tex 7137–7139 chooses the
original de Rham generator "so that its Betti period on this line is `Ω_E^ε e_B^ε`, absorbing a fixed
rational comparison in `b_ε`", and tex 7146 fixes the convention `Ω_E^- = i|Ω_E^-|`. The `v₂(r_±)` shift
`ε_rec` by a constant independent of `h` (`padicValRat_lh`). -/
def KatoPeriodCompat (Z : KatoZetaData W M) (Ωp Ωm : ℝ) : Prop :=
  ∃ rp rm : ℚ, rp ≠ 0 ∧ rm ≠ 0 ∧ Z.Ωper true = (rp : ℂ) * (Ωp : ℂ) ∧
    Z.Ωper false = (rm : ℂ) * (Ωm : ℂ) * Complex.I

/-- From `KatoPeriodCompat`, the period comparison `hperL` of `k3Value_eq_of_kato_anchor` holds for
every `h` with the sign `σ = decide (0 < h)`, uniformly in `h` (PROVED). -/
theorem hperL_of_compat (Z : KatoZetaData W M) (Ωp Ωm : ℝ) (hc : KatoPeriodCompat Z Ωp Ωm) :
    ∃ rp rm : ℚ, rp ≠ 0 ∧ rm ≠ 0 ∧ ∀ h : ℤ,
      Z.Ωper (decide (0 < h)) = (((if 0 < h then rp else rm : ℚ)) : ℂ) *
        (((if 0 < h then Ωp else Ωm : ℝ)) : ℂ) * (if 0 < h then 1 else Complex.I) := by
  obtain ⟨rp, rm, hrp, hrm, hp, hm⟩ := hc
  refine ⟨rp, rm, hrp, hrm, fun h => ?_⟩
  by_cases hh : 0 < h
  · simp only [hh, decide_true, ite_true, mul_one]
    exact hp
  · simp only [hh, decide_false, ite_false]
    exact hm

end System2

section System3

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The `L`-function identity** (OPEN, one named input; see the module docstring): Kato's
`S`-truncated twisted value is `L(E^h, 1)` times the Euler factors at `S`,
`L_S(f, χ_h, 1) = L(E^h, 1) · ∏_{p ∈ S} N_p(W_h)/p`. -/
def KatoLFunIdentity (Z : KatoZetaData W M) (S : Finset ℕ) (D : ℕ) (χ : DirichletCharacter ℂ D)
    (F1 : ℂ) (Wh : WeierstrassCurve ℤ) : Prop :=
  Z.LS S D χ = F1 * ((eulerAtS Wh S : ℚ) : ℂ)

/-- **The value identity behind (K3)**, with `hLval` reduced to the anchor, `KatoPeriodCompat`-type
period comparison and the named `L`-function identity, and with the Euler factor `P = eulerAtS W_h S`
positive (PROVED). -/
theorem k3Value_eq_of_kato_lfun (Z : KatoZetaData W M) (hDR : KatoDeRhamFacts Z) (h97 : KatoThm9_7 Z)
    (h66 : KatoThm6_6 Z)
    (D : ℕ) [NeZero D] (c d : ℤ) (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ)
    (hS : SideS W D S) (h2S : 2 ∈ S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (hcd6 : Int.gcd (c * d) 6 = 1) (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N])
    (hdN' : d ≡ 1 [ZMOD W.N])
    (χ : DirichletCharacter ℂ D) (χℚ : (ZMod D)ˣ → ℚ) (hχ : ∀ b : (ZMod D)ˣ, χ b = (χℚ b : ℂ))
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (h : ℤ) (hh : h ≠ 0) (s : CyclotomicField D ℚ) (hs : s ≠ 0)
    (hs2 : s ^ 2 = (h : CyclotomicField D ℚ))
    (σ : Bool) (bε : ℚ)
    (hper : pmPart Z (χ (-1)) (Z.perf Z.f₀) = Z.Ωper σ • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (hδ : pmPart Z (χ (-1)) ((1 : ℂ) ⊗ₜ[ℚ] Z.δ ξ) = (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (heB : Z.eB σ ≠ 0) (hΩ : Z.Ωper σ ≠ 0)
    (sF : ℚ) (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) = (sF : ℂ))
    (Lst : ℚ) (F1 : ℂ) (ΩL : ℝ) (hΩL : ΩL ≠ 0) (Wh : WeierstrassCurve ℤ) (r : ℚ) (hr : r ≠ 0)
    (hanchor : ((Lst : ℚ) : ℂ) = (Real.sqrt |(h : ℝ)| : ℂ) * F1 / (ΩL : ℂ))
    (hLfun : KatoLFunIdentity Z S D χ F1 Wh)
    (hperL : Z.Ωper σ = (r : ℂ) * (ΩL : ℂ) * (if 0 < h then 1 else Complex.I))
    (x : ℚ_[2]) (cE : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (κ : ℚ_[2])
    (hcor : κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s)) =
      ∑ b : (ZMod D)ˣ, χℚ b • (LinearMap.lTensor ℚ_[2]
        (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (Z.expStarF D (Z.zloc D c d ξ S)))
    (hE1 : x = ((2 : ℚ_[2]) ^ cE)⁻¹ * FE0 * (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) * κ) :
    0 < eulerAtS Wh S ∧ ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      x = k3Value cE FE0 unused N sF bε (eulerAtS Wh S / (r * ε)) Lst h :=
  ⟨eulerAtS_pos Wh S hS.2.1,
    k3Value_eq_of_kato_anchor Z hDR h97 h66 D c d ξ S hS h2S hcdS hcd6 hdN hcN hdN' χ χℚ hχ ι hι h hh s hs
      hs2 σ bε hper hδ heB hΩ sF hsF Lst F1 ΩL hΩL (eulerAtS Wh S) r hr hanchor hLfun hperL x cE FE0
      unused N κ hcor hE1⟩

end System3

end ZInQ.Manuscript.RC.Even.ExpStar.ZD
