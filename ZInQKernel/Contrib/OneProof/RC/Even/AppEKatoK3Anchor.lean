import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoK3
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoPeriods

/-!
# App E, lane (d): the value identity behind (K3) with the value normalization derived

`k3Value_eq_of_kato` took the value normalization `hLval` as a named link. Here it is derived by
`lval_of_anchor` from:
* `hanchor`: the anchor of the central normalization, `L_*(h) = √|h| · L(E^h, 1) / Ω_L^±`;
* `hLfun`: the `L`-function identity `L_S(f, χ_h, 1) = L(E^h, 1) · P` with `P ∈ ℚ`. This comes from
  modularity and twisting (lane (a)'s quotation) plus the Euler factors at `S`; it is OPEN until those
  are supplied;
* `hper`: `KatoPeriodCompat`, `Ω_K^ε = r · Ω_L^± · (1 or i)` with `r ∈ ℚ^×`. This is TRANSCRIPTION: the
  choice of the de Rham generator, tex 7137–7139;
* `hs2`: `s² = h` in `ℚ(ζ_D)`.

The omitted local factor is then `ℓ_h = P / (r ε)` with `ε = ±1`, and `v₂ ℓ_h = v₂ P − v₂ r`
(`padicValRat_lh`).
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular TensorProduct

/-- **The smoothing factor of Theorem 6.6 at a rational-valued character is rational** (PROVED):
`(c² − c χ̄(c))(d² − d χ̄(d)) = (c² − c q_c)(d² − d q_d)` when `χ(c) = q_c`, `χ(d) = q_d` are rational. -/
theorem smoothing_eq_rat {D : ℕ} (χ : DirichletCharacter ℂ D) (c d : ℤ) (qc qd : ℚ)
    (hc : χ (c : ZMod D) = (qc : ℂ)) (hd : χ (d : ZMod D) = (qd : ℂ)) :
    ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
        ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) =
      (((c ^ 2 - c * qc) * (d ^ 2 - d * qd) : ℚ) : ℂ) := by
  rw [hc, hd, map_ratCast, map_ratCast]
  push_cast
  ring

section System

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The value identity behind (K3), with the value normalization derived** (PROVED). It holds
under Kato's Theorems 9.7 and 6.6, the coordinate links `hcor` and `hE1`, the period data `hper`,
`hδ`, `heB`, `hΩ`, the anchor `hanchor`, the `L`-function identity `hLfun` and the period comparison
`hperL`: for some sign `ε = ±1`, `x = k3Value c_E F_E(0) unused N s_F b_ε (P / (r ε)) L_*(h) h`. -/
theorem k3Value_eq_of_kato_anchor (Z : KatoZetaSystem W M) (h97 : KatoThm9_7 Z) (h66 : KatoThm6_6 Z)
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
  exact k3Value_eq_of_kato Z h97 h66 D c d ξ S hS h2S hcdS hcd6 hdN hcN hdN' χ χℚ hχ ι hι h s hs σ bε
    hper hδ heB hΩ sF hsF Lst (P / (r * ε)) hL x cE FE0 unused N κ hcor hE1

/-- **`KatoPeriodCompat`**: Kato's periods `Ω_K^±` are fixed nonzero rational multiples of the
central normalization's periods `Ω_p, Ω_m > 0`, namely `Ω_K^+ = r₊ · Ω_p` and `Ω_K^- = r₋ · Ω_m · i`.
`r₊, r₋` are quantified before the twist parameter. This is TRANSCRIPTION: tex 7137–7139 chooses the
original de Rham generator "so that its Betti period on this line is `Ω_E^ε e_B^ε`, absorbing a fixed
rational comparison in `b_ε`", and tex 7146 fixes the convention `Ω_E^- = i|Ω_E^-|`. The `v₂(r_±)` shift
`ε_rec` by a constant independent of `h` (`padicValRat_lh`). -/
def KatoPeriodCompat (Z : KatoZetaSystem W M) (Ωp Ωm : ℝ) : Prop :=
  ∃ rp rm : ℚ, rp ≠ 0 ∧ rm ≠ 0 ∧ Z.Ωper true = (rp : ℂ) * (Ωp : ℂ) ∧
    Z.Ωper false = (rm : ℂ) * (Ωm : ℂ) * Complex.I

/-- From `KatoPeriodCompat`, the period comparison `hperL` of `k3Value_eq_of_kato_anchor` holds for
every `h` with the sign `σ = decide (0 < h)`, uniformly in `h` (PROVED). -/
theorem hperL_of_compat (Z : KatoZetaSystem W M) (Ωp Ωm : ℝ) (hc : KatoPeriodCompat Z Ωp Ωm) :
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

end System

end ZInQ.Manuscript.RC.Even.ExpStar
