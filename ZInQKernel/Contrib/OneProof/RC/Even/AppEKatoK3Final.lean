import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoK3Xi
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoEulerMinimal

/-!
# App E, lane (d): the (K3) value identity in its assembly form

This file assembles the (K3) value identity for the combination class (`k3Value_eq_of_kato_xi_lfun`)
with the wiring the receivers need:
* the shape facts from Kato §6.3 as printed (`KatoDeRhamFacts2`, via `katoDeRhamFacts_of_printed`);
* the period comparison with its two rational factors fixed before `h` (`KatoPeriodCompatWith`);
* the **period sign link** (`KatoSignLink χ h : χ(−1) = sign h`, and `periodSign`): the Betti sign of
  Theorem 6.6, `± = χ(−1)`, is the sign of `h`, and the period used is `Ω^{sign h}`
  (`σ = decide (0 < h)`);
* the `L`-function identity on the model of the squarefree part `c` of `ℓh` (`KatoLFunIdentitySq`),
  which is minimal at every odd prime (`padicValInt_twistModel_Δ_lt`);
* the anchor of the central normalization, with the same `F 1` in the anchor and in the
  `L`-function identity.

Classification of the named inputs:
* `KatoThm9_7`, `KatoThm6_6`: PRINTED. Kato, Astérisque 295, Thm 9.7 (p. 189) and Thm 6.6 (p. 163),
  with (8.1.2)–(8.1.3) on p. 180, (5.1.1) on p. 152 and (5.2.1)–(5.2.2) on p. 153. The docstrings of
  `AppEKatoExpStar` / `AppEKatoExpStarZD` give "p. 185" for (8.1.2)–(8.1.3); the correct page is p. 180.
* `KatoDeRhamFacts2`: PRINTED (pp. 161–162), with the TRANSCRIPTION steps listed in
  `AppEKatoDeRhamFacts`.
* Theorem 9.7 enters as the single instance `h97₀` at the local class `zl₀`; at the constituents
  `zl₀` is lane (b)'s native level-`0` class `Zl.zlocLvlAt D′` (`D = 4D′`) and `h97₀` is lane (e)'s
  `KatoThm9_7Lvl` (PRINTED, Kato 9.7 at `m = 4D′` for the combination `ξ`).
* `katoTwistLinkOf` at the class `zl₀`: TRANSCRIPTION; the shared link file is lane (c)'s.
* `hE1`: lane (b)'s (E.1) at `t = 0`.
* `KatoSignLink χ h`: TRANSCRIPTION. For the quadratic character `χ_h` of `ℚ(√h)`, `χ_h(−1)` is the
  sign of `h`; `χ` is a parameter here.
* `KatoPeriodCompatWith`, `hper`, `hδ`, `heB`: TRANSCRIPTION (data choices, tex 7128–7146).
* `KatoLFunIdentitySq`: OPEN, a single named input. It needs BCDT's `L(E, s) = L(f, s)` for `E` and
  `E^h` (lane (a)'s quotation), the twist relation of traces (native, `natCard_point_ecurveTwist`), the
  local factors at `S = prime(2ND)` read off the minimal-at-odd-primes model (`twistModel c`, with the
  `p = 2` argument in `AppEKatoEulerMinimal`), and the identity theorem for the continuation at `s = 1`.
  Only the last is unformalized.
* `hanchor`: the receivers' `CentralNormalization.anchor`, at the same `F`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar.ZD

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
  TensorProduct

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The period sign link** (TRANSCRIPTION): `χ(−1) = sign h` for the quadratic character of the
twist by `h`. -/
def KatoSignLink {D : ℕ} (χ : DirichletCharacter ℂ D) (h : ℤ) : Prop :=
  χ (-1) = if 0 < h then 1 else -1

/-- Under the sign link, the `χ(−1)`-part is the `sign h`-part (PROVED). -/
theorem pmPart_of_signLink (Z : KatoZetaData W M) {D : ℕ} (χ : DirichletCharacter ℂ D) (h : ℤ)
    (hsign : KatoSignLink χ h) : pmPart Z (χ (-1)) = pmPart Z (if 0 < h then 1 else -1) := by
  rw [hsign]

/-- **`KatoPeriodCompat` with its rational factors exposed** (TRANSCRIPTION, tex 7137–7146):
`Ω_K^+ = r₊ Ω_p`, `Ω_K^- = r₋ Ω_m i`, `r₊, r₋ ∈ ℚ^×`. -/
def KatoPeriodCompatWith (Z : KatoZetaData W M) (Ωp Ωm : ℝ) (rp rm : ℚ) : Prop :=
  rp ≠ 0 ∧ rm ≠ 0 ∧ Z.Ωper true = (rp : ℂ) * (Ωp : ℂ) ∧
    Z.Ωper false = (rm : ℂ) * (Ωm : ℂ) * Complex.I

/-- `KatoPeriodCompat` is the existential form of `KatoPeriodCompatWith` (PROVED). -/
theorem katoPeriodCompat_iff (Z : KatoZetaData W M) (Ωp Ωm : ℝ) :
    KatoPeriodCompat Z Ωp Ωm ↔ ∃ rp rm : ℚ, KatoPeriodCompatWith Z Ωp Ωm rp rm :=
  Iff.rfl

/-- **The period sign lemma** (PROVED): with the factors fixed before `h`, the period of sign
`decide (0 < h)` is `r_h · Ω_h · (1 or i)` with `r_h = r_{sign h}`, `Ω_h = Ω_{sign h}`. -/
theorem periodSign (Z : KatoZetaData W M) {Ωp Ωm : ℝ} {rp rm : ℚ}
    (hc : KatoPeriodCompatWith Z Ωp Ωm rp rm) (h : ℤ) :
    Z.Ωper (decide (0 < h)) = (((if 0 < h then rp else rm : ℚ)) : ℂ) *
      (((if 0 < h then Ωp else Ωm : ℝ)) : ℂ) * (if 0 < h then 1 else Complex.I) := by
  obtain ⟨-, -, hp, hm⟩ := hc
  by_cases hh : 0 < h
  · simp only [hh, decide_true, ite_true, mul_one]
    exact hp
  · simp only [hh, decide_false, ite_false]
    exact hm

/-- **The `L`-function identity on the squarefree-part model** (OPEN; see the module docstring):
`L_S(f, χ_h, 1) = L(E^h, 1) · ∏_{p ∈ S} N_p(twistModel c)/p`, with `c` the squarefree part of `ℓh`. -/
def KatoLFunIdentitySq (Z : KatoZetaData W M) (S : Finset ℕ) (D : ℕ) (χ : DirichletCharacter ℂ D)
    (F1 : ℂ) (c : ℤ) : Prop :=
  KatoLFunIdentity Z S D χ F1 (twistModel c)

/-- **The (K3) value identity, assembly form** (PROVED from the named inputs; see the module
docstring). -/
theorem k3Value_eq_of_kato_final (Z : KatoZetaData W M) (hDR2 : KatoDeRhamFacts2 Z)
    (h66 : KatoThm6_6 Z)
    (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm) (rp rm : ℚ)
    (hcompat : KatoPeriodCompatWith Z Ωp Ωm rp rm)
    (D : ℕ) [NeZero D] (c d : ℤ) (S : Finset ℕ)
    (zl₀ : Z.H1loc D) (h97₀ : Z.expStarF D zl₀ = (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXiZD Z D c d S)
    (hS : SideS W D S) (h2S : 2 ∈ S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (hcd6 : Int.gcd (c * d) 6 = 1) (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N])
    (hdN' : d ≡ 1 [ZMOD W.N])
    (χ : DirichletCharacter ℂ D) (χK : (ZMod D)ˣ →* ℚˣ)
    (hχ : ∀ b : (ZMod D)ˣ, χ b = (((χK b : ℚˣ) : ℚ) : ℂ))
    (h : ℤ) (hh : h ≠ 0) (hsign : KatoSignLink χ h)
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (s : CyclotomicField D ℚ) (hs : s ≠ 0) (hs2 : s ^ 2 = (h : CyclotomicField D ℚ))
    (bε : ℚ)
    (hper : pmPart Z (if 0 < h then 1 else -1) (Z.perf Z.f₀) =
      Z.Ωper (decide (0 < h)) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))))
    (hδ : pmPart Z (if 0 < h then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) =
      (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))))
    (heB : Z.eB (decide (0 < h)) ≠ 0)
    (sF : ℚ) (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) = (sF : ℂ))
    (Lst : ℚ) (F1 : ℂ)
    (hanchor : ((Lst : ℚ) : ℂ) =
      (Real.sqrt |(h : ℝ)| : ℂ) * F1 / (((if 0 < h then Ωp else Ωm : ℝ)) : ℂ))
    (csq : ℤ) (hLfun : KatoLFunIdentitySq Z S D χ F1 csq)
    (x : ℚ_[2]) (cE : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (κ : ℚ_[2])
    (hT : katoTwistLinkOf Z D zl₀ (algebraMap ℚ (AlgebraicClosure ℚ_[2])) χK
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ))
    (hE1 : x = ((2 : ℚ_[2]) ^ cE)⁻¹ * FE0 * (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) * κ) :
    0 < eulerAtS (twistModel csq) S ∧ ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      x = k3Value cE FE0 unused N sF bε
        (eulerAtS (twistModel csq) S / ((if 0 < h then rp else rm) * ε)) Lst h := by
  have hDR := katoDeRhamFacts_of_printed Z hDR2
  have hperL := periodSign Z hcompat h
  have hr : (if 0 < h then rp else rm) ≠ 0 := by
    split_ifs
    · exact hcompat.1
    · exact hcompat.2.1
  have hΩL : (if 0 < h then Ωp else Ωm : ℝ) ≠ 0 := by
    split_ifs
    · exact hΩp.ne'
    · exact hΩm.ne'
  have hΩ : Z.Ωper (decide (0 < h)) ≠ 0 := by
    rw [hperL]
    refine mul_ne_zero (mul_ne_zero (by exact_mod_cast hr) (by exact_mod_cast hΩL)) ?_
    split_ifs
    · exact one_ne_zero
    · exact Complex.I_ne_zero
  have hper' : pmPart Z (χ (-1)) (Z.perf Z.f₀) =
      Z.Ωper (decide (0 < h)) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))) := by
    rw [pmPart_of_signLink Z χ h hsign]
    exact hper
  have hδ' : pmPart Z (χ (-1)) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) =
      (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))) := by
    rw [pmPart_of_signLink Z χ h hsign]
    exact hδ
  exact k3Value_eq_of_kato_xi_lfun Z hDR h66 D c d S zl₀ h97₀ hS h2S hcdS hcd6 hdN hcN hdN' χ χK hχ
    ι hι
    h hh s hs hs2 (decide (0 < h)) bε hper' hδ' heB hΩ sF hsF Lst F1 _ hΩL (twistModel csq) _ hr
    hanchor hLfun hperL x cE FE0 unused N κ hT hE1

end ZInQ.Manuscript.RC.Even.ExpStar.ZD
