import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoTwistShared
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoK3ZD
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoDeRhamFacts
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoThm97Xi

/-!
# App E, lane (d): the (K3) value identity for the class of the combination `ξ`

The retained class of Appendix E is built from lane (b)'s towers `Z.z D`, hence from the fixed
`SL₂(ℤ)`-combination `Z.ξ = Σ n_g g` (tex 6923–6929). This file restates the (K3) value identity for
the local class of that combination, `zlocXiZD Z D c d S`. It uses the shared file `AppEKatoTwistShared`
(owned by lane (c), imported unchanged), which provides:
* `zlocXiZD`, `zdRXiZD`, `deltaXiZD`: the combination of the localized classes, of the de Rham zeta
  elements and of `δ(f, 1, g)`;
* `katoTwistLinkOf`: the shared twist link (TRANSCRIPTION, tex 7109–7124, 7163–7168, 7211–7212);
* `expStarF_zlocXiZD` and `katoThm6_6_xiZD`: Theorems 9.7 and 6.6 for the combination (PROVED there
  from `ZD.KatoThm9_7` and `ZD.KatoThm6_6`, by linearity).

PROVED here:
* `hcor_of_twistLinkOf`: the central instance of the twist link (`K = ℚ`, `g = 1 ⊗ √h`, `v = κ`) gives
  the coordinate identity `κ • (1 ⊗ (f₀ ⊗ s)) = Σ_b χ(b) • σ_b(exp*_f(zl))`, for any local class `zl`;
* `k3Value_eq_of_kato_xi`: the (K3) value identity for a local class `zl₀` at level `D`, under
  `KatoDeRhamFacts Z`, Theorem 9.7 at `zl₀` as the single instance it uses (`h97₀`; at the constituents
  `zl₀` is lane (b)'s native level-`0` class `Zl.zlocLvlAt D′` at `D = 4D′` and `h97₀` is lane (e)'s
  `KatoThm9_7Lvl` there), `ZD.KatoThm6_6 Z`, the shared twist link at `zl₀`,
  `hE1`, the period data on `deltaXiZD`, and the value normalization `hLval`;
* `dexp_eq_zero_iff_of_kato_xi`: the zero assertion of (K3) for the combination class;
* `k3Value_eq_of_kato_xi_lfun`: with `hLval` replaced by the anchor, the period comparison and the
  named `L`-function identity `KatoLFunIdentity` (Euler factor `P = eulerAtS W_h S > 0`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar.ZD

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
  TensorProduct

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The central instance of the shared twist link** (PROVED): for `K = ℚ`, a rational character `χK`,
the eigenvector `1 ⊗ s` and the value `κ`, `katoTwistLinkOf` for a local class `zl` gives
`κ • (1 ⊗ (f₀ ⊗ s)) = Σ_b χK(b) • σ_b(exp*_f(zl))` in `ℚ₂ ⊗ (S(f) ⊗ ℚ(ζ_D))`. -/
theorem hcor_of_twistLinkOf (Z : KatoZetaData W M) (D : ℕ) [NeZero D] (zl : Z.H1loc D)
    (χK : (ZMod D)ˣ →* ℚˣ) (s : CyclotomicField D ℚ) (κ : ℚ_[2])
    (hT : katoTwistLinkOf Z D zl (algebraMap ℚ (AlgebraicClosure ℚ_[2])) χK
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ)) :
    κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s)) =
      ∑ b : (ZMod D)ˣ, ((χK b : ℚˣ) : ℚ) • (LinearMap.lTensor ℚ_[2]
        (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (Z.expStarF D zl) := by
  apply pushF_injective
  have hL : pushF _ (κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s))) =
      (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ) • (LinearMap.lTensor (AlgebraicClosure ℚ_[2])
        (TensorProduct.mk ℚ Z.Sf (CyclotomicField D ℚ) Z.f₀))
          ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, pushF_tmul, LinearMap.lTensor_tmul,
      TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hR : pushF _ (∑ b : (ZMod D)ˣ, ((χK b : ℚˣ) : ℚ) • (LinearMap.lTensor ℚ_[2]
        (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (Z.expStarF D zl)) =
      ∑ b : (ZMod D)ˣ, (algebraMap ℚ (AlgebraicClosure ℚ_[2])) ((χK b : ℚˣ) : ℚ) •
        (LinearMap.lTensor (AlgebraicClosure ℚ_[2])
          (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (pushF _ (Z.expStarF D zl)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, algebraMap_smul]
    congr 1
    exact congrArg (fun F => F (Z.expStarF D zl))
      ((LinearMap.rTensor_comp_lTensor ℚ_[2]
          (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).toAddMonoidHom.toRatLinearMap
          (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)).trans
        (LinearMap.lTensor_comp_rTensor ℚ_[2]
          (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).toAddMonoidHom.toRatLinearMap
          (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)).symm)
  rw [hL, hR]
  exact hT

/-- **The (K3) value identity for the combination class** (PROVED): the dual exponential `x` of the
retained class, read through `hE1` from the coordinate `κ` of the specialization of the combination
class, is `k3Value c_E F_E(0) unused N s_F b_ε ℓ_h L_*(h) h`. -/
theorem k3Value_eq_of_kato_xi (Z : KatoZetaData W M) (hDR : KatoDeRhamFacts Z)
    (h66 : KatoThm6_6 Z) (D : ℕ) [NeZero D] (c d : ℤ) (S : Finset ℕ)
    (zl₀ : Z.H1loc D) (h97₀ : Z.expStarF D zl₀ = (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXiZD Z D c d S)
    (hS : SideS W D S) (_h2S : 2 ∈ S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (_hcd6 : Int.gcd (c * d) 6 = 1) (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N])
    (hdN' : d ≡ 1 [ZMOD W.N])
    (χ : DirichletCharacter ℂ D) (χK : (ZMod D)ˣ →* ℚˣ)
    (hχ : ∀ b : (ZMod D)ˣ, χ b = (((χK b : ℚˣ) : ℚ) : ℂ))
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (h : ℤ) (s : CyclotomicField D ℚ) (hs : s ≠ 0)
    (σ : Bool) (bε : ℚ)
    (hper : pmPart Z (χ (-1)) (Z.perf Z.f₀) = Z.Ωper σ • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (hδ : pmPart Z (χ (-1)) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) = (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (heB : Z.eB σ ≠ 0) (hΩ : Z.Ωper σ ≠ 0)
    (sF : ℚ) (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) = (sF : ℂ))
    (Lst lh : ℚ) (hLval : Z.LS S D χ = Z.Ωper σ * ι s * ((Lst / h * lh : ℚ) : ℂ))
    (x : ℚ_[2]) (cE : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (κ : ℚ_[2])
    (hT : katoTwistLinkOf Z D zl₀ (algebraMap ℚ (AlgebraicClosure ℚ_[2])) χK
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ))
    (hE1 : x = ((2 : ℚ_[2]) ^ cE)⁻¹ * FE0 * (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) * κ) :
    x = k3Value cE FE0 unused N sF bε lh Lst h := by
  have hcor := hcor_of_twistLinkOf Z D zl₀ χK s κ hT
  -- Theorem 9.7 at the class `zl₀`
  have h97D : Z.expStarF D zl₀ = (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXiZD Z D c d S := h97₀
  set βχ : TensorProduct ℚ Z.Sf (CyclotomicField D ℚ) :=
    ∑ b : (ZMod D)ˣ, ((χK b : ℚˣ) : ℚ) •
      LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap (zdRXiZD Z D c d S) with hβχ
  have hcor' : κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s)) = (1 : ℚ_[2]) ⊗ₜ[ℚ] βχ := by
    rw [hcor, h97D, hβχ, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.lTensor_tmul, TensorProduct.tmul_smul]
  -- `κ` is rational and `βχ = κ · (f₀ ⊗ s)`
  obtain ⟨q, hqκ, hβ⟩ := exists_rat_of_smul_tmul (tmul_ne_zero_of_ne_zero hDR.2.1 hs) hcor'
  -- Theorem 6.6 for the combination
  have h66' := katoThm6_6_xiZD Z h66 χ ι hι hS hcdS hdN hcN hdN'
  have hterm : ∀ b : (ZMod D)ˣ, χ b • pmPart Z (χ (-1))
      (perC Z D ι (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap (zdRXiZD Z D c d S))) =
      pmPart Z (χ (-1)) (perC Z D ι (((χK b : ℚˣ) : ℚ) •
        LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap (zdRXiZD Z D c d S))) := by
    intro b
    rw [hχ b, map_smul (perC Z D ι), ← map_smul (pmPart Z (χ (-1))), Rat.cast_smul_eq_qsmul]
  have hLHS : ∑ b : (ZMod D)ˣ, χ b • pmPart Z (χ (-1))
      (perC Z D ι (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap (zdRXiZD Z D c d S))) =
      pmPart Z (χ (-1)) (perC Z D ι βχ) := by
    rw [Finset.sum_congr rfl fun b _ => hterm b, hβχ, map_sum, map_sum]
  have hβq : perC Z D ι βχ = ((q : ℂ) * ι s) • Z.perf Z.f₀ := by
    rw [hβ, map_smul, perC_tmul, ← Rat.cast_smul_eq_qsmul ℂ, smul_smul]
  rw [hLHS, hβq, map_smul, hper, hδ, hsF] at h66'
  rw [smul_smul, smul_smul, smul_smul] at h66'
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

/-- **The zero assertion of (K3) for the combination class** (PROVED): with the fixed factors
nonzero, `x = 0 ↔ L_*(h) = 0`. -/
theorem dexp_eq_zero_iff_of_kato_xi (Z : KatoZetaData W M) (hDR : KatoDeRhamFacts Z)
    (h66 : KatoThm6_6 Z) (D : ℕ) [NeZero D] (c d : ℤ) (S : Finset ℕ)
    (zl₀ : Z.H1loc D) (h97₀ : Z.expStarF D zl₀ = (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXiZD Z D c d S)
    (hS : SideS W D S) (h2S : 2 ∈ S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (hcd6 : Int.gcd (c * d) 6 = 1) (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N])
    (hdN' : d ≡ 1 [ZMOD W.N])
    (χ : DirichletCharacter ℂ D) (χK : (ZMod D)ˣ →* ℚˣ)
    (hχ : ∀ b : (ZMod D)ˣ, χ b = (((χK b : ℚˣ) : ℚ) : ℂ))
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (h : ℤ) (s : CyclotomicField D ℚ) (hs : s ≠ 0)
    (σ : Bool) (bε : ℚ)
    (hper : pmPart Z (χ (-1)) (Z.perf Z.f₀) = Z.Ωper σ • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (hδ : pmPart Z (χ (-1)) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) = (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (heB : Z.eB σ ≠ 0) (hΩ : Z.Ωper σ ≠ 0)
    (sF : ℚ) (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) = (sF : ℂ))
    (Lst lh : ℚ) (hLval : Z.LS S D χ = Z.Ωper σ * ι s * ((Lst / h * lh : ℚ) : ℂ))
    (x : ℚ_[2]) (cE : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (κ : ℚ_[2])
    (hT : katoTwistLinkOf Z D zl₀ (algebraMap ℚ (AlgebraicClosure ℚ_[2])) χK
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ))
    (hE1 : x = ((2 : ℚ_[2]) ^ cE)⁻¹ * FE0 * (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) * κ)
    (hFE0 : FE0 ≠ 0) (hN : ∀ q ∈ unused, N q ≠ 0) (hq : ∀ q ∈ unused, q ≠ 0) (hsF0 : sF ≠ 0)
    (hbε : bε ≠ 0) (hlh : lh ≠ 0) (hh : h ≠ 0) :
    x = 0 ↔ Lst = 0 := by
  rw [k3Value_eq_of_kato_xi Z hDR h66 D c d S zl₀ h97₀ hS h2S hcdS hcd6 hdN hcN hdN' χ χK hχ ι
    hι h s hs
    σ bε hper hδ heB hΩ sF hsF Lst lh hLval x cE FE0 unused N κ hT hE1]
  exact value_eq_zero_iff cE FE0 unused N sF bε lh Lst h hFE0 hN hq hsF0 hbε hlh hh

/-- **The (K3) value identity for the combination class, with the value normalization reduced to the
anchor, the period comparison and the named `L`-function identity** (PROVED). The Euler factor
`P = eulerAtS W_h S` is positive. -/
theorem k3Value_eq_of_kato_xi_lfun (Z : KatoZetaData W M) (hDR : KatoDeRhamFacts Z)
    (h66 : KatoThm6_6 Z) (D : ℕ) [NeZero D] (c d : ℤ) (S : Finset ℕ)
    (zl₀ : Z.H1loc D) (h97₀ : Z.expStarF D zl₀ = (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXiZD Z D c d S)
    (hS : SideS W D S) (h2S : 2 ∈ S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (hcd6 : Int.gcd (c * d) 6 = 1) (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N])
    (hdN' : d ≡ 1 [ZMOD W.N])
    (χ : DirichletCharacter ℂ D) (χK : (ZMod D)ˣ →* ℚˣ)
    (hχ : ∀ b : (ZMod D)ˣ, χ b = (((χK b : ℚˣ) : ℚ) : ℂ))
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (h : ℤ) (hh : h ≠ 0) (s : CyclotomicField D ℚ) (hs : s ≠ 0)
    (hs2 : s ^ 2 = (h : CyclotomicField D ℚ))
    (σ : Bool) (bε : ℚ)
    (hper : pmPart Z (χ (-1)) (Z.perf Z.f₀) = Z.Ωper σ • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (hδ : pmPart Z (χ (-1)) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) = (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (heB : Z.eB σ ≠ 0) (hΩ : Z.Ωper σ ≠ 0)
    (sF : ℚ) (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) = (sF : ℂ))
    (Lst : ℚ) (F1 : ℂ) (ΩL : ℝ) (hΩL : ΩL ≠ 0) (Wh : WeierstrassCurve ℤ) (r : ℚ) (hr : r ≠ 0)
    (hanchor : ((Lst : ℚ) : ℂ) = (Real.sqrt |(h : ℝ)| : ℂ) * F1 / (ΩL : ℂ))
    (hLfun : KatoLFunIdentity Z S D χ F1 Wh)
    (hperL : Z.Ωper σ = (r : ℂ) * (ΩL : ℂ) * (if 0 < h then 1 else Complex.I))
    (x : ℚ_[2]) (cE : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (κ : ℚ_[2])
    (hT : katoTwistLinkOf Z D zl₀ (algebraMap ℚ (AlgebraicClosure ℚ_[2])) χK
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ))
    (hE1 : x = ((2 : ℚ_[2]) ^ cE)⁻¹ * FE0 * (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) * κ) :
    0 < eulerAtS Wh S ∧ ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      x = k3Value cE FE0 unused N sF bε (eulerAtS Wh S / (r * ε)) Lst h := by
  have hιs2 : (ι s) ^ 2 = (h : ℂ) := by
    rw [← map_pow, hs2, map_intCast]
  obtain ⟨ε, hε, hL⟩ := lval_of_anchor (Z.LS S D χ) (Z.Ωper σ) (ι s) F1 ΩL Lst (eulerAtS Wh S) r h
    hh hr hΩL hanchor hLfun hperL hιs2
  exact ⟨eulerAtS_pos Wh S hS.2.1, ε, hε,
    k3Value_eq_of_kato_xi Z hDR h66 D c d S zl₀ h97₀ hS h2S hcdS hcd6 hdN hcN hdN' χ χK hχ ι hι
      h s hs σ
      bε hper hδ heB hΩ sF hsF Lst (eulerAtS Wh S / (r * ε)) hL x cE FE0 unused N κ hT hE1⟩

end ZInQ.Manuscript.RC.Even.ExpStar.ZD
