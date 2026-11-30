import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoExpStar

/-!
# App E, lane (d): the shared twist link `KatoTwistLinkAt` (equality form, general level and character)

Tex 7109–7124 and 7163–7168 (the central case) and 7211–7212 (general `ρ`): "corestriction and the
`ρ`-sum combine into the single `(χρ)`-weighted sum on the original class", whose value is computed by
the dual exponential: the coordinate of the specialization in the basis `f₀ ⊗ g_χ` of the
`χ`-isotypic line is the `χ`-weighted sum `Σ_b χ(b) σ_b(exp*_f(z_m))`.

`KatoTwistLinkAt` states this at a level `m`, for a character `χK : (ℤ/m)^× → K^×` with values in a
field `K` embedded into the coefficient field `F̄_λ` (lane (b)'s `Z.Fbar`), with eigenvector `g` and
specialization value `v`, as an equality in `F̄_λ ⊗ (S(f) ⊗ ℚ(ζ_m))`. Classification: TRANSCRIPTION
(one named link shared by the central case and the general-`ρ` case). Its Galois-side content is
PROVED natively in abstract form (`Transversal.expStar_corH1`, `Twist.cor0Fun_of`), the bijectivity of
the cup product with `log χ_cyclo` being printed (Berger, Documenta Math. Extra Volume Kato (2003),
Prop. II.5, p. 116).

PROVED here: `hcor_of_twistLink` — the central instance (`K = ℚ`, `g = 1 ⊗ √h`, `v = κ`) gives exactly
the hypothesis `hcor` of `k3Value_eq_of_kato`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular TensorProduct

section System

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- `F̄_λ` has characteristic zero (it is a `ℚ₂`-algebra). -/
theorem fbar_charZero (Z : KatoZetaSystem W M) : CharZero Z.Fbar :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[2] Z.Fbar).injective

attribute [local instance] fbar_charZero

/-- Base change `ℚ₂ ⊗ X → F̄_λ ⊗ X` along `ℚ₂ → F̄_λ` (a `ℚ`-linear map). -/
def pushF (Z : KatoZetaSystem W M) (X : Type) [AddCommGroup X] [Module ℚ X] :
    TensorProduct ℚ ℚ_[2] X →ₗ[ℚ] TensorProduct ℚ Z.Fbar X :=
  LinearMap.rTensor X (algebraMap ℚ_[2] Z.Fbar).toAddMonoidHom.toRatLinearMap

theorem pushF_tmul (Z : KatoZetaSystem W M) (X : Type) [AddCommGroup X] [Module ℚ X] (a : ℚ_[2])
    (x : X) : pushF Z X (a ⊗ₜ[ℚ] x) = (algebraMap ℚ_[2] Z.Fbar a) ⊗ₜ[ℚ] x :=
  rfl

/-- The base change `ℚ₂ ⊗ X → F̄_λ ⊗ X` is injective (`ℚ₂ → F̄_λ` is injective and `X` is flat over
`ℚ`) (PROVED). -/
theorem pushF_injective (Z : KatoZetaSystem W M) (X : Type) [AddCommGroup X] [Module ℚ X] :
    Function.Injective (pushF Z X) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap ℚ_[2] Z.Fbar).injective

/-- **The twist link at level `m`** (TRANSCRIPTION; see the module docstring): the specialization
value `v ∈ F̄_λ` of the class at the character `χK`, in the basis `f₀ ⊗ g` of the `χ`-isotypic line,
satisfies `v · (f₀ ⊗ g) = Σ_{b ∈ (ℤ/m)^×} ιF(χK(b)) · σ_b(exp*_f(z_m))` in `F̄_λ ⊗ (S(f) ⊗ ℚ(ζ_m))`,
where `z_m = _{c,d}z_m^{(2)}(f, 1, 1, ξ, S)` localized at `2`. -/
def KatoTwistLinkAt (Z : KatoZetaSystem W M) (m : ℕ) [NeZero m] (c d : ℤ)
    (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ) {K : Type} [Field K]
    (ιF : K →+* Z.Fbar) (χK : (ZMod m)ˣ →* Kˣ) (g : TensorProduct ℚ Z.Fbar (CyclotomicField m ℚ))
    (v : Z.Fbar) : Prop :=
  v • (LinearMap.lTensor Z.Fbar (TensorProduct.mk ℚ Z.Sf (CyclotomicField m ℚ) Z.f₀)) g =
    ∑ b : (ZMod m)ˣ, ιF ((χK b : Kˣ) : K) •
      (LinearMap.lTensor Z.Fbar (LinearMap.lTensor Z.Sf (cycSigma m b).toLinearMap))
        (pushF Z _ (Z.expStarF m (Z.zloc m c d ξ S)))

/-- **The central instance of the twist link is `hcor`** (PROVED): for `K = ℚ`, a rational character
`χK`, the eigenvector `1 ⊗ s` and the value `κ ∈ ℚ₂`, `KatoTwistLinkAt` gives
`κ • (1 ⊗ (f₀ ⊗ s)) = Σ_b χK(b) • σ_b(exp*_f(z_D))` in `ℚ₂ ⊗ (S(f) ⊗ ℚ(ζ_D))`. -/
theorem hcor_of_twistLink (Z : KatoZetaSystem W M) (D : ℕ) [NeZero D] (c d : ℤ)
    (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ) (χK : (ZMod D)ˣ →* ℚˣ)
    (s : CyclotomicField D ℚ) (κ : ℚ_[2])
    (hT : KatoTwistLinkAt Z D c d ξ S (algebraMap ℚ Z.Fbar) χK ((1 : Z.Fbar) ⊗ₜ[ℚ] s)
      (algebraMap ℚ_[2] Z.Fbar κ)) :
    κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s)) =
      ∑ b : (ZMod D)ˣ, ((χK b : ℚˣ) : ℚ) • (LinearMap.lTensor ℚ_[2]
        (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (Z.expStarF D (Z.zloc D c d ξ S)) := by
  apply pushF_injective Z
  -- the left side
  have hL : pushF Z _ (κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s))) =
      (algebraMap ℚ_[2] Z.Fbar κ) • (LinearMap.lTensor Z.Fbar
        (TensorProduct.mk ℚ Z.Sf (CyclotomicField D ℚ) Z.f₀)) ((1 : Z.Fbar) ⊗ₜ[ℚ] s) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, pushF_tmul, LinearMap.lTensor_tmul,
      TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  -- the right side
  have hR : pushF Z _ (∑ b : (ZMod D)ˣ, ((χK b : ℚˣ) : ℚ) • (LinearMap.lTensor ℚ_[2]
        (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (Z.expStarF D (Z.zloc D c d ξ S))) =
      ∑ b : (ZMod D)ˣ, (algebraMap ℚ Z.Fbar) ((χK b : ℚˣ) : ℚ) •
        (LinearMap.lTensor Z.Fbar (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap))
          (pushF Z _ (Z.expStarF D (Z.zloc D c d ξ S))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, algebraMap_smul]
    congr 1
    have hcomm := congrArg (fun F => F (Z.expStarF D (Z.zloc D c d ξ S)))
      ((LinearMap.rTensor_comp_lTensor ℚ_[2]
          (algebraMap ℚ_[2] Z.Fbar).toAddMonoidHom.toRatLinearMap
          (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)).trans
        (LinearMap.lTensor_comp_rTensor ℚ_[2]
          (algebraMap ℚ_[2] Z.Fbar).toAddMonoidHom.toRatLinearMap
          (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)).symm)
    exact hcomm
  rw [hL, hR]
  exact hT

end System

end ZInQ.Manuscript.RC.Even.ExpStar
