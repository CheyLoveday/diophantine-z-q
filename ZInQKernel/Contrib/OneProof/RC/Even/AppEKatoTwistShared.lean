import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoExpStarZD

/-!
# Theorem 5.3, Lane RC11-even, App E: the shared twist link and Kato 9.7 / 6.6 for the combination `ξ`

Shared by the `y ≠ 0` (lane c) and K3 (lane d) consumers of Appendix E (tex 7109–7146,
7163–7168, 7209–7222). The classes of the zeta-system node `Z : KatoZetaData W M` (`Z.z D`, hence
`y_{2^∞}` and `(Z_F)_x`) are built from the fixed `SL₂(ℤ)`-combination `Z.ξ = Σ n_g g`
(tex 6923–6929), while `Z.zloc`, `Z.zdR`, `Z.δ` take one `g ∈ SL₂(ℤ)`. This file holds:

* `zlocXiZD`, `zdRXiZD`, `deltaXiZD`: the localized and de Rham zeta elements and `δ(f, 1, ξ)` of
  the combination, extended linearly in `ξ`;
* `katoTwistLinkOf`: the twist link (TRANSCRIPTION, tex 7211–7212) for an arbitrary local class.
  The specialization value `v` of the class at the character `χK` (values in a field `K` with
  `ιF : K → ℚ̄₂`), in the basis `f₀ ⊗ g` of the `χ`-isotypic line, satisfies
  `v · (f₀ ⊗ g) = Σ_b ιF(χK(b)) · σ_b(exp*_f(zl))`. `katoTwistLinkAt_iff` (PROVED, `Iff.rfl`) shows
  that `ExpStar.ZD.KatoTwistLinkAt` is its instance at the local class of one `ξ`. The shared link is
  `katoTwistLinkOf` at `zlocXiZD`.
* `expStarF_zlocXiZD`, `katoThm6_6_xiZD` (PROVED from `ExpStar.ZD.KatoThm9_7` and
  `ExpStar.ZD.KatoThm6_6`, by linearity): Theorems 9.7 and 6.6 for the combination.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- `_{c,d}z_m^{(2)}(f, 1, 1, ξ, S)` for the fixed combination `ξ = Σ n_g g`. -/
def zlocXiZD (Z : KatoZetaData W M) (m : ℕ) (c d : ℤ) (S : Finset ℕ) : Z.H1loc m :=
  Z.ξ.sum fun g n => n • Z.zloc m c d g S

/-- `_{c,d}z_m(f, 1, 1, ξ, S)` for the fixed combination `ξ`. -/
def zdRXiZD (Z : KatoZetaData W M) (m : ℕ) (c d : ℤ) (S : Finset ℕ) :
    TensorProduct ℚ Z.Sf (CyclotomicField m ℚ) :=
  Z.ξ.sum fun g n => n • Z.zdR m c d g S

/-- `δ(f, 1, ξ)` for the fixed combination `ξ`. -/
def deltaXiZD (Z : KatoZetaData W M) : Z.VB :=
  Z.ξ.sum fun g n => n • Z.δ g

/-- **The twist link for a local class** (TRANSCRIPTION, tex 7211–7212; lane (d)'s form): the
specialization value `v` of the class at the character `χK`, in the basis `f₀ ⊗ g` of the
`χ`-isotypic line, is `Σ_b ιF(χK(b)) · σ_b(exp*_f(zl))`. -/
def katoTwistLinkOf (Z : KatoZetaData W M) (m : ℕ) [NeZero m] (zl : Z.H1loc m) {K : Type}
    [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2]) (χK : (ZMod m)ˣ →* Kˣ)
    (g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField m ℚ))
    (v : AlgebraicClosure ℚ_[2]) : Prop :=
  v • (LinearMap.lTensor (AlgebraicClosure ℚ_[2])
      (TensorProduct.mk ℚ Z.Sf (CyclotomicField m ℚ) Z.f₀)) g =
    ∑ b : (ZMod m)ˣ, ιF ((χK b : Kˣ) : K) •
      (LinearMap.lTensor (AlgebraicClosure ℚ_[2])
        (LinearMap.lTensor Z.Sf (cycSigma m b).toLinearMap))
        (ZD.pushF _ (Z.expStarF m zl))

/-- Lane (d)'s `KatoTwistLinkAt` is `katoTwistLinkOf` at the local class of one `ξ` (PROVED). -/
theorem katoTwistLinkAt_iff (Z : KatoZetaData W M) (m : ℕ) [NeZero m] (c d : ℤ)
    (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ) {K : Type} [Field K]
    (ιF : K →+* AlgebraicClosure ℚ_[2]) (χK : (ZMod m)ˣ →* Kˣ)
    (g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField m ℚ))
    (v : AlgebraicClosure ℚ_[2]) :
    ZD.KatoTwistLinkAt Z m c d ξ S ιF χK g v ↔
      katoTwistLinkOf Z m (Z.zloc m c d ξ S) ιF χK g v :=
  Iff.rfl

/-- **Theorem 9.7 for the combination `ξ`** (PROVED from `ZD.KatoThm9_7`, by linearity). -/
theorem expStarF_zlocXiZD (Z : KatoZetaData W M) (h97 : ZD.KatoThm9_7 Z) {m : ℕ} {c d : ℤ}
    {S : Finset ℕ} (hm : 1 ≤ m) (hS : SideS W m S) (h2 : 2 ∈ S)
    (hdisj : Disjoint (c * d).natAbs.primeFactors S) (h6 : Int.gcd (c * d) 6 = 1)
    (hdN : Int.gcd d W.N = 1) :
    Z.expStarF m (zlocXiZD Z m c d S) = (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXiZD Z m c d S := by
  unfold zlocXiZD zdRXiZD Finsupp.sum
  rw [map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_zsmul, h97 m c d g S hm hS h2 hdisj h6 hdN, TensorProduct.tmul_smul]

/-- **Theorem 6.6 for the combination `ξ`** (PROVED from `ZD.KatoThm6_6`, by linearity). -/
theorem katoThm6_6_xiZD (Z : KatoZetaData W M) (h66 : ZD.KatoThm6_6 Z) {m : ℕ} [NeZero m]
    {S : Finset ℕ} {c d : ℤ} (χ' : DirichletCharacter ℂ m) (ι : CyclotomicField m ℚ →ₐ[ℚ] ℂ)
    (hι : ι (cycZeta m) = Complex.exp (2 * Real.pi * Complex.I / m)) (hS : SideS W m S)
    (hdisj : Disjoint (c * d).natAbs.primeFactors S) (hdN : Int.gcd d W.N = 1)
    (hc : c ≡ 1 [ZMOD W.N]) (hd : d ≡ 1 [ZMOD W.N]) :
    ∑ b : (ZMod m)ˣ, χ' b • ZD.pmPart Z (χ' (-1))
        (ZD.perC Z m ι (LinearMap.lTensor Z.Sf (cycSigma m b).toLinearMap (zdRXiZD Z m c d S))) =
      Z.LS S m χ' • ((((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ' (c : ZMod m))) *
          ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ' (d : ZMod m)))) •
        ZD.pmPart Z (χ' (-1)) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z)) := by
  unfold zdRXiZD deltaXiZD Finsupp.sum
  simp only [map_sum, map_zsmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h := h66 m g S c d χ' ι hι hS hdisj hdN hc hd
  rw [map_smul] at h
  simp only [smul_comm (χ' _) (Z.ξ g)]
  rw [← Finset.smul_sum, h, smul_comm (Z.ξ g) (Z.LS S m χ'), smul_comm (Z.ξ g) (_ : ℂ)]

end ZInQ.Manuscript.RC.Even.AppE
