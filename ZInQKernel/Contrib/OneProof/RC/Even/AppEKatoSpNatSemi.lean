import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoEvNatTheta
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoTwScalar

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): semilinearity of the scalar specialization

Lane (b)'s native composite (`katoSpVec`) is semilinear at the group-ring level: `s` acts on its
values through `Σ_γ (katoTheta n s)_γ · ψ₂(γ) · σ_{crt(γ)}` (lane (b)'s `katoSpVec_smul`, under
`KatoExpStarEquivariant`). Composed with lane (c)'s scalar (`katoTwScalar`, `AppEKatoTwScalar`),
`σ_g` becomes `χK(g)⁻¹`, so the scalar specialization is semilinear along `katoEvTheta n ρ` with
`ρ(γ) = ψ₂(γ) · χK(crt γ)⁻¹`; for the characters `χK = ψ · ψ₂ · ρ_w` of `katoChiKDy` this `ρ` is
`ρ_w⁻¹`, so (lemma (2), `katoEvTheta_eq_katoEvNat`) the specialization is semilinear along
`katoEvNat ψm ζ`. Everything here is generic in the composite `V` and the CRT map `crt`; lane (b)'s
names enter only at the instance. All PROVED:

* `katoTwScalar_thetaSum`: the scalar of a `katoTheta`-weighted sum (lane (b)'s literal shape);
* `katoTwScalar_semilinear_theta`: semilinearity along `katoEvTheta n ρ`;
* `katoRhoSp`, `katoRhoSp_apply`, `katoChiKDy_crt`, `katoRhoSp_neg_one`, `katoRhoSp_five`:
  the character `ρ` and its values `ρ(−1) = −1`, `ρ(5) = ζ⁻¹`;
* **`katoTwScalar_semilinear_nat`**: semilinearity along `katoEvNat ψm ζ`.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar

section Generic

variable (Sf : Type) [AddCommGroup Sf] [Module ℚ Sf] (f₀ : Sf) (m : ℕ) [NeZero m]

/-- **The scalar of a `katoTheta`-weighted sum** (PROVED), in lane (b)'s shape: the coefficient
acts through `ℤ₂ → ℚ₂`, the dyadic sign by `ℤ`. -/
theorem katoTwScalar_thetaSum {K : Type} [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2])
    (χK : (ZMod m)ˣ →* Kˣ) {n : ℕ} (u : MonoidAlgebra ℤ_[2] (FullGroup n))
    (e : FullGroup n → ℤ) (crt : FullGroup n → (ZMod m)ˣ)
    (ρ : FullGroup n →* AlgebraicClosure ℚ_[2])
    (hρ : ∀ γ, (e γ : AlgebraicClosure ℚ_[2]) * ιF (((χK (crt γ))⁻¹ : Kˣ) : K) = ρ γ)
    (v : ℚ_[2] ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) :
    katoTwScalar Sf f₀ m ιF χK (∑ γ : FullGroup n, ((u.coeff γ : ℤ_[2]) : ℚ_[2]) • (e γ •
        LinearMap.lTensor ℚ_[2] (LinearMap.lTensor Sf (cycSigma m (crt γ)).toLinearMap) v)) =
      MonoidAlgebra.lift ℤ_[2] (AlgebraicClosure ℚ_[2]) (FullGroup n) ρ u •
        katoTwScalar Sf f₀ m ιF χK v := by
  rw [map_sum, MonoidAlgebra.lift_apply', Finsupp.sum_fintype _ _ (fun _ => by simp),
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  change katoTwScalar Sf f₀ m ιF χK ((algebraMap ℤ_[2] ℚ_[2] (u.coeff γ)) • (e γ •
    LinearMap.lTensor ℚ_[2] (LinearMap.lTensor Sf (cycSigma m (crt γ)).toLinearMap) v)) = _
  rw [katoTwScalar_smul, map_zsmul, katoTwScalar_cycSigma, ← hρ γ,
    IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] (AlgebraicClosure ℚ_[2]), zsmul_eq_mul]
  simp only [smul_eq_mul]
  ring

/-- **Changing the embedding multiplies the scalar by a root of unity** (PROVED):
`katoTwScalarF (τ₀ ∘ σ_c) = χK(c)⁻¹ · katoTwScalarF τ₀`. The embedding `τ₀ = katoTau0` of
`AppEKatoTwScalar` is ONE uniform CHOICE (no existing statement fixes an embedding
`ℚ(ζ_m) → ℚ̄₂`); every embedding is `τ₀ ∘ σ_c` for some `c`, so the scalar is defined up to the
root of unity `χK(c)⁻¹`, and every zero / annihilator statement (`KatoSpAnn`, the certificate) is
independent of the choice. -/
theorem katoTwScalarF_comp_cycSigma {Ω : Type} [Field Ω] [Algebra ℚ Ω] {K : Type} [Field K]
    (τ₀ : CyclotomicField m ℚ →ₐ[ℚ] Ω) (ιF : K →+* Ω) (χK : (ZMod m)ˣ →* Kˣ) (c : (ZMod m)ˣ)
    (w : Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) :
    katoTwScalarF Sf f₀ m (τ₀.comp (cycSigma m c).toAlgHom) ιF χK w =
      ιF (((χK c)⁻¹ : Kˣ) : K) * katoTwScalarF Sf f₀ m τ₀ ιF χK w := by
  have hcoord : katoTwCoord Sf f₀ m (τ₀.comp (cycSigma m c).toAlgHom) =
      katoTwCoord Sf f₀ m τ₀ ∘ₗ LinearMap.lTensor Sf (cycSigma m c).toLinearMap := by
    refine TensorProduct.ext' fun s a => ?_
    simp [katoTwCoord]
  have hlift : ∀ v : Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ),
      (katoTwCoord Sf f₀ m (τ₀.comp (cycSigma m c).toAlgHom)).liftBaseChange Ω v =
        (katoTwCoord Sf f₀ m τ₀).liftBaseChange Ω
          (LinearMap.lTensor Ω (LinearMap.lTensor Sf (cycSigma m c).toLinearMap) v) := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul a x => rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul, hcoord, LinearMap.comp_apply]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  change (katoTwCoord Sf f₀ m (τ₀.comp (cycSigma m c).toAlgHom)).liftBaseChange Ω
      (katoTwSum Sf m ιF χK w) = _
  rw [hlift, katoTwSum_isotypic, LinearMap.map_smul, smul_eq_mul]
  rfl

/-- **Semilinearity of the scalar specialization along `katoEvTheta`** (PROVED from the
group-ring form of the composite `V`). -/
theorem katoTwScalar_semilinear_theta {K : Type} [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2])
    (χK : (ZMod m)ˣ →* Kˣ) {H : Type} [AddCommGroup H] [Module fullIwasawaRing H] [Module KatoLam H]
    (hcomp : ∀ (l : KatoLam) (y : H), l • y = katoFullEquiv l • y)
    (V : H →+ ℚ_[2] ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) {n : ℕ}
    (e : FullGroup n → ℤ) (crt : FullGroup n → (ZMod m)ˣ)
    (hV : ∀ (s : fullIwasawaRing) (y : H), V (s • y) = ∑ γ : FullGroup n,
      (((katoTheta n s).coeff γ : ℤ_[2]) : ℚ_[2]) •
        (e γ • LinearMap.lTensor ℚ_[2] (LinearMap.lTensor Sf (cycSigma m (crt γ)).toLinearMap) (V y)))
    (ρ : FullGroup n →* AlgebraicClosure ℚ_[2])
    (hρ : ∀ γ, (e γ : AlgebraicClosure ℚ_[2]) * ιF (((χK (crt γ))⁻¹ : Kˣ) : K) = ρ γ)
    (l : KatoLam) (y : H) :
    katoTwScalar Sf f₀ m ιF χK (V (l • y)) = katoEvTheta n ρ l • katoTwScalar Sf f₀ m ιF χK (V y) := by
  rw [hcomp, hV, katoTwScalar_thetaSum Sf f₀ m ιF χK _ e crt ρ hρ, katoEvTheta_apply]

end Generic

/-! ## The character `ρ = ψ₂ · χK⁻¹ ∘ crt` of `G_n` -/

section Rho

variable (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ) (ζ : katoOddChar)

/-- `G_{k+1} = (ℤ/2^{k+3})ˣ → (ℤ/8)ˣ`. -/
def katoRed8 (k : ℕ) : FullGroup (k + 1) →* FullGroup 1 :=
  ZMod.unitsMap (pow_dvd_pow 2 (by omega : 1 + 2 ≤ k + 1 + 2))

/-- `G_{k+1} = (ℤ/2^{k+3})ˣ → (ℤ/2^{k+2})ˣ`. -/
def katoRed2 (k : ℕ) : FullGroup (k + 1) →* (ZMod (2 ^ (k + 2)))ˣ :=
  ZMod.unitsMap (pow_dvd_pow 2 (by omega : k + 2 ≤ k + 1 + 2))

/-- **The character `ρ(γ) = ψ₂(γ mod 8) · χK(crt γ)⁻¹`** of `G_{k+1}`, `χK = katoChiKDy D ψ ψ₂ ζ`. -/
def katoRhoSp (crt : FullGroup (katoOddCharLevel ζ + 1) →* (ZMod (katoChrLevelDy D ζ : ℕ))ˣ) :
    FullGroup (katoOddCharLevel ζ + 1) →* AlgebraicClosure ℚ_[2] :=
  ((Units.coeHom _).comp ((Units.map (Int.castRingHom (AlgebraicClosure ℚ_[2])).toMonoidHom).comp
      (ψ₂.comp (katoRed8 (katoOddCharLevel ζ))))) *
    ((Units.coeHom _).comp ((Units.map katoQbarToF.toMonoidHom).comp
      ((katoChiKDy D ψ ψ₂ ζ).comp crt)⁻¹))

theorem katoRhoSp_apply (crt : FullGroup (katoOddCharLevel ζ + 1) →* (ZMod (katoChrLevelDy D ζ : ℕ))ˣ)
    (γ : FullGroup (katoOddCharLevel ζ + 1)) :
    katoRhoSp D ψ ψ₂ ζ crt γ = ((((ψ₂ (katoRed8 (katoOddCharLevel ζ) γ) : ℤˣ) : ℤ) :
        AlgebraicClosure ℚ_[2])) *
      katoQbarToF ((((katoChiKDy D ψ ψ₂ ζ (crt γ))⁻¹ : (AlgebraicClosure ℚ)ˣ)) : AlgebraicClosure ℚ) := by
  simp [katoRhoSp]

/-- **`χK(crt γ) = ψ₂(γ mod 8) · ρ_w(γ mod 2^{k+2})`** for a CRT map `crt` with `crt γ ≡ γ`
mod `2^{k+3}` and `crt γ ≡ 1` mod `D` (PROVED). -/
theorem katoChiKDy_crtNat (crt : FullGroup (katoOddCharLevel ζ + 1) →* (ZMod (katoChrLevelDy D ζ : ℕ))ˣ)
    (h2 : ∀ γ, ZMod.unitsMap (Dvd.intro_left _ (katoChrLevelDy_coe D ζ).symm :
      2 ^ (katoOddCharLevel ζ + 1 + 2) ∣ (katoChrLevelDy D ζ : ℕ)) (crt γ) = γ)
    (hD : ∀ γ, ZMod.unitsMap (katoChrLevelDy_dvd_D D ζ) (crt γ) = 1)
    (γ : FullGroup (katoOddCharLevel ζ + 1)) :
    katoChiKDy D ψ ψ₂ ζ (crt γ) =
      Units.map (Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom (ψ₂ (katoRed8 (katoOddCharLevel ζ) γ)) *
        rhoUnit (katoOddCharLevel ζ) (katoOddCharUnit ζ) (katoOddCharUnit_pow ζ)
          (katoRed2 (katoOddCharLevel ζ) γ) := by
  have hdv : 2 ^ (katoOddCharLevel ζ + 1 + 2) ∣ (katoChrLevelDy D ζ : ℕ) :=
    Dvd.intro_left _ (katoChrLevelDy_coe D ζ).symm
  have h8 : ZMod.unitsMap (katoChrLevelDy_dvd_eight D ζ) (crt γ) = katoRed8 (katoOddCharLevel ζ) γ := by
    have h := DFunLike.congr_fun (ZMod.unitsMap_comp (pow_dvd_pow 2
      (by omega : 1 + 2 ≤ katoOddCharLevel ζ + 1 + 2)) hdv) (crt γ)
    rw [MonoidHom.comp_apply, h2 γ] at h
    exact h.symm
  have h22 : ZMod.unitsMap (katoChrLevelDy_dvd_two_pow D ζ) (crt γ) = katoRed2 (katoOddCharLevel ζ) γ := by
    have h := DFunLike.congr_fun (ZMod.unitsMap_comp (pow_dvd_pow 2
      (by omega : katoOddCharLevel ζ + 2 ≤ katoOddCharLevel ζ + 1 + 2)) hdv) (crt γ)
    rw [MonoidHom.comp_apply, h2 γ] at h
    exact h.symm
  simp only [katoChiKDy, MonoidHom.mul_apply, MonoidHom.comp_apply, hD γ, h8, h22, map_one, one_mul]

theorem katoRhoSp_eq (crt : FullGroup (katoOddCharLevel ζ + 1) →* (ZMod (katoChrLevelDy D ζ : ℕ))ˣ)
    (h2 : ∀ γ, ZMod.unitsMap (Dvd.intro_left _ (katoChrLevelDy_coe D ζ).symm :
      2 ^ (katoOddCharLevel ζ + 1 + 2) ∣ (katoChrLevelDy D ζ : ℕ)) (crt γ) = γ)
    (hD : ∀ γ, ZMod.unitsMap (katoChrLevelDy_dvd_D D ζ) (crt γ) = 1)
    (γ : FullGroup (katoOddCharLevel ζ + 1)) :
    katoRhoSp D ψ ψ₂ ζ crt γ = katoQbarToF ((((rhoUnit (katoOddCharLevel ζ) (katoOddCharUnit ζ)
      (katoOddCharUnit_pow ζ) (katoRed2 (katoOddCharLevel ζ) γ))⁻¹ : (AlgebraicClosure ℚ)ˣ)) :
        AlgebraicClosure ℚ) := by
  rw [katoRhoSp_apply, katoChiKDy_crtNat D ψ ψ₂ ζ crt h2 hD γ, mul_inv, Units.val_mul, map_mul,
    ← mul_assoc]
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : AlgebraicClosure ℚ_[2]) *
      katoQbarToF (((Units.map (Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom u)⁻¹ :
        (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) = 1 := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [hsq, one_mul]

theorem katoRhoSp_neg_one
    (crt : FullGroup (katoOddCharLevel ζ + 1) →* (ZMod (katoChrLevelDy D ζ : ℕ))ˣ)
    (h2 : ∀ γ, ZMod.unitsMap (Dvd.intro_left _ (katoChrLevelDy_coe D ζ).symm :
      2 ^ (katoOddCharLevel ζ + 1 + 2) ∣ (katoChrLevelDy D ζ : ℕ)) (crt γ) = γ)
    (hD : ∀ γ, ZMod.unitsMap (katoChrLevelDy_dvd_D D ζ) (crt γ) = 1) :
    katoRhoSp D ψ ψ₂ ζ crt (-1) = -1 := by
  have hr : katoRed2 (katoOddCharLevel ζ) (-1) = -1 := by
    apply Units.ext
    rw [katoRed2, ZMod.unitsMap_def, Units.coe_map]
    change ZMod.castHom (pow_dvd_pow 2 (by omega : katoOddCharLevel ζ + 2 ≤ katoOddCharLevel ζ + 1 + 2))
      (ZMod (2 ^ (katoOddCharLevel ζ + 2))) (((-1 : FullGroup (katoOddCharLevel ζ + 1))) :
      ZMod (2 ^ (katoOddCharLevel ζ + 1 + 2))) = _
    rw [Units.val_neg, Units.val_one, map_neg, map_one, Units.val_neg, Units.val_one]
  rw [katoRhoSp_eq D ψ ψ₂ ζ crt h2 hD, hr, rhoUnit_neg_one]
  simp

theorem katoRhoSp_five
    (crt : FullGroup (katoOddCharLevel ζ + 1) →* (ZMod (katoChrLevelDy D ζ : ℕ))ˣ)
    (h2 : ∀ γ, ZMod.unitsMap (Dvd.intro_left _ (katoChrLevelDy_coe D ζ).symm :
      2 ^ (katoOddCharLevel ζ + 1 + 2) ∣ (katoChrLevelDy D ζ : ℕ)) (crt γ) = γ)
    (hD : ∀ γ, ZMod.unitsMap (katoChrLevelDy_dvd_D D ζ) (crt γ) = 1) :
    katoRhoSp D ψ ψ₂ ζ crt (fullFive (katoOddCharLevel ζ + 1)) = ζ.1⁻¹ := by
  have hr : katoRed2 (katoOddCharLevel ζ) (fullFive (katoOddCharLevel ζ + 1)) =
      fiveUnit (katoOddCharLevel ζ) := by
    apply Units.ext
    rw [katoRed2, ZMod.unitsMap_def, Units.coe_map]
    change ZMod.castHom (pow_dvd_pow 2 (by omega : katoOddCharLevel ζ + 2 ≤ katoOddCharLevel ζ + 1 + 2))
      (ZMod (2 ^ (katoOddCharLevel ζ + 2))) ((fullFive (katoOddCharLevel ζ + 1) :
        FullGroup (katoOddCharLevel ζ + 1)) :
      ZMod (2 ^ (katoOddCharLevel ζ + 1 + 2))) = _
    rw [coe_fullFive, coe_fiveUnit, map_ofNat]
  rw [katoRhoSp_eq D ψ ψ₂ ζ crt h2 hD, hr, rhoUnit_five, Units.val_inv_eq_inv_val, map_inv₀,
    katoOddCharUnit, Units.val_mk0, katoQbarToF_katoOddCharVal]

end Rho

/-- `katoKOGroupRed` to `G_1` is `katoRed8` (PROVED). -/
theorem katoKOGroupRed_eq_katoRed8 (k : ℕ) (hn : 1 ≤ k + 1) (γ : FullGroup (k + 1)) :
    katoKOGroupRed hn γ = katoRed8 k γ :=
  rfl

/-- **Semilinearity of the scalar specialization along `katoEvNat`** (PROVED): if the composite
`V` has lane (b)'s group-ring form with the CRT map `crt`, then `katoTwScalar ∘ V` at
`χK = katoChiKDy D ψ ψ₂ ζ` is semilinear along `katoEvNat ψm ζ` (`ψm(−1) = −1`, `ψm(5) = 1`). -/
theorem katoTwScalar_semilinear_nat (Sf : Type) [AddCommGroup Sf] [Module ℚ Sf] (f₀ : Sf)
    (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ) (ζ : katoOddChar)
    (ψm : FullGroup 1 →* ℤˣ) (hψm : ψm (-1) = -1) (h5 : ψm (fullFive 1) = 1)
    {H : Type} [AddCommGroup H] [Module fullIwasawaRing H] [Module KatoLam H]
    (hcomp : ∀ (l : KatoLam) (y : H), l • y = katoFullEquiv l • y)
    (V : H →+ ℚ_[2] ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField (katoChrLevelDy D ζ : ℕ) ℚ))
    (crt : FullGroup (katoOddCharLevel ζ + 1) →* (ZMod (katoChrLevelDy D ζ : ℕ))ˣ)
    (h2 : ∀ γ, ZMod.unitsMap (Dvd.intro_left _ (katoChrLevelDy_coe D ζ).symm :
      2 ^ (katoOddCharLevel ζ + 1 + 2) ∣ (katoChrLevelDy D ζ : ℕ)) (crt γ) = γ)
    (hD : ∀ γ, ZMod.unitsMap (katoChrLevelDy_dvd_D D ζ) (crt γ) = 1)
    (hV : ∀ (s : fullIwasawaRing) (y : H), V (s • y) = ∑ γ : FullGroup (katoOddCharLevel ζ + 1),
      (((katoTheta (katoOddCharLevel ζ + 1) s).coeff γ : ℤ_[2]) : ℚ_[2]) •
        ((((ψ₂ (katoRed8 (katoOddCharLevel ζ) γ) : ℤˣ) : ℤ)) •
          LinearMap.lTensor ℚ_[2] (LinearMap.lTensor Sf (cycSigma _ (crt γ)).toLinearMap) (V y)))
    (l : KatoLam) (y : H) :
    katoTwScalar Sf f₀ (katoChrLevelDy D ζ : ℕ) katoQbarToF (katoChiKDy D ψ ψ₂ ζ) (V (l • y)) =
      katoEvNat ψm ζ l •
        katoTwScalar Sf f₀ (katoChrLevelDy D ζ : ℕ) katoQbarToF (katoChiKDy D ψ ψ₂ ζ) (V y) := by
  rw [katoTwScalar_semilinear_theta Sf f₀ _ katoQbarToF (katoChiKDy D ψ ψ₂ ζ) hcomp V
      (fun γ => ((ψ₂ (katoRed8 (katoOddCharLevel ζ) γ) : ℤˣ) : ℤ)) crt hV (katoRhoSp D ψ ψ₂ ζ crt)
      (fun γ => (katoRhoSp_apply D ψ ψ₂ ζ crt γ).symm) l y,
    katoEvTheta_eq_katoEvNat ψm hψm h5 _ _ (katoRhoSp_neg_one D ψ ψ₂ ζ crt h2 hD) ζ
      (katoRhoSp_five D ψ ψ₂ ζ crt h2 hD)]

end ZInQ.Manuscript.RC.Even.AppE
