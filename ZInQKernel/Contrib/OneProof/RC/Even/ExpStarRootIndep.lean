import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarFil0Coord

/-! # `D_r` does not depend on the root `r` of `h`

For two roots `r, r'` of `h` in `ℚ̄`, `r' = ± r`. For `r' = -r`, `φ_{-r} = -φ_r` and `rB(-r) = -rB(r)`, so
`Θ_{-r} = Θ_r` (`thetaR_neg_root`). Hence `D_{r'} = D_r` (`thetaFil0_root_indep`), and
`coord_h = coord₁ ∘ D_r` for every root `r` of `h` (`coordFam_eq`). -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.PAdicHodge
open ZInQ.Contrib.G9.PkgI4 (GQp BdR bdrAct)
open scoped TensorProduct

attribute [local instance] decEqQ2bar v2Top v2_isModuleTopology v2_continuousSMul v2_isTopologicalAddGroup

section RootIndep

variable {ℓ : ℕ} {h : ℤ} (hh : Odd h) {r : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ))
  (hr' : (-r) ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ))

/-- `rB(-x) = -rB(x)`. -/
theorem rB_neg (x : PadicAlgCl 2) : rB 2 (-x) = -rB 2 x := by
  have h1 := rB_algebraMap_mul (x := x) (a := -1) (by norm_num)
  rwa [map_neg, map_one, neg_one_mul, map_neg, map_one, neg_one_mul] at h1

include hh hr hr' in
/-- `T₂(φ_{-r}) = -T₂(φ_r)`. -/
theorem T2Phi_neg_root (t : T2Carrier (ellE ℓ h)) : T2Phi hh hr' t = -T2Phi hh hr t := by
  change TauCeti.TateModule.map (phiScaleQ hh hr').ptHom t = -TauCeti.TateModule.map (phiScaleQ hh hr).ptHom t
  have hneg : (phiScaleQ (ℓ := ℓ) hh hr').ptHom = -(phiScaleQ hh hr).ptHom := by
    refine AddMonoidHom.ext fun P => ?_
    change (phiScaleQ hh hr').ptFun P = -(phiScaleQ hh hr).ptFun P
    have hn := (phiScaleQ (ℓ := ℓ) hh hr).neg_scale
    rw [(phiScaleQ hh hr').ptFun_congr hn (by rw [inv_neg]) P, (phiScaleQ hh hr).ptFun_neg hn P]
  rw [hneg, tateModule_map_neg]

include hh hr hr' in
/-- `V₂(φ_{-r}) = -V₂(φ_r)`. -/
theorem V2Phi_neg_root (v : V2Carrier (ellE ℓ h)) : V2Phi hh hr' v = -V2Phi hh hr v := by
  induction v using TensorProduct.inductionOn with
  | tmul a t =>
    change a ⊗ₜ T2Phi hh hr' t = -(a ⊗ₜ T2Phi hh hr t)
    rw [T2Phi_neg_root hh hr hr', TensorProduct.tmul_neg]
  | add x y hx hy => rw [map_add, map_add, hx, hy, neg_add]

include hh hr hr' in
theorem lTensor_V2PhiR_neg_root (x : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h)) :
    LinearMap.lTensor (BdR 2) (V2PhiR hh hr') x = -LinearMap.lTensor (BdR 2) (V2PhiR hh hr) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    change b ⊗ₜ V2PhiR hh hr' v = -(b ⊗ₜ V2PhiR hh hr v)
    rw [show V2PhiR hh hr' v = -V2PhiR hh hr v from V2Phi_neg_root hh hr hr' v, TensorProduct.tmul_neg]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    exact (neg_add _ _).symm

include hh hr hr' in
/-- **`Θ_{-r} = Θ_r`.** -/
theorem thetaR_neg_root (x : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ h)) : thetaR hh hr' x = thetaR hh hr x := by
  rw [thetaR_apply, thetaR_apply, lTensor_V2PhiR_neg_root hh hr hr', NegMemClass.coe_neg, rB_neg]
  exact neg_smul_neg _ _

include hh in
/-- **`D_{r'} = D_r` for any two roots of `h`.** -/
theorem thetaFil0_root_indep {r r' : algebraicClosure ℚ (PadicAlgCl 2)}
    (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ))
    (hr' : r' ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ)) :
    thetaFil0 (ℓ := ℓ) hh hr' = thetaFil0 hh hr := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr'.trans hr.symm) with rfl | rfl
  · rfl
  · exact LinearMap.ext fun x => Subtype.ext (Subtype.ext (thetaR_neg_root hh hr hr' _))

/-- **`coord_h = coord₁ ∘ D_r` for every root `r` of `h`.** -/
theorem coordFam_eq (coord1 : Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2]) {r : algebraicClosure ℚ (PadicAlgCl 2)}
    (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ)) :
    coordFam coord1 h hh = coord1 ∘ₗ thetaFil0 hh hr := by
  rw [coordFam, thetaFil0_root_indep hh hr (rootFam_sq h)]

end RootIndep

/-! ## The normalization `b_h = D_dR(τ_r)⁻¹(cmpF(f₀) ⊗ t_h ⊗ e_χ)` (`t_h = rB(r)`)

`D_r(b_h) = rB(r)² cmpF(f₀) = h cmpF(f₀)` for the agreed basis, so the coordinate with `coord_h(b_h) = 1` is
`h⁻¹ · coord₁ ∘ D_r` (`coordFamN`); along `Ψ_c` it scales by `c⁻¹` (`hcoordnat_coordFamN`, `k = -1`). -/

section Normalized

variable {ℓ : ℕ} (coord1 : Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2])

/-- **`coord_h := h⁻¹ · coord₁ ∘ D_{r_h}`** (the normalization of the agreed basis). -/
def coordFamN (h : ℤ) (hh : Odd h) : Fil (V2E (ellE ℓ h)) 0 →ₗ[ℚ_[2]] ℚ_[2] :=
  ((h : ℚ_[2]))⁻¹ • coordFam coord1 h hh

theorem odd_ne_zero_padic {h : ℤ} (hh : Odd h) : (h : ℚ_[2]) ≠ 0 := by
  rw [Int.cast_ne_zero]
  rintro rfl
  exact (Int.not_odd_iff_even.mpr (Int.even_iff.mpr rfl)) hh

theorem ker_coordFamN (hc1 : LinearMap.ker coord1 = ⊥) (h : ℤ) (hh : Odd h) :
    LinearMap.ker (coordFamN coord1 h hh) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro m hm
  have h0 : coordFam coord1 h hh m = 0 := by
    have h1 : ((h : ℚ_[2]))⁻¹ * coordFam coord1 h hh m = 0 := hm
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero (odd_ne_zero_padic hh))
    · exact h2
  exact (LinearMap.ker_eq_bot'.mp (ker_coordFam coord1 hc1 h hh)) m h0

/-- The scalar identity behind `k = -1`: `h'⁻¹ (c B) = c⁻¹ (h⁻¹ B)` when `c² = h'/h`. -/
theorem coordN_arith {h h' : ℤ} (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
    (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2])) (A B : ℚ_[2])
    (hAB : A = ((c : ℤ_[2]) : ℚ_[2]) * B) :
    ((h' : ℚ_[2]))⁻¹ * A = (((c ^ (-1 : ℤ) : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (((h : ℚ_[2]))⁻¹ * B) := by
  have hc0 : ((c : ℤ_[2]) : ℚ_[2]) ≠ 0 := fun h0 => c.ne_zero (PadicInt.ext h0)
  have hinv : (((c ^ (-1 : ℤ) : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = ((c : ℤ_[2]) : ℚ_[2])⁻¹ := by
    rw [zpow_neg_one]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
  have h0 := odd_ne_zero_padic hh
  have h0' := odd_ne_zero_padic hh'
  have hc' : (h' : ℚ_[2]) = ((c : ℤ_[2]) : ℚ_[2]) ^ 2 * (h : ℚ_[2]) := by
    rw [hc]
    field_simp
  rw [hinv, hAB, hc']
  field_simp

/-- **`hcoordnat` for `coordFamN`** (PROVED, `k = -1`). -/
theorem hcoordnat_coordFamN : ∀ (h h' : ℤ) (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
    (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2])), ∃ k ∈ ({1, -1} : Set ℤ), ∀ x,
      coordFamN coord1 h' hh' (DdR.mapFil0 (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h'))
        (V2Psi hh hh' c hc) (V2Psi_equivariant hh hh' c hc) x) =
        (((c ^ k : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * coordFamN coord1 h hh x := by
  intro h h' hh hh' c hc
  refine ⟨-1, Or.inr rfl, fun x => ?_⟩
  change ((h' : ℚ_[2]))⁻¹ * coord1 (thetaFil0 hh' (rootFam_sq h') (DdR.mapFil0 (V := V2E (ellE ℓ h))
      (W := V2E (ellE ℓ h')) (V2Psi hh hh' c hc) (V2Psi_equivariant hh hh' c hc) x)) =
    (((c ^ (-1 : ℤ) : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) *
      (((h : ℚ_[2]))⁻¹ * coord1 (thetaFil0 hh (rootFam_sq h) x))
  exact coordN_arith hh hh' c hc _ _ ((congrArg coord1
    (thetaFil0_mapFil0 hh hh' c hc (rootFam_sq h) (rootFam_sq h') x)).trans (map_smul coord1 _ _))

end Normalized

/-! ## Roots from any `ℚ`-embedding, and `hres` with the normalized coordinates -/

section RootOfEmb

/-- **A root of `h` from any `ℚ`-algebra map into `ℚ̄₂`** (e.g. the image of `ctrlCharEmb D s` under an
embedding of the global `ℚ̄`): its value lies in `ℚ̄ = algebraicClosure ℚ ℚ̄₂` and squares to `h`. -/
theorem algHom_mem_algebraicClosure {Ω : Type*} [Field Ω] [Algebra ℚ Ω] (e : Ω →ₐ[ℚ] PadicAlgCl 2)
    {x : Ω} {q : ℚ} (hx : x ^ 2 = algebraMap ℚ Ω q) : e x ∈ algebraicClosure ℚ (PadicAlgCl 2) := by
  rw [mem_algebraicClosure_iff]
  refine ⟨Polynomial.X ^ 2 - Polynomial.C q, Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
  rw [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, ← map_pow, hx, AlgHom.commutes,
    sub_self]

/-- The root `e x ∈ ℚ̄`. -/
def rootOfAlgHom {Ω : Type*} [Field Ω] [Algebra ℚ Ω] (e : Ω →ₐ[ℚ] PadicAlgCl 2) {x : Ω} {q : ℚ}
    (hx : x ^ 2 = algebraMap ℚ Ω q) : algebraicClosure ℚ (PadicAlgCl 2) :=
  ⟨e x, algHom_mem_algebraicClosure e hx⟩

theorem rootOfAlgHom_sq {Ω : Type*} [Field Ω] [Algebra ℚ Ω] (e : Ω →ₐ[ℚ] PadicAlgCl 2) {x : Ω} {q : ℚ}
    (hx : x ^ 2 = algebraMap ℚ Ω q) :
    rootOfAlgHom e hx ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) q := by
  apply Subtype.ext
  rw [IntermediateField.coe_pow]
  change (e x) ^ 2 = ((algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) q : algebraicClosure ℚ (PadicAlgCl 2)) :
    PadicAlgCl 2)
  rw [← map_pow, hx, AlgHom.commutes]
  exact ((algebraicClosure ℚ (PadicAlgCl 2)).val.commutes q).symm

end RootOfEmb

section HresN

attribute [local instance] hasExt_gp2 FinSys.md

variable {ℓ : ℕ} (hE : ∀ h : ℤ, Odd h → (ellE ℓ h).IsElliptic)
  (hfin : ∀ (h : ℤ) (_ : Odd h) (n : ℕ), Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
  (β : ∀ (h : ℤ) (hh : Odd h), (sysΩ2 (ellE ℓ h) (hfin h hh)).L ≃ₗ[ℤ_[2]] H1Z (T2E (ellE ℓ h)))
  {ψ : GK 2 ⊥ →* Multiplicative ℚ_[2]}
  (hK : ∀ (h : ℤ) (_ : Odd h), KatoFormulaInput ψ (V2E (ellE ℓ h)))
  (coord1 : Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2]) (hc1 : LinearMap.ker coord1 = ⊥)
  (hP352 : ∀ (h : ℤ) (hh : Odd h) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
    y ∈ @KΩ2 (ellE ℓ h) (hE h hh) (hfin h hh) ↔ @ratV2 (ellE ℓ h) (hE h hh) (β h hh y) ∈ H1g (V2E (ellE ℓ h)))

/-- **T17 for the native family with the normalized coordinates `coordFamN`** (PROVED from `hβnat`;
`k = -1`). -/
theorem hresNative_coordFamN
    (hβnat : ∀ (h h' : ℤ) (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
      (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2])) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
      β h' hh' (twistLimEquiv hh hh' c hc (hfin h hh) (hfin h' hh') y) =
        H1Z.map (T := T2E (ellE ℓ h)) (T' := T2E (ellE ℓ h')) (T2Psi hh hh' c hc)
          (T2Psi_equivariant hh hh' c hc) (continuous_T2Psi hh hh' c hc) (β h hh y)) :
    ExpStarCurveIsoNaturalII5 hE
      (loc2V2Fam hE hfin β hK (coordFamN coord1) (ker_coordFamN coord1 hc1) hP352) :=
  hresNative hE hfin β hK (coordFamN coord1) (ker_coordFamN coord1 hc1) hP352 hβnat
    (hcoordnat_coordFamN coord1)

end HresN

end ZInQ.Manuscript.RC.Even.ExpStar
