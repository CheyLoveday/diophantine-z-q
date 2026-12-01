import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarRootIndep
import ZInQKernel.Contrib.OneProof.Tate22H1

/-! # The App E side of T7(i): the normalized coordinate of `exp*` through a twist `τ_r`

Let `U` be a representation (P2's `χ_h`-part `U_χ`) and `τ : V₂(E^h) → U` an equivariant map of the form
`τ = pin ∘ V₂(φ_r)` with `pin : V₂(E^1) → U` injective. Let `b_U ∈ Fil⁰ D_dR(U)` be `rB(r) · (id ⊗ pin)(f₀')`
(the agreed `cmpF(f₀) ⊗ t_h ⊗ e_χ`, `t_h = r`) with `coord₁(f₀') = 1`. Then

* `coordFamN_of_mapFil0`: if `D_dR(τ) x = c • b_U` then `coord_h x = c` (`coord_h = coordFamN coord₁ h`);
* `coordFamN_expStar_eq`: if `H¹(τ) y = H¹(pr) w` for an equivariant `pr : V_m → U` and
  `D_dR(pr)(exp*_{V_m} w) = v • b_U`, then `coord_h (exp*_{V₂(E^h)} y) = v`.

The second is T7(i)'s chain with the class identification (`hclass`) and the projected coefficient (`hproj`) as
hypotheses; the rest is PK-C's `expStar_natural`. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.PAdicHodge
open ZInQ.Contrib.G9.PkgI4 (GQp BdR bdrAct)
open scoped TensorProduct IntermediateField

attribute [local instance] decEqQ2bar v2Top v2_isModuleTopology v2_continuousSMul v2_isTopologicalAddGroup

/-- `rB(x)² = q` when `x² = q ∈ ℚ₂`. -/
theorem rB_mul_self {x : PadicAlgCl 2} {q : ℚ_[2]} (hx : x * x = algebraMap ℚ_[2] (PadicAlgCl 2) q) :
    rB 2 x * rB 2 x = algebraMap ℚ_[2] (BdR 2) q := by
  have := finiteDimensional_adjoin 2 x
  change embK 2 ℚ_[2]⟮x⟯ ⟨x, IntermediateField.mem_adjoin_simple_self ℚ_[2] x⟩ *
      embK 2 ℚ_[2]⟮x⟯ ⟨x, IntermediateField.mem_adjoin_simple_self ℚ_[2] x⟩ = _
  rw [← map_mul, ← embK_algebraMap 2 ℚ_[2]⟮x⟯ q]
  congr 1
  exact Subtype.ext hx

/-- `id ⊗ f` commutes with the `B_dR`-action on the left factor. -/
theorem lTensor_bdR_smul {V W : TopRep.{0} ℚ_[2] (GK 2 ⊥)} (f : V →ₗ[ℚ_[2]] W) (b : BdR 2)
    (x : BdR 2 ⊗[ℚ_[2]] V) : LinearMap.lTensor (BdR 2) f (b • x) = b • LinearMap.lTensor (BdR 2) f x := by
  induction x using TensorProduct.inductionOn with
  | tmul b' v => rw [TensorProduct.smul_tmul', LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.smul_tmul']
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add]
    exact (smul_add _ _ _).symm

section KatoLink

variable {ℓ : ℕ} {h : ℤ} (hh : Odd h) {r : algebraicClosure ℚ (PadicAlgCl 2)}
  (hr : r ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ))

include hr in
theorem rB_root_mul_self :
    rB 2 (r : PadicAlgCl 2) * rB 2 (r : PadicAlgCl 2) = algebraMap ℚ_[2] (BdR 2) (h : ℚ_[2]) := by
  refine rB_mul_self ?_
  have h1 := congrArg (fun z : algebraicClosure ℚ (PadicAlgCl 2) => (z : PadicAlgCl 2)) hr
  simp only [IntermediateField.coe_pow] at h1
  rw [← sq, h1]
  change algebraMap ℚ (PadicAlgCl 2) (h : ℚ) = _
  rw [map_intCast, map_intCast]

variable {U : TopRep.{0} ℚ_[2] (GK 2 ⊥)} (pin : V2E (ellE ℓ 1) →ₗ[ℚ_[2]] U) (hpin : Function.Injective pin)
  (τ : V2E (ellE ℓ h) →ₗ[ℚ_[2]] U) (hτ : ∀ v, τ v = pin (V2PhiR hh hr v))
  (hτeq : ∀ g v, τ ((V2E (ellE ℓ h)).ρ g v) = U.ρ g (τ v))
  (coord1 : Fil (V2E (ellE ℓ 1)) 0 →ₗ[ℚ_[2]] ℚ_[2]) (f₀' : Fil (V2E (ellE ℓ 1)) 0) (hf₀ : coord1 f₀' = 1)
  (bU : Fil U 0)
  (hbU : ((bU : DdR U) : BdR 2 ⊗[ℚ_[2]] U) =
    rB 2 (r : PadicAlgCl 2) • LinearMap.lTensor (BdR 2) pin ((f₀' : DdR (V2E (ellE ℓ 1))) : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ 1)))

include hpin hτ hbU in
/-- `(id ⊗ φ_r) x = c rB(r) f₀'` from `D_dR(τ) x = c • b_U`. -/
theorem lTensor_V2PhiR_of_mapFil0 (x : Fil (V2E (ellE ℓ h)) 0) (c : ℚ_[2])
    (hx : DdR.mapFil0 (V := V2E (ellE ℓ h)) (W := U) τ hτeq x = c • bU) :
    LinearMap.lTensor (BdR 2) (V2PhiR hh hr) ((x : DdR (V2E (ellE ℓ h))) : BdR 2 ⊗[ℚ_[2]] _) =
      c • rB 2 (r : PadicAlgCl 2) • ((f₀' : DdR (V2E (ellE ℓ 1))) : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ 1)) := by
  have hinj : Function.Injective (LinearMap.lTensor (BdR 2) pin) :=
    Module.Flat.lTensor_preserves_injective_linearMap pin hpin
  apply hinj
  have hcomp : LinearMap.lTensor (BdR 2) pin ∘ₗ LinearMap.lTensor (BdR 2) (V2PhiR hh hr) =
      LinearMap.lTensor (BdR 2) τ := by
    rw [← LinearMap.lTensor_comp]
    exact congrArg (LinearMap.lTensor (BdR 2)) (LinearMap.ext fun v => (hτ v).symm)
  have h2 := congrArg (fun z : Fil U 0 => ((z : DdR U) : BdR 2 ⊗[ℚ_[2]] U)) hx
  calc LinearMap.lTensor (BdR 2) pin (LinearMap.lTensor (BdR 2) (V2PhiR hh hr)
        ((x : DdR (V2E (ellE ℓ h))) : BdR 2 ⊗[ℚ_[2]] _))
      = LinearMap.lTensor (BdR 2) τ ((x : DdR (V2E (ellE ℓ h))) : BdR 2 ⊗[ℚ_[2]] _) :=
        LinearMap.congr_fun hcomp _
    _ = c • ((bU : DdR U) : BdR 2 ⊗[ℚ_[2]] U) := h2
    _ = c • (rB 2 (r : PadicAlgCl 2) • LinearMap.lTensor (BdR 2) pin
          ((f₀' : DdR (V2E (ellE ℓ 1))) : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ 1))) := congrArg (c • ·) hbU
    _ = LinearMap.lTensor (BdR 2) pin (c • rB 2 (r : PadicAlgCl 2) •
          ((f₀' : DdR (V2E (ellE ℓ 1))) : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ 1))) := by
        rw [map_smul, lTensor_bdR_smul]

include hpin hτ hf₀ hbU in
/-- **If `D_dR(τ) x = c • b_U` then `coord_h x = c`.** -/
theorem coordFamN_of_mapFil0 (x : Fil (V2E (ellE ℓ h)) 0) (c : ℚ_[2])
    (hx : DdR.mapFil0 (V := V2E (ellE ℓ h)) (W := U) τ hτeq x = c • bU) :
    coordFamN coord1 h hh x = c := by
  have hθ : thetaR hh hr ((x : DdR (V2E (ellE ℓ h))) : BdR 2 ⊗[ℚ_[2]] _) =
      (c * (h : ℚ_[2])) • ((f₀' : DdR (V2E (ellE ℓ 1))) : BdR 2 ⊗[ℚ_[2]] V2E (ellE ℓ 1)) := by
    rw [thetaR_apply, lTensor_V2PhiR_of_mapFil0 hh hr pin hpin τ hτ hτeq f₀' bU hbU x c hx, smul_comm,
      smul_smul, rB_root_mul_self hr, algebraMap_smul (BdR 2) (h : ℚ_[2]), smul_smul]
  have hθ' : thetaFil0 hh hr x = (c * (h : ℚ_[2])) • f₀' := Subtype.ext (Subtype.ext hθ)
  have h0 := odd_ne_zero_padic hh
  have harith : ((h : ℚ_[2]))⁻¹ * coord1 ((c * (h : ℚ_[2])) • f₀') = c := by
    rw [map_smul, hf₀, smul_eq_mul, mul_one, mul_comm c, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  calc coordFamN coord1 h hh x = ((h : ℚ_[2]))⁻¹ * coord1 (thetaFil0 hh (rootFam_sq h) x) := rfl
    _ = ((h : ℚ_[2]))⁻¹ * coord1 (thetaFil0 hh hr x) :=
        congrArg (fun D : Fil (V2E (ellE ℓ h)) 0 →ₗ[ℚ_[2]] Fil (V2E (ellE ℓ 1)) 0 =>
          ((h : ℚ_[2]))⁻¹ * coord1 (D x)) (thetaFil0_root_indep hh hr (rootFam_sq h))
    _ = ((h : ℚ_[2]))⁻¹ * coord1 ((c * (h : ℚ_[2])) • f₀') :=
        congrArg (fun z => ((h : ℚ_[2]))⁻¹ * coord1 z) hθ'
    _ = c := harith

include hpin hτ hf₀ hbU in
/-- **T7(i)'s chain on the App E side**: from the class identification `hclass` and the projected coefficient
`hproj`, the normalized coordinate of `exp*` is the coefficient `v`. -/
theorem coordFamN_expStar_eq {ψ : GK 2 ⊥ →* Multiplicative ℚ_[2]}
    (hKh : KatoFormulaInput ψ (V2E (ellE ℓ h))) (hKU : KatoFormulaInput ψ U)
    (hτc : Continuous τ) {Vm : TopRep.{0} ℚ_[2] (GK 2 ⊥)} (hKm : KatoFormulaInput ψ Vm)
    (pr : Vm →ₗ[ℚ_[2]] U) (hpr : ∀ g v, pr (Vm.ρ g v) = U.ρ g (pr v)) (hprc : Continuous pr)
    (y : ZInQ.Contrib.PAdicHodge.H1 (V2E (ellE ℓ h))) (w : ZInQ.Contrib.PAdicHodge.H1 Vm)
    (hclass : ZInQ.Contrib.PAdicHodge.H1.map (V := V2E (ellE ℓ h)) (W := U) τ hτeq hτc y =
      ZInQ.Contrib.PAdicHodge.H1.map (V := Vm) (W := U) pr hpr hprc w)
    (v : ℚ_[2]) (hproj : DdR.mapFil0 (V := Vm) (W := U) pr hpr (expStar Vm hKm w) = v • bU) :
    coordFamN coord1 h hh (expStar (V2E (ellE ℓ h)) hKh y) = v := by
  refine coordFamN_of_mapFil0 hh hr pin hpin τ hτ hτeq coord1 f₀' hf₀ bU hbU _ v ?_
  have h1 : DdR.mapFil0 (V := V2E (ellE ℓ h)) (W := U) τ hτeq (expStar (V2E (ellE ℓ h)) hKh y) =
      expStar U hKU (ZInQ.Contrib.PAdicHodge.H1.map (V := V2E (ellE ℓ h)) (W := U) τ hτeq hτc y) :=
    LinearMap.congr_fun (expStar_natural (V := V2E (ellE ℓ h)) (W := U) τ hτeq hτc hKh hKU) y
  have h2 : DdR.mapFil0 (V := Vm) (W := U) pr hpr (expStar Vm hKm w) =
      expStar U hKU (ZInQ.Contrib.PAdicHodge.H1.map (V := Vm) (W := U) pr hpr hprc w) :=
    LinearMap.congr_fun (expStar_natural (V := Vm) (W := U) pr hpr hprc hKm hKU) w
  exact h1.trans ((congrArg (expStar U hKU) hclass).trans (h2.symm.trans hproj))

end KatoLink

/-! ## S4: the class identification by layer determination, then `⊗ ℚ₂`

The layers (`red n`), the six-term layer classes (`ξ n`), Kato's layer classes (`w n`) and the maps `B n` (lane
(d)'s `C_n`), `Lτ n` (`τ` at layer `n` after `β`'s level map) and `A n` (the `χ`-part on Kato's side) are abstract:
`H1Z_twist_eq_of_layers` composes `hβ` (`β`'s layer lemma with coefficient naturality), `hS1` (lane (d)), `hS3`
(lane (e)) and `hS2` (C2). `hred` is the injectivity of `tate22H1Free` (layer determination). -/

section Layers

variable {T UZ VmZ : TopRep.{0} ℤ_[2] (GK 2 ⊥)}
  (τZ : T →ₗ[ℤ_[2]] UZ) (hτZ : ∀ g x, τZ (T.ρ g x) = UZ.ρ g (τZ x)) (hτZc : Continuous τZ)
  (prZ : VmZ →ₗ[ℤ_[2]] UZ) (hprZ : ∀ g x, prZ (VmZ.ρ g x) = UZ.ρ g (prZ x)) (hprZc : Continuous prZ)

/-- **S4, integral form**: the two images agree in every layer, hence in `H¹_Z(U_Z)`. -/
theorem H1Z_twist_eq_of_layers {Hn : ℕ → Type} [∀ n, AddCommGroup (Hn n)]
    (red : ∀ n, ZInQ.Contrib.PAdicHodge.H1Z UZ →+ Hn n)
    (hred : ∀ a b : ZInQ.Contrib.PAdicHodge.H1Z UZ, (∀ n, red n a = red n b) → a = b)
    {Xn Wn : ℕ → Type} (ξ : ∀ n, Xn n) (w : ∀ n, Wn n) (B : ∀ n, Wn n → Xn n) (Lτ : ∀ n, Xn n → Hn n)
    (A : ∀ n, Wn n → Hn n) (xE : ZInQ.Contrib.PAdicHodge.H1Z T) (xK : ZInQ.Contrib.PAdicHodge.H1Z VmZ)
    (hβ : ∀ n, red n (ZInQ.Contrib.PAdicHodge.H1Z.map τZ hτZ hτZc xE) = Lτ n (ξ n))
    (hS1 : ∀ n, ξ n = B n (w n)) (hS3 : ∀ n w', Lτ n (B n w') = A n w')
    (hS2 : ∀ n, red n (ZInQ.Contrib.PAdicHodge.H1Z.map prZ hprZ hprZc xK) = A n (w n)) :
    ZInQ.Contrib.PAdicHodge.H1Z.map τZ hτZ hτZc xE = ZInQ.Contrib.PAdicHodge.H1Z.map prZ hprZ hprZc xK :=
  hred _ _ fun n => by rw [hβ, hS1, hS3, hS2]

/-- **S4, `⊗ ℚ₂`**: the integral identity gives the rational one (PK-A's `rat_natural`). -/
theorem H1_twist_eq_of_integral {V U Vm : TopRep.{0} ℚ_[2] (GK 2 ⊥)}
    (ιT : T →+ V) (hιT : ∀ (c : ℤ_[2]) (t : T), ιT (c • t) = (c : ℚ_[2]) • ιT t) (hιTc : Continuous ιT)
    (hιTe : ∀ g t, ιT (T.ρ g t) = V.ρ g (ιT t))
    (ιU : UZ →+ U) (hιU : ∀ (c : ℤ_[2]) (t : UZ), ιU (c • t) = (c : ℚ_[2]) • ιU t) (hιUc : Continuous ιU)
    (hιUe : ∀ g t, ιU (UZ.ρ g t) = U.ρ g (ιU t))
    (ιV : VmZ →+ Vm) (hιV : ∀ (c : ℤ_[2]) (t : VmZ), ιV (c • t) = (c : ℚ_[2]) • ιV t) (hιVc : Continuous ιV)
    (hιVe : ∀ g t, ιV (VmZ.ρ g t) = Vm.ρ g (ιV t))
    (τ : V →ₗ[ℚ_[2]] U) (hτ : ∀ g v, τ (V.ρ g v) = U.ρ g (τ v)) (hτc : Continuous τ)
    (pr : Vm →ₗ[ℚ_[2]] U) (hpr : ∀ g v, pr (Vm.ρ g v) = U.ρ g (pr v)) (hprc : Continuous pr)
    (hτι : ∀ t, ιU (τZ t) = τ (ιT t)) (hprι : ∀ t, ιU (prZ t) = pr (ιV t))
    (xE : ZInQ.Contrib.PAdicHodge.H1Z T) (xK : ZInQ.Contrib.PAdicHodge.H1Z VmZ)
    (hZ : ZInQ.Contrib.PAdicHodge.H1Z.map τZ hτZ hτZc xE = ZInQ.Contrib.PAdicHodge.H1Z.map prZ hprZ hprZc xK) :
    ZInQ.Contrib.PAdicHodge.H1.map τ hτ hτc (rat ιT hιT hιTc hιTe xE) =
      ZInQ.Contrib.PAdicHodge.H1.map pr hpr hprc (rat ιV hιV hιVc hιVe xK) := by
  rw [← rat_natural ιT hιT hιTc hιTe ιU hιU hιUc hιUe τZ hτZ hτZc τ hτ hτc hτι xE,
    ← rat_natural ιV hιV hιVc hιVe ιU hιU hιUc hιUe prZ hprZ hprZc pr hpr hprc hprι xK, hZ]

attribute [local instance] TopRep.distribMulAction in
/-- **Layer determination for a free lattice** (from `tate22H1Free`, Tate 1976 (2.2)): two classes of `H¹_Z(U_Z)`
with the same images in every finite level `M k` (`π k : U_Z → M k` with kernel `2ᵏ U_Z`) are equal. -/
theorem H1Z_eq_of_explicit_layers (UZ : TopRep.{0} ℤ_[2] (GK 2 ⊥)) (hUc : IsContAct UZ)
    [ContinuousSMul (GK 2 ⊥) UZ] [Module.Free ℤ_[2] UZ] [Module.Finite ℤ_[2] UZ] [IsModuleTopology ℤ_[2] UZ]
    {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, TopologicalSpace (M k)] [∀ k, DiscreteTopology (M k)]
    [∀ k, IsTopologicalAddGroup (M k)] [∀ k, DistribMulAction (GK 2 ⊥) (M k)]
    [∀ k, ContinuousSMul (GK 2 ⊥) (M k)] {t : ∀ k, M (k + 1) →+[GK 2 ⊥] M k} {π : ∀ k, UZ →+[GK 2 ⊥] M k}
    (hπt : ∀ k x, t k (π (k + 1) x) = π k x) (hsurjπ : ∀ k, Function.Surjective (π k))
    (hker : ∀ k x, π k x = 0 ↔ x ∈ IsLocalRing.maximalIdeal ℤ_[2] ^ k • (⊤ : Submodule ℤ_[2] UZ))
    (hfin : ∀ k, Finite (M k)) (hπc : ∀ k, Continuous (π k)) (a b : ZInQ.Contrib.PAdicHodge.H1Z UZ)
    (h : ∀ k, TauCeti.ContCohomology.explicitCoeff1 (GK 2 ⊥) UZ (π k) (hπc k)
        (ZInQ.Contrib.PAdicHodge.H1Z.toExplicit UZ hUc a) =
      TauCeti.ContCohomology.explicitCoeff1 (GK 2 ⊥) UZ (π k) (hπc k)
        (ZInQ.Contrib.PAdicHodge.H1Z.toExplicit UZ hUc b)) : a = b := by
  apply (ZInQ.Contrib.PAdicHodge.H1Z.toExplicit UZ hUc).injective
  apply (ZInQ.Contrib.Tate22.tate22H1Free hπt hsurjπ hker hfin).injective
  apply Subtype.ext
  funext k
  rw [ZInQ.Contrib.Tate22.tate22H1Free_apply, ZInQ.Contrib.Tate22.tate22H1Free_apply]
  exact h k

end Layers

end ZInQ.Manuscript.RC.Even.ExpStar
