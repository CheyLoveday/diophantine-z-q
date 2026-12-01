import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescFam
import ZInQKernel.Contrib.OneProof.KatoEtaleGlueBridge

/-!
# ELLIOT E9: the `Δ`-augmentation coefficient map of the shared chain (PROVED)

Part (A) of the family descent L2. For the family link `F : E9FamLink D E χ₀ ψ` (the tower `D`,
lane (b)'s family coefficients `famTate`, `famRep χ₀ ψ`):

* `Θ = e9FamLevel k : famTate/2^{k+1} → M_k = T_k ⊗ R_k`, `[t ⊗ y] ↦ φT_k t ⊗ red_{k+1} y`, with
  `R_k = (ℤ/2^{k+1})[Γ_{k+1}][G]` (well defined since `φT_k` is semilinear mod `2^{k+1}`,
  `e9φT_smul`, from `φT_ker`);
* `towMDisc D k` (`M_k` as a discrete `G_S`-module) and `towMuDisc D k` (the transition `μ`);
* **`e9CoeffMap F k : famCoindDisc F (k+1) k ⟶ towMDisc D k`**, `f ↦ ∑_g [π_{k+1} g] · Θ(f g)`
  with `π_{k+1} = deltaCPi (k+1)`; `G_S`-equivariant through `katoGL_q_eq` (`π ∘ q = cycCharLevel`)
  and the link's `hκ`, `hχ₀`, `hψ`, `φT_equiv`;
* **`e9CoeffMap_towMu`**: `e9CoeffMap (k+1) ≫ μ = proj ≫ red ≫ e9CoeffMap k` (with lane (e)'s
  `famCoindProj`, `famCoindTrans`), from `deltaCPi_galRes` and `φT_compat`;
* **`e9CoeffMap_shapiro_gamma`** (R1): the Shapiro coordinate `g ∈ Gal(K_{k+1}/ℚ)` goes to the
  `Γ_{k+1}`-coordinate `[π_{k+1} g]` of `R_k`.

The core (`e9CoeffFun`, `e9CoeffFun_equiv`, `e9CoeffFun_towMu`) is stated for plain functions on
`Gal(K_{k+1}/ℚ)` and plain hypotheses, and the wrapper instantiates it at the link.
-/

noncomputable section

open scoped TensorProduct
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.KatoDeltaComponent

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] TwTensor.instAddCommGroup TwTensor.instModule TwTensor.instModuleRight
  PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instDistribMulAction
  PosTowerData.instSMulCommClass TwTensor.instDistribMulAction TwTensor.instSMulCommClass

section Core

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) {E : WeierstrassCurve ℚ}
  (φT : ∀ k, ellTate E katoGTOmega →+ D.T k)
  (φT_ker : ∀ k t, φT k t = 0 ↔ ∃ u, t = (2 : ℤ_[2]) ^ (k + 1) • u)

include φT_ker in
/-- `φT k` is semilinear for `ℤ₂ → ℤ/2^{k+1}`. -/
theorem e9φT_smul (k : ℕ) (c : ℤ_[2]) (t : ellTate E katoGTOmega) :
    φT k (c • t) = PadicInt.toZModPow (k + 1) c • φT k t := by
  set n : ℕ := (PadicInt.toZModPow (k + 1) c).val
  have hn : PadicInt.toZModPow (k + 1) (c - (n : ℤ_[2])) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have hmem : c - (n : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (k + 1)} := by
    rw [← PadicInt.ker_toZModPow]
    exact hn
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  have hc : c = (n : ℤ_[2]) + (2 : ℤ_[2]) ^ (k + 1) * u := by
    rw [mul_comm, show ((2 : ℕ) : ℤ_[2]) = 2 by norm_num] at hu
    rw [hu]
    ring
  have h0 : φT k ((2 : ℤ_[2]) ^ (k + 1) • (u • t)) = 0 := (φT_ker k _).mpr ⟨u • t, rfl⟩
  have e1 : φT k (c • t) = n • φT k t := by
    conv_lhs => rw [hc]
    rw [add_smul, map_add, mul_smul, h0, add_zero, Nat.cast_smul_eq_nsmul, map_nsmul]
  rw [e1, ← ZMod.natCast_zmod_val (PadicInt.toZModPow (k + 1) c), Nat.cast_smul_eq_nsmul]

/-- The coefficient reduction `ℤ₂[G] → R_k = (ℤ/2^{k+1})[Γ_{k+1}][G]`. -/
def e9FamRed (nb k : ℕ) : famGR nb →+* towR nb k :=
  AddMonoidAlgebra.mapRingHom (Fin nb → ZMod 2)
    ((algebraMap (ZMod (2 ^ (k + 1))) (IwasawaLimit.cycLevel (k + 1))).comp
      (PadicInt.toZModPow (k + 1)))

theorem e9FamRed_single (nb k : ℕ) (g : Fin nb → ZMod 2) (a : ℤ_[2]) :
    e9FamRed nb k (AddMonoidAlgebra.single g a) =
      AddMonoidAlgebra.single g (algebraMap _ _ (PadicInt.toZModPow (k + 1) a)) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

theorem e9FamRed_smul (nb k : ℕ) (c : ℤ_[2]) (y : famGR nb) :
    e9FamRed nb k (c • y) = PadicInt.toZModPow (k + 1) c • e9FamRed nb k y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | single g a =>
    rw [AddMonoidAlgebra.smul_single, e9FamRed_single, e9FamRed_single,
      AddMonoidAlgebra.smul_single, smul_eq_mul, map_mul, map_mul, Algebra.smul_def]

include φT_ker in
/-- **`Θ` on the family coefficients**: `t ⊗ y ↦ φT k t ⊗ red_{k+1} y ∈ M_k`. -/
def e9FamBase (k : ℕ) : famTate nb E →+ towM D k :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun y => TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (φT k t) (e9FamRed nb k y))
        (fun y y' => by rw [map_add, TwTensor.tmul_add]))
      (fun t t' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, TwTensor.add_tmul]))
    (fun c t y => by
      simp only [AddMonoidHom.mk'_apply]
      rw [e9φT_smul D φT φT_ker, e9FamRed_smul]
      exact TwTensor.tmul_zsmul _ _ _ _ _)

theorem e9FamBase_tmul (k : ℕ) (t : ellTate E katoGTOmega) (y : famGR nb) :
    e9FamBase D φT φT_ker k (t ⊗ₜ y) =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (φT k t) (e9FamRed nb k y) :=
  TensorProduct.liftAddHom_tmul _ _ _ _

theorem e9FamBase_smul (k : ℕ) (c : ℤ_[2]) (x : famTate nb E) :
    e9FamBase D φT φT_ker k (c • x) = PadicInt.toZModPow (k + 1) c • e9FamBase D φT φT_ker k x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | tmul t y =>
    rw [TensorProduct.smul_tmul', e9FamBase_tmul, e9FamBase_tmul, e9φT_smul D φT φT_ker]
    rfl

theorem e9toZModPow_two_pow (k : ℕ) : PadicInt.toZModPow (k + 1) ((2 : ℤ_[2]) ^ (k + 1)) = 0 := by
  rw [map_pow, map_ofNat]
  exact two_pow_succ_eq_zero k

variable (χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))

/-- `Θ` on the level `T/2^{k+1}` of the family coefficients. -/
def e9FamLevel (k : ℕ) : katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1) →+ towM D k :=
  QuotientAddGroup.lift (katoNATPow (famTate nb E) (k + 1)).toAddSubgroup
    (e9FamBase D φT φT_ker k) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      change e9FamBase D φT φT_ker k ((2 : ℤ_[2]) ^ (k + 1) • y) = 0
      rw [e9FamBase_smul, e9toZModPow_two_pow, zero_smul])

theorem e9FamLevel_mk (k : ℕ) (x : famTate nb E) :
    e9FamLevel D φT φT_ker χ₀ ψ k (katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) x) =
      e9FamBase D φT φT_ker k x := rfl

variable (φT_equiv : ∀ k (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (t : ellTate E katoGTOmega),
    φT k (ellTateRep E katoGTOmega σ t) = resKS S σ • φT k t)
  (hχ₀ : ∀ σ, χ₀ σ = D.χ₀ (resKS S σ)) (hψ : ∀ σ, ψ σ = D.ψ (resKS S σ))

theorem e9FamRed_mul (k : ℕ) (g : Fin nb → ZMod 2) (y : famGR nb) :
    e9FamRed nb k (famGRMul nb g y) =
      AddMonoidAlgebra.of (IwasawaLimit.cycLevel (k + 1)) (Fin nb → ZMod 2)
        (Multiplicative.ofAdd g) * e9FamRed nb k y := by
  rw [famGRMul, LinearMap.mulLeft_apply, map_mul, e9FamRed_single, map_one, map_one]
  rfl

include φT_equiv hχ₀ hψ in
/-- **Equivariance of `Θ` up to `κ`**: `σ • Θ(x) = [κ_k(σ)]⁻¹ • Θ(σ x)`. -/
theorem e9FamBase_equiv (k : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (x : famTate nb E) :
    resKS S σ • e9FamBase D φT φT_ker k x =
      algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
        (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
          (D.κ k (resKS S σ))⁻¹) • e9FamBase D φT φT_ker k (famRep χ₀ ψ σ x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, smul_add, ha, hb, map_add, map_add, smul_add]
  | tmul t y =>
    rw [famRep_tmul, e9FamBase_tmul, e9FamBase_tmul, katoRTTwistRep_apply, e9φT_smul D φT φT_ker,
      φT_equiv, TwTensor.gsmul_tmul, TwTensor.smul_tmul, TwTensor.tmul_zsmul, e9FamRed_mul]
    refine congrArg (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (resKS S σ • φT k t)) ?_
    have hc : PadicInt.toZModPow (k + 1) (((χ₀ σ : ℤˣ) : ℤ) : ℤ_[2]) =
        (((D.χ₀ (resKS S σ) : ℤˣ) : ℤ) : ZMod (2 ^ (k + 1))) := by
      rw [map_intCast, hχ₀]
    rw [hc, Algebra.smul_def, map_intCast, PosTowerData.wt_apply, ofAdd_toAdd, hψ]
    ring

include φT_equiv hχ₀ hψ in
theorem e9FamLevel_equiv (k : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (v : katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) :
    e9FamLevel D φT φT_ker χ₀ ψ k (σ • v) =
      algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
        (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
          (D.κ k (resKS S σ))) • (resKS S σ • e9FamLevel D φT φT_ker χ₀ ψ k v) := by
  induction v using QuotientAddGroup.induction_on with
  | H x =>
    change e9FamLevel D φT φT_ker χ₀ ψ k (σ • katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) x) = _
    rw [katoNATLevel_smul_mk, e9FamLevel_mk]
    change _ = _ • (resKS S σ • e9FamBase D φT φT_ker k x)
    rw [e9FamBase_equiv D φT φT_ker χ₀ ψ φT_equiv hχ₀ hψ, smul_smul, ← map_mul, ← map_mul,
      mul_inv_cancel, map_one, map_one, one_smul]

/-- **The coefficient map on coinduced functions**: `f ↦ ∑_g [π_{k+1} g] · Θ(f g)`. -/
def e9CoeffFun (k : ℕ) :
    (katoTowG (k + 1) → katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) →+ towM D k where
  toFun f := ∑ g : katoTowG (k + 1), algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
    (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1)) (deltaCPi (k + 1) g)) •
      e9FamLevel D φT φT_ker χ₀ ψ k (f g)
  map_zero' := by simp only [Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero]
  map_add' f f' := by simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

variable (hκ : ∀ k (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega),
  D.κ k (resKS S σ) = cycCharLevel katoGTOmega (k + 1) σ)

include φT_equiv hχ₀ hψ hκ in
/-- **`G_S`-equivariance of the coefficient map** (for the coinduced action
`(σ • f) x = σ • f (x · q_{k+1} σ)`). -/
theorem e9CoeffFun_equiv (k : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (f : katoTowG (k + 1) → katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) :
    e9CoeffFun D φT φT_ker χ₀ ψ k (fun x => σ • f (x * katoGBQ (k + 1) σ)) =
      resKS S σ • e9CoeffFun D φT φT_ker χ₀ ψ k f := by
  have hq : deltaCPi (k + 1) (katoGBQ (k + 1) σ) = D.κ k (resKS S σ) := by
    rw [hκ]
    exact congrFun (congrArg DFunLike.coe (katoGL_q_eq (k + 1))) σ
  change ∑ x, _ • e9FamLevel D φT φT_ker χ₀ ψ k (σ • f (x * katoGBQ (k + 1) σ)) =
    resKS S σ • ∑ g, _
  rw [Finset.smul_sum]
  refine (Fintype.sum_equiv (Equiv.mulRight (katoGBQ (k + 1) σ)) _ _ fun x => ?_)
  simp only [Equiv.coe_mulRight]
  rw [e9FamLevel_equiv D φT φT_ker χ₀ ψ φT_equiv hχ₀ hψ, map_mul (deltaCPi (k + 1)), hq, map_mul,
    map_mul, mul_smul, smul_comm (resKS S σ) _ (_ • e9FamLevel D φT φT_ker χ₀ ψ k _),
    smul_comm (resKS S σ)]

variable (φT_compat : ∀ k t, D.τ k (φT (k + 1) t) = φT k t)

theorem e9FamRed_towRho (k : ℕ) (y : famGR nb) :
    towRho nb k (e9FamRed nb (k + 1) y) = e9FamRed nb k y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single g a =>
    rw [e9FamRed_single, e9FamRed_single, towRho_single, cycTransition_algebraMap]
    congr 2
    exact congrFun (congrArg DFunLike.coe
      (PadicInt.zmod_cast_comp_toZModPow (k + 1) (k + 1 + 1) (Nat.le_succ _))) a

include φT_compat in
theorem e9FamBase_towMu (k : ℕ) (x : famTate nb E) :
    towMu D k (e9FamBase D φT φT_ker (k + 1) x) = e9FamBase D φT φT_ker k x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | tmul t y => rw [e9FamBase_tmul, e9FamBase_tmul, towMu_tmul, φT_compat, e9FamRed_towRho]

include φT_compat in
theorem e9FamLevel_towMu (k : ℕ)
    (v : katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1 + 1)) :
    towMu D k (e9FamLevel D φT φT_ker χ₀ ψ (k + 1) v) =
      e9FamLevel D φT φT_ker χ₀ ψ k (katoNATLevelRed (famTate nb E) (famRep χ₀ ψ) (k + 1) v) := by
  induction v using QuotientAddGroup.induction_on with
  | H x =>
    change towMu D k (e9FamLevel D φT φT_ker χ₀ ψ (k + 1)
      (katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1 + 1) x)) =
      e9FamLevel D φT φT_ker χ₀ ψ k (katoNATLevelRed (famTate nb E) (famRep χ₀ ψ) (k + 1)
        (katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1 + 1) x))
    rw [katoNATLevelRed_mk, e9FamLevel_mk, e9FamLevel_mk, e9FamBase_towMu D φT φT_ker φT_compat]

theorem e9TowRho_of (k : ℕ) (γ : IwasawaLimit.CycGroup (k + 1 + 1)) :
    towRho nb k (algebraMap (IwasawaLimit.cycLevel (k + 1 + 1)) (towR nb (k + 1))
      (MonoidAlgebra.of _ _ γ)) =
      algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
        (MonoidAlgebra.of _ _ (IwasawaLimit.cycGroupReduction (k + 1) γ)) := by
  rw [towRho_algebraMap', cycTransition_of]

include φT_compat in
/-- **The transition square** (function form): `μ ∘ Θ_{k+1} = Θ_k ∘ (fibre sum along
`katoTowRes (k+1)`) ∘ (coefficient reduction)`. -/
theorem e9CoeffFun_towMu (k : ℕ) [DecidableEq (katoTowG (k + 1))]
    (f : katoTowG (k + 1 + 1) → katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1 + 1)) :
    towMu D k (e9CoeffFun D φT φT_ker χ₀ ψ (k + 1) f) =
      e9CoeffFun D φT φT_ker χ₀ ψ k (fun y => katoNATLevelRed (famTate nb E) (famRep χ₀ ψ) (k + 1)
        (∑ᶠ x, if katoTowRes (k + 1) x = y then f x else 0)) := by
  change towMu D k (∑ g, _) = ∑ y, _
  rw [map_sum]
  simp only [towMu_smul, e9TowRho_of, e9FamLevel_towMu D φT φT_ker χ₀ ψ φT_compat]
  simp only [finsum_eq_sum_of_fintype, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hz : ∀ x₁, (algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
      (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
        (deltaCPi (k + 1) x₁)) •
        e9FamLevel D φT φT_ker χ₀ ψ k (katoNATLevelRed (famTate nb E) (famRep χ₀ ψ) (k + 1)
          (if katoTowRes (k + 1) x = x₁ then f x else 0))) =
      if katoTowRes (k + 1) x = x₁ then algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
        (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
        (deltaCPi (k + 1) x₁)) •
          e9FamLevel D φT φT_ker χ₀ ψ k (katoNATLevelRed (famTate nb E) (famRep χ₀ ψ) (k + 1) (f x))
      else 0 := fun x₁ => by
    split_ifs
    · rfl
    · rw [map_zero, map_zero, smul_zero]
  simp only [hz]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rw [katoKO_res_eq_galRes, deltaCPi_galRes]


theorem e9CoeffFun_single (k : ℕ) [DecidableEq (katoTowG (k + 1))] (g : katoTowG (k + 1))
    (t : ellTate E katoGTOmega) (y : famGR nb) :
    e9CoeffFun D φT φT_ker χ₀ ψ k
        (Pi.single g (katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) (t ⊗ₜ y))) =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (φT k t)
        (algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
          (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
            (deltaCPi (k + 1) g)) * e9FamRed nb k y) := by
  change ∑ h, _ • e9FamLevel D φT φT_ker χ₀ ψ k
    ((Pi.single g (katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) (t ⊗ₜ y)) :
      katoTowG (k + 1) → katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) h) = _
  rw [Fintype.sum_eq_single g (fun h hh => by rw [Pi.single_eq_of_ne hh, map_zero, smul_zero]),
    Pi.single_eq_same, e9FamLevel_mk, e9FamBase_tmul, TwTensor.smul_tmul]

end Core

section Wrap

open CategoryTheory ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.MilneII29Printed
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.KatoGaloisCoinduction
  ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] TwTensor.instTopologicalSpace TwTensor.instDiscreteTopology
  continuousSMul_towM famS.instAddCommGroup famS.instAction e9FamDecEq

variable {M nb : ℕ} {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2)}
  (F : E9FamLink D E χ₀ ψ)

variable (D) in
theorem towM_stab_open (k : ℕ) (m : towM D k) :
    IsOpen (MulAction.stabilizer (GS (k16S M)) m : Set (GS (k16S M))) :=
  continuousSMul_iff_stabilizer_isOpen.1 (continuousSMul_towM D k) m

variable (D) in
/-- **`M_k` as a discrete `G_S`-module.** -/
def towMDisc (k : ℕ) : DiscreteModCat (GS (k16S M)) :=
  discModOfAction (towM D k) (towM_stab_open D k)

variable (D) in
/-- `μ : M_{k+1} → M_k` as a morphism of discrete `G_S`-modules. -/
def towMuDisc (k : ℕ) : towMDisc D (k + 1) ⟶ towMDisc D k :=
  discModHomOfEquivariant _ _ (towMu D k) (towMu_gsmul D k)

/-- The coefficient map on the coinduced carrier. -/
def e9CoeffAdd (k : ℕ) : (katoTowG (k + 1) → famS F k) →+ towM D k :=
  (e9CoeffFun D F.φT F.φT_ker χ₀ ψ k).comp (famCoindEquiv F (k + 1) k).toAddMonoidHom

theorem e9CoeffAdd_equiv (k : ℕ) (σ' : GS (k16S M)) (f : katoTowG (k + 1) → famS F k) :
    e9CoeffAdd F k (fun x => σ' • f (x * F.p (k + 1) σ')) = σ' • e9CoeffAdd F k f := by
  obtain ⟨σ, rfl⟩ := surjective_resKS (k16S M) σ'
  have h := e9CoeffFun_equiv D F.φT F.φT_ker χ₀ ψ F.φT_equiv F.hχ₀ F.hψ F.hκ k σ
    (fun x => famS.lvl F (f x))
  refine Eq.trans ?_ h
  change e9CoeffFun D F.φT F.φT_ker χ₀ ψ k (fun x => famS.lvl F (resKS (k16S M) σ •
    f (x * F.p (k + 1) (resKS (k16S M) σ)))) = _
  congr 1
  funext x
  rw [F.hp]
  exact famS_smul_resKS F k σ _

/-- **The `Δ`-augmentation coefficient map** `famCoindDisc F (k+1) k ⟶ towMDisc D k`,
`f ↦ ∑_g [π_{k+1} g] · Θ(f g)`. -/
def e9CoeffMap (k : ℕ) : famCoindDisc F (k + 1) k ⟶ towMDisc D k :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (e9CoeffAdd F k)
      comm := fun σ' => by
        ext f
        exact e9CoeffAdd_equiv F k σ' f }

theorem e9CoeffMap_apply (k : ℕ) (f : katoTowG (k + 1) → famS F k) :
    (e9CoeffMap F k).hom.hom.hom f = e9CoeffAdd F k f := rfl

/-- **The transition square**: `e9CoeffMap (k+1) ≫ μ = proj ≫ red ≫ e9CoeffMap k`. -/
theorem e9CoeffMap_towMu (k : ℕ) :
    e9CoeffMap F (k + 1) ≫ towMuDisc D k =
      famCoindProj F (k + 1) (k + 1) ≫ famCoindTrans F (k + 1) k ≫ e9CoeffMap F k := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext f
  exact e9CoeffFun_towMu D F.φT F.φT_ker χ₀ ψ F.φT_compat k (fun x => famS.lvl F (f x))

/-- **The coefficient map, explicitly**: `f ↦ ∑_g [π_{k+1} g] · Θ(f g)`. -/
theorem e9CoeffMap_apply_sum (k : ℕ) (f : katoTowG (k + 1) → famS F k) :
    (e9CoeffMap F k).hom.hom.hom f = ∑ g : katoTowG (k + 1),
      algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
        (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
          (deltaCPi (k + 1) g)) •
          e9FamLevel D F.φT F.φT_ker χ₀ ψ k (famS.lvl F (f g)) := rfl

/-- **The Shapiro factor goes to the `Γ`-coordinate** (reading note R1): the coinduced coefficient
concentrated at `g ∈ Gal(K_{k+1}/ℚ)` with value `[t ⊗ y]` is sent to
`φT_k t ⊗ [π_{k+1} g] · red_{k+1} y ∈ M_k = T_k ⊗ (ℤ/2^{k+1})[Γ_{k+1}][G]`. -/
theorem e9CoeffMap_shapiro_gamma (k : ℕ) [DecidableEq (katoTowG (k + 1))] (g : katoTowG (k + 1))
    (t : ellTate E katoGTOmega) (y : famGR nb) :
    (e9CoeffMap F k).hom.hom.hom
        ((Pi.single g (katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) (t ⊗ₜ y) : famS F k) :
          katoTowG (k + 1) → famS F k)) =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (F.φT k t)
        (algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
          (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
            (deltaCPi (k + 1) g)) * e9FamRed nb k y) :=
  e9CoeffFun_single D F.φT F.φT_ker χ₀ ψ k g t y

end Wrap

end ZInQ.Manuscript.RC.Even.AppE
