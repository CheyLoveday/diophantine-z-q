import ZInQKernel.Contrib.OneProof.RC.Even.AppEX2Real
import ZInQKernel.Contrib.OneProof.K16Kato134IVV

/-!
# E9 X2b: the global degree-zero cohomology of the specialized tower vanishes in the limit

Let `E` be an elliptic curve over `ℚ` with `SerreOpenImage2 E` (the leaf, exactly the binder of the
assembled statement) and `EllNoCMQbar E`. Let `TateLink D E` link the levels of lane (c)'s tower to
`T₂E`: `φ_k : T₂E → T_k` is onto with kernel `2^{k+1} T₂E` and is equivariant through
`res : Gal(Ω/ℚ) → G_S`. Then every compatible family of `G_S`-invariants of `X_{x,k} = towMx D x k`
is zero (`global_family_zero`). The same holds for compatible families in
`H⁰(G_S, X_{x,k}) = continuousCohomology 0 (towRep D x k)` (`global_h0_family_zero`).

Proof (tex 7553–7555).
* With Serre's exponent `m` and `a = 2^{m+1}`, take `σ₁, σ₂` with `ρ_E(σ₁) = 1 + a E₀₁` and
  `ρ_E(σ₂) = 1 + a E₁₀`.
* Their commutator `h` satisfies `ρ_E(h) = 1 + a² W` with `W` invertible (`comm_formula`, `W * W' = 1`).
* The weight of `res h` on `X_{x,k}` is trivial, since the weight characters are abelian.
* So `res h` acts on `X_{x,k}` as `1 + 2^{2m+2} (W̄ ⊗ 1)`, and an invariant `v` has
  `2^{2m+2} v = 0`.
* `X_{x,K}` is free over `ℤ/2^{K+1}`, so at level `K = k + 2m + 2` the invariant lies in `2^{k+1} X`.
  The transitions down to level `k` kill it.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.RealX2

open CategoryTheory ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.Even.AppE TensorProduct
  ZInQ.Contrib.K16Kato134IVV ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoTwist

open scoped commutatorElement

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx

/-! ### The commutator of two elementary unipotents -/

section Comm

variable {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] (b : Module.Basis (Fin 2) ℤ_[2] M)

/-- `W = [[1 + a², -a], [a, -1]]` (columns are the images of `e₀`, `e₁`). -/
def wEnd (a : ℤ_[2]) : Module.End ℤ_[2] M :=
  (1 + a * a) • k134Elem b 0 0 + a • k134Elem b 1 0 - a • k134Elem b 0 1 - k134Elem b 1 1

/-- `W⁻¹ = [[1, -a], [a, -(1 + a²)]]`. -/
def wEndInv (a : ℤ_[2]) : Module.End ℤ_[2] M :=
  k134Elem b 0 0 + a • k134Elem b 1 0 - a • k134Elem b 0 1 - (1 + a * a) • k134Elem b 1 1

theorem wEnd_mul_inv (a : ℤ_[2]) : wEnd b a * wEndInv b a = 1 := by
  refine b.ext fun i => ?_
  fin_cases i <;>
    simp [wEnd, wEndInv, k134Elem_basis, Module.End.mul_apply] <;> module

theorem wEndInv_mul (a : ℤ_[2]) : wEndInv b a * wEnd b a = 1 := by
  refine b.ext fun i => ?_
  fin_cases i <;>
    simp [wEnd, wEndInv, k134Elem_basis, Module.End.mul_apply] <;> module

theorem hP01 : k134Elem b 0 1 * k134Elem b 0 1 = (0 : ℤ_[2]) • k134Elem b 0 1 :=
  k134Elem_sq_offdiag b (by decide)

theorem hP10 : k134Elem b 1 0 * k134Elem b 1 0 = (0 : ℤ_[2]) • k134Elem b 1 0 :=
  k134Elem_sq_offdiag b (by decide)

theorem ha_neg (a : ℤ_[2]) : a + -a + a * -a * 0 = 0 := by ring

/-- **`[1 + a E₀₁, 1 + a E₁₀] = 1 + a² W`.** -/
theorem comm_formula (a : ℤ_[2]) (t : M) :
    k134Equiv (k134Elem b 0 1) a (-a) 0 (hP01 b) (ha_neg a)
        (k134Equiv (k134Elem b 1 0) a (-a) 0 (hP10 b) (ha_neg a)
          ((k134Equiv (k134Elem b 0 1) a (-a) 0 (hP01 b) (ha_neg a)).symm
            ((k134Equiv (k134Elem b 1 0) a (-a) 0 (hP10 b) (ha_neg a)).symm t))) =
      t + (a * a) • wEnd b a t := by
  have key : ((k134Equiv (k134Elem b 0 1) a (-a) 0 (hP01 b) (ha_neg a)).toLinearMap ∘ₗ
      (k134Equiv (k134Elem b 1 0) a (-a) 0 (hP10 b) (ha_neg a)).toLinearMap ∘ₗ
        (k134Equiv (k134Elem b 0 1) a (-a) 0 (hP01 b) (ha_neg a)).symm.toLinearMap ∘ₗ
          (k134Equiv (k134Elem b 1 0) a (-a) 0 (hP10 b) (ha_neg a)).symm.toLinearMap) =
      LinearMap.id + (a * a) • wEnd b a := by
    refine b.ext fun i => ?_
    fin_cases i <;>
      simp [k134Equiv_apply, k134Equiv_symm_apply, wEnd, k134Elem_basis] <;> module
  exact LinearMap.congr_fun key t

end Comm

/-! ### The link with the Tate module -/

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (x : Fin nb → ZMod 2)
variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- **The link between the levels of the tower and `T₂E`** (to be discharged at instantiation, with
`res = resKS S`). -/
structure TateLink where
  res : Gal(katoGTOmega/ℚ) →* GS S
  φ : ∀ k, ellTate E katoGTOmega →+ D.T k
  φ_surj : ∀ k, Function.Surjective (φ k)
  φ_ker : ∀ k t, φ k t = 0 ↔ ∃ u, t = (2 : ℤ_[2]) ^ (k + 1) • u
  φ_equiv : ∀ k σ t, φ k (ellTateRep E katoGTOmega σ t) = res σ • φ k t
  φ_compat : ∀ k t, D.τ k (φ (k + 1) t) = φ k t

variable {D E} (L : TateLink D E)

namespace TateLink

omit [E.IsElliptic] in
theorem φ_eq_of (k : ℕ) {t t' : ellTate E katoGTOmega} (h : L.φ k t = L.φ k t')
    (F : Module.End ℤ_[2] (ellTate E katoGTOmega)) : L.φ k (F t) = L.φ k (F t') := by
  have h0 : L.φ k (t - t') = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨u, hu⟩ := (L.φ_ker k _).1 h0
  have h1 : L.φ k (F t - F t') = 0 :=
    (L.φ_ker k _).2 ⟨F u, by rw [← map_sub, hu, map_smul]⟩
  rw [map_sub, sub_eq_zero] at h1
  exact h1

/-- The endomorphism of `T_k` induced by a `ℤ₂`-endomorphism of `T₂E`. -/
def descendFun (k : ℕ) (F : Module.End ℤ_[2] (ellTate E katoGTOmega)) (y : D.T k) : D.T k :=
  L.φ k (F (Classical.choose (L.φ_surj k y)))

omit [E.IsElliptic] in
theorem descendFun_φ (k : ℕ) (F : Module.End ℤ_[2] (ellTate E katoGTOmega))
    (t : ellTate E katoGTOmega) : L.descendFun k F (L.φ k t) = L.φ k (F t) :=
  L.φ_eq_of k (Classical.choose_spec (L.φ_surj k (L.φ k t))) F

/-- The descended endomorphism, additive. -/
def descend (k : ℕ) (F : Module.End ℤ_[2] (ellTate E katoGTOmega)) : D.T k →+ D.T k where
  toFun := L.descendFun k F
  map_zero' := by simpa using L.descendFun_φ k F 0
  map_add' y y' := by
    obtain ⟨t, rfl⟩ := L.φ_surj k y
    obtain ⟨t', rfl⟩ := L.φ_surj k y'
    rw [← map_add, L.descendFun_φ, L.descendFun_φ, L.descendFun_φ, map_add, map_add]

omit [E.IsElliptic] in
theorem descend_φ (k : ℕ) (F : Module.End ℤ_[2] (ellTate E katoGTOmega))
    (t : ellTate E katoGTOmega) : L.descend k F (L.φ k t) = L.φ k (F t) :=
  L.descendFun_φ k F t

omit [E.IsElliptic] in
theorem descend_descend (k : ℕ) (F G : Module.End ℤ_[2] (ellTate E katoGTOmega))
    (hFG : F * G = 1) (y : D.T k) : L.descend k F (L.descend k G y) = y := by
  obtain ⟨t, rfl⟩ := L.φ_surj k y
  rw [L.descend_φ, L.descend_φ, ← Module.End.mul_apply, hFG, Module.End.one_apply]

/-- The descended endomorphism on `X_{x,k} = T_k ⊗ A_k`. -/
def descendX (k : ℕ) (F : Module.End ℤ_[2] (ellTate E katoGTOmega)) :
    towMx D x k →ₗ[ZMod (2 ^ (k + 1))] towMx D x k :=
  TensorProduct.map ((L.descend k F).toZModLinearMap (2 ^ (k + 1))) LinearMap.id

omit [E.IsElliptic] in
theorem descendX_tmul (k : ℕ) (F : Module.End ℤ_[2] (ellTate E katoGTOmega)) (y : D.T k)
    (α : IwasawaLimit.cycLevel (k + 1)) :
    L.descendX x k F (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) y α) =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (L.descend k F y) α :=
  TensorProduct.map_tmul _ _ _ _

omit [E.IsElliptic] in
theorem descendX_descendX (k : ℕ) (F G : Module.End ℤ_[2] (ellTate E katoGTOmega))
    (hFG : F * G = 1) (v : towMx D x k) : L.descendX x k F (L.descendX x k G v) = v := by
  induction v using TwTensor.induction with
  | tmul y α => rw [descendX_tmul, descendX_tmul, L.descend_descend k F G hFG]
  | add v w hv hw => rw [map_add, map_add, hv, hw]

end TateLink

/-! ### Invariants are killed by a fixed power of two -/

theorem wtx_commutator (k : ℕ) (g₁ g₂ : GS S) : D.wtx x k ⁅g₁, g₂⁆ = 1 := by
  have h1 : D.wtx x k g₁ * D.wtx x k g₁⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : D.wtx x k g₂ * D.wtx x k g₂⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [commutatorElement_def, map_mul, map_mul, map_mul]
  linear_combination (D.wtx x k g₂ * D.wtx x k g₂⁻¹) * h1 + h2

omit [E.IsElliptic] in
theorem two_pow_smul_eq_nsmul (j : ℕ) (u : ellTate E katoGTOmega) :
    (2 : ℤ_[2]) ^ j • u = (2 ^ j : ℕ) • u := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat]

/-- The action of the commutator on `T_k`: `y ↦ y + 2^{2m+2} W̄ y`. -/
theorem comm_smul_T (m k : ℕ) (σ₁ σ₂ : Gal(katoGTOmega/ℚ))
    (h₁ : ellTateRep E katoGTOmega σ₁ =
      k134Equiv (k134Elem (k134Basis E) 0 1) ((2 : ℤ_[2]) ^ (m + 1)) (-(2 : ℤ_[2]) ^ (m + 1)) 0
        (hP01 (k134Basis E)) (ha_neg _))
    (h₂ : ellTateRep E katoGTOmega σ₂ =
      k134Equiv (k134Elem (k134Basis E) 1 0) ((2 : ℤ_[2]) ^ (m + 1)) (-(2 : ℤ_[2]) ^ (m + 1)) 0
        (hP10 (k134Basis E)) (ha_neg _))
    (y : D.T k) :
    L.res ⁅σ₁, σ₂⁆ • y = y + (2 ^ (2 * m + 2) : ℕ) •
      L.descend k (wEnd (k134Basis E) ((2 : ℤ_[2]) ^ (m + 1))) y := by
  obtain ⟨t, rfl⟩ := L.φ_surj k y
  rw [← L.φ_equiv, map_commutatorElement, commutatorElement_def, LinearEquiv.mul_apply,
    LinearEquiv.mul_apply, LinearEquiv.mul_apply, LinearEquiv.coe_inv, LinearEquiv.coe_inv, h₁, h₂,
    comm_formula, map_add, L.descend_φ]
  congr 1
  rw [← pow_add, show m + 1 + (m + 1) = 2 * m + 2 by ring, two_pow_smul_eq_nsmul, map_nsmul]

/-- The action of the commutator on `X_{x,k}`: `v ↦ v + 2^{2m+2} (W̄ ⊗ 1) v`. -/
theorem comm_smul_X (m k : ℕ) (σ₁ σ₂ : Gal(katoGTOmega/ℚ))
    (h₁ : ellTateRep E katoGTOmega σ₁ =
      k134Equiv (k134Elem (k134Basis E) 0 1) ((2 : ℤ_[2]) ^ (m + 1)) (-(2 : ℤ_[2]) ^ (m + 1)) 0
        (hP01 (k134Basis E)) (ha_neg _))
    (h₂ : ellTateRep E katoGTOmega σ₂ =
      k134Equiv (k134Elem (k134Basis E) 1 0) ((2 : ℤ_[2]) ^ (m + 1)) (-(2 : ℤ_[2]) ^ (m + 1)) 0
        (hP10 (k134Basis E)) (ha_neg _))
    (v : towMx D x k) :
    L.res ⁅σ₁, σ₂⁆ • v = v + (2 ^ (2 * m + 2) : ℕ) •
      L.descendX x k (wEnd (k134Basis E) ((2 : ℤ_[2]) ^ (m + 1))) v := by
  induction v using TwTensor.induction with
  | tmul y α =>
    rw [TwTensor.gsmul_tmul, map_commutatorElement, wtx_commutator, one_mul,
      ← map_commutatorElement, comm_smul_T L m k σ₁ σ₂ h₁ h₂, TwTensor.add_tmul, L.descendX_tmul]
    congr 1
  | add v w hv hw =>
    rw [smul_add, hv, hw, map_add, smul_add]
    abel

/-- **Invariants are killed by `2^{2m+2}`.** -/
theorem two_pow_smul_of_invariant (m k : ℕ) (σ₁ σ₂ : Gal(katoGTOmega/ℚ))
    (h₁ : ellTateRep E katoGTOmega σ₁ =
      k134Equiv (k134Elem (k134Basis E) 0 1) ((2 : ℤ_[2]) ^ (m + 1)) (-(2 : ℤ_[2]) ^ (m + 1)) 0
        (hP01 (k134Basis E)) (ha_neg _))
    (h₂ : ellTateRep E katoGTOmega σ₂ =
      k134Equiv (k134Elem (k134Basis E) 1 0) ((2 : ℤ_[2]) ^ (m + 1)) (-(2 : ℤ_[2]) ^ (m + 1)) 0
        (hP10 (k134Basis E)) (ha_neg _))
    {v : towMx D x k} (hv : L.res ⁅σ₁, σ₂⁆ • v = v) : (2 ^ (2 * m + 2) : ℕ) • v = 0 := by
  rw [comm_smul_X x L m k σ₁ σ₂ h₁ h₂, add_eq_left] at hv
  have h1 := congrArg (L.descendX x k (wEndInv (k134Basis E) ((2 : ℤ_[2]) ^ (m + 1)))) hv
  rw [map_nsmul, L.descendX_descendX x k _ _ (wEndInv_mul _ _), map_zero] at h1
  exact h1

/-! ### The vanishing -/

/-- **X2b: every compatible family of `G_S`-invariants of the specialized tower is zero.** -/
theorem global_family_zero (L : TateLink D E) (hS : SerreOpenImage2 E) (hN : EllNoCMQbar E) (v : ∀ k, towMx D x k)
    (hinv : ∀ k, v k ∈ (towRep D x k).ρ.invariants)
    (hcomp : ∀ k, towMxMu D x k (v (k + 1)) = v k) : ∀ k, v k = 0 := by
  obtain ⟨m, hm⟩ := k134_serre_elem E hS hN
  obtain ⟨σ₁, h₁⟩ := hm (k134Elem (k134Basis E) 0 1) (-(2 : ℤ_[2]) ^ (m + 1)) 0
    (hP01 (k134Basis E)) (ha_neg _)
  obtain ⟨σ₂, h₂⟩ := hm (k134Elem (k134Basis E) 1 0) (-(2 : ℤ_[2]) ^ (m + 1)) 0
    (hP10 (k134Basis E)) (ha_neg _)
  intro k
  have hK : (2 ^ (2 * m + 2) : ℕ) • v (k + (2 * m + 2)) = 0 :=
    two_pow_smul_of_invariant x L m (k + (2 * m + 2)) σ₁ σ₂ h₁ h₂ (hinv _ (L.res ⁅σ₁, σ₂⁆))
  have := free_towMx D x (k + (2 * m + 2))
  obtain ⟨w, hw⟩ := exists_eq_two_pow_smul (N := k + (2 * m + 2) + 1) (j := 2 * m + 2) (by omega)
    (v (k + (2 * m + 2))) hK
  rw [show k + (2 * m + 2) + 1 - (2 * m + 2) = k + 1 by omega] at hw
  rw [← towMxMuIter_of_compatible D x v hcomp k (2 * m + 2), hw, towMxMuIter_two_pow_smul]

/-- `H⁰(G_S, X_{x,k}) ≃ X_{x,k}^{G_S}` on underlying modules (`zeroIso`). -/
def h0EquivG (k : ℕ) :
    (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
      (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (continuousCohomology 0 (towRep D x k)) ≃ₗ[
        IwasawaLimit.cycLevel (k + 1)]
      (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
        (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (↧↥(towRep D x k).ρ.invariants) :=
  ((forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
    (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).mapIso
      (ContinuousCohomology.zeroIso (towRep D x k))).toLinearEquiv

/-- The value in `X_{x,k}` of a class of `H⁰(G_S, X_{x,k})`. -/
def h0ValG (k : ℕ) : (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
      (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (continuousCohomology 0 (towRep D x k)) →ₗ[
        IwasawaLimit.cycLevel (k + 1)] towMx D x k :=
  ((towRep D x k).ρ.invariants.subtype).comp (h0EquivG (D := D) x k).toLinearMap

/-- **X2b on `continuousCohomology 0`**: a family of classes of `H⁰(G_S, X_{x,k})` whose values
are compatible under the transitions is zero. -/
theorem global_h0_family_zero (L : TateLink D E) (hS : SerreOpenImage2 E) (hN : EllNoCMQbar E)
    (z : ∀ k, (forget₂ (TopModuleCat (IwasawaLimit.cycLevel (k + 1)))
      (ModuleCat (IwasawaLimit.cycLevel (k + 1)))).obj (continuousCohomology 0 (towRep D x k)))
    (hz : ∀ k, towMxMu D x k (h0ValG x (k + 1) (z (k + 1))) = h0ValG x k (z k)) : ∀ k, z k = 0 := by
  have h := global_family_zero x L hS hN (fun k => h0ValG x k (z k))
    (fun k => ((h0EquivG x k) (z k)).2) hz
  intro k
  apply Subtype.val_injective.comp (h0EquivG (D := D) x k).injective
  rw [Function.comp_apply, Function.comp_apply, map_zero]
  exact h k

end ZInQ.Manuscript.RC.Even.RealX2
