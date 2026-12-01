import ZInQKernel.Contrib.OneProof.Ms3StageMaps.StagePin
import ZInQKernel.Contrib.RC53Assist.ResidualFiniteness.StageResidual
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.Iota

/-!
# Q2′, part 8: the fibre `t = 0` of the stage coefficients

Lemma 8.8 (M: tex 2724–2727, 4428–4437). The stage maps `ιₛ` land in the fibre `t = 0` of the
stage complex, `Rz s ⊗_{A_s} C_∅`, with `A_s = Λ/(2^s, t^s)` acting through `fib0 : t ↦ 0`. By the
tree's residual comparison (`residualSelmerHom`, bijective) this is the Selmer complex of the
residual coefficients `Rz s ⊗_{A_s} M_s`; at `t = 0` the character `χ_h(1 + t)^ξ` of `M_s` becomes
`χ_h`, so these coefficients receive `(ℤ/2^s ⊗ E[2^s])(χ_h)`.

* `rzEquiv` (definition): `ℤ₂/2^s ≅ ℤ/2^s`; `rzEquiv_fib0` (PROVED): the two constant
  coefficients agree, `fib0 = acoefConst ∘ stageEquiv` through `rzEquiv`.
* `fibAlgebra` (definition): `A_s → Rz s` as an algebra (the one of `GCx.baseChange (fib0 s)`).
* **`fibreCoef`** (definition): `(ℤ/2^s ⊗ T)(χ) → Rz s ⊗_{A_s} (A_s ⊗ T)(α)`,
  `a ⊗ t ↦ a ⊗ (1 ⊗ t)`; **`fibreCoef_smul`** (PROVED): it is `G`-equivariant as soon as the
  constant coefficient of `α` is `χ`.
* **`ghomInv`** (definition), `ghomInv_comp` (PROVED): the inverse of a degreewise bijective chain
  map (for the inverse of `residualSelmerHom`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Manuscript.RC.Wiring (StageRing stageMk stageCompModule)
open ZInQ.Manuscript.RC.Limits (stageEquiv stageMap)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz fib0 fib0_stageMk)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (BCoef bcTmul smul_bcTmul)
open ZInQ.Manuscript.RC.KummerMaps (acoefConst oneTmul oneTmul_apply)
open ZInQ.Manuscript.RC.CoefModules (CoefMod intUnitsTo)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.SelmerComplex (GKS)
open NumberField IsDedekindDomain TensorProduct

/-! ### The constant coefficient -/

/-- `2^s ℤ₂` is the kernel of the reduction `ℤ₂ → ℤ/2^s`. PROVED. -/
theorem twoAdicStage_eq_ker (s : ℕ) :
    twoAdicStage s = RingHom.ker (PadicInt.toZModPow (p := 2) s) := by
  rw [PadicInt.ker_toZModPow, twoAdicStage, Nat.cast_ofNat]

/-- **`ℤ₂/2^s ≅ ℤ/2^s`.** Definition. -/
def rzEquiv (s : ℕ) : Rz s ≃+* ZMod (2 ^ s) :=
  (Ideal.quotEquivOfEq (twoAdicStage_eq_ker s)).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _))

theorem rzEquiv_mk (s : ℕ) (c : ℤ_[2]) :
    rzEquiv s (Ideal.Quotient.mk (twoAdicStage s) c) = PadicInt.toZModPow s c :=
  rfl

/-- **The two constant coefficients agree**: `fib0 = acoefConst ∘ stageEquiv` through `rzEquiv`.
PROVED. -/
theorem rzEquiv_fib0 (s : ℕ) (hs : s ≠ 0) (y : StageRing s) :
    rzEquiv s (fib0 s y) = acoefConst s hs (stageEquiv s y) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  change rzEquiv s (fib0 s (stageMk s f)) = acoefConst s hs (stageMap s f)
  rw [fib0_stageMk, rzEquiv_mk]
  change _ = Ideal.Quotient.lift _ Polynomial.constantCoeff _
    (Ideal.Quotient.mk _ (PowerSeries.trunc s (PowerSeries.map (PadicInt.toZModPow s) f)))
  rw [Ideal.Quotient.lift_mk, Polynomial.constantCoeff_apply, PowerSeries.coeff_trunc]
  simp only [show 0 < s from Nat.pos_of_ne_zero hs, ↓reduceIte, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]

/-- `A_s → Rz s`, `t ↦ 0`, as an algebra (the algebra of `GCx.baseChange (fib0 s)`).
Definition. -/
abbrev fibAlgebra (s : ℕ) : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra

/-! ### The residual coefficients receive `(ℤ/2^s ⊗ T)(χ)` -/

section Coef

attribute [local instance] fibAlgebra

variable {K : Type} [Field K] [NumberField K] {S₀ : Set (HeightOneSpectrum (𝓞 K))} (s : ℕ)
  (α : GKS K S₀ →* (Acoef s)ˣ) (χ : GKS K S₀ →* ℤˣ) (T : Type) [AddCommGroup T]
  [DistribMulAction (GKS K S₀) T]

attribute [local instance] stageCompModule in
/-- **`(ℤ/2^s ⊗ T)(χ) → Rz s ⊗_{A_s} (A_s ⊗ T)(α)`**, `a ⊗ t ↦ a ⊗ (1 ⊗ t)` (`ℤ/2^s ≅ Rz s`).
Definition. -/
def fibreCoef :
    CoefMod (ZMod (2 ^ s)) ((intUnitsTo (ZMod (2 ^ s))).comp χ) T →+
      BCoef (StageRing s) (Rz s) (CoefMod (Acoef s) α T) :=
  (TensorProduct.lift (LinearMap.mk₂ ℤ (fun (a : ZMod (2 ^ s)) (t : T) =>
      bcTmul (StageRing s) (Rz s) (CoefMod (Acoef s) α T) ((rzEquiv s).symm a)
        (oneTmul (Acoef s) α T t))
    (fun a a' t => by
      rw [map_add, bcTmul, bcTmul, bcTmul, TensorProduct.add_tmul]
      rfl)
    (fun c a t => by
      rw [map_zsmul, bcTmul, bcTmul]
      exact (TensorProduct.smul_tmul' c _ _).symm)
    (fun a t t' => by
      rw [map_add, bcTmul, bcTmul, bcTmul, TensorProduct.tmul_add]
      rfl)
    (fun c a t => by
      rw [map_zsmul, bcTmul, bcTmul, TensorProduct.tmul_smul]
      rfl))).toAddMonoidHom.comp
    (CoefMod.equiv (ZMod (2 ^ s)) ((intUnitsTo (ZMod (2 ^ s))).comp χ)
      T).symm.toAddEquiv.toAddMonoidHom

omit [NumberField K] [DistribMulAction (GKS K S₀) T] in
attribute [local instance] stageCompModule in
theorem fibreCoef_tmul (a : ZMod (2 ^ s)) (t : T) :
    fibreCoef s α χ T (CoefMod.equiv (ZMod (2 ^ s)) ((intUnitsTo (ZMod (2 ^ s))).comp χ) T
        (a ⊗ₜ[ℤ] t)) =
      bcTmul (StageRing s) (Rz s) (CoefMod (Acoef s) α T) ((rzEquiv s).symm a)
        (oneTmul (Acoef s) α T t) :=
  rfl

omit [NumberField K] in
/-- On `M_s`, `g` acts on `1 ⊗ t` through `α(g)`, read in `A_s`. PROVED. -/
theorem smul_oneTmul_stage (g : GKS K S₀) (t : T) :
    g • oneTmul (Acoef s) α T t =
      (letI := stageCompModule s α T
       ((stageEquiv s).symm (α g : Acoef s) • oneTmul (Acoef s) α T (g • t) :
        CoefMod (Acoef s) α T)) := by
  let _ : Module (StageRing s) (CoefMod (Acoef s) α T) := stageCompModule s α T
  change _ = (stageEquiv s ((stageEquiv s).symm (α g : Acoef s))) • oneTmul (Acoef s) α T (g • t)
  rw [RingEquiv.apply_symm_apply, oneTmul_apply, oneTmul_apply, CoefMod.smul_tmul, mul_one,
    ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

omit [NumberField K] in
attribute [local instance] stageCompModule ZInQ.Manuscript.RC.Wiring.stageComp_smulCommClass in
/-- **`fibreCoef` is `G`-equivariant** when the constant coefficient of `α` is `χ`
(at `t = 0`, `χ_h(1 + t)^ξ ↦ χ_h`). PROVED. -/
theorem fibreCoef_smul (hs : s ≠ 0) (hα : ∀ g, acoefConst s hs (α g) = ((χ g : ℤˣ) : ℤ))
    (g : GKS K S₀) (z : CoefMod (ZMod (2 ^ s)) ((intUnitsTo (ZMod (2 ^ s))).comp χ) T) :
    fibreCoef s α χ T (g • z) = g • fibreCoef s α χ T z := by
  obtain ⟨w, rfl⟩ :=
    (CoefMod.equiv (ZMod (2 ^ s)) ((intUnitsTo (ZMod (2 ^ s))).comp χ) T).surjective z
  induction w using TensorProduct.inductionOn with
  | tmul a t =>
    rw [CoefMod.smul_tmul, fibreCoef_tmul, fibreCoef_tmul, smul_bcTmul, smul_oneTmul_stage,
      bcTmul, bcTmul, ← TensorProduct.smul_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    congr 1
    rw [map_mul]
    congr 1
    apply (rzEquiv s).injective
    rw [RingEquiv.apply_symm_apply, rzEquiv_fib0 s hs, RingEquiv.apply_symm_apply, hα]
    rfl
  | add x y hx hy => rw [map_add, smul_add, map_add, hx, hy, map_add, smul_add]

end Coef

/-! ### The inverse of a bijective chain map -/

/-- **The inverse of a degreewise bijective chain map.** Definition. -/
def ghomInv {R : Type} [CommRing R] {C D : GCx R} (f : GHom C D)
    (hf : ∀ n, Function.Bijective (f.f n n rfl)) : GHom D C where
  f i j h := h ▸ (LinearEquiv.ofBijective (f.f i i rfl) (hf i)).symm.toLinearMap
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    apply (hf i₁).1
    have e1 : ∀ n (y : D.X n),
        f.f n n rfl ((LinearEquiv.ofBijective (f.f n n rfl) (hf n)).symm y) = y :=
      fun n y => (LinearEquiv.ofBijective (f.f n n rfl) (hf n)).apply_symm_apply y
    change f.f i₁ i₁ rfl ((LinearEquiv.ofBijective (f.f i₁ i₁ rfl) (hf i₁)).symm (D.d i i₁ h₁ x)) =
      f.f i₁ i₁ rfl (C.d i i₁ h₂ ((LinearEquiv.ofBijective (f.f i i rfl) (hf i)).symm x))
    rw [f.comm i i₁ i i₁ rfl h₂ h₂ rfl, e1, e1]

/-- The inverse is a right inverse. PROVED. -/
theorem ghomInv_apply {R : Type} [CommRing R] {C D : GCx R} (f : GHom C D)
    (hf : ∀ n, Function.Bijective (f.f n n rfl)) (n : ℤ) (y : D.X n) :
    f.f n n rfl ((ghomInv f hf).f n n rfl y) = y :=
  (LinearEquiv.ofBijective (f.f n n rfl) (hf n)).apply_symm_apply y

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
