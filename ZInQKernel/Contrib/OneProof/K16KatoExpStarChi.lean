import ZInQKernel.Contrib.OneProof.K16KatoCodInst
import ZInQKernel.Contrib.OneProof.K16KatoChiPart

/-!
# The `χ`-part of `exp*`: `D_dR(pr_χ)` through the target identification

For a level `m ≠ 0`, `n = toPNat' m`, a quadratic character `χ : (ℤ/n)ˣ → {±1}`, an element
`s ∈ ℚ(ζ_m)` of the `χ`-eigenspace (`σ_a s = χ(a) • s`, a `ℤ`-multiple) and `f₀ ∈ S(f)`:

* `katoChiId L D ψ : V(f)(1) ≃ U_χ`: the two representations share the carrier `ℚ₂ ⊗_{ℤ₂} L`, and
  `σ` acts on `U_χ` by `χ(σ)` times its action on `V(f)(1)` (`katoVf1Twist_ρ_katoChiId`);
* `t_h = katoArtinB m (1 ⊗ s)`, the image of `s` in `B_dR` through `ℚ(ζ_m) → L ⊆ ℚ̄₂ → B_dR⁺`; it
  transforms by `χ` (`bdrAct_katoArtinB_chi`);
* **`katoChiLine Pd L m χ s hs f₀ : Fil⁰ D_dR(U_χ)`**, the element `t_h · cmpF(1 ⊗ f₀)`
  (`coe_katoChiLine`);
* **`katoExpStarF_chi`**: if `x ∈ Fil⁰ D_dR(V_m)` satisfies
  `Σ_{a ∈ (ℤ/m)ˣ} χ(a) σ_a(cod x) = v · (1 ⊗ f₀ ⊗ s)`, then `D_dR(pr_χ)(x) = v · katoChiLine`
  (the normalizing constant is `1`).

The proof: on `x = Σ_k x_k · y_k` (the `Fil⁰` tensor equivalence with the Artin basis `y`),
`D_dR(pr_χ)` gives `Σ_k ι ε(T ζ^k) · x_k` with `T = Σ_a χ(a) σ_a⁻¹`
(`tensorMap_katoChiProj_bdRMul_y`),
so `D_dR(pr_χ) ∘ cod⁻¹` sends `q ⊗ f ⊗ z` to `ι ε(T z) · cmpF(q ⊗ f)`
(`tensorMap_katoChiProj_codSymm`); then
`pr_χ ∘ [g] = χ(g) pr_χ` (`katoChiProj_shapMulGQ`), `cod_act` and `T s = φ(n) s` (`katoChiT_eigen`).

All results are PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular ZInQ.Contrib.PAdicHodge.ArtinDdR
  ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

attribute [local instance] katoArtinL_finiteDimensional

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'}

section Generic

/-- `b ⊗ (k • w) = k • (b ⊗ w)` for `k : ℕ`. -/
theorem katoChi_tmul_nsmul {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] (b : A) (k : ℕ) (w : M) :
    b ⊗ₜ[R] (k • w) = k • (b ⊗ₜ[R] w) :=
  map_nsmul (TensorProduct.mk R A M b) k w

/-- `b ⊗ (k • w) = k • (b ⊗ w)` for `k : ℤ`. -/
theorem katoChi_tmul_zsmul {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] (b : A) (k : ℤ) (w : M) :
    b ⊗ₜ[R] (k • w) = k • (b ⊗ₜ[R] w) :=
  map_zsmul (TensorProduct.mk R A M b) k w

/-- `q ⊗ (k • y) = (k : ℚ₂) • (q ⊗ y)` on `ℚ₂ ⊗_{ℤ₂} N`, for `k : ℤ`. -/
theorem katoChi_tmul_intCast_smul {N : Type*} [AddCommGroup N] [Module ℤ_[2] N] (q : ℚ_[2]) (k : ℤ)
    (y : N) : q ⊗ₜ[ℤ_[2]] (k • y) = (k : ℚ_[2]) • (q ⊗ₜ[ℤ_[2]] y) := by
  rw [Int.cast_smul_eq_zsmul ℚ_[2], katoChi_tmul_zsmul]

/-- `(c t) • (c X) = t • X` when `c · c = 1`. -/
theorem katoChi_smul_smul_of_mul_self {R A U : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid U] [Module R U] [Module A U] [IsScalarTower R A U] {c : R} (hc : c * c = 1)
    (t : A) (X : U) : (c • t) • (c • X) = t • X := by
  rw [smul_assoc, smul_algebra_smul_comm, smul_smul, hc, one_smul]

/-- `id ⊗ f` is `B_dR`-linear. -/
theorem katoChi_tensorMap_smul {V V' : TopRep.{0} ℚ_[2] (GK 2 ⊥)} (f : V →ₗ[ℚ_[2]] V') (b : BdR 2)
    (x : BdR 2 ⊗[ℚ_[2]] V) : tensorMap f (b • x) = b • tensorMap f x := by
  induction x using TensorProduct.inductionOn with
  | tmul b' v => rw [TensorProduct.smul_tmul', tensorMap_tmul, tensorMap_tmul,
      TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

end Generic

section Carrier

/-- The carrier of `U_χ = katoVf1Twist L D ψ` is `ℚ₂ ⊗_{ℤ₂} L.L` (by definition). -/
def katoVf1TwistCarrierChi (L : KatoLattice W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    katoVf1Twist L D ψ ≃ₗ[ℚ_[2]] ℚ_[2] ⊗[ℤ_[2]] L.L :=
  LinearEquiv.refl _ _

/-- `V(f)(1)` and `U_χ` have the same carrier `ℚ₂ ⊗_{ℤ₂} L.L`: the identity, as a `ℚ₂`-linear
equivalence `katoVf1 L ≃ katoVf1Twist L D ψ`. -/
def katoChiId (L : KatoLattice W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    katoVf1 L ≃ₗ[ℚ_[2]] katoVf1Twist L D ψ :=
  (katoVf1Carrier L).trans (katoVf1TwistCarrierChi L D ψ).symm

/-- `σ` acts on `U_χ` by `ψ(κ_D σ)` times its action on `V(f)(1)`. -/
theorem katoVf1Twist_ρ_katoChiId (L : KatoLattice W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ)
    (g : GK 2 ⊥) (v : katoVf1 L) :
    (katoVf1Twist L D ψ).ρ g (katoChiId L D ψ v) =
      (((ψ (katoCycD D (katoLCIota (katoRGofGK g))) : ℤˣ) : ℤ) : ℚ_[2]) •
        katoChiId L D ψ ((katoVf1 L).ρ g v) := by
  obtain ⟨v, rfl⟩ := (katoVf1Carrier L).symm.surjective v
  induction v using TensorProduct.inductionOn with
  | tmul q l =>
    change q ⊗ₜ (((ψ (katoCycD D (katoLCIota (katoRGofGK g))) : ℤˣ) : ℤ) •
        katoL1Rep W L (katoLCIota (katoRGofGK g)) l) =
      (((ψ (katoCycD D (katoLCIota (katoRGofGK g))) : ℤˣ) : ℤ) : ℚ_[2]) •
        (q ⊗ₜ katoL1Rep W L (katoLCIota (katoRGofGK g)) l)
    exact katoChi_tmul_intCast_smul q _ _
  | add x y hx hy =>
    have e : (katoVf1Carrier L).symm (x + y) =
        (katoVf1Carrier L).symm x + (katoVf1Carrier L).symm y := map_add _ x y
    rw [e, map_add, map_add, hx, hy, map_add, map_add, smul_add]

/-- On `B_dR ⊗ -`: `σ (id ⊗ katoChiId)(x) = ψ(κ_D σ) (id ⊗ katoChiId)(σ x)`. -/
theorem bdRTensorAct_katoChiId (L : KatoLattice W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ)
    (g : GK 2 ⊥) (x : BdR 2 ⊗[ℚ_[2]] katoVf1 L) :
    bdRTensorAct (katoVf1Twist L D ψ) g (tensorMap (katoChiId L D ψ).toLinearMap x) =
      (((ψ (katoCycD D (katoLCIota (katoRGofGK g))) : ℤˣ) : ℤ) : ℚ_[2]) •
        tensorMap (katoChiId L D ψ).toLinearMap (bdRTensorAct (katoVf1 L) g x) := by
  have key : bdRTensorAct (katoVf1Twist L D ψ) g ∘ₗ tensorMap (katoChiId L D ψ).toLinearMap =
      (((ψ (katoCycD D (katoLCIota (katoRGofGK g))) : ℤˣ) : ℤ) : ℚ_[2]) •
        (tensorMap (katoChiId L D ψ).toLinearMap ∘ₗ bdRTensorAct (katoVf1 L) g) := by
    refine TensorProduct.ext' fun b v => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, tensorMap_tmul,
      bdRTensorAct_tmul, bdRTensorAct_tmul, tensorMap_tmul]
    erw [katoVf1Twist_ρ_katoChiId]
    rw [TensorProduct.tmul_smul]
    rfl
  exact LinearMap.congr_fun key x

end Carrier

section Th

variable (m : ℕ)

/-- `t = katoArtinB m (1 ⊗ z)` is `ι(ε(z))` with `ι = embPlus 2 (katoArtinL m)`, in `B_dR⁺`. -/
theorem katoArtinB_one_tmul (z : CyclotomicField m ℚ) :
    katoArtinB m ((1 : ℚ_[2]) ⊗ₜ z) =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[2] 2) (BdR 2)
        (embPlus 2 (katoArtinL m) (katoArtinEpsL m z)) := by
  change katoArtinEmbK m (epsE ℚ_[2] (katoArtinL m) (CyclotomicField m ℚ) (katoArtinEpsL m)
    ((1 : ℚ_[2]) ⊗ₜ z)) = _
  rw [epsE_tmul, map_one, one_mul]
  rfl

/-- `σ (ι ε(s)) = χ(κ σ) ι ε(s)` for `s` in the `χ`-eigenspace. -/
theorem bdrAct_katoArtinB_chi (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ)
    (s : CyclotomicField m ℚ) (hs : ∀ a, katoArtinSig m a s = ((χ a : ℤˣ) : ℤ) • s)
    (σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))) :
    bdrAct 2 (σ : GQp 2) (katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s)) =
      (((χ (katoArtinKappa m σ) : ℤˣ) : ℤ) : ℚ_[2]) • katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) := by
  rw [bdrAct_katoArtinB, sigE_tmul, hs, katoChi_tmul_zsmul, map_zsmul, Int.cast_smul_eq_zsmul ℚ_[2]]

/-- `T = Σ_a χ(a) σ_a⁻¹ : ℚ(ζ_m) → ℚ(ζ_m)`, the `χ`-projector (up to the factor `φ(n)`). -/
def katoChiT (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) :
    CyclotomicField m ℚ →ₗ[ℚ] CyclotomicField m ℚ :=
  ∑ a, ((χ a : ℤˣ) : ℤ) • (katoArtinSig m a⁻¹).toLinearMap

/-- `T z = Σ_a χ(a) σ_a⁻¹ z`. -/
theorem katoChiT_apply (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (z : CyclotomicField m ℚ) :
    katoChiT m χ z = ∑ a, ((χ a : ℤˣ) : ℤ) • katoArtinSig m a⁻¹ z := by
  rw [katoChiT, LinearMap.sum_apply]
  rfl

/-- **`T s = φ(n) s`** for `s` in the `χ`-eigenspace. -/
theorem katoChiT_eigen (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (s : CyclotomicField m ℚ)
    (hs : ∀ a, katoArtinSig m a s = ((χ a : ℤˣ) : ℤ) • s) :
    katoChiT m χ s = Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ • s := by
  rw [katoChiT_apply, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs, smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_smul]

end Th

section Compute

/-- **`pr_χ ∘ Ψ` on `u ⊗ [a]`**: `pr_χ(Ψ(u ⊗ [a])) = χ(a) u`. -/
theorem katoChiProj_inducedTensor (L : KatoLattice W) (m : ℕ)
    (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (v : katoVf1 L)
    (a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    katoChiProj L (Nat.toPNat' m) χ (katoInducedTensor L m (v ⊗ₜ katoArtinOf m a)) =
      (((χ a : ℤˣ) : ℤ) : ℚ_[2]) • katoChiId L _ χ v := by
  obtain ⟨v, rfl⟩ := (katoVf1Carrier L).symm.surjective v
  induction v using TensorProduct.inductionOn with
  | tmul q l =>
    have h1 := katoInducedTensor_tmul L m q l a 1
    change (katoChiProjT L _ χ).baseChange ℚ_[2] (katoH1locNatVCarrier L _ (katoInducedTensor L m
        ((katoVf1Carrier L).symm (q ⊗ₜ l) ⊗ₜ
          (katoArtinCarrier m).symm (MonoidAlgebra.single a 1)))) =
      (((χ a : ℤˣ) : ℤ) : ℚ_[2]) • (q ⊗ₜ l)
    rw [h1, LinearMap.baseChange_tmul, katoChiProjT_tmul, katoPsiLift_single, one_mul, mul_one,
      Int.cast_smul_eq_zsmul ℤ_[2]]
    exact katoChi_tmul_intCast_smul q _ l
  | add x y hx hy =>
    have e : (katoVf1Carrier L).symm (x + y) =
        (katoVf1Carrier L).symm x + (katoVf1Carrier L).symm y := map_add _ x y
    rw [e, TensorProduct.add_tmul, map_add, map_add, hx, hy, map_add, smul_add]

/-- On `B_dR ⊗ -`: `(id ⊗ pr_χ)(z · (1 ⊗ [a])) = χ(a) (id ⊗ katoChiId)(z)`. -/
theorem tensorMap_katoChiProj_bdRMul_of (L : KatoLattice W) (m : ℕ)
    (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (z : BdR 2 ⊗[ℚ_[2]] katoVf1 L)
    (a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    tensorMap (katoChiProj L (Nat.toPNat' m) χ)
        (bdRMul (katoInducedTensor L m).toLinearMap z ((1 : BdR 2) ⊗ₜ katoArtinOf m a)) =
      (((χ a : ℤˣ) : ℤ) : ℚ_[2]) • tensorMap (katoChiId L _ χ).toLinearMap z := by
  have key : tensorMap (katoChiProj L (Nat.toPNat' m) χ) ∘ₗ
      (bdRMul (katoInducedTensor L m).toLinearMap).flip ((1 : BdR 2) ⊗ₜ katoArtinOf m a) =
      (((χ a : ℤˣ) : ℤ) : ℚ_[2]) • tensorMap (katoChiId L _ χ).toLinearMap := by
    refine TensorProduct.ext' fun b v => ?_
    rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, bdRMul_tmul, mul_one,
      tensorMap_tmul, tensorMap_tmul]
    simp only [LinearEquiv.coe_coe]
    rw [katoChiProj_inducedTensor, TensorProduct.tmul_smul]
  exact LinearMap.congr_fun key z

/-- The Artin basis vector `y_l = Σ_a ι ε'(σ_a⁻¹(1 ⊗ ζ^l)) ⊗ [a]` in `B_dR ⊗ W_m`. -/
theorem katoArtinY_coe_sum (m : ℕ) (l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    ((katoArtinY m l : DdR (katoArtinRep m)) : BdR 2 ⊗[ℚ_[2]] katoArtinRep m) =
      ∑ a, katoArtinB m ((1 : ℚ_[2]) ⊗ₜ katoArtinSig m a⁻¹ (katoArtinB0 m l)) •
        ((1 : BdR 2) ⊗ₜ katoArtinOf m a) := by
  rw [katoArtinY_eq_psi, katoArtinPsiDdREquiv_apply, katoArtinPsiDdR0_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sigE_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **`D_dR(pr_χ)` against the Artin basis**:
`(id ⊗ pr_χ)(z · y_l) = ι ε(T ζ^l) · (id ⊗ katoChiId)(z)`. -/
theorem tensorMap_katoChiProj_bdRMul_y (L : KatoLattice W) (m : ℕ)
    (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (z : BdR 2 ⊗[ℚ_[2]] katoVf1 L)
    (l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    tensorMap (katoChiProj L (Nat.toPNat' m) χ) (bdRMul (katoInducedTensor L m).toLinearMap z
        ((katoArtinY m l : DdR (katoArtinRep m)) : BdR 2 ⊗[ℚ_[2]] katoArtinRep m)) =
      katoArtinB m ((1 : ℚ_[2]) ⊗ₜ katoChiT m χ (katoArtinB0 m l)) •
        tensorMap (katoChiId L _ χ).toLinearMap z := by
  rw [katoArtinY_coe_sum, map_sum, map_sum, katoChiT_apply, TensorProduct.tmul_sum, map_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bdRMul_smul_right, katoChi_tensorMap_smul, tensorMap_katoChiProj_bdRMul_of,
    katoChi_tmul_zsmul,
    map_zsmul, ← Int.cast_smul_eq_zsmul ℚ_[2], smul_assoc, smul_comm]

end Compute

/-- `ι ε(1 ⊗ T s) = |(ℤ/m)ˣ| · ι ε(1 ⊗ s)` for a `χ`-eigenvector `s`. -/
theorem katoArtinB_chiT_eigen (m : ℕ) (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ)
    (s : CyclotomicField m ℚ) (hs : ∀ a, katoArtinSig m a s = ((χ a : ℤˣ) : ℤ) • s) :
    katoArtinB m ((1 : ℚ_[2]) ⊗ₜ katoChiT m χ s) =
      ((Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ : ℕ) : ℚ_[2]) •
        katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) := by
  rw [katoChiT_eigen m χ s hs, katoChi_tmul_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]

section Line

variable (Pd : KatoPeriodDatumDR W) (L : KatoLattice W) (m : ℕ)
  (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (s : CyclotomicField m ℚ)
  (hs : ∀ a, katoArtinSig m a s = ((χ a : ℤˣ) : ℤ) • s) (f₀ : Pd.Sf)

/-- `u · u = 1` in `ℚ₂` for `u : ℤˣ`. -/
theorem katoChi_intCast_units_mul_self (u : ℤˣ) : ((u : ℤ) : ℚ_[2]) * ((u : ℤ) : ℚ_[2]) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

include hs in
/-- `t_h · cmpF(1 ⊗ f₀)` lies in `D_dR(U_χ)`. -/
theorem katoChiLine_mem_DdR :
    katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) • tensorMap (katoChiId L _ χ).toLinearMap
      ((Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 L) ∈
        DdR (katoVf1Twist L (Nat.toPNat' m) χ) := by
  intro g
  have hd : bdRTensorAct (katoVf1 L) g
      ((Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 L) =
      ((Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 L) :=
    (Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)).2 g
  have e3 := bdRTensorAct_katoChiId L (Nat.toPNat' m) χ g
    ((Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 L)
  rw [hd] at e3
  have e2 := bdrAct_katoArtinB_chi m χ s hs g
  have hk := katoChi_intCast_units_mul_self (χ (katoArtinKappa m g))
  change bdRTensorAct (katoVf1Twist L (Nat.toPNat' m) χ) g (katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) •
    tensorMap (katoChiId L _ χ).toLinearMap
      ((Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 L)) = _
  refine (bdRTensorAct_smul' g _ _).trans ?_
  refine (congrArg₂ HSMul.hSMul e2 e3).trans ?_
  exact katoChi_smul_smul_of_mul_self hk _ _

/-- `t_h · cmpF(1 ⊗ f₀)` lies in the image of `Fil⁰ B_dR ⊗ U_χ`. -/
theorem katoChiLine_mem_rangeFilB :
    katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) • tensorMap (katoChiId L _ χ).toLinearMap
      ((Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 L) ∈
        rangeFilB (katoVf1Twist L (Nat.toPNat' m) χ) 0 := by
  rw [katoArtinB_one_tmul]
  exact smul_mem_rangeFilB _ (lTensor_mem_rangeFilB _ (Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀)).2)

/-- **The `χ`-line** `t_h · cmpF(1 ⊗ f₀) ∈ Fil⁰ D_dR(U_χ)`, with `t_h = katoArtinB m (1 ⊗ s)` the
image of `s` in `B_dR` and `cmpF` Kato's comparison at the lattice `L`. -/
def katoChiLine : Fil (katoVf1Twist L (Nat.toPNat' m) χ) 0 :=
  ⟨⟨katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) • tensorMap (katoChiId L _ χ).toLinearMap
      ((Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 L),
    katoChiLine_mem_DdR Pd L m χ s hs f₀⟩, katoChiLine_mem_rangeFilB Pd L m χ s f₀⟩

/-- `katoChiLine = t_h · (id ⊗ katoChiId)(cmpF(1 ⊗ f₀))` in `B_dR ⊗ U_χ`. -/
theorem coe_katoChiLine :
    ((katoChiLine Pd L m χ s hs f₀ : DdR (katoVf1Twist L (Nat.toPNat' m) χ)) :
      BdR 2 ⊗[ℚ_[2]] katoVf1Twist L (Nat.toPNat' m) χ) =
      katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) • tensorMap (katoChiId L _ χ).toLinearMap
        ((Pd.cmpFAt L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 L) :=
  rfl

end Line

section ShapMul

/-- **`pr_χ ∘ [g] = χ(g) · pr_χ`** on `V_D`. -/
theorem katoChiProj_shapMulGQ (L : KatoLattice W) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (g : (ZMod D)ˣ)
    (y : katoH1locNatV L D) :
    katoChiProj L D ψ (katoShapMulGQ L D g y) =
      (((ψ g : ℤˣ) : ℤ) : ℚ_[2]) • katoChiProj L D ψ y := by
  obtain ⟨y, rfl⟩ := (katoH1locNatVCarrier L D).symm.surjective y
  induction y using TensorProduct.inductionOn with
  | tmul q t =>
    change q ⊗ₜ katoChiProjT L D ψ (katoShapMulG L.L D g t) =
      (((ψ g : ℤˣ) : ℤ) : ℚ_[2]) • (q ⊗ₜ katoChiProjT L D ψ t)
    have ht : katoChiProjT L D ψ (katoShapMulG L.L D g t) =
        ((ψ g : ℤˣ) : ℤ) • katoChiProjT L D ψ t := by
      induction t using TensorProduct.inductionOn with
      | tmul l r =>
        change katoChiProjT L D ψ (l ⊗ₜ (MonoidAlgebra.of ℤ_[2] _ g * r)) = _
        rw [katoChiProjT_tmul, katoChiProjT_tmul, map_mul, katoPsiLift_of, mul_smul,
          Int.cast_smul_eq_zsmul ℤ_[2]]
      | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, smul_add]
    rw [ht]
    exact katoChi_tmul_intCast_smul q _ _
  | add y y' hy hy' =>
    have e : (katoH1locNatVCarrier L D).symm (y + y') =
        (katoH1locNatVCarrier L D).symm y + (katoH1locNatVCarrier L D).symm y' := map_add _ y y'
    rw [e, map_add, map_add, hy, hy', map_add, smul_add]

/-- On `B_dR ⊗ -`: `(id ⊗ pr_χ)((id ⊗ [g]) X) = χ(g) (id ⊗ pr_χ)(X)`. -/
theorem tensorMap_katoChiProj_shapMulGQ (L : KatoLattice W) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ)
    (g : (ZMod D)ˣ) (X : BdR 2 ⊗[ℚ_[2]] katoH1locNatV L D) :
    tensorMap (katoChiProj L D ψ) (tensorMap (katoShapMulGQ L D g) X) =
      (((ψ g : ℤˣ) : ℤ) : ℚ_[2]) • tensorMap (katoChiProj L D ψ) X := by
  have key : tensorMap (katoChiProj L D ψ) ∘ₗ tensorMap (katoShapMulGQ L D g) =
      (((ψ g : ℤˣ) : ℤ) : ℚ_[2]) • tensorMap (katoChiProj L D ψ) := by
    refine TensorProduct.ext' fun b y => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, tensorMap_tmul, tensorMap_tmul, tensorMap_tmul,
      katoChiProj_shapMulGQ, TensorProduct.tmul_smul]
  exact LinearMap.congr_fun key X

end ShapMul

section Cod

/-- The coordinates of `q ⊗ f ⊗ z` in a basis `b`: `(l ↦ b*_l(z) · (q ⊗ f))`. -/
theorem katoCodCoord_repr (S : Type) [AddCommGroup S] [Module ℚ S] {F : Type} [AddCommGroup F]
    {instF : Module ℚ F} {k : ℕ} (b : Module.Basis (Fin k) ℚ F) (q : ℚ_[2]) (f : S) (z : F) :
    katoCodCoord S b (fun l => algebraMap ℚ ℚ_[2] (b.repr z l) • (q ⊗ₜ f)) = q ⊗ₜ (f ⊗ₜ z) := by
  conv_rhs => rw [← b.sum_repr z]
  rw [TensorProduct.tmul_sum, TensorProduct.tmul_sum]
  conv_lhs => rw [← Finset.univ_sum_single (fun l => algebraMap ℚ ℚ_[2] (b.repr z l) • (q ⊗ₜ f))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.single_smul, map_smul, katoCodCoord_single, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul,
    algebraMap_smul]

/-- `Σ_l b*_l(z) · ι ε(1 ⊗ T b_l) = ι ε(1 ⊗ T z)`. -/
theorem sum_repr_katoArtinB (m : ℕ) (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ)
    (z : CyclotomicField m ℚ) :
    ∑ l, algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr z l) •
        katoArtinB m ((1 : ℚ_[2]) ⊗ₜ katoChiT m χ (katoArtinB0 m l)) =
      katoArtinB m ((1 : ℚ_[2]) ⊗ₜ katoChiT m χ z) := by
  conv_rhs => rw [← (katoArtinB0 m).sum_repr z]
  rw [map_sum, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : (1 : ℚ_[2]) ⊗ₜ[ℚ] katoChiT m χ ((katoArtinB0 m).repr z l • katoArtinB0 m l) =
      algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr z l) •
        ((1 : ℚ_[2]) ⊗ₜ[ℚ] katoChiT m χ (katoArtinB0 m l)) := by
    rw [map_smul, algebraMap_smul]
    exact map_smul (TensorProduct.mk ℚ ℚ_[2] (CyclotomicField m ℚ) 1) _ _
  exact ((congrArg (katoArtinB m) e).trans (map_smul (katoArtinB m) _ _)).symm

variable [E'.IsElliptic] {M : ℕ} [NeZero M]

/-- `y = Σ_l (katoCodE⁻¹ y)_l · y_l` in `B_dR ⊗ V_m`. -/
theorem coe_eq_sum_katoCodE {P : KatoPeriodDatum W} (Z : KatoZetaDataLoc W M P) (m : ℕ)
    (y : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0) :
    ((y : DdR (katoH1locNatV Z.L (Nat.toPNat' m))) :
      BdR 2 ⊗[ℚ_[2]] katoH1locNatV Z.L (Nat.toPNat' m)) =
      ∑ l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ),
        bdRMul (katoInducedTensor Z.L m).toLinearMap
          (((katoCodE Z m (katoArtinBasisDatum m)).symm y l : DdR (katoVf1 Z.L)) :
            BdR 2 ⊗[ℚ_[2]] katoVf1 Z.L)
          ((katoArtinY m l : DdR (katoArtinRep m)) : BdR 2 ⊗[ℚ_[2]] katoArtinRep m) := by
  conv_lhs => rw [← (katoCodE Z m (katoArtinBasisDatum m)).apply_symm_apply y]
  rfl

/-- The `Fil⁰` coordinates of `cod⁻¹(q ⊗ f ⊗ z)`: the `l`-th is `b*_l(z) · cmpF(q ⊗ f)`. -/
theorem katoCodE_symm_codSymm (Pd : KatoPeriodDatumDR W)
    (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ) (q : ℚ_[2]) (f : Pd.Sf)
    (z : CyclotomicField m ℚ) (l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    (katoCodE Z m (katoArtinBasisDatum m)).symm
        ((katoCod Pd Z m (katoArtinBasisDatum m)).symm (q ⊗ₜ (f ⊗ₜ z))) l =
      algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr z l) • Pd.cmpFAt Z.L (q ⊗ₜ f) := by
  have h : katoCodCoord Pd.Sf (katoArtinB0 m)
      (katoCodP Pd Z.L (katoArtinBasisDatum m).k ((katoCodE Z m (katoArtinBasisDatum m)).symm
        ((katoCod Pd Z m (katoArtinBasisDatum m)).symm (q ⊗ₜ (f ⊗ₜ z))))) =
      katoCodCoord Pd.Sf (katoArtinB0 m)
        (fun l => algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr z l) • (q ⊗ₜ f)) :=
    ((katoCod Pd Z m (katoArtinBasisDatum m)).apply_symm_apply _).trans
      (katoCodCoord_repr Pd.Sf (katoArtinB0 m) q f z).symm
  have hc : (Pd.cmpFAt Z.L).symm ((katoCodE Z m (katoArtinBasisDatum m)).symm
      ((katoCod Pd Z m (katoArtinBasisDatum m)).symm (q ⊗ₜ (f ⊗ₜ z))) l) =
      algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr z l) • (q ⊗ₜ f) :=
    congrFun ((katoCodCoord Pd.Sf (katoArtinB0 m)).injective h) l
  calc _ = Pd.cmpFAt Z.L ((Pd.cmpFAt Z.L).symm ((katoCodE Z m (katoArtinBasisDatum m)).symm
        ((katoCod Pd Z m (katoArtinBasisDatum m)).symm (q ⊗ₜ (f ⊗ₜ z))) l)) :=
        (LinearEquiv.apply_symm_apply _ _).symm
    _ = Pd.cmpFAt Z.L (algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr z l) • (q ⊗ₜ f)) :=
        congrArg _ hc
    _ = _ := LinearEquiv.map_smul _ _ _

/-- One summand of `D_dR(pr_χ)(cod⁻¹(q ⊗ f ⊗ z))`. -/
theorem tensorMap_katoChiProj_codSymm_summand (Pd : KatoPeriodDatumDR W)
    (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ)
    (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (q : ℚ_[2]) (f : Pd.Sf)
    (z : CyclotomicField m ℚ) (l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    tensorMap (katoChiProj Z.L (Nat.toPNat' m) χ) (bdRMul (katoInducedTensor Z.L m).toLinearMap
        (((katoCodE Z m (katoArtinBasisDatum m)).symm
          ((katoCod Pd Z m (katoArtinBasisDatum m)).symm (q ⊗ₜ (f ⊗ₜ z))) l : DdR (katoVf1 Z.L)) :
            BdR 2 ⊗[ℚ_[2]] katoVf1 Z.L)
        ((katoArtinY m l : DdR (katoArtinRep m)) : BdR 2 ⊗[ℚ_[2]] katoArtinRep m)) =
      (algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr z l) •
        katoArtinB m ((1 : ℚ_[2]) ⊗ₜ katoChiT m χ (katoArtinB0 m l))) •
        tensorMap (katoChiId Z.L _ χ).toLinearMap
          ((Pd.cmpFAt Z.L (q ⊗ₜ f) : DdR (katoVf1 Z.L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 Z.L) := by
  rw [katoCodE_symm_codSymm Pd Z m q f z l]
  change tensorMap (katoChiProj Z.L (Nat.toPNat' m) χ) (bdRMul (katoInducedTensor Z.L m).toLinearMap
      (algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr z l) •
        ((Pd.cmpFAt Z.L (q ⊗ₜ f) : DdR (katoVf1 Z.L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 Z.L))
      ((katoArtinY m l : DdR (katoArtinRep m)) : BdR 2 ⊗[ℚ_[2]] katoArtinRep m)) = _
  exact (congrArg (tensorMap (katoChiProj Z.L (Nat.toPNat' m) χ))
      (LinearMap.map_smul₂ (bdRMul (katoInducedTensor Z.L m).toLinearMap) _ _ _)).trans
    ((LinearMap.map_smul _ _ _).trans
      ((congrArg (fun X => algebraMap ℚ ℚ_[2] ((katoArtinB0 m).repr z l) • X)
        (tensorMap_katoChiProj_bdRMul_y Z.L m χ _ l)).trans (smul_assoc _ _ _).symm))

/-- **`D_dR(pr_χ) ∘ cod⁻¹`** sends `q ⊗ f ⊗ z` to `ι ε(1 ⊗ T z) · (id ⊗ katoChiId)(cmpF(q ⊗ f))`. -/
theorem tensorMap_katoChiProj_codSymm (Pd : KatoPeriodDatumDR W)
    (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ)
    (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (q : ℚ_[2]) (f : Pd.Sf)
    (z : CyclotomicField m ℚ) :
    tensorMap (katoChiProj Z.L (Nat.toPNat' m) χ)
        (((katoCod Pd Z m (katoArtinBasisDatum m)).symm (q ⊗ₜ (f ⊗ₜ z)) :
          DdR (katoH1locNatV Z.L (Nat.toPNat' m))) :
            BdR 2 ⊗[ℚ_[2]] katoH1locNatV Z.L (Nat.toPNat' m)) =
      katoArtinB m ((1 : ℚ_[2]) ⊗ₜ katoChiT m χ z) • tensorMap (katoChiId Z.L _ χ).toLinearMap
        ((Pd.cmpFAt Z.L (q ⊗ₜ f) : DdR (katoVf1 Z.L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 Z.L) :=
  ((congrArg (tensorMap (katoChiProj Z.L (Nat.toPNat' m) χ))
      (coe_eq_sum_katoCodE Z m
        ((katoCod Pd Z m (katoArtinBasisDatum m)).symm (q ⊗ₜ (f ⊗ₜ z))))).trans
    (map_sum _ _ _)).trans
    ((Finset.sum_congr rfl fun l _ => tensorMap_katoChiProj_codSymm_summand Pd Z m χ q f z l).trans
      (Finset.sum_smul.symm.trans (congrArg (· • _) (sum_repr_katoArtinB m χ z))))

end Cod

section Main

variable [E'.IsElliptic] {M : ℕ} [NeZero M]

/-- `D_dR(pr_χ) ∘ cod⁻¹`, as a `ℚ₂`-linear map `ℚ₂ ⊗ (S(f) ⊗ ℚ(ζ_m)) → B_dR ⊗ U_χ`. -/
def katoChiG (Pd : KatoPeriodDatumDR W) (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ)
    (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) :
    TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ)) →ₗ[ℚ_[2]]
      BdR 2 ⊗[ℚ_[2]] katoVf1Twist Z.L (Nat.toPNat' m) χ :=
  tensorMap (katoChiProj Z.L (Nat.toPNat' m) χ) ∘ₗ (DdR _).subtype ∘ₗ (Fil _ 0).subtype ∘ₗ
    (katoCod Pd Z m (katoArtinBasisDatum m)).symm.toLinearMap

/-- `katoChiG (cod y) = D_dR(pr_χ)(y)`. -/
theorem katoChiG_katoCod (Pd : KatoPeriodDatumDR W) (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum)
    (m : ℕ) (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ)
    (y : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0) :
    katoChiG Pd Z m χ (katoCod Pd Z m (katoArtinBasisDatum m) y) =
      tensorMap (katoChiProj Z.L (Nat.toPNat' m) χ) ((y : DdR (katoH1locNatV Z.L (Nat.toPNat' m))) :
        BdR 2 ⊗[ℚ_[2]] katoH1locNatV Z.L (Nat.toPNat' m)) := by
  change tensorMap (katoChiProj Z.L (Nat.toPNat' m) χ)
    (((katoCod Pd Z m (katoArtinBasisDatum m)).symm (katoCod Pd Z m (katoArtinBasisDatum m) y) :
      DdR (katoH1locNatV Z.L (Nat.toPNat' m))) :
        BdR 2 ⊗[ℚ_[2]] katoH1locNatV Z.L (Nat.toPNat' m)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- `katoChiG (χ(a) · σ_a (cod x)) = D_dR(pr_χ)(x)`. -/
theorem katoChiG_cycAct (Pd : KatoPeriodDatumDR W) (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum)
    (m : ℕ) [NeZero m] (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ)
    (x : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0) (a : (ZMod m)ˣ) :
    katoChiG Pd Z m χ ((((χ (katoUnitsCast m a) : ℤˣ) : ℤ) : ℚ_[2]) •
      katoCycAct Pd.Sf m a (katoCod Pd Z m (katoArtinBasisDatum m) x)) =
        tensorMap (katoChiProj Z.L (Nat.toPNat' m) χ)
          ((x : DdR (katoH1locNatV Z.L (Nat.toPNat' m))) :
          BdR 2 ⊗[ℚ_[2]] katoH1locNatV Z.L (Nat.toPNat' m)) := by
  rw [LinearMap.map_smul (katoChiG Pd Z m χ), ← katoCod_act Pd Z m (katoArtinBasisDatum m) a x,
    katoChiG_katoCod]
  have e := tensorMap_katoChiProj_shapMulGQ Z.L (Nat.toPNat' m) χ (katoUnitsCast m a)
    ((x : DdR (katoH1locNatV Z.L (Nat.toPNat' m))) :
      BdR 2 ⊗[ℚ_[2]] katoH1locNatV Z.L (Nat.toPNat' m))
  refine (congrArg (fun X => (((χ (katoUnitsCast m a) : ℤˣ) : ℤ) : ℚ_[2]) • X) e).trans ?_
  rw [smul_smul, katoChi_intCast_units_mul_self, one_smul]

/-- `katoChiG (q ⊗ f ⊗ z) = ι ε(1 ⊗ T z) · (id ⊗ katoChiId)(cmpF(q ⊗ f))`. -/
theorem katoChiG_tmul (Pd : KatoPeriodDatumDR W) (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum)
    (m : ℕ) (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (q : ℚ_[2]) (f : Pd.Sf)
    (z : CyclotomicField m ℚ) :
    katoChiG Pd Z m χ (q ⊗ₜ (f ⊗ₜ z)) =
      katoArtinB m ((1 : ℚ_[2]) ⊗ₜ katoChiT m χ z) • tensorMap (katoChiId Z.L _ χ).toLinearMap
        ((Pd.cmpFAt Z.L (q ⊗ₜ f) : DdR (katoVf1 Z.L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 Z.L) :=
  tensorMap_katoChiProj_codSymm Pd Z m χ q f z

/-- `katoChiG` of the left side of `hx`: `|(ℤ/m)ˣ| · D_dR(pr_χ)(x)`. -/
theorem katoChiG_sum_cycAct (Pd : KatoPeriodDatumDR W)
    (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ) [NeZero m]
    (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (x : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0) :
    katoChiG Pd Z m χ (∑ a : (ZMod m)ˣ, (((χ (katoUnitsCast m a) : ℤˣ) : ℤ) : ℚ_[2]) •
        katoCycAct Pd.Sf m a (katoCod Pd Z m (katoArtinBasisDatum m) x)) =
      ((Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ : ℕ) : ℚ_[2]) •
        tensorMap (katoChiProj Z.L (Nat.toPNat' m) χ)
          ((x : DdR (katoH1locNatV Z.L (Nat.toPNat' m))) :
          BdR 2 ⊗[ℚ_[2]] katoH1locNatV Z.L (Nat.toPNat' m)) := by
  rw [map_sum (katoChiG Pd Z m χ)]
  rw [Finset.sum_congr rfl fun a _ => katoChiG_cycAct Pd Z m χ x a, Finset.sum_const,
    Finset.card_univ, Fintype.card_congr (katoUnitsCast m).toEquiv, Nat.cast_smul_eq_nsmul]

/-- `katoChiG` of the right side of `hx`: `|(ℤ/m)ˣ| · v · katoChiLine`. -/
theorem katoChiG_smul_tmul (Pd : KatoPeriodDatumDR W)
    (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ)
    (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (s : CyclotomicField m ℚ)
    (hs : ∀ a, katoArtinSig m a s = ((χ a : ℤˣ) : ℤ) • s) (f₀ : Pd.Sf) (v : ℚ_[2]) :
    katoChiG Pd Z m χ (v • ((1 : ℚ_[2]) ⊗ₜ (f₀ ⊗ₜ s))) =
      ((Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ : ℕ) : ℚ_[2]) •
        (v • (katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) • tensorMap (katoChiId Z.L _ χ).toLinearMap
          ((Pd.cmpFAt Z.L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 Z.L)) :
            BdR 2 ⊗[ℚ_[2]] katoVf1 Z.L))) := by
  refine (LinearMap.map_smul (katoChiG Pd Z m χ) v _).trans
    ((congrArg (fun X => v • X) (katoChiG_tmul Pd Z m χ 1 f₀ s)).trans
      ((congrArg (fun t => v • (t • tensorMap (katoChiId Z.L _ χ).toLinearMap
        ((Pd.cmpFAt Z.L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 Z.L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 Z.L)))
        (katoArtinB_chiT_eigen m χ s hs)).trans ?_))
  exact (congrArg (fun Y => v • Y) (smul_assoc _ _ _)).trans (smul_comm _ _ _)

/-- **The projected coefficient, in `B_dR ⊗ U_χ`** (see `katoExpStarF_chi`). -/
theorem katoExpStarF_chi_coe (Pd : KatoPeriodDatumDR W)
    (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ) [NeZero m]
    (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (s : CyclotomicField m ℚ)
    (hs : ∀ a, katoArtinSig m a s = ((χ a : ℤˣ) : ℤ) • s) (f₀ : Pd.Sf) (v : ℚ_[2])
    (x : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0)
    (hx : ∑ a : (ZMod m)ˣ, (((χ (katoUnitsCast m a) : ℤˣ) : ℤ) : ℚ_[2]) •
        katoCycAct Pd.Sf m a (katoCod Pd Z m (katoArtinBasisDatum m) x) =
      v • ((1 : ℚ_[2]) ⊗ₜ (f₀ ⊗ₜ s))) :
    tensorMap (katoChiProj Z.L (Nat.toPNat' m) χ)
        ((x : DdR (katoH1locNatV Z.L (Nat.toPNat' m))) :
          BdR 2 ⊗[ℚ_[2]] katoH1locNatV Z.L (Nat.toPNat' m)) =
      v • (katoArtinB m ((1 : ℚ_[2]) ⊗ₜ s) • tensorMap (katoChiId Z.L _ χ).toLinearMap
        ((Pd.cmpFAt Z.L ((1 : ℚ_[2]) ⊗ₜ f₀) : DdR (katoVf1 Z.L)) : BdR 2 ⊗[ℚ_[2]] katoVf1 Z.L)) :=
  smul_right_injective _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    ((katoChiG_sum_cycAct Pd Z m χ x).symm.trans
      ((congrArg (katoChiG Pd Z m χ) hx).trans (katoChiG_smul_tmul Pd Z m χ s hs f₀ v)))

/-- **The `χ`-part of `exp*`** (the `hproj` input): for `x ∈ Fil⁰ D_dR(V_m)` with
`Σ_{a ∈ (ℤ/m)ˣ} χ(a) σ_a(cod x) = v · (1 ⊗ f₀ ⊗ s)`, where `σ_a s = χ(a) s`, the projection
`D_dR(pr_χ)(x) ∈ Fil⁰ D_dR(U_χ)` is `v · katoChiLine` (normalizing constant `1`). -/
theorem katoExpStarF_chi (Pd : KatoPeriodDatumDR W) (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum)
    (m : ℕ) [NeZero m] (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (s : CyclotomicField m ℚ)
    (hs : ∀ a, katoArtinSig m a s = ((χ a : ℤˣ) : ℤ) • s) (f₀ : Pd.Sf) (v : ℚ_[2])
    (x : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0)
    (hx : ∑ a : (ZMod m)ˣ, (((χ (katoUnitsCast m a) : ℤˣ) : ℤ) : ℚ_[2]) •
        katoCycAct Pd.Sf m a (katoCod Pd Z m (katoArtinBasisDatum m) x) =
      v • ((1 : ℚ_[2]) ⊗ₜ (f₀ ⊗ₜ s))) :
    DdR.mapFil0 (katoChiProj Z.L (Nat.toPNat' m) χ)
        (katoChiProj_equivariant Z.L (Nat.toPNat' m) χ) x =
      v • katoChiLine Pd Z.L m χ s hs f₀ :=
  Subtype.ext (Subtype.ext (katoExpStarF_chi_coe Pd Z m χ s hs f₀ v x hx))

/-- `katoExpStarF_chi` with the eigen-hypothesis written as `σ_a s = (χ(a) : ℚ) • s`. -/
theorem katoExpStarF_chi_ratCast (Pd : KatoPeriodDatumDR W)
    (Z : KatoZetaDataLoc W M Pd.toKatoPeriodDatum) (m : ℕ) [NeZero m]
    (χ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* ℤˣ) (s : CyclotomicField m ℚ)
    (hs : ∀ a, katoArtinSig m a s = (((χ a : ℤˣ) : ℤ) : ℚ) • s) (f₀ : Pd.Sf) (v : ℚ_[2])
    (x : Fil (katoH1locNatV Z.L (Nat.toPNat' m)) 0)
    (hx : ∑ a : (ZMod m)ˣ, (((χ (katoUnitsCast m a) : ℤˣ) : ℤ) : ℚ_[2]) •
        katoCycAct Pd.Sf m a (katoCod Pd Z m (katoArtinBasisDatum m) x) =
      v • ((1 : ℚ_[2]) ⊗ₜ (f₀ ⊗ₜ s))) :
    DdR.mapFil0 (katoChiProj Z.L (Nat.toPNat' m) χ)
        (katoChiProj_equivariant Z.L (Nat.toPNat' m) χ) x =
      v • katoChiLine Pd Z.L m χ s (fun a => (hs a).trans (Int.cast_smul_eq_zsmul ℚ _ _)) f₀ :=
  katoExpStarF_chi Pd Z m χ s _ f₀ v x hx

end Main

end ZInQ.Manuscript.RC.KatoSupport
