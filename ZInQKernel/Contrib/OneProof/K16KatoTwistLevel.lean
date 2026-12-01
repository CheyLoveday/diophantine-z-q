import ZInQKernel.Contrib.OneProof.K16KatoTwistAlg
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNaturalT
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjectsDiag

/-! # The cyclotomic twist on Kato's global objects: coefficient level

Let `T` be a `ℤ₂`-module with two actions `ρ₀`, `ρ₁ = κ · ρ₀` of `Gal(Ω/ℚ)` (`κ` the `2`-adic
cyclotomic character), and `A_i(m) = T/2^m T` with the action `ρ_i`. For `m ≤ n + 2` the
`Gal(Ω/ℚ)`-modules `A_i(m) ⊗ ℤ[G_n]` (functions `G_n → T/2^m T`, `galCoindTensor`) are
isomorphic:

* `katoTwPhi n m h : A₁(m) ⊗ ℤ[G_n] ⟶ A₀(m) ⊗ ℤ[G_n]`, `f ↦ (x ↦ χ(x) · f(x))`, `χ = deltaCChi n`
  (an integer representative), equivariant because `χ(q_n σ) ≡ κ(σ) mod 2^{n+2}`
  (`katoTw_chi_kappa`); `katoTwPhiIso`, with inverse `f ↦ (x ↦ χ(x)⁻¹ · f(x))`.
* `katoTwPhi_translate`: `Φ ∘ (translation by γ) = χ(γ)⁻¹ · (translation by γ) ∘ Φ`, up to the
  `2^m`-torsion (stated as `Φ ≫ T_γ = χ(γ) • (T_γ ≫ Φ)`);
* `katoTwPhi_proj`: `Φ` commutes with the coefficient projection `ℤ[G_{n+1}] → ℤ[G_n]`;
* `katoTwPhi_red`: `Φ` commutes with the reductions `T/2^{m+1} → T/2^m`.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open CategoryTheory
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Contrib.K16KatoModular ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois

section Scalar

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))

/-- `a • t` on `T/2^m T` only depends on `a mod 2^m`. -/
theorem katoTw_mk_smul (m : ℕ) (a : ℤ_[2]) (c : ℕ)
    (hc : ((c : ℕ) : ZMod (2 ^ m)) = PadicInt.toZModPow m a) (t : T) :
    katoNATMk T ρ m (a • t) = c • katoNATMk T ρ m t := by
  have h1 : c • katoNATMk T ρ m t = katoNATMk T ρ m (c • t) :=
    (map_nsmul (Submodule.mkQ (katoNATPow T m)).toAddMonoidHom c t).symm
  rw [h1, katoNATMk_eq_iff]
  have hmem : a - (c : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow m : ℤ_[2] →+* ZMod (2 ^ m)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hc, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨w, hw⟩ := hmem
  have hw' : w * (2 : ℤ_[2]) ^ m = a - c := by simpa using hw
  refine ⟨w • t, ?_⟩
  rw [smul_smul, mul_comm, hw', sub_smul, Nat.cast_smul_eq_nsmul]

/-- `T/2^m T` is killed by `2^m`. -/
theorem katoTw_level_tors (m : ℕ) (y : katoNATLevel T ρ m) : (2 ^ m : ℕ) • y = 0 := by
  obtain ⟨t, rfl⟩ := katoNATMk_surjective T ρ m y
  change (2 ^ m : ℕ) • (Submodule.Quotient.mk t : T ⧸ katoNATPow T m) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← Nat.cast_smul_eq_nsmul ℤ_[2],
    Nat.cast_pow, Nat.cast_ofNat]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

end Scalar

/-- Equal residues modulo `N` act equally on an `N`-torsion group. -/
theorem katoTw_nsmul_congr {Y : Type*} [AddCommGroup Y] {N : ℕ} (hY : ∀ y : Y, N • y = 0)
    {a b : ℕ} (h : (a : ZMod N) = b) (y : Y) : a • y = b • y := by
  rw [← katoKO_nsmul_mod hY a, ← katoKO_nsmul_mod hY b, (ZMod.natCast_eq_natCast_iff' a b N).mp h]

/-! ## The integer representatives of the cyclotomic character of `G_n` -/

/-- `χ(x) ∈ {0, …, 2^{n+2} − 1}` for `x ∈ G_n`. -/
def katoTwC (n : ℕ) (x : katoTowG n) : ℕ := ((deltaCChi n x : ZMod (2 ^ (n + 2)))).val

/-- `χ(x)⁻¹` as an integer representative. -/
def katoTwCInv (n : ℕ) (x : katoTowG n) : ℕ := katoTwC n x⁻¹

theorem katoTwC_cast (n m : ℕ) (h : m ≤ n + 2) (x : katoTowG n) :
    ((katoTwC n x : ℕ) : ZMod (2 ^ m)) =
      ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) (deltaCChi n x : ZMod (2 ^ (n + 2))) := by
  rw [katoTwC, ZMod.natCast_val, ZMod.castHom_apply]

theorem katoTwC_mul_cast (n m : ℕ) (h : m ≤ n + 2) (x y : katoTowG n) :
    ((katoTwC n (x * y) : ℕ) : ZMod (2 ^ m)) = ((katoTwC n x * katoTwC n y : ℕ) : ZMod (2 ^ m)) := by
  rw [Nat.cast_mul, katoTwC_cast n m h, katoTwC_cast n m h, katoTwC_cast n m h, map_mul,
    Units.val_mul, map_mul]

theorem katoTwCInv_mul_cast (n m : ℕ) (h : m ≤ n + 2) (x : katoTowG n) :
    ((katoTwCInv n x * katoTwC n x : ℕ) : ZMod (2 ^ m)) = 1 := by
  rw [katoTwCInv, ← katoTwC_mul_cast n m h, inv_mul_cancel, katoTwC_cast n m h, map_one,
    Units.val_one, map_one]

/-- The residue of `κ(σ)` modulo `2^m` as an integer. -/
def katoTwD (m : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) : ℕ :=
  (PadicInt.toZModPow m ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2])).val

theorem katoTwD_cast (m : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ((katoTwD m σ : ℕ) : ZMod (2 ^ m)) = PadicInt.toZModPow m ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) :=
  ZMod.natCast_zmod_val _

/-- **`χ(q_n σ) ≡ κ(σ) mod 2^m`** (`m ≤ n + 2`). -/
theorem katoTwC_q_cast (n m : ℕ) (h : m ≤ n + 2) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ((katoTwC n (katoGBQ n σ) : ℕ) : ZMod (2 ^ m)) = ((katoTwD m σ : ℕ) : ZMod (2 ^ m)) := by
  rw [katoTwC_cast n m h, katoTw_chi_kappa, katoTwD_cast, ← RingHom.comp_apply,
    PadicInt.zmod_cast_comp_toZModPow m (n + 2) h]

/-! ## The coefficient isomorphism -/

section Phi

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]

/-- The identity of `T/2^m T` between two actions. -/
def katoTwCast (m : ℕ) (ρa ρb : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) :
    katoNATLevel T ρa m →+ katoNATLevel T ρb m :=
  AddMonoidHom.id (T ⧸ katoNATPow T m)

theorem katoTwCast_mk (m : ℕ) (ρa ρb : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (t : T) :
    katoTwCast T m ρa ρb (katoNATMk T ρa m t) = katoNATMk T ρb m t :=
  rfl

theorem katoTwCast_cast (m : ℕ) (ρa ρb : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (y : katoNATLevel T ρa m) : katoTwCast T m ρb ρa (katoTwCast T m ρa ρb y) = y :=
  rfl

/-- Pointwise multiplication by integers `c x` on functions `G_n → T/2^m T`, between two actions
(the underlying groups agree). -/
def katoTwMulHom (n m : ℕ) (ρa ρb : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (c : katoTowG n → ℕ) : (katoTowG n → katoNATLevel T ρa m) →+ (katoTowG n → katoNATLevel T ρb m)
    where
  toFun f x := c x • katoTwCast T m ρa ρb (f x)
  map_zero' := by
    funext x
    change c x • katoTwCast T m ρa ρb 0 = 0
    rw [map_zero, smul_zero]
  map_add' f g := by
    funext x
    change c x • katoTwCast T m ρa ρb (f x + g x) =
      c x • katoTwCast T m ρa ρb (f x) + c x • katoTwCast T m ρa ρb (g x)
    rw [map_add, smul_add]

/-- **The multiplication map as a morphism of discrete modules**, given the equivariance on
generators. -/
def katoTwMul (n m : ℕ) (ρa ρb : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hca : KatoContinuous T ρa) (hcb : KatoContinuous T ρb) (c : katoTowG n → ℕ)
    (hc : ∀ (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (x : katoTowG n) (t : T),
      c x • katoNATMk T ρb m (ρa σ t) = c (x * katoGBQ n σ) • katoNATMk T ρb m (ρb σ t)) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρa hca m) ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρb hcb m) :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (katoTwMulHom T n m ρa ρb c)
      comm := fun σ => by
        ext f
        revert f
        intro (f : katoTowG n → katoNATLevel T ρa m)
        funext x
        obtain ⟨t, ht⟩ := katoNATMk_surjective T ρa m (f (x * katoGBQ n σ))
        change c x • katoTwCast T m ρa ρb (σ • f (x * katoGBQ n σ)) =
          σ • (c (x * katoGBQ n σ) • katoTwCast T m ρa ρb (f (x * katoGBQ n σ)))
        rw [← ht, smul_comm σ (c (x * katoGBQ n σ)), katoNATLevel_smul_mk, katoTwCast_mk,
          katoTwCast_mk, katoNATLevel_smul_mk]
        exact hc σ x t }

theorem katoTwMul_apply (n m : ℕ) (ρa ρb : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hca : KatoContinuous T ρa) (hcb : KatoContinuous T ρb) (c : katoTowG n → ℕ) (hc)
    (f : katoTowG n → katoNATLevel T ρa m) (x : katoTowG n) :
    (katoTwMul T n m ρa ρb hca hcb c hc).hom.hom.hom f x = c x • katoTwCast T m ρa ρb (f x) :=
  rfl

variable (ρ₀ ρ₁ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hρ : ∀ σ, ρ₁ σ = ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) • ρ₀ σ)
  (hc₀ : KatoContinuous T ρ₀) (hc₁ : KatoContinuous T ρ₁)

include hρ in
theorem katoTwPhi_gen (n m : ℕ) (h : m ≤ n + 2) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (x : katoTowG n) (t : T) :
    katoTwC n x • katoNATMk T ρ₀ m (ρ₁ σ t) =
      katoTwC n (x * katoGBQ n σ) • katoNATMk T ρ₀ m (ρ₀ σ t) := by
  rw [hρ, LinearMap.smul_apply, katoTw_mk_smul T ρ₀ m _ (katoTwD m σ) (katoTwD_cast m σ), smul_smul]
  refine katoTw_nsmul_congr (katoTw_level_tors T ρ₀ m) ?_ _
  rw [katoTwC_mul_cast n m h, Nat.cast_mul, Nat.cast_mul, katoTwC_q_cast n m h, mul_comm]

include hρ in
theorem katoTwPhiInv_gen (n m : ℕ) (h : m ≤ n + 2) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (x : katoTowG n) (t : T) :
    katoTwCInv n x • katoNATMk T ρ₁ m (ρ₀ σ t) =
      katoTwCInv n (x * katoGBQ n σ) • katoNATMk T ρ₁ m (ρ₁ σ t) := by
  rw [hρ, LinearMap.smul_apply, katoTw_mk_smul T ρ₁ m _ (katoTwD m σ) (katoTwD_cast m σ), smul_smul]
  refine katoTw_nsmul_congr (katoTw_level_tors T ρ₁ m) ?_ _
  -- χ(x)⁻¹ = χ(x q σ)⁻¹ χ(q σ)
  have e1 := katoTwCInv_mul_cast n m h (x * katoGBQ n σ)
  have e2 : ((katoTwC n (x * katoGBQ n σ) : ℕ) : ZMod (2 ^ m)) =
      ((katoTwC n x : ℕ) : ZMod (2 ^ m)) * ((katoTwD m σ : ℕ) : ZMod (2 ^ m)) := by
    rw [katoTwC_mul_cast n m h, Nat.cast_mul, katoTwC_q_cast n m h]
  have e3 := katoTwCInv_mul_cast n m h x
  rw [Nat.cast_mul] at e1 e3 ⊢
  rw [e2] at e1
  calc ((katoTwCInv n x : ℕ) : ZMod (2 ^ m))
      = (katoTwCInv n x : ZMod (2 ^ m)) * ((katoTwCInv n (x * katoGBQ n σ) : ZMod (2 ^ m)) *
          ((katoTwC n x : ZMod (2 ^ m)) * (katoTwD m σ : ZMod (2 ^ m)))) := by rw [e1, mul_one]
    _ = ((katoTwCInv n x : ZMod (2 ^ m)) * (katoTwC n x : ZMod (2 ^ m))) *
          ((katoTwCInv n (x * katoGBQ n σ) : ZMod (2 ^ m)) * (katoTwD m σ : ZMod (2 ^ m))) := by ring
    _ = _ := by rw [e3, one_mul, mul_comm]

/-- **`Φ : A₁(m) ⊗ ℤ[G_n] → A₀(m) ⊗ ℤ[G_n]`**, `f ↦ (x ↦ χ(x) · f(x))` (`m ≤ n + 2`). -/
def katoTwPhi (n m : ℕ) (h : m ≤ n + 2) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρ₁ hc₁ m) ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρ₀ hc₀ m) :=
  katoTwMul T n m ρ₁ ρ₀ hc₁ hc₀ (katoTwC n) (katoTwPhi_gen T ρ₀ ρ₁ hρ n m h)

/-- The inverse `f ↦ (x ↦ χ(x)⁻¹ · f(x))`. -/
def katoTwPhiInv (n m : ℕ) (h : m ≤ n + 2) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρ₀ hc₀ m) ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρ₁ hc₁ m) :=
  katoTwMul T n m ρ₀ ρ₁ hc₀ hc₁ (katoTwCInv n) (katoTwPhiInv_gen T ρ₀ ρ₁ hρ n m h)

/-- **`Φ` is an isomorphism.** -/
def katoTwPhiIso (n m : ℕ) (h : m ≤ n + 2) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρ₁ hc₁ m) ≅
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρ₀ hc₀ m) where
  hom := katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ n m h
  inv := katoTwPhiInv T ρ₀ ρ₁ hρ hc₀ hc₁ n m h
  hom_inv_id := by
    ext f
    revert f
    intro (f : katoTowG n → katoNATLevel T ρ₁ m)
    funext x
    change katoTwCInv n x • katoTwCast T m ρ₀ ρ₁ (katoTwC n x • katoTwCast T m ρ₁ ρ₀ (f x)) = f x
    rw [map_nsmul, katoTwCast_cast, smul_smul]
    conv_rhs => rw [← one_smul ℕ (f x)]
    exact katoTw_nsmul_congr (katoTw_level_tors T ρ₁ m)
      (by rw [katoTwCInv_mul_cast n m h, Nat.cast_one]) _
  inv_hom_id := by
    ext f
    revert f
    intro (f : katoTowG n → katoNATLevel T ρ₀ m)
    funext x
    change katoTwC n x • katoTwCast T m ρ₁ ρ₀ (katoTwCInv n x • katoTwCast T m ρ₀ ρ₁ (f x)) = f x
    rw [map_nsmul, katoTwCast_cast, smul_smul, mul_comm]
    conv_rhs => rw [← one_smul ℕ (f x)]
    exact katoTw_nsmul_congr (katoTw_level_tors T ρ₀ m)
      (by rw [katoTwCInv_mul_cast n m h, Nat.cast_one]) _

/-- **Translation**: `Φ ≫ T_γ = χ(γ) • (T_γ ≫ Φ)`. -/
theorem katoTwPhi_translate (n m : ℕ) (h : m ≤ n + 2) (γ : katoTowG n) :
    katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ n m h ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app (katoNATA T ρ₀ hc₀ m) =
      katoTwC n γ • ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app
        (katoNATA T ρ₁ hc₁ m) ≫ katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ n m h) := by
  ext f
  revert f
  intro (f : katoTowG n → katoNATLevel T ρ₁ m)
  funext x
  change katoTwC n (γ * x) • katoTwCast T m ρ₁ ρ₀ (f (γ * x)) =
    katoTwC n γ • (katoTwC n x • katoTwCast T m ρ₁ ρ₀ (f (γ * x)))
  rw [smul_smul]
  exact katoTw_nsmul_congr (katoTw_level_tors T ρ₀ m) (katoTwC_mul_cast n m h γ x) _

/-- **Coefficient projection**: `proj ≫ Φ_n = Φ_{n+1} ≫ proj`. -/
theorem katoTwPhi_proj (n m : ℕ) (h : m ≤ n + 2) :
    (katoKOBProj n).app (katoNATA T ρ₁ hc₁ m) ≫ katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ n m h =
      katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ (n + 1) m (h.trans (Nat.le_succ _)) ≫
        (katoKOBProj n).app (katoNATA T ρ₀ hc₀ m) := by
  ext f
  revert f
  intro (f : katoTowG (n + 1) → katoNATLevel T ρ₁ m)
  funext y
  have h1 := katoKOBProj_app_apply n (katoNATA T ρ₁ hc₁ m)
    f y
  have h0 := katoKOBProj_app_apply n (katoNATA T ρ₀ hc₀ m)
    (fun δ => katoTwC (n + 1) δ • katoTwCast T m ρ₁ ρ₀ (f δ)) y
  refine ((congrArg (fun z => katoTwC n y • katoTwCast T m ρ₁ ρ₀ z) h1).trans ?_).trans h0.symm
  refine (AddMonoidHom.map_finsum ((nsmulAddMonoidHom (katoTwC n y)).comp
    (katoTwCast T m ρ₁ ρ₀)) (Set.toFinite _)).trans (finsum_congr fun δ => ?_)
  by_cases hδ : katoTowRes n δ = y
  · simp only [hδ]
    change katoTwC n y • katoTwCast T m ρ₁ ρ₀ (f δ) = katoTwC (n + 1) δ • katoTwCast T m ρ₁ ρ₀ (f δ)
    refine katoTw_nsmul_congr (katoTw_level_tors T ρ₀ m) ?_ _
    rw [← hδ, katoTwC_cast n m h, katoTwC_cast (n + 1) m (h.trans (Nat.le_succ _)), katoKO_chi_res]
    exact katoKO_zmod_cast_cast _ _ _ _
  · simp only [hδ]
    exact map_zero _

/-- **Coefficient reduction**: `Φ` commutes with `T/2^{m+1} → T/2^m`. -/
theorem katoTwPhi_red (n m : ℕ) (h : m + 1 ≤ n + 2) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoNATτ T ρ₁ hc₁ m) ≫
        katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ n m ((Nat.le_succ m).trans h) =
      katoTwPhi T ρ₀ ρ₁ hρ hc₀ hc₁ n (m + 1) h ≫
        (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoNATτ T ρ₀ hc₀ m) := by
  ext f
  revert f
  intro (f : katoTowG n → katoNATLevel T ρ₁ (m + 1))
  funext x
  change katoTwC n x • katoTwCast T m ρ₁ ρ₀ (katoNATLevelRed T ρ₁ m (f x)) =
    katoNATLevelRed T ρ₀ m (katoTwC n x • katoTwCast T (m + 1) ρ₁ ρ₀ (f x))
  rw [map_nsmul]
  rfl

end Phi

end ZInQ.Contrib.K16KatoTwist
