import ZInQKernel.Contrib.OneProof.K16KatoH2Torsion

/-! # Twisting Kato's global objects by a character of `Gal(ℚ(ζ₈)/ℚ)`

Let `ψ : Gal(Ω/ℚ) →* ℤˣ` factor through `G_1 = Gal(ℚ(ζ₈)/ℚ)`: `ψ σ = ψ̄ (χ₁ (q₁ σ))` with
`ψ̄ : (ℤ/8)ˣ →* ℤˣ` and `χ₁ = deltaCChi 1` (e.g. the dyadic quadratic character `χ₂`). For
`ρ₁ = ψ · ρ₀` on a `ℤ₂`-module `T`:

* `katoPsiTau ψ̄ : fullIwasawaRing ≃+* fullIwasawaRing` (PROVED): levelwise `[γ] ↦ ψ̄(γ mod 8) [γ]`
  on `ℤ/2^k[G_k]` (`k ≥ 1`; level `0` is the zero ring); `katoPsiTau_proj`, `katoTwistBy_single`
  give it on singles;
* **`katoPsiTwH M q T ρ₀ ρ₁ hρ hc₀ hc₁ : katoNATH M T ρ₀ hc₀ q →ₛₗ[katoPsiTau ψ̄] katoNATH M T ρ₁
  hc₁ q`** (PROVED): a `katoPsiTau`-semilinear additive map from the untwisted to the twisted
  object (natural action), injective (`katoPsiTwH_injective`); `katoPsiTwH_smul_lam`: the same
  over `KatoLam`;
* `katoPsi_continuous` (PROVED): `ψ · ρ₀` is continuous when `ρ₀` is.

Route: C2's diagonal coefficient form and the coefficient maps `f ↦ (x ↦ ψ̄(χ(x)) · f(x))` on
`A(m) ⊗ ℤ[G_n]`, equivariant because `ψ̄(χ(x q σ)) ψ(σ) = ψ̄(χ(x))`.

Local instances: `galoisSheaf` and `H^q(Y, j_* -)` are additive (as in `KatoEtaleKatoObjects`).
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open CategoryTheory
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Contrib.K16KatoModular ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois

/-! ## The characters -/

section Chars

variable (ψb : FullGroup 1 →* ℤˣ)

/-- `G_n → ℤˣ`, `γ ↦ ψ̄(γ mod 8)` (`n ≥ 1`), trivial for `n = 0`. -/
def katoPsiC : (n : ℕ) → FullGroup n →* ℤˣ
  | 0 => 1
  | n + 1 => ψb.comp (katoKOGroupRed (by omega : 1 ≤ n + 1))

theorem katoPsiC_succ (n : ℕ) (γ : FullGroup (n + 1)) :
    katoPsiC ψb (n + 1) γ = ψb (katoKOGroupRed (by omega : 1 ≤ n + 1) γ) :=
  rfl

theorem katoPsiC_red (n : ℕ) (γ : FullGroup (n + 1 + 1)) :
    katoPsiC ψb (n + 1) (katoKOGroupRed (Nat.le_succ _) γ) = katoPsiC ψb (n + 1 + 1) γ := by
  rw [katoPsiC_succ, katoPsiC_succ, katoKOGroupRed_comp]

theorem katoPsi_units_mul_self (u : ℤˣ) : ((u : ℤ) * (u : ℤ)) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

theorem katoPsiC_inv (n : ℕ) (γ : FullGroup n) : katoPsiC ψb n γ⁻¹ = katoPsiC ψb n γ := by
  rw [map_inv, Int.units_inv_eq_self]

/-- `ψ̄(χ(x))` as an integer, for `x ∈ G_n`. -/
def katoPsiCG (n : ℕ) (x : katoTowG n) : ℤ := (katoPsiC ψb n (deltaCChi n x) : ℤ)

theorem katoPsiCG_mul (n : ℕ) (x y : katoTowG n) :
    katoPsiCG ψb n (x * y) = katoPsiCG ψb n x * katoPsiCG ψb n y := by
  rw [katoPsiCG, katoPsiCG, katoPsiCG, map_mul, map_mul, Units.val_mul]

theorem katoPsiCG_mul_self (n : ℕ) (x : katoTowG n) : katoPsiCG ψb n x * katoPsiCG ψb n x = 1 :=
  katoPsi_units_mul_self _

/-- Restriction `G_{n+1} → G_n` and `χ`. -/
theorem katoPsiCG_res (n : ℕ) (δ : katoTowG (n + 1 + 1)) :
    katoPsiCG ψb (n + 1) (katoTowRes (n + 1) δ) = katoPsiCG ψb (n + 1 + 1) δ := by
  rw [katoPsiCG, katoPsiCG, katoKO_chi_res, katoPsiC_red]

/-- `χ_{n+1}(q_{n+1} σ) mod 8 = χ_1(q_1 σ)`. -/
theorem katoPsi_red_q (n : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoKOGroupRed (by omega : 1 ≤ n + 1) (deltaCChi (n + 1) (katoGBQ (n + 1) σ)) =
      deltaCChi 1 (katoGBQ 1 σ) := by
  apply Units.ext
  change ZMod.castHom (katoKO_dvd_group (by omega : 1 ≤ n + 1)) (ZMod (2 ^ (1 + 2)))
      ((deltaCChi (n + 1) (katoGBQ (n + 1) σ) : (ZMod (2 ^ (n + 1 + 2)))ˣ) : ZMod (2 ^ (n + 1 + 2))) =
    ((deltaCChi 1 (katoGBQ 1 σ) : (ZMod (2 ^ (1 + 2)))ˣ) : ZMod (2 ^ (1 + 2)))
  rw [katoTw_chi_kappa, katoTw_chi_kappa, ← RingHom.comp_apply,
    PadicInt.zmod_cast_comp_toZModPow (1 + 2) (n + 1 + 2) (by omega)]

variable (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))

include hψ in
theorem katoPsiCG_q (n : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoPsiCG ψb (n + 1) (katoGBQ (n + 1) σ) = (ψ σ : ℤ) := by
  rw [katoPsiCG, katoPsiC_succ, katoPsi_red_q, hψ]

end Chars

/-! ## Integer multiples on `2^m`-torsion groups -/

theorem katoPsi_zsmul_congr {Y : Type*} [AddCommGroup Y] {N : ℕ} (hY : ∀ y : Y, N • y = 0)
    {a b : ℤ} (h : (a : ZMod N) = b) (y : Y) : a • y = b • y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have h0 : (b - a) • y = 0 := by
    rw [hk, mul_comm, mul_smul, natCast_zsmul, hY, smul_zero]
  rw [sub_smul, sub_eq_zero] at h0
  exact h0.symm

theorem katoPsi_level_zero (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (y : katoNATLevel T ρ 0) : y = 0 := by
  have h := katoTw_level_tors T ρ 0 y
  rwa [pow_zero, one_smul] at h

/-! ## The coefficient maps -/

section Phi

variable (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
  (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ₀ ρ₁ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hρ : ∀ σ, ρ₁ σ = (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • ρ₀ σ)
  (hc₀ : KatoContinuous T ρ₀) (hc₁ : KatoContinuous T ρ₁)

/-- Pointwise integer multiples `c x` on functions `G_n → T/2^m T`, between two actions. -/
def katoPsiMulHom (n m : ℕ) (ρa ρb : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (c : katoTowG n → ℤ) : (katoTowG n → katoNATLevel T ρa m) →+ (katoTowG n → katoNATLevel T ρb m)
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

/-- The integer-multiple map as a morphism of discrete modules. -/
def katoPsiMul (n m : ℕ) (ρa ρb : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hca : KatoContinuous T ρa) (hcb : KatoContinuous T ρb) (c : katoTowG n → ℤ)
    (hc : ∀ (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (x : katoTowG n) (t : T),
      c x • katoNATMk T ρb m (ρa σ t) = c (x * katoGBQ n σ) • katoNATMk T ρb m (ρb σ t)) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρa hca m) ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρb hcb m) :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (katoPsiMulHom T n m ρa ρb c)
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

include hψ hρ in
theorem katoPsiPhi_gen (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (x : katoTowG n) (t : T) :
    katoPsiCG ψb n x • katoNATMk T ρ₁ m (ρ₀ σ t) =
      katoPsiCG ψb n (x * katoGBQ n σ) • katoNATMk T ρ₁ m (ρ₁ σ t) := by
  rcases hn with hn | hm
  · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmk : katoNATMk T ρ₁ m ((((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • ρ₀ σ t) =
        ((ψ σ : ℤˣ) : ℤ) • katoNATMk T ρ₁ m (ρ₀ σ t) := by
      change (Submodule.Quotient.mk _ : T ⧸ katoNATPow T m) = _ • Submodule.Quotient.mk _
      rw [Submodule.Quotient.mk_smul, Int.cast_smul_eq_zsmul]
      rfl
    rw [hρ, LinearMap.smul_apply, hmk, katoPsiCG_mul, katoPsiCG_q ψb ψ hψ, smul_smul, mul_assoc,
      katoPsi_units_mul_self, mul_one]
  · subst hm
    rw [katoPsi_level_zero T ρ₁ (katoNATMk T ρ₁ 0 (ρ₀ σ t)),
      katoPsi_level_zero T ρ₁ (katoNATMk T ρ₁ 0 (ρ₁ σ t)), smul_zero, smul_zero]

/-- **`Φ : A₀(m) ⊗ ℤ[G_n] → A₁(m) ⊗ ℤ[G_n]`**, `f ↦ (x ↦ ψ̄(χ(x)) · f(x))`. -/
def katoPsiPhi (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρ₀ hc₀ m) ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρ₁ hc₁ m) :=
  katoPsiMul T n m ρ₀ ρ₁ hc₀ hc₁ (katoPsiCG ψb n) (katoPsiPhi_gen ψb ψ hψ T ρ₀ ρ₁ hρ n m hn)

/-- **Translation**: `Φ ≫ T_γ = c(γ) • (T_γ ≫ Φ)`. -/
theorem katoPsiPhi_translate (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) (γ : katoTowG n) :
    katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app (katoNATA T ρ₁ hc₁ m) =
      katoPsiCG ψb n γ • ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app
        (katoNATA T ρ₀ hc₀ m) ≫ katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn) := by
  ext f
  revert f
  intro (f : katoTowG n → katoNATLevel T ρ₀ m)
  funext x
  change katoPsiCG ψb n (γ * x) • katoTwCast T m ρ₀ ρ₁ (f (γ * x)) =
    katoPsiCG ψb n γ • (katoPsiCG ψb n x • katoTwCast T m ρ₀ ρ₁ (f (γ * x)))
  rw [smul_smul, katoPsiCG_mul]

/-- **Coefficient projection**. -/
theorem katoPsiPhi_proj (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) :
    (katoKOBProj n).app (katoNATA T ρ₀ hc₀ m) ≫ katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn =
      katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (n + 1) m (Or.inl (by omega)) ≫
        (katoKOBProj n).app (katoNATA T ρ₁ hc₁ m) := by
  ext f
  revert f
  intro (f : katoTowG (n + 1) → katoNATLevel T ρ₀ m)
  funext y
  rcases hn with hn | hm
  · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h1 := katoKOBProj_app_apply (n + 1) (katoNATA T ρ₀ hc₀ m) f y
    have h0 := katoKOBProj_app_apply (n + 1) (katoNATA T ρ₁ hc₁ m)
      (fun δ => katoPsiCG ψb (n + 1 + 1) δ • katoTwCast T m ρ₀ ρ₁ (f δ)) y
    refine ((congrArg (fun z => katoPsiCG ψb (n + 1) y • katoTwCast T m ρ₀ ρ₁ z) h1).trans ?_).trans
      h0.symm
    refine (AddMonoidHom.map_finsum ((zsmulAddGroupHom (katoPsiCG ψb (n + 1) y)).comp
      (katoTwCast T m ρ₀ ρ₁)) (Set.toFinite _)).trans (finsum_congr fun δ => ?_)
    by_cases hδ : katoTowRes (n + 1) δ = y
    · simp only [hδ]
      change katoPsiCG ψb (n + 1) y • katoTwCast T m ρ₀ ρ₁ (f δ) =
        katoPsiCG ψb (n + 1 + 1) δ • katoTwCast T m ρ₀ ρ₁ (f δ)
      rw [← hδ, katoPsiCG_res]
    · simp only [hδ]
      exact map_zero _
  · subst hm
    exact (katoPsi_level_zero T ρ₁ _).trans (katoPsi_level_zero T ρ₁ _).symm

/-- **Coefficient reduction**. -/
theorem katoPsiPhi_red (n m : ℕ) (hn : 1 ≤ n) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoNATτ T ρ₀ hc₀ m) ≫
        katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m (Or.inl hn) =
      katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n (m + 1) (Or.inl hn) ≫
        (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoNATτ T ρ₁ hc₁ m) := by
  ext f
  revert f
  intro (f : katoTowG n → katoNATLevel T ρ₀ (m + 1))
  funext x
  change katoPsiCG ψb n x • katoTwCast T m ρ₀ ρ₁ (katoNATLevelRed T ρ₀ m (f x)) =
    katoNATLevelRed T ρ₁ m (katoPsiCG ψb n x • katoTwCast T (m + 1) ρ₀ ρ₁ (f x))
  rw [map_zsmul]
  rfl

end Phi

end ZInQ.Contrib.K16KatoTwist
