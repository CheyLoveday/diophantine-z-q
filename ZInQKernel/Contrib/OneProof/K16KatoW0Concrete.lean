import ZInQKernel.Contrib.OneProof.K16KatoDSCons

/-! # A concrete `KatoNewformRep₀` from the curve: `V = ℚ₂ ⊗ T₂E'`, `ρ = κ⁻¹ · ρ_{E'}`

For an elliptic curve `E'/ℚ` with an integral model `Wz`, a finite set `S ∋ 2` of primes outside
which `Wz` has unit discriminant, and level / coefficient data `N`, `a` (with `a_good` and with
every prime of `S` dividing `2N`), `ellNewformRep₀` builds `KatoNewformRep₀ E'` with:

* `V = ℚ₂ ⊗_{ℤ₂} T₂E'` and `ρ(σ) = κ(σ)⁻¹ ρ_{E'}(σ)` (`katoKappaInvTwist`);
* `continuous_ρ` PROVED (`katoEllQRep_continuous` and `katoKappaInvTwist_continuous`);
* `irred` PROVED from the open-image input (`katoEllQRep_irred`) through the twist;
* `frob₀` at `ℓ ∤ 2N` PROVED: `ρ` is unramified at `ℓ` (Milne 8.1 and `κ` trivial on inertia), and
  `ρ(σ)⁻¹ = ℓ · ρ_{E'}(σ)⁻¹` has trace `a_ℓ` and determinant `ℓ` (Milne 8.3 with its determinant
  clause, `κ(Fr_ℓ) = ℓ`).

`N` and `a` stay parameters (with `a_good` and `hN`): no level or conductor is defined here.

Local instances: none.
-/

noncomputable section

open scoped TensorProduct
open Polynomial

namespace ZInQ.Contrib.K16KatoDS

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular

/-! ### The twist `κ⁻¹ · ρ` -/

section InvTwist

variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V]

/-- `σ ↦ κ(σ)⁻¹ ρ(σ)`, written `κ(σ⁻¹) ρ(σ)`. -/
def katoKappaInvTwist (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)) : KatoGal →* (V →ₗ[ℚ_[2]] V) where
  toFun σ := (((katoKappa σ⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) • ρ σ
  map_one' := by rw [inv_one, map_one, map_one, Units.val_one, PadicInt.coe_one, one_smul]
  map_mul' σ τ := by
    rw [mul_inv_rev, map_mul, map_mul, Units.val_mul, PadicInt.coe_mul, smul_mul_smul_comm,
      mul_comm (((katoKappa τ⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])]

theorem katoKappaInvTwist_apply (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)) (σ : KatoGal) (v : V) :
    katoKappaInvTwist ρ σ v = (((katoKappa σ⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) • ρ σ v :=
  rfl

theorem katoKappaInvTwist_irred {ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)}
    (h : ∀ W : Submodule ℚ_[2] V, (∀ σ, ∀ v ∈ W, ρ σ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ W : Submodule ℚ_[2] V, (∀ σ, ∀ v ∈ W, katoKappaInvTwist ρ σ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  refine h W fun σ v hv => ?_
  have := W.smul_mem ((((katoKappa σ⁻¹)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) (hW σ v hv)
  rwa [katoKappaInvTwist_apply, smul_smul, ← PadicInt.coe_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, PadicInt.coe_one, one_smul] at this

variable [Module ℤ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V]

theorem katoKappaInvTwist_continuous {ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)}
    (h : KatoRepContinuous ρ) : KatoRepContinuous (katoKappaInvTwist ρ) := by
  obtain ⟨L, hfg, hpow, hc⟩ := h
  refine ⟨L, hfg, hpow, fun v n => ?_⟩
  obtain ⟨k, hk⟩ := hpow v
  have hB0 : {σ : KatoGal | PadicInt.toZModPow (n + k) ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) = 1} ∈
      nhds (1 : KatoGal) :=
    (ZInQ.Contrib.K16KatoTwist.katoKappa_open (n + k)).mem_nhds (by simp)
  have hB : {σ : KatoGal | PadicInt.toZModPow (n + k) ((katoKappa σ⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1} ∈
      nhds (1 : KatoGal) := by
    have hcont : ContinuousAt (fun σ : KatoGal => σ⁻¹) 1 := continuous_inv.continuousAt
    have := hcont.preimage_mem_nhds (by rw [inv_one]; exact hB0)
    exact this
  filter_upwards [hc v n, hB] with σ hσ hκ
  obtain ⟨u, hu, huv⟩ := hσ
  have hker : ((katoKappa σ⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) - 1 ∈
      RingHom.ker (PadicInt.toZModPow (p := 2) (n + k)) := by
    rw [RingHom.mem_ker, map_sub,
      show PadicInt.toZModPow (n + k) ((katoKappa σ⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 from hκ, map_one,
      sub_self]
  rw [PadicInt.ker_toZModPow] at hker
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hker
  simp only [Nat.cast_ofNat] at hw
  refine ⟨((katoKappa σ⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • u + w • ((2 : ℤ_[2]) ^ k • v),
    L.add_mem (L.smul_mem _ hu) (L.smul_mem _ hk), ?_⟩
  have hκ' : ((katoKappa σ⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = w * (2 : ℤ_[2]) ^ (n + k) + 1 := by
    rw [hw]
    ring
  have hρ : ρ σ v = v + (2 : ℤ_[2]) ^ n • u := by
    rw [← huv]
    abel
  rw [katoKappaInvTwist_apply, padic_smul_eq, hρ, hκ', pow_add]
  module

end InvTwist


/-! ### Linear algebra in rank two over `ℚ₂` -/

section RankTwo

variable {M : Type} [AddCommGroup M] [Module ℚ_[2] M] [FiniteDimensional ℚ_[2] M]

theorem charpoly_eq_of_finrank_two_Q (h : Module.finrank ℚ_[2] M = 2) (f : M →ₗ[ℚ_[2]] M) :
    f.charpoly = X ^ 2 - C (LinearMap.trace ℚ_[2] M f) * X + C (LinearMap.det f) := by
  classical
  let b := Module.finBasis ℚ_[2] M
  have hcard : Fintype.card (Fin (Module.finrank ℚ_[2] M)) = 2 := by rw [Fintype.card_fin, h]
  have h2 := Matrix.charpoly_of_card_eq_two (M := LinearMap.toMatrix b b f) hcard
  rw [← LinearMap.charpoly_toMatrix f b]
  convert h2 using 3
  · rw [LinearMap.trace_eq_matrix_trace ℚ_[2] b f]
  · rw [LinearMap.det_toMatrix b f]

/-- `ℓ · A⁻¹` has the trace and determinant of `A` when `det A = ℓ` (rank two). -/
theorem charpoly_smul_inv (h : Module.finrank ℚ_[2] M = 2) (A Ai : Module.End ℚ_[2] M)
    (hAi : A * Ai = 1) (hiA : Ai * A = 1) (c : ℚ_[2]) (hc : c ≠ 0) (hdet : LinearMap.det A = c) :
    (c • Ai).charpoly = X ^ 2 - C (LinearMap.trace ℚ_[2] M A) * X + C c := by
  set t := LinearMap.trace ℚ_[2] M A
  have hCH : A * A - t • A + c • (1 : Module.End ℚ_[2] M) = 0 := by
    have := LinearMap.aeval_self_charpoly A
    rw [charpoly_eq_of_finrank_two_Q h, hdet] at this
    simp only [map_sub, map_add, map_mul, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, pow_two, smul_mul_assoc, one_mul] at this
    exact this
  have hAi' : c • Ai = t • (1 : Module.End ℚ_[2] M) - A := by
    have h1 := congrArg (· * Ai) hCH
    simp only [sub_mul, add_mul, zero_mul, smul_mul_assoc, one_mul, mul_assoc, hAi, mul_one] at h1
    rw [← sub_eq_zero, ← h1]
    abel
  have htr : LinearMap.trace ℚ_[2] M (c • Ai) = t := by
    rw [hAi', map_sub, map_smul, LinearMap.trace_one, h, smul_eq_mul]
    push_cast
    ring
  have hdetAi : LinearMap.det Ai * c = 1 := by
    rw [← hdet, ← map_mul, hiA, map_one]
  have hdetB : LinearMap.det (c • Ai) = c := by
    rw [LinearMap.det_smul, h]
    have : LinearMap.det Ai = c⁻¹ := by
      field_simp
      linear_combination hdetAi
    rw [this]
    field_simp
  rw [charpoly_eq_of_finrank_two_Q h, htr, hdetB]

theorem reverse_quad (t c : ℚ_[2]) :
    (X ^ 2 - C t * X + C c : ℚ_[2][X]).reverse = 1 - C t * X + C c * X ^ 2 := by
  have hdeg : (X ^ 2 - C t * X + C c : ℚ_[2][X]).natDegree = 2 := by
    have : (X ^ 2 - C t * X + C c : ℚ_[2][X]) = C 1 * X ^ 2 + C (-t) * X + C c := by
      rw [C_neg, C_1]
      ring
    rw [this]
    exact natDegree_quadratic one_ne_zero
  ext n
  rw [coeff_reverse, hdeg]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | hn
  · simp [revAt_le, coeff_one, coeff_X_pow, coeff_C]
  · simp [revAt_le, coeff_one, coeff_X_pow, coeff_C]
  · simp [revAt_le, coeff_one, coeff_X_pow, coeff_C]
  · rw [revAt_eq_self_of_lt (by omega)]
    have h3 : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 := by omega
    simp [coeff_X, coeff_one, coeff_X_pow, coeff_C, h3.1, h3.2.2,
      show (1 : ℕ) ≠ n from fun h => h3.2.1 h.symm]

end RankTwo

/-! ### The construction -/

section Cons

variable (E' : WeierstrassCurve ℚ) [E'.IsElliptic]

theorem finrank_katoVE : Module.finrank ℚ_[2] (KatoVE E') = 2 := by
  have := free_ellTate E' katoGTOmega
  rw [Module.finrank_baseChange, finrank_ellTate]

theorem det_katoEllQRep (σ : KatoGal) :
    LinearMap.det (katoEllQRep E' σ) =
      ((LinearMap.det (ellTateRep E' katoGTOmega σ).toLinearMap : ℤ_[2]) : ℚ_[2]) := by
  have := free_ellTate E' katoGTOmega
  rw [show katoEllQRep E' σ = LinearMap.baseChange ℚ_[2] (ellTateRep E' katoGTOmega σ).toLinearMap
    from rfl, LinearMap.det_baseChange, PadicInt.algebraMap_apply]


variable {E'}

/-- **`frob₀` for `κ⁻¹ · ρ_{E'}` at `ℓ ∉ S`** (PROVED from Milne 8.1, 8.3 with determinant). -/
theorem frob₀_ellRep (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0) (hM83 : MilneEC2Prop83C Wz S)
    (h81 : MilneEC2Prop81C E' S) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S) {σ : KatoGal}
    {𝔓 : Ideal KatoOk} (hσ : IsGalArithFrobAtP σ 𝔓 ℓ) :
    katoDetOneMinus (katoFrobOnInv (katoKappaInvTwist (katoEllQRep E')) hℓ.pos hσ) =
      1 - C ((ellTraceOfFrob Wz ℓ : ℤ) : ℚ_[2]) * X + C (ℓ : ℚ_[2]) * X ^ 2 := by
  have hℓ2 : ℓ ≠ 2 := fun h => hℓS (h ▸ h2)
  set ρ := katoKappaInvTwist (katoEllQRep E') with hρ
  -- unramified at `𝔓`
  have hU := h81 Wz hWz h2 hΔ
  have hinert : ∀ τ, IsGalInertiaAt τ 𝔓 → ρ τ = 1 := by
    intro τ hτ
    have hE1 := katoEllQRep_unram E' hU ℓ hℓ hℓS σ 𝔓 hσ τ hτ
    have hk : katoKappa τ⁻¹ = 1 := by
      rw [map_inv, katoKappa_inertia hσ.1 hℓ hℓ2 hσ.2.1 hτ, inv_one]
    refine LinearMap.ext fun v => ?_
    rw [katoKappaInvTwist_apply, hk, hE1]
    simp
  have htop : katoInertiaInv ρ 𝔓 = ⊤ := by
    refine eq_top_iff.mpr fun v _ τ hτ => ?_
    rw [hinert τ hτ]
    rfl
  set e := LinearEquiv.ofTop _ htop
  have hconj : e.conj (katoFrobOnInv ρ hℓ.pos hσ) = ρ σ⁻¹ := by
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.conj_apply_apply]
    rfl
  have hch : (katoFrobOnInv ρ hℓ.pos hσ).charpoly = (ρ σ⁻¹).charpoly := by
    rw [← hconj, LinearEquiv.charpoly_conj]
  rw [katoDetOneMinus_eq, hch]
  -- `ρ(σ⁻¹) = ℓ · ρ_{E'}(σ)⁻¹`
  have hκ : (((katoKappa σ⁻¹⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = (ℓ : ℚ_[2]) := by
    rw [inv_inv, katoKappa_frob hℓ hℓ2 hσ, PadicInt.coe_natCast]
  have hB : ρ σ⁻¹ = (ℓ : ℚ_[2]) • katoEllQRep E' σ⁻¹ := by
    refine LinearMap.ext fun v => ?_
    rw [katoKappaInvTwist_apply, hκ, LinearMap.smul_apply]
  -- trace and determinant of `ρ_{E'}(σ)`
  have hΔ' : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (Wz.map (Int.castRingHom ℚ)).Δ = 0 := by
    rw [hWz]
    exact hΔ
  obtain ⟨htr, hdet⟩ := hM83 h2 hΔ' ℓ hℓ hℓS σ ⟨𝔓, hσ⟩
  have htrA : LinearMap.trace ℚ_[2] (KatoVE E') (katoEllQRep E' σ) =
      ((ellTraceOfFrob Wz ℓ : ℤ) : ℚ_[2]) := by
    rw [katoEllQRep_trace]
    subst hWz
    rw [htr, PadicInt.coe_intCast]
  have hdetA : LinearMap.det (katoEllQRep E' σ) = (ℓ : ℚ_[2]) := by
    rw [det_katoEllQRep]
    subst hWz
    rw [hdet, PadicInt.coe_natCast]
  have hAi : katoEllQRep E' σ * katoEllQRep E' σ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hiA : katoEllQRep E' σ⁻¹ * katoEllQRep E' σ = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hc : (ℓ : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  rw [hB, charpoly_smul_inv (finrank_katoVE E') _ _ hAi hiA _ hc hdetA, htrA, reverse_quad]


/-- **A concrete `KatoNewformRep₀ E'`**: `V = ℚ₂ ⊗ T₂E'`, `ρ = κ⁻¹ · ρ_{E'}`, with `N`, `a` given
(every prime of `S` divides `2N`; `a_good`). `continuous_ρ`, `irred` and `frob₀` are PROVED. -/
def ellNewformRep₀ (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0) (hM83 : MilneEC2Prop83C Wz S)
    (h81 : MilneEC2Prop81C E' S) (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E')
    (hE : ZInQ.Contrib.K16KatoTwist.EllNoCMQbar E') (N : ℕ) (hNpos : 0 < N)
    (hN : ∀ p : ℕ, p.Prime → p ∈ S → p ∣ 2 * N) (a : ℕ → ℤ)
    (ha : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = E' →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → a p = ellTraceOfFrob Wz' p) :
    KatoNewformRep₀ E' where
  V := KatoVE E'
  finrank_eq := finrank_katoVE E'
  ρ := katoKappaInvTwist (katoEllQRep E')
  N := N
  N_pos := hNpos
  a := a
  frob₀ ℓ hℓ h2N σ 𝔓 hσ := by
    have hℓS : ℓ ∉ S := fun h => h2N (hN ℓ hℓ h)
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have haℓ : a ℓ = ellTraceOfFrob Wz ℓ :=
      ha Wz hWz ℓ hℓ (not_dvd_disc_of_padicVal hWz (hΔ ℓ hℓ hℓS))
    have hε : katoEps N ℓ = 1 := by
      have h : ¬ ℓ ∣ N := fun h => h2N (dvd_mul_of_dvd_right h 2)
      simp [katoEps, h]
    rw [hε, one_mul, haℓ]
    exact frob₀_ellRep Wz hWz S h2 hΔ hM83 h81 hℓ hℓS hσ
  a_good := ha
  continuous_ρ := katoKappaInvTwist_continuous (katoEllQRep_continuous E')
  irred := katoKappaInvTwist_irred (katoEllQRep_irred E' hS hE)

theorem ellNewformRep₀_ρ (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0) (hM83 : MilneEC2Prop83C Wz S)
    (h81 : MilneEC2Prop81C E' S) (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E')
    (hE : ZInQ.Contrib.K16KatoTwist.EllNoCMQbar E') (N : ℕ) (hNpos : 0 < N)
    (hN : ∀ p : ℕ, p.Prime → p ∈ S → p ∣ 2 * N) (a : ℕ → ℤ)
    (ha : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = E' →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → a p = ellTraceOfFrob Wz' p) :
    (ellNewformRep₀ Wz hWz S h2 hΔ hM83 h81 hS hE N hNpos hN a ha).ρ =
      katoKappaInvTwist (katoEllQRep E') :=
  rfl

end Cons

end ZInQ.Contrib.K16KatoDS
