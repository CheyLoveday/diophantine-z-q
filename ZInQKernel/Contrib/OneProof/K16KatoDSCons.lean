import ZInQKernel.Contrib.OneProof.K16KatoDSNode
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoTateHyp
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllIrred
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneDetPoints

/-! # `KatoNewformRep` from `KatoNewformRep₀` and Deligne–Serre

`KatoNewformRep.ofDS` builds the node `KatoNewformRep E'` (with its comparison
`e : ℚ₂ ⊗ T₂E' ≅ V` and `ρ(σ) = κ(σ)⁻¹ ρ_{E'}(σ)`) from:

* `W₀ : KatoNewformRep₀ E'` (Kato's printed facts on `V_{ℚ₂}(f)`: continuity, (14.10.3) on inertia
  invariants, irreducibility);
* the leaf `DeligneSerre32` (Deligne–Serre 1974, Lemme 3.2, p. 513);
* on the curve side: Milne's Proposition 8.3 trace leaf `MilneEC2Prop83Tr` and Proposition 8.1
  `MilneEC2Prop81C` (constrained form), and the open-image input `SerreOpenImage2 E'` with
  `EllNoCMQbar E'` for the irreducibility of `V₂E'`.

Deligne–Serre is applied to `V₁ = ℚ₂ ⊗ T₂E'` with `ρ_{E'}` and `V₂ = V` with `κ · ρ`, for
`S' = S ∪ {p ∣ 2N}`. The hypotheses are PROVED:
* continuity: `katoEllQRep_continuous` (from `katoContinuous_ellTateTwistRep`) and
  `katoKappaTwist_continuous` (from `continuous_ρ` and the openness of `κ ≡ 1 mod 2ⁿ`);
* semisimplicity: from irreducibility on both sides;
* unramifiedness: `katoEllQRep_unram` (Milne 8.1 through `ellTateRep_eq_one_of_inertia`) and
  `rho_inertia` with `katoKappa_inertia`;
* traces: `Tr ρ_{E'}(σ) = a_p` (Milne 8.3) and `Tr κ(σ)ρ(σ) = p · a_p/p = a_p`
  (`katoKappa_frob`, `trace_rho`, `a_good`).

`e` is chosen from the isomorphism Deligne–Serre gives; `equivariant` follows by untwisting.
-/

noncomputable section

open scoped TensorProduct
open Polynomial

namespace ZInQ.Contrib.K16KatoDS

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular

theorem padic_smul_eq {V : Type} [AddCommGroup V] [Module ℚ_[2] V] [Module ℤ_[2] V]
    [IsScalarTower ℤ_[2] ℚ_[2] V] (c : ℤ_[2]) (x : V) : (c : ℚ_[2]) • x = c • x := by
  rw [← PadicInt.algebraMap_apply, algebraMap_smul]

/-! ### The twist `κ · ρ` -/

section Twist

variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V]

/-- `σ ↦ κ(σ) ρ(σ)`. -/
def katoKappaTwist (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)) : KatoGal →* (V →ₗ[ℚ_[2]] V) where
  toFun σ := (((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) • ρ σ
  map_one' := by rw [map_one, map_one, Units.val_one, PadicInt.coe_one, one_smul]
  map_mul' σ τ := by
    rw [map_mul, map_mul, Units.val_mul, PadicInt.coe_mul, smul_mul_smul_comm]

theorem katoKappaTwist_apply (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)) (σ : KatoGal) (v : V) :
    katoKappaTwist ρ σ v = (((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) • ρ σ v :=
  rfl

theorem katoKappaTwist_irred {ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)}
    (h : ∀ W : Submodule ℚ_[2] V, (∀ σ, ∀ v ∈ W, ρ σ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ W : Submodule ℚ_[2] V, (∀ σ, ∀ v ∈ W, katoKappaTwist ρ σ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  refine h W fun σ v hv => ?_
  have := W.smul_mem ((((katoKappa σ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) (hW σ v hv)
  rwa [katoKappaTwist_apply, smul_smul, ← PadicInt.coe_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, PadicInt.coe_one, one_smul] at this

theorem katoKappaTwist_unram {ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)} {S : Finset ℕ} (hS2 : 2 ∈ S)
    (h : ∀ p : ℕ, p.Prime → p ∉ S → ∀ (σ : KatoGal) (𝔓 : Ideal KatoOk), IsGalArithFrobAtP σ 𝔓 p →
      ∀ τ, IsGalInertiaAt τ 𝔓 → ρ τ = 1) :
    KatoRepUnramOutside (katoKappaTwist ρ) S := by
  intro p hp hpS σ 𝔓 hσ τ hτ
  have hp2 : p ≠ 2 := fun h2 => hpS (h2 ▸ hS2)
  refine LinearMap.ext fun v => ?_
  rw [katoKappaTwist_apply, katoKappa_inertia hσ.1 hp hp2 hσ.2.1 hτ, h p hp hpS σ 𝔓 hσ τ hτ]
  simp

variable [Module ℤ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V]

theorem katoKappaTwist_continuous {ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)} (h : KatoRepContinuous ρ) :
    KatoRepContinuous (katoKappaTwist ρ) := by
  obtain ⟨L, hfg, hpow, hc⟩ := h
  refine ⟨L, hfg, hpow, fun v n => ?_⟩
  obtain ⟨k, hk⟩ := hpow v
  have hB : {σ : KatoGal | PadicInt.toZModPow (n + k) ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) = 1} ∈
      nhds (1 : KatoGal) :=
    (ZInQ.Contrib.K16KatoTwist.katoKappa_open (n + k)).mem_nhds (by simp)
  filter_upwards [hc v n, hB] with σ hσ hκ
  obtain ⟨u, hu, huv⟩ := hσ
  have hker : ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := 2) (n + k)) := by
    rw [RingHom.mem_ker, map_sub, show PadicInt.toZModPow (n + k) ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) = 1 from hκ, map_one, sub_self]
  rw [PadicInt.ker_toZModPow] at hker
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hker
  simp only [Nat.cast_ofNat] at hw
  refine ⟨((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) • u + w • ((2 : ℤ_[2]) ^ k • v),
    L.add_mem (L.smul_mem _ hu) (L.smul_mem _ hk), ?_⟩
  have hκ' : ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) = w * (2 : ℤ_[2]) ^ (n + k) + 1 := by
    rw [hw]
    ring
  have hρ : ρ σ v = v + (2 : ℤ_[2]) ^ n • u := by
    rw [← huv]
    abel
  rw [katoKappaTwist_apply, padic_smul_eq, hρ, hκ', pow_add]
  module

end Twist

/-! ### The curve side -/

section Ell

variable (E' : WeierstrassCurve ℚ)

/-- `ℚ₂ ⊗_{ℤ₂} T₂E'`. -/
abbrev KatoVE : Type := ℚ_[2] ⊗[ℤ_[2]] ellTate E' katoGTOmega

/-- `ρ_{E'}` on `ℚ₂ ⊗ T₂E'`. -/
def katoEllQRep : KatoGal →* (KatoVE E' →ₗ[ℚ_[2]] KatoVE E') where
  toFun σ := LinearMap.baseChange ℚ_[2]
    ((ellTateRep E' katoGTOmega σ : ellTate E' katoGTOmega ≃ₗ[ℤ_[2]] ellTate E' katoGTOmega) :
      ellTate E' katoGTOmega →ₗ[ℤ_[2]] ellTate E' katoGTOmega)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    refine TensorProduct.inductionOn x (fun q t => ?_) (fun x y hx hy => ?_)
    · simp
    · rw [map_add, hx, hy, map_add]
  map_mul' σ τ := by
    refine LinearMap.ext fun x => ?_
    refine TensorProduct.inductionOn x (fun q t => ?_) (fun x y hx hy => ?_)
    · simp [LinearMap.baseChange_tmul]
    · rw [map_add, hx, hy, map_add]

theorem katoEllQRep_tmul (σ : KatoGal) (q : ℚ_[2]) (t : ellTate E' katoGTOmega) :
    katoEllQRep E' σ (q ⊗ₜ t) = q ⊗ₜ ellTateRep E' katoGTOmega σ t :=
  LinearMap.baseChange_tmul _ _ _

/-- The lattice `1 ⊗ T₂E'`. -/
def katoVEIncl : ellTate E' katoGTOmega →ₗ[ℤ_[2]] KatoVE E' :=
  TensorProduct.mk ℤ_[2] ℚ_[2] (ellTate E' katoGTOmega) 1

theorem exists_two_pow_mul_mem (q : ℚ_[2]) : ∃ (k : ℕ) (c : ℤ_[2]), (c : ℚ_[2]) = 2 ^ k * q := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖q‖ (one_lt_two : (1 : ℝ) < 2)
  refine ⟨k, ⟨2 ^ k * q, ?_⟩, rfl⟩
  change ‖(2 : ℚ_[2]) ^ k * q‖ ≤ 1
  have h2n : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
    have := Padic.norm_p (p := 2)
    simpa using this
  rw [norm_mul, norm_pow, h2n]
  calc (2 : ℝ)⁻¹ ^ k * ‖q‖ ≤ (2 : ℝ)⁻¹ ^ k * 2 ^ k :=
        mul_le_mul_of_nonneg_left hk.le (pow_nonneg (by norm_num) k)
    _ = 1 := by rw [← mul_pow]; norm_num

theorem exists_pow_smul_mem_range (v : KatoVE E') :
    ∃ k : ℕ, (2 : ℤ_[2]) ^ k • v ∈ LinearMap.range (katoVEIncl E') := by
  refine TensorProduct.inductionOn v (fun q t => ?_) (fun x y hx hy => ?_)
  · obtain ⟨k, c, hc⟩ := exists_two_pow_mul_mem q
    refine ⟨k, c • t, ?_⟩
    have h1 : (c • (1 : ℚ_[2])) = (2 : ℤ_[2]) ^ k • q := by
      rw [Algebra.smul_def, mul_one, PadicInt.algebraMap_apply, hc, Algebra.smul_def,
        PadicInt.algebraMap_apply]
      have h22 : (((2 : ℤ_[2])) : ℚ_[2]) = 2 := by norm_cast
      push_cast
      rw [h22]
    simp only [katoVEIncl, TensorProduct.mk_apply]
    rw [← TensorProduct.smul_tmul, h1, TensorProduct.smul_tmul']
  · obtain ⟨k₁, hk₁⟩ := hx
    obtain ⟨k₂, hk₂⟩ := hy
    refine ⟨k₁ + k₂, ?_⟩
    rw [smul_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [pow_add, mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ hk₁
    · rw [pow_add, mul_smul]
      exact Submodule.smul_mem _ _ hk₂

theorem two_pow_smul_cancel {V : Type} [AddCommGroup V] [Module ℚ_[2] V] [Module ℤ_[2] V]
    [IsScalarTower ℤ_[2] ℚ_[2] V] (k : ℕ) {x y : V} (h : (2 : ℤ_[2]) ^ k • x = (2 : ℤ_[2]) ^ k • y) :
    x = y := by
  rw [← padic_smul_eq, ← padic_smul_eq] at h
  have hc : (((2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
    rw [PadicInt.coe_pow]
    exact pow_ne_zero _ (by norm_num)
  exact smul_right_injective V hc h

variable [E'.IsElliptic]

theorem katoEllQRep_continuous : KatoRepContinuous (katoEllQRep E') := by
  have : Module.Free ℤ_[2] (ellTate E' katoGTOmega) := free_ellTate E' katoGTOmega
  have : Module.Finite ℤ_[2] (ellTate E' katoGTOmega) :=
    Module.finite_of_finrank_pos (by rw [finrank_ellTate]; norm_num)
  refine ⟨LinearMap.range (katoVEIncl E'), ?_, exists_pow_smul_mem_range E', fun v n => ?_⟩
  · rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map _
  obtain ⟨k, t, ht⟩ := exists_pow_smul_mem_range E' v
  have hopen := katoContinuous_ellTateTwistRep E' katoGTOmega (1 : KatoGal →* ℤˣ)
    (by rw [MonoidHom.ker_one]; exact isOpen_univ) (n + k) t
  filter_upwards [hopen.mem_nhds ⟨0, by simp⟩] with σ hσ
  obtain ⟨u, hu⟩ := hσ
  rw [ellTateTwistRep_apply, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul] at hu
  refine ⟨katoVEIncl E' u, LinearMap.mem_range_self _ u, two_pow_smul_cancel k ?_⟩
  rw [smul_sub, ← LinearMap.map_smul_of_tower, ← ht, smul_smul, ← pow_add, add_comm k n,
    ← map_smul, ← hu, map_sub]
  simp only [katoVEIncl, TensorProduct.mk_apply, katoEllQRep_tmul]

theorem katoEllQRep_unram {S : Finset ℕ} (hU : EllUnramifiedOutside E' (AlgebraicClosure ℚ) S) :
    ∀ p : ℕ, p.Prime → p ∉ S → ∀ (σ : KatoGal) (𝔓 : Ideal KatoOk), IsGalArithFrobAtP σ 𝔓 p →
      ∀ τ, IsGalInertiaAt τ 𝔓 → katoEllQRep E' τ = 1 := by
  intro p hp hpS σ 𝔓 hσ τ hτ
  have h1 : ∀ t, ellTateRep E' katoGTOmega τ t = t := fun t =>
    ellTateRep_eq_one_of_inertia E' τ p hp 𝔓 hσ.1 hσ.2.1 hτ (fun n => hU n p hp hpS) t
  refine LinearMap.ext fun x => ?_
  refine TensorProduct.inductionOn x (fun q t => ?_) (fun x y hx hy => ?_)
  · rw [katoEllQRep_tmul, h1, Module.End.one_apply]
  · rw [map_add, hx, hy, map_add]

theorem katoEllQRep_irred (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E')
    (hE : ZInQ.Contrib.K16KatoTwist.EllNoCMQbar E') :
    ∀ W : Submodule ℚ_[2] (KatoVE E'), (∀ σ, ∀ v ∈ W, katoEllQRep E' σ v ∈ W) → W = ⊥ ∨ W = ⊤ :=
  fun W hW => Assembled.ellTate_baseChange_irreducible E' hS hE W hW

theorem katoEllQRep_trace (σ : KatoGal) :
    LinearMap.trace ℚ_[2] (KatoVE E') (katoEllQRep E' σ) =
      ((LinearMap.trace ℤ_[2] (ellTate E' katoGTOmega) (ellTateRep E' katoGTOmega σ).toLinearMap :
        ℤ_[2]) : ℚ_[2]) := by
  have : Module.Free ℤ_[2] (ellTate E' katoGTOmega) := free_ellTate E' katoGTOmega
  have : Module.Finite ℤ_[2] (ellTate E' katoGTOmega) :=
    Module.finite_of_finrank_pos (by rw [finrank_ellTate]; norm_num)
  rw [show katoEllQRep E' σ = LinearMap.baseChange ℚ_[2] (ellTateRep E' katoGTOmega σ).toLinearMap
    from rfl, LinearMap.trace_baseChange, PadicInt.algebraMap_apply]

end Ell

/-! ### The construction -/

section Cons

attribute [local instance] KatoNewformRep₀.acg KatoNewformRep₀.modQ KatoNewformRep₀.modZ
  KatoNewformRep₀.tower KatoNewformRep₀.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

theorem not_dvd_disc_of_padicVal {Wz : WeierstrassCurve ℤ} (hWz : Wz.map (Int.castRingHom ℚ) = E')
    {p : ℕ} [Fact p.Prime] (h : padicValRat p E'.Δ = 0) : ¬ (p : ℤ) ∣ Wz.Δ := by
  subst hWz
  have hne : (Wz.map (Int.castRingHom ℚ)).Δ ≠ 0 :=
    ((Wz.map (Int.castRingHom ℚ)).isElliptic_iff.mp inferInstance).ne_zero
  rw [WeierstrassCurve.map_Δ, eq_intCast] at hne h
  rw [padicValRat.of_int, Nat.cast_eq_zero] at h
  have hW : Wz.Δ ≠ 0 := by exact_mod_cast hne
  intro hd
  rcases (padicValInt_dvd_iff 1 Wz.Δ).mp (by rwa [pow_one]) with h0 | h1
  · exact hW h0
  · omega

/-- **Deligne–Serre gives the comparison**: an isomorphism `ℚ₂ ⊗ T₂E' ≅ V` intertwining `ρ_{E'}`
with `κ · ρ`. -/
theorem katoNewformRep_exists_e (W₀ : KatoNewformRep₀ E') (hDS : DeligneSerre32)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E') (hE : ZInQ.Contrib.K16KatoTwist.EllNoCMQbar E')
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0)
    (hTr : MilneEC2Prop83Tr Wz S) (h81 : MilneEC2Prop81C E' S) :
    ∃ e : KatoVE E' ≃ₗ[ℚ_[2]] W₀.V, ∀ σ v, e (katoEllQRep E' σ v) = katoKappaTwist W₀.ρ σ (e v) := by
  set S' := S ∪ (2 * W₀.N).primeFactors with hS'
  have hS'2 : 2 ∈ S' := Finset.mem_union_left _ h2
  have hp' : ∀ p : ℕ, p.Prime → p ∉ S' → p ∉ S ∧ ¬ p ∣ 2 * W₀.N := by
    intro p hp hpS
    refine ⟨fun h => hpS (Finset.mem_union_left _ h), fun hd => hpS (Finset.mem_union_right _ ?_)⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, by have := W₀.N_pos; omega⟩
  have hU := h81 Wz hWz h2 hΔ
  refine hDS (KatoVE E') W₀.V (katoEllQRep E') (katoKappaTwist W₀.ρ) S'
    (katoEllQRep_continuous E') (katoKappaTwist_continuous W₀.continuous_ρ)
    (katoRepSemisimple_of_irred _ (katoEllQRep_irred E' hS hE))
    (katoRepSemisimple_of_irred _ (katoKappaTwist_irred W₀.irred))
    (fun p hp hpS σ 𝔓 hσ τ hτ => katoEllQRep_unram E' hU p hp (hp' p hp hpS).1 σ 𝔓 hσ τ hτ)
    (katoKappaTwist_unram hS'2 fun p hp hpS σ 𝔓 hσ τ hτ =>
      W₀.rho_inertia hp (hp' p hp hpS).2 hσ hτ) ?_
  intro p hp hpS σ hσ
  have hpS0 := (hp' p hp hpS).1
  have h2N := (hp' p hp hpS).2
  have hp2 : p ≠ 2 := W₀.ne_two_of_not_dvd h2N
  have : Fact p.Prime := ⟨hp⟩
  have hgood := W₀.a_good Wz hWz p hp (not_dvd_disc_of_padicVal hWz (hΔ p hp hpS0))
  obtain ⟨𝔓, hσP⟩ := hσ
  rw [katoEllQRep_trace, show katoKappaTwist W₀.ρ σ =
    (((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) • W₀.ρ σ from rfl, LinearMap.map_smul, smul_eq_mul,
    katoKappa_frob hp hp2 hσP, PadicInt.coe_natCast, W₀.trace_rho p hp h2N σ ⟨𝔓, hσP⟩, hgood]
  subst hWz
  have hΔ' : ∀ q : ℕ, q.Prime → q ∉ S → padicValRat q (Wz.map (Int.castRingHom ℚ)).Δ = 0 := hΔ
  rw [hTr h2 hΔ' p hp hpS0 σ ⟨𝔓, hσP⟩, PadicInt.coe_intCast]

/-- **The node `KatoNewformRep E'`, constructed**: `KatoNewformRep₀ E'` with Deligne–Serre and the
curve-side inputs gives the comparison `e` and its equivariance; the other fields are `W₀`'s, with
`frob` derived from (14.10.3). -/
def KatoNewformRep.ofDS (W₀ : KatoNewformRep₀ E') (hDS : DeligneSerre32)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E') (hE : ZInQ.Contrib.K16KatoTwist.EllNoCMQbar E')
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0)
    (hTr : MilneEC2Prop83Tr Wz S) (h81 : MilneEC2Prop81C E' S) : KatoNewformRep E' where
  V := W₀.V
  acg := W₀.acg
  modQ := W₀.modQ
  modZ := W₀.modZ
  tower := W₀.tower
  fin := W₀.fin
  finrank_eq := W₀.finrank_eq
  ρ := W₀.ρ
  e := Classical.choose (katoNewformRep_exists_e W₀ hDS hS hE Wz hWz S h2 hΔ hTr h81)
  equivariant σ t := by
    have he := Classical.choose_spec (katoNewformRep_exists_e W₀ hDS hS hE Wz hWz S h2 hΔ hTr h81)
      σ (1 ⊗ₜ t)
    rw [katoEllQRep_tmul] at he
    rw [he, katoKappaTwist_apply, smul_smul, ← PadicInt.coe_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, PadicInt.coe_one, one_smul]
  N := W₀.N
  a := W₀.a
  frob := W₀.frob
  a_good := W₀.a_good

theorem KatoNewformRep.ofDS_ρ (W₀ : KatoNewformRep₀ E') (hDS : DeligneSerre32)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E') (hE : ZInQ.Contrib.K16KatoTwist.EllNoCMQbar E')
    (Wz : WeierstrassCurve ℤ) [(Wz.map (Int.castRingHom ℚ)).IsElliptic]
    (hWz : Wz.map (Int.castRingHom ℚ) = E') (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E'.Δ = 0)
    (hTr : MilneEC2Prop83Tr Wz S) (h81 : MilneEC2Prop81C E' S) :
    (KatoNewformRep.ofDS W₀ hDS hS hE Wz hWz S h2 hΔ hTr h81).ρ = W₀.ρ :=
  rfl

end Cons

end ZInQ.Contrib.K16KatoDS
