import Mathlib

/-!
# Transport of finite places and of their completions along an isomorphism of number fields

For a ring isomorphism `σ : K₁ ≃+* K₂` of number fields:
* `trPlace σ : HeightOneSpectrum (𝓞 K₁) ≃ HeightOneSpectrum (𝓞 K₂)`, `v ↦ σ(v)`;
* sets of primes cut out by an integer, `{v | n ∈ v}`, correspond (`trPlacesRel_int`);
* the valuations correspond, `v_{σ(v)}(σ x) = v_v(x)` (`trValuation`);
* the completions are isomorphic, `K₁,v ≃+* K₂,w` for `w = σ(v)`, compatibly with `σ`
  (`trCompl`, `trCompl_algebraMap`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain

/-! ### Valued fields -/

/-- Comparison of the canonical valuation of a valuative relation with a compatible one. -/
theorem trValLt {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ] [ValuativeRel R]
    (v : Valuation R Γ) [v.Compatible] (x y : R) :
    ValuativeRel.valuation R x < ValuativeRel.valuation R y ↔ v x < v y := by
  rw [← not_le, ← not_le, ← (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation R) y x),
    ← (Valuation.Compatible.vle_iff_le (v := v) y x)]

/-- A ring isomorphism of fields carrying one valuation to another is continuous for the
valuation topologies. -/
theorem trWithVal_continuous {R S : Type*} [Field R] [Field S] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) (w : Valuation S Γ) (f : R ≃+* S)
    (hf : ∀ x, w (f x) = v x) : Continuous (WithVal.congr v w f) := by
  refine continuous_of_continuousAt_zero (WithVal.congr v w f) ?_
  rw [ContinuousAt, map_zero]
  refine ((IsValuativeTopology.hasBasis_nhds_zero' (WithVal w)).tendsto_right_iff).mpr
    fun γ hγ => ?_
  obtain ⟨c, rfl⟩ := ValuativeRel.valuation_surjective γ
  have hc : WithVal.valuation v (WithVal.toVal v (f.symm c.ofVal)) ≠ 0 := by
    rw [WithVal.valuation_toVal, ← hf, RingEquiv.apply_symm_apply]
    intro h0
    apply hγ
    have h1 : WithVal.valuation w c = 0 := by
      rw [← WithVal.toVal_ofVal w c, WithVal.valuation_toVal]
      exact h0
    rw [(WithVal.valuation w).zero_iff] at h1
    rw [h1, map_zero]
  filter_upwards [IsValuativeTopology.eventually_lt_nhds_zero (WithVal.valuation v) hc] with x hx
  change ValuativeRel.valuation (WithVal w) (WithVal.congr v w f x) <
    ValuativeRel.valuation (WithVal w) c
  rw [trValLt (WithVal.valuation w), WithVal.congr_apply, WithVal.valuation_toVal,
    ← WithVal.toVal_ofVal w c, WithVal.valuation_toVal, hf]
  have e1 : WithVal.valuation v (WithVal.toVal v (f.symm c.ofVal)) = w c.ofVal := by
    rw [WithVal.valuation_toVal, ← hf, RingEquiv.apply_symm_apply]
  rw [e1, ← WithVal.toVal_ofVal v x, WithVal.valuation_toVal] at hx
  simpa only [WithVal.ofVal_toVal] using hx

/-! ### Places -/

variable {K₁ K₂ : Type} [Field K₁] [Field K₂] (σ : K₁ ≃+* K₂)

/-- `S₂` is the image of `S₁` under `σ`, read on primes. -/
def TrPlacesRel (S₁ : Set (HeightOneSpectrum (𝓞 K₁))) (S₂ : Set (HeightOneSpectrum (𝓞 K₂))) :
    Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 K₁)) (w : HeightOneSpectrum (𝓞 K₂)),
    w.asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv σ : 𝓞 K₁ →+* 𝓞 K₂) →
      (v ∈ S₁ ↔ w ∈ S₂)

variable {σ} in
/-- The relation for `σ⁻¹`. -/
theorem TrPlacesRel.symm {S₁ : Set (HeightOneSpectrum (𝓞 K₁))}
    {S₂ : Set (HeightOneSpectrum (𝓞 K₂))} (hS : TrPlacesRel σ S₁ S₂) :
    TrPlacesRel σ.symm S₂ S₁ := fun w v h => by
  have hid : (RingOfIntegers.mapRingEquiv σ : 𝓞 K₁ →+* 𝓞 K₂).comp
      (RingOfIntegers.mapRingEquiv σ.symm : 𝓞 K₂ →+* 𝓞 K₁) = RingHom.id _ := by
    ext a
    simp [RingOfIntegers.mapRingEquiv_apply]
  have hv : w.asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv σ : 𝓞 K₁ →+* 𝓞 K₂) := by
    rw [h, Ideal.map_map, hid, Ideal.map_id]
  exact (hS v w hv).symm

/-- **The place `σ(v)`** of `K₂` attached to a finite place `v` of `K₁`. -/
def trPlace : HeightOneSpectrum (𝓞 K₁) ≃ HeightOneSpectrum (𝓞 K₂) :=
  HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ)

theorem trPlace_asIdeal (v : HeightOneSpectrum (𝓞 K₁)) :
    (trPlace σ v).asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv σ : 𝓞 K₁ →+* 𝓞 K₂) := by
  rw [Ideal.map_comap_of_equiv]
  rfl

theorem trPlace_mem_iff (v : HeightOneSpectrum (𝓞 K₁)) (a : 𝓞 K₁) :
    RingOfIntegers.mapRingEquiv σ a ∈ (trPlace σ v).asIdeal ↔ a ∈ v.asIdeal := by
  rw [trPlace_asIdeal, Ideal.map_comap_of_equiv, Ideal.mem_comap, RingEquiv.symm_apply_apply]

theorem trPlace_eq_of_asIdeal {v : HeightOneSpectrum (𝓞 K₁)} {w : HeightOneSpectrum (𝓞 K₂)}
    (h : w.asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv σ : 𝓞 K₁ →+* 𝓞 K₂)) :
    w = trPlace σ v :=
  HeightOneSpectrum.ext (h.trans (trPlace_asIdeal σ v).symm)

/-- **The primes containing an integer `n` correspond under `σ`.** -/
theorem trPlacesRel_int (n : ℤ) :
    TrPlacesRel σ {v : HeightOneSpectrum (𝓞 K₁) | (n : 𝓞 K₁) ∈ v.asIdeal}
      {w : HeightOneSpectrum (𝓞 K₂) | (n : 𝓞 K₂) ∈ w.asIdeal} := by
  intro v w h
  rw [trPlace_eq_of_asIdeal σ h]
  change (n : 𝓞 K₁) ∈ v.asIdeal ↔ (n : 𝓞 K₂) ∈ (trPlace σ v).asIdeal
  rw [← map_intCast (RingOfIntegers.mapRingEquiv σ) n, trPlace_mem_iff]

/-! ### Valuations -/

variable [NumberField K₁] [NumberField K₂]

omit [NumberField K₁] [NumberField K₂] in
/-- Two elements of `ℤₘ₀` in `(0, 1]` with the same position against all `exp (-n)` agree. -/
theorem trZm0_eq {x y : WithZero (Multiplicative ℤ)} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≤ 1)
    (hy1 : y ≤ 1) (h : ∀ n : ℕ, x ≤ WithZero.exp (-(n : ℤ)) ↔ y ≤ WithZero.exp (-(n : ℤ))) :
    x = y := by
  rw [← WithZero.exp_log hx0, ← WithZero.exp_log hy0] at h ⊢
  rw [← WithZero.exp_log hx0, ← WithZero.exp_zero, WithZero.exp_le_exp] at hx1
  rw [← WithZero.exp_log hy0, ← WithZero.exp_zero, WithZero.exp_le_exp] at hy1
  have h1 := (h (-x.log).toNat).mp (by
    rw [WithZero.exp_le_exp, Int.toNat_of_nonneg (by omega), neg_neg])
  have h2 := (h (-y.log).toNat).mpr (by
    rw [WithZero.exp_le_exp, Int.toNat_of_nonneg (by omega), neg_neg])
  rw [WithZero.exp_le_exp, Int.toNat_of_nonneg (by omega), neg_neg] at h1 h2
  rw [le_antisymm h2 h1]

/-- **The integral valuations correspond**: `v_{σ(v)}(σ a) = v_v(a)` on `𝒪_{K₁}`. -/
theorem trIntValuation (v : HeightOneSpectrum (𝓞 K₁)) (a : 𝓞 K₁) :
    (trPlace σ v).intValuation (RingOfIntegers.mapRingEquiv σ a) = v.intValuation a := by
  by_cases ha : a = 0
  · subst ha
    simp
  have hb : RingOfIntegers.mapRingEquiv σ a ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (RingOfIntegers.mapRingEquiv σ).injective]
  refine trZm0_eq ((trPlace σ v).intValuation_ne_zero _ hb) (v.intValuation_ne_zero _ ha)
    ((trPlace σ v).intValuation_le_one _) (v.intValuation_le_one _) fun n => ?_
  rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    trPlace_asIdeal, ← Ideal.map_pow, Ideal.map_comap_of_equiv, Ideal.mem_comap,
    RingEquiv.symm_apply_apply]

/-- **The valuations correspond**: `v_{σ(v)}(σ x) = v_v(x)` on `K₁`. -/
theorem trValuation (v : HeightOneSpectrum (𝓞 K₁)) (x : K₁) :
    (trPlace σ v).valuation K₂ (σ x) = v.valuation K₁ x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 K₁) x
  have e : ∀ c : 𝓞 K₁, σ (algebraMap (𝓞 K₁) K₁ c) =
      algebraMap (𝓞 K₂) K₂ (RingOfIntegers.mapRingEquiv σ c) := fun c =>
    (RingOfIntegers.mapRingEquiv_apply σ c).symm
  rw [map_div₀, map_div₀, map_div₀, e, e, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, trIntValuation, trIntValuation]

variable {v : HeightOneSpectrum (𝓞 K₁)} {w : HeightOneSpectrum (𝓞 K₂)} (hw : trPlace σ v = w)

include hw in
/-- The valuations correspond at a place `w = σ(v)`. -/
theorem trValuation' (x : K₁) : w.valuation K₂ (σ x) = v.valuation K₁ x := by
  subst hw
  exact trValuation σ v x

/-! ### Completions -/

/-- **The completions `K₁,v ≃+* K₂,w`** for `w = σ(v)`: the completion of the
valuation-preserving isomorphism `σ`. -/
def trCompl : v.adicCompletion K₁ ≃+* w.adicCompletion K₂ :=
  (HeightOneSpectrum.adicCompletion.equiv K₁ v).trans
    ((UniformSpace.Completion.mapRingEquiv
      (WithVal.congr (v.valuation K₁) (w.valuation K₂) σ)
      (trWithVal_continuous _ _ σ (trValuation' σ hw))
      (by
        rw [WithVal.congr_symm]
        exact trWithVal_continuous _ _ σ.symm fun y => by
          rw [← trValuation' σ hw, RingEquiv.apply_symm_apply])).trans
      (HeightOneSpectrum.adicCompletion.equiv K₂ w).symm)

/-- `trCompl` extends `σ`. -/
theorem trCompl_algebraMap (x : K₁) :
    trCompl σ hw (algebraMap K₁ (v.adicCompletion K₁) x) =
      algebraMap K₂ (w.adicCompletion K₂) (σ x) := by
  have hu := uniformContinuous_addMonoidHom_of_continuous
    (trWithVal_continuous _ _ σ (trValuation' σ hw))
  rw [HeightOneSpectrum.algebraMap_adicCompletion, HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  change (HeightOneSpectrum.adicCompletion.equiv K₂ w).symm
      (UniformSpace.Completion.map
        (WithVal.congr (v.valuation K₁) (w.valuation K₂) σ)
        ((HeightOneSpectrum.adicCompletion.equiv K₁ v)
          (HeightOneSpectrum.adicCompletion.ofCompletion
            (WithVal.toVal (v.valuation K₁) x : (v.valuation K₁).Completion)))) = _
  rw [HeightOneSpectrum.adicCompletion.equiv_apply,
    HeightOneSpectrum.adicCompletion.coe_toCompletion, UniformSpace.Completion.map_coe hu,
    WithVal.congr_apply, WithVal.ofVal_toVal]
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
