import ZInQKernel.Contrib.OneProof.Ms7E15.Descent

/-!
# The prime of `\bar ℤ` below a place of `ℚ̄`, and decomposition and inertia at the place

For a valuation subring `v` of `ℚ̄` above a rational prime `q`:

* `placeIdeal v`: the prime `𝔓 = \bar ℤ ∩ 𝔪_v` of `\bar ℤ`, lying over `q` (`placeIdeal_under`);
* `mem_iff_locMem`: `v` is the localization `\bar ℤ_𝔓`;
* `mem_decomp`, `mem_inertia`: an element `σ ∈ G_ℚ` acting trivially on `\bar ℤ` modulo `𝔓`
  stabilizes `v` and lies in the inertia group of `v`.
-/

open NumberField
open scoped Pointwise

namespace ZInQ.Contrib.OneProof.Ms7E16

open ZInQ.Contrib.ChebFD.C10 (Qbar GQ Zbar toZbar toZbar_coe)
open ZInQ.Contrib.ChebFD.HSyn (LocMem locMem_or_inv gZ gZ_coe)

section Place

variable (v : ValuationSubring Qbar)

theorem zbar_mem (z : Zbar) : (z : Qbar) ∈ v := GlueB3Unram.mem_of_isIntegral v z.2

/-- `\bar ℤ → v`. -/
noncomputable def toV : Zbar →+* v :=
  RingHom.codRestrict (algebraMap Zbar Qbar) v (zbar_mem v)

/-- The prime of `\bar ℤ` below `v`. -/
noncomputable def placeIdeal : Ideal Zbar := (IsLocalRing.maximalIdeal v).comap (toV v)

instance : (placeIdeal v).IsPrime := Ideal.comap_isPrime _ _

theorem mem_placeIdeal (z : Zbar) : z ∈ placeIdeal v ↔ (z : Qbar) ∈ v.nonunits :=
  Ideal.mem_comap.trans ValuationSubring.coe_mem_nonunits_iff.symm

theorem placeIdeal_under {q : ℕ} (hq : q.Prime) (hv : (q : Qbar) ∈ v.nonunits) :
    (placeIdeal v).under ℤ = Ideal.span {(q : ℤ)} := by
  have : Fact q.Prime := ⟨hq⟩
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime q
  symm
  apply hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
  rw [Ideal.span_le]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  change algebraMap ℤ Zbar q ∈ placeIdeal v
  rw [mem_placeIdeal]
  simpa using hv

theorem valuation_eq_one {s : Zbar} (hs : s ∉ placeIdeal v) : v.valuation (s : Qbar) = 1 := by
  rw [mem_placeIdeal, v.mem_nonunits_iff, not_lt] at hs
  exact le_antisymm ((v.valuation_le_one_iff _).2 (zbar_mem v s)) hs

theorem mem_iff_locMem {q : ℕ} (hq : q.Prime) (hv : (q : Qbar) ∈ v.nonunits) (x : Qbar) :
    x ∈ v ↔ LocMem (placeIdeal v) x := by
  constructor
  · intro hx
    rcases locMem_or_inv (placeIdeal v) q hq (placeIdeal_under v hq hv) x with h | ⟨a, s, hs, ha⟩
    · exact h
    by_cases hx0 : x = 0
    · exact ⟨0, 1, ZInQ.Contrib.ChebFD.HSyn.one_notMem _, by simp [hx0]⟩
    by_cases haP : a ∈ placeIdeal v
    · exfalso
      rw [mem_placeIdeal, v.mem_nonunits_iff, ← ha, map_mul, valuation_eq_one v hs,
        mul_one] at haP
      have h1 : v.valuation x * v.valuation x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      have h2 : v.valuation x ≤ 1 := (v.valuation_le_one_iff _).2 hx
      have h3 : v.valuation x * v.valuation x⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' h2) haP
      rw [h1] at h3
      exact lt_irrefl _ h3
    · refine ⟨s, a, haP, ?_⟩
      rw [← ha, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
  · rintro ⟨a, s, hs, ha⟩
    rw [← v.valuation_le_one_iff]
    have h : v.valuation x * v.valuation (s : Qbar) = v.valuation (a : Qbar) := by
      rw [← map_mul, ha]
    rw [valuation_eq_one v hs, mul_one] at h
    rw [h]
    exact (v.valuation_le_one_iff _).2 (zbar_mem v a)

variable {v}

theorem gZ_mem_iff {σ : GQ} (hσ : ∀ z : Zbar, gZ σ z - z ∈ placeIdeal v) (z : Zbar) :
    gZ σ z ∈ placeIdeal v ↔ z ∈ placeIdeal v := by
  constructor
  · intro h
    have := (placeIdeal v).sub_mem h (hσ z)
    rwa [sub_sub_cancel] at this
  · intro h
    have := (placeIdeal v).add_mem (hσ z) h
    rwa [sub_add_cancel] at this

theorem mem_decomp {q : ℕ} (hq : q.Prime) (hv : (q : Qbar) ∈ v.nonunits) {σ : GQ}
    (hσ : ∀ z : Zbar, gZ σ z - z ∈ placeIdeal v) : σ ∈ v.decompositionSubgroup ℚ := by
  have hmemP := gZ_mem_iff hσ
  refine MulAction.mem_stabilizer_iff.2 (SetLike.ext fun x => ?_)
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
    mem_iff_locMem v hq hv, mem_iff_locMem v hq hv]
  constructor
  · rintro ⟨a, s, hs, ha⟩
    refine ⟨gZ σ a, gZ σ s, fun h' => hs ((hmemP s).1 h'), ?_⟩
    have := congrArg σ ha
    rw [map_mul] at this
    simpa [AlgEquiv.aut_inv] using this
  · rintro ⟨a, s, hs, ha⟩
    have hts : gZ σ (gZ σ⁻¹ s) = s := by
      apply Subtype.ext
      simp [AlgEquiv.aut_inv]
    refine ⟨gZ σ⁻¹ a, gZ σ⁻¹ s, fun h' => hs (hts ▸ (hmemP _).2 h'), ?_⟩
    have := congrArg (fun y => (σ⁻¹ : GQ) y) ha
    simp only [map_mul] at this
    simpa using this

theorem mem_inertia {q : ℕ} (hq : q.Prime) (hv : (q : Qbar) ∈ v.nonunits) {σ : GQ}
    (hσ : ∀ z : Zbar, gZ σ z - z ∈ placeIdeal v) (hD : σ ∈ v.decompositionSubgroup ℚ) :
    (⟨σ, hD⟩ : v.decompositionSubgroup ℚ) ∈ v.inertiaSubgroup ℚ := by
  have hmemP := gZ_mem_iff hσ
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
  apply RingEquiv.ext
  intro r
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  change (⟨σ, hD⟩ : v.decompositionSubgroup ℚ) • IsLocalRing.residue v x = IsLocalRing.residue v x
  rw [← IsLocalRing.ResidueField.residue_smul]
  apply Ideal.Quotient.eq.2
  rw [ValuationSubring.valuation_lt_one_iff]
  obtain ⟨a, s, hs, ha⟩ := (mem_iff_locMem v hq hv (x : Qbar)).1 x.2
  have hσs : gZ σ s ∉ placeIdeal v := fun h => hs ((hmemP s).1 h)
  let n : Zbar := gZ σ a * s - a * gZ σ s
  have hn : n ∈ placeIdeal v := by
    have : n = (gZ σ a - a) * s - a * (gZ σ s - s) := by ring
    rw [this]
    exact (placeIdeal v).sub_mem ((placeIdeal v).mul_mem_right _ (hσ a))
      ((placeIdeal v).mul_mem_left _ (hσ s))
  have e1 : σ (x : Qbar) * σ (s : Qbar) = σ (a : Qbar) := by rw [← map_mul, ha]
  have hcoe : ((((⟨σ, hD⟩ : v.decompositionSubgroup ℚ) • x - x : v)) : Qbar) =
      σ (x : Qbar) - (x : Qbar) := rfl
  have e3 : (σ (x : Qbar) - (x : Qbar)) * (σ (s : Qbar) * (s : Qbar)) = (n : Qbar) := by
    simp only [n]
    push_cast
    simp only [gZ_coe]
    linear_combination (s : Qbar) * e1 - σ (s : Qbar) * ha
  rw [hcoe]
  have hval := congrArg v.valuation e3
  rw [map_mul, map_mul, valuation_eq_one v hs] at hval
  have h1 : v.valuation (σ (s : Qbar)) = 1 := by
    have := valuation_eq_one v hσs
    simpa using this
  rw [h1, mul_one, mul_one] at hval
  rw [hval, ← v.mem_nonunits_iff, ← mem_placeIdeal]
  exact hn

end Place

end ZInQ.Contrib.OneProof.Ms7E16
