import ZInQKernel.Contrib.Chebotarev.FrobeniusDenseOfExists
import ZInQKernel.Contrib.Chebotarev.Exists
import ZInQKernel.HDecomp.LeafPush2.T

/-!
# Frobenius elements, complex conjugation and roots of unity in `Gal(ℚ̄/ℚ)`

For the absolute Galois group `GQ = Gal(ℚ̄/ℚ)` with the arithmetic Frobenius elements
`IsArithFrob τ v p` at valuation rings `v` of `ℚ̄` above `p` (`τ ∈ D_v` and `τ x ≡ x^p` modulo
the maximal ideal of `v`):

* `frobeniusDense'`: the tree's Chebotarev density theorem (proved from the Chebotarev
  existence theorem; standard axioms only).
* `eq_univ_of_closed_frob`: a closed subset of `GQ` containing every arithmetic Frobenius element
  at the primes outside a finite set is everything.
* `exists_frob_near`: every open set containing `g` contains an arithmetic Frobenius element at a
  prime outside a given finite set which agrees with `g` on a given finite extension.
* `mul_self_of_isComplexConj`, `apply_root_of_isComplexConj`: a complex conjugation is an
  involution inverting every root of unity.
* `dvd_succ_of_frob_inv`: an arithmetic Frobenius element at `p ∤ M` which inverts a primitive
  `M`-th root of unity has `M ∣ p + 1` (the classical computation `τ ζ = ζ^p`, done here at the
  valuation ring).

Everything here is proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E15

open PkgI4

/-- The tree's Chebotarev density theorem. -/
theorem frobeniusDense' : ZInQ.Contrib.ChebFD.HSyn.FrobeniusDense :=
  ZInQ.Contrib.ChebFD.HSyn.frobeniusDense_of_chebotarev ZInQ.Contrib.chebotarevExists

/-- Every open set containing `g` contains an arithmetic Frobenius element at a prime outside
`S` agreeing with `g` on the finite extension `E₂`. -/
theorem exists_frob_near (g : GQ) (O : Set GQ) (hO : IsOpen O) (hg : g ∈ O) (S : Finset ℕ)
    (E₂ : IntermediateField ℚ Qbar) [FiniteDimensional ℚ E₂] :
    ∃ p, p.Prime ∧ p ∉ S ∧ ∃ (v : ValuationSubring Qbar) (τ : GQ), LiesOver v p ∧
      IsArithFrob τ v p ∧ τ ∈ O ∧ ∀ x ∈ E₂, τ x = g x := by
  have hW : (fun x => g * x) ⁻¹' O ∈ nhds (1 : GQ) := by
    apply (hO.preimage (continuous_const.mul continuous_id)).mem_nhds
    simpa using hg
  obtain ⟨E₁, hE₁, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar _).1 hW
  have := hE₁
  let U : Subgroup GQ := E₁.fixingSubgroup ⊓ E₂.fixingSubgroup
  have hU : IsOpen (U : Set GQ) := by
    change IsOpen ((E₁.fixingSubgroup : Set GQ) ∩ (E₂.fixingSubgroup : Set GQ))
    exact E₁.fixingSubgroup_isOpen.inter E₂.fixingSubgroup_isOpen
  obtain ⟨p, hp, hpS, v, τ, hv, hτ, hτU⟩ := frobeniusDense' U hU g S
  have hU' : g⁻¹ * τ ∈ U := by
    have := U.inv_mem hτU
    rwa [mul_inv_rev, inv_inv] at this
  refine ⟨p, hp, hpS, v, τ, hv, hτ, ?_, ?_⟩
  · have h1 : g⁻¹ * τ ∈ (fun x => g * x) ⁻¹' O := hsub hU'.1
    simpa using h1
  · intro x hx
    have h2 : (g⁻¹ * τ) x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hU'.2 x hx
    have h3 := congrArg g h2
    rwa [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h3

/-- A closed subset of `GQ` containing every arithmetic Frobenius element at the primes outside
`S` is all of `GQ`. -/
theorem eq_univ_of_closed_frob (C : Set GQ) (hC : IsClosed C) (S : Finset ℕ)
    (hF : ∀ (p : ℕ) (v : ValuationSubring Qbar) (τ : GQ), p.Prime → p ∉ S → LiesOver v p →
      IsArithFrob τ v p → τ ∈ C) (g : GQ) : g ∈ C := by
  by_contra hg
  obtain ⟨p, hp, hpS, v, τ, hv, hτ, hτO, -⟩ :=
    exists_frob_near g Cᶜ hC.isOpen_compl hg S ⊥
  exact hτO (hF p v τ hp hpS hv hτ)

/-- A complex conjugation is an involution. -/
theorem mul_self_of_isComplexConj {c : GQ} (hc : IsComplexConj c) : c * c = 1 := by
  obtain ⟨ι, hι⟩ := hc
  apply AlgEquiv.ext
  intro x
  refine ι.injective ?_
  show ι (c (c x)) = ι ((1 : GQ) x)
  rw [hι, hι, Complex.conj_conj, AlgEquiv.one_apply]

/-- A complex conjugation inverts every root of unity. -/
theorem apply_root_of_isComplexConj {c : GQ} (hc : IsComplexConj c) {M : ℕ} (hM : M ≠ 0)
    {ζ : Qbar} (hζ : ζ ^ M = 1) : c ζ = ζ⁻¹ := by
  obtain ⟨ι, hι⟩ := hc
  refine ι.injective ?_
  show ι (c ζ) = ι ζ⁻¹
  have h1 : (ι ζ) ^ M = 1 := by rw [← map_pow, hζ, map_one]
  rw [hι, map_inv₀, Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h1 hM)]

/-- An arithmetic Frobenius element at `p ∤ M` inverting a primitive `M`-th root of unity has
`M ∣ p + 1`. -/
theorem dvd_succ_of_frob_inv {τ : GQ} {v : ValuationSubring Qbar} {p : ℕ} (hp : p.Prime)
    (hv : LiesOver v p) (hτ : IsArithFrob τ v p) {M : ℕ} (hM : 0 < M) (hpM : ¬ p ∣ M)
    {ζ : Qbar} (hζ : IsPrimitiveRoot ζ M) (hτζ : τ ζ = ζ⁻¹) : M ∣ p + 1 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hM.ne'
  -- `ζ` and `ζ⁻¹` lie in `v`
  have hpow : ∀ x ∈ v, ∀ n : ℕ, x ^ n ∈ v := fun x hx n => v.pow_mem hx n
  have hζinv : ζ⁻¹ = ζ ^ (M - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hζ0, ← pow_succ, Nat.sub_add_cancel hM, hζ.pow_eq_one]
  have hζv : ζ ∈ v := by
    rcases v.mem_or_inv_mem ζ with h | h
    · exact h
    · have : ζ = (ζ⁻¹) ^ (M - 1) := by
        rw [inv_pow, ← hζinv, inv_inv]
      rw [this]; exact hpow _ h _
  have h1 := hτ.2 ζ hζv
  rw [hτζ, v.mem_nonunits_iff] at h1
  set η := ζ ^ (p + 1) with hη
  have hηv : η ∈ v := hpow _ hζv _
  have h2 : v.valuation (1 - η) < 1 := by
    have e : 1 - η = ζ * (ζ⁻¹ - ζ ^ p) := by
      rw [hη, mul_sub, mul_inv_cancel₀ hζ0, pow_succ']
    rw [e, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((v.valuation_le_one_iff ζ).2 hζv)) h1
  by_contra hdvd
  have hη1 : η ≠ 1 := fun h => hdvd ((hζ.pow_eq_one_iff_dvd _).1 h)
  have hηM : η ^ M = 1 := by rw [hη, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  set d := orderOf η with hd
  have hdM : d ∣ M := orderOf_dvd_of_pow_eq_one hηM
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM hM
  have hd1 : 1 < d := by
    rcases Nat.lt_or_ge 1 d with h | h
    · exact h
    · exfalso
      have : d = 1 := le_antisymm h hdpos
      exact hη1 (orderOf_eq_one_iff.1 this)
  have hprim : IsPrimitiveRoot η d := IsPrimitiveRoot.orderOf η
  have hgeom := hprim.geom_sum_eq_zero hd1
  -- `d = ∑ (1 - η^i)` lies in the maximal ideal
  have hdsum : (d : Qbar) = ∑ i ∈ Finset.range d, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, hgeom, sub_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  have hdlt : v.valuation (d : Qbar) < 1 := by
    rw [hdsum]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i _
    rw [← mul_neg_geom_sum, Valuation.map_mul]
    have hs : v.valuation (∑ j ∈ Finset.range i, η ^ j) ≤ 1 := by
      apply Valuation.map_sum_le
      intro j _
      exact (v.valuation_le_one_iff _).2 (hpow _ hηv _)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h2
  have hplt : v.valuation (p : Qbar) < 1 := (v.mem_nonunits_iff).1 hv
  -- `gcd(p, d) = 1`
  have hcop : Nat.Coprime p d := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    exact fun h => hpM (h.trans hdM)
  have hb := Nat.gcd_eq_gcd_ab p d
  rw [hcop, Nat.cast_one] at hb
  have hint : ∀ z : ℤ, v.valuation (z : Qbar) ≤ 1 := fun z =>
    (v.valuation_le_one_iff _).2 (intCast_mem v.toSubring z)
  have hone : (1 : Qbar) = (p : Qbar) * (p.gcdA d : Qbar) + (d : Qbar) * (p.gcdB d : Qbar) := by
    have := congrArg (fun z : ℤ => (z : Qbar)) hb
    push_cast at this
    exact this
  have hlt : v.valuation (1 : Qbar) < 1 := by
    rw [hone]
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    apply max_lt
    · rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hplt
    · rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hdlt
  rw [Valuation.map_one] at hlt
  exact lt_irrefl _ hlt

end ZInQ.Contrib.OneProof.Ms7E15
