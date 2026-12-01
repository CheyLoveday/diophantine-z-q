import ZInQKernel.Contrib.OneProof.Ms7E16.CycInertiaSurj

/-!
# Satisfiability: concrete instances of `CycInertiaSurj`

* `exists_place`: every rational prime has a place of `ℚ̄` above it, so the hypotheses of
  `CycInertiaSurj` are met.
* `N = 33`, `q = 3`, `u = 23` (`23 ≡ 1 mod 11`, `23 ≡ 2 mod 3`): an inertia element above `3`
  acting by `ζ ↦ ζ^23` on the `33`-rd roots of unity; it is not the identity.
* `N = 22`, `q = 11`, `u = 3`: an inertia element above `11` acting by `ζ ↦ ζ^3`; not the identity.
* `N = 22`, `q = 2`: the whole statement at this level.
-/

open NumberField

namespace ZInQ.Contrib.OneProof.Ms7E16

open ZInQ.Contrib.ChebFD.C10 (Qbar GQ Zbar)

/-- Every rational prime has a place of `ℚ̄` above it. -/
theorem exists_place {q : ℕ} (hq : q.Prime) :
    ∃ v : ValuationSubring Qbar, (q : Qbar) ∈ v.nonunits := by
  have : Fact q.Prime := ⟨hq⟩
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime q
  obtain ⟨P, -, hP, hPq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := Zbar)
    (Ideal.span {(q : ℤ)}) (⊥ : Ideal Zbar) (by
      intro x hx
      have : algebraMap ℤ Zbar x = 0 := hx
      have hx0 : x = 0 := (FaithfulSMul.algebraMap_injective ℤ Zbar) (by rw [this, map_zero])
      rw [hx0]
      exact Ideal.zero_mem _)
  have hPp : P.under ℤ = Ideal.span {(q : ℤ)} := hPq
  have hpP := ZInQ.Contrib.ChebFD.HSyn.natCast_mem P q hPp
  refine ⟨ZInQ.Contrib.ChebFD.HSyn.zbarLoc P q hq hPp, ?_⟩
  rw [ValuationSubring.mem_nonunits_iff_or]
  right
  rintro ⟨a, s, hs, ha⟩
  apply hs
  have : s = (q : Zbar) * a := by
    apply Subtype.ext
    push_cast
    rw [← ha, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hq.ne_zero), one_mul]
  rw [this]
  exact P.mul_mem_right _ hpP

/-- **Instance `N = 33`, `q = 3`, `u = 23`** (PROVED): there is a place `v` above `3`, and an
element of its inertia group acting on the `33`-rd roots of unity by `ζ ↦ ζ^23`; it is not the
identity. -/
theorem cycInertia_thirtyThree_three :
    ∃ v : ValuationSubring Qbar, PkgI4.LiesOver v 3 ∧
      ∃ σ ∈ v.inertiaSubgroup ℚ,
        ZInQ.Manuscript.RC.AddressGenuine.cycChar 33 ((σ : v.decompositionSubgroup ℚ) : GQ) =
          ZMod.unitOfCoprime 23 (by norm_num) ∧ σ ≠ 1 := by
  obtain ⟨v, hv⟩ := exists_place Nat.prime_three
  obtain ⟨σ, hσ, hc⟩ := cycInertiaSurj 33 3 Nat.prime_three (by norm_num) (by norm_num) v hv
    (ZMod.unitOfCoprime 23 (by norm_num)) (by decide)
  refine ⟨v, hv, σ, hσ, hc, ?_⟩
  rintro rfl
  rw [OneMemClass.coe_one, map_one] at hc
  revert hc
  decide

/-- **Instance `N = 22`, `q = 11`, `u = 3`** (PROVED). -/
theorem cycInertia_twentyTwo_eleven :
    ∃ v : ValuationSubring Qbar, PkgI4.LiesOver v 11 ∧
      ∃ σ ∈ v.inertiaSubgroup ℚ,
        ZInQ.Manuscript.RC.AddressGenuine.cycChar 22 ((σ : v.decompositionSubgroup ℚ) : GQ) =
          ZMod.unitOfCoprime 3 (by norm_num) ∧ σ ≠ 1 := by
  have h11 : Nat.Prime 11 := by norm_num
  obtain ⟨v, hv⟩ := exists_place h11
  obtain ⟨σ, hσ, hc⟩ := cycInertiaSurj 22 11 h11 (by norm_num) (by norm_num) v hv
    (ZMod.unitOfCoprime 3 (by norm_num)) (by decide)
  refine ⟨v, hv, σ, hσ, hc, ?_⟩
  rintro rfl
  rw [OneMemClass.coe_one, map_one] at hc
  revert hc
  decide

/-- **Instance `N = 22`, `q = 2`** (PROVED): the whole statement at this level, for every place
above `2` (there is one). -/
theorem cycInertia_twentyTwo_two :
    (∃ v : ValuationSubring Qbar, PkgI4.LiesOver v 2) ∧
      ∀ v : ValuationSubring Qbar, PkgI4.LiesOver v 2 → ∀ u : (ZMod 22)ˣ,
        ((u : ZMod 22).cast : ZMod (22 / 2)) = 1 →
          ∃ σ ∈ v.inertiaSubgroup ℚ,
            ZInQ.Manuscript.RC.AddressGenuine.cycChar 22 ((σ : v.decompositionSubgroup ℚ) : GQ) =
              u :=
  ⟨exists_place Nat.prime_two, fun v hv u hu =>
    cycInertiaSurj 22 2 Nat.prime_two (by norm_num) (by norm_num) v hv u hu⟩

end ZInQ.Contrib.OneProof.Ms7E16
