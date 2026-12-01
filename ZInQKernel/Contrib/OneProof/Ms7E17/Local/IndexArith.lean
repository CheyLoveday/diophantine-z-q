import ZInQKernel.Contrib.OneProof.Ms7E17.Local.Prints

/-!
# The index `(R : 2^d R)` for the ring of integers `R` of a finite extension `F` of `ℚ_p`

Milne ADT Theorem I.2.8 evaluates `χ(G, M) = (R : mR)^{-1}`; for an `𝔽₂`-module `M` of dimension
`d`, `m = 2^d`. Here (`padicIntegers_index_two_pow`):

* `p = 2`: `R` is a free `ℤ₂`-module of rank `[F : ℚ₂]` (Mathlib's integral-closure theorems), so
  `R/2^d R ≅ (ℤ₂/2^d)^{[F:ℚ₂]}` and `(R : 2^d R) = 2^{d[F:ℚ₂]}`;
* `p` odd: `2` is a unit of `ℤ_p`, so `2^d R = R` and the index is `1`.

All declarations are proved statements or definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

section Index

/-- `ℤ_p/p^n ≅ ℤ/p^n`, so `#(ℤ_p/p^n) = p^n`. -/
theorem natCard_padicInt_quot_pow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) = p ^ n := by
  have hsurj : Function.Surjective (PadicInt.toZModPow (p := p) n) := fun k =>
    ⟨(k.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have e := (Ideal.quotEquivOfEq (PadicInt.ker_toZModPow (p := p) n).symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

/-- The `ℤ_p`-algebra structure on `F` through `ℚ_p`. -/
abbrev padicIntAlgebra (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] :
    Algebra ℤ_[p] F :=
  Algebra.compHom F (algebraMap ℤ_[p] ℚ_[p])

/-- For `p` odd, `(R : 2^d R) = 1`. -/
theorem padicIntegers_index_two_pow_of_ne (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra ℚ_[p] F] (hp : p ≠ 2) (d : ℕ) :
    Nat.card (padicIntegers p F ⧸ Ideal.span {((2 ^ d : ℕ) : padicIntegers p F)}) = 1 := by
  let _ := padicIntAlgebra p F
  have h2 : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    have := (PadicInt.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr
      ((Nat.coprime_primes (Fact.out) Nat.prime_two).mpr hp)
    exact_mod_cast this
  have h2d : ((2 ^ d : ℕ) : padicIntegers p F) =
      (algebraMap ℤ_[p] (padicIntegers p F) 2) ^ d := by
    rw [map_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hunit : IsUnit ((2 ^ d : ℕ) : padicIntegers p F) := by
    rw [h2d]
    exact (h2.map _).pow d
  rw [Ideal.span_singleton_eq_top.mpr hunit]
  exact Nat.card_unique

/-- For `p = 2`, `(R : 2^d R) = 2^{d[F:ℚ₂]}`. -/
theorem padicIntegers_index_two_pow_two (F : Type) [Field F] [Algebra ℚ_[2] F]
    [FiniteDimensional ℚ_[2] F] (d : ℕ) :
    Nat.card (padicIntegers 2 F ⧸ Ideal.span {((2 ^ d : ℕ) : padicIntegers 2 F)}) =
      2 ^ (d * Module.finrank ℚ_[2] F) := by
  let _ := padicIntAlgebra 2 F
  have : IsScalarTower ℤ_[2] ℚ_[2] F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hinj : Function.Injective (algebraMap ℤ_[2] F) :=
    (algebraMap ℚ_[2] F).injective.comp (IsFractionRing.injective ℤ_[2] ℚ_[2])
  have : Module.IsTorsionFree ℤ_[2] F := Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun h => hinj (by rw [h, map_zero])) id
  let C := padicIntegers 2 F
  have : Module.Free ℤ_[2] C := IsIntegralClosure.module_free ℤ_[2] ℚ_[2] F C
  have : Module.Finite ℤ_[2] C := IsIntegralClosure.finite ℤ_[2] ℚ_[2] F C
  have hrank : Module.finrank ℤ_[2] C = Module.finrank ℚ_[2] F :=
    IsIntegralClosure.rank ℤ_[2] ℚ_[2] F C
  let n := Module.finrank ℚ_[2] F
  let b : Module.Basis (Fin n) ℤ_[2] C := Module.finBasisOfFinrankEq ℤ_[2] C hrank
  let I : Ideal ℤ_[2] := Ideal.span {((2 : ℕ) : ℤ_[2]) ^ d}
  have h2d : ((2 ^ d : ℕ) : C) = algebraMap ℤ_[2] C (((2 : ℕ) : ℤ_[2]) ^ d) := by
    rw [map_pow, map_natCast, Nat.cast_pow]
  -- the coordinate map `C → (ℤ₂/2^d)^n`
  let φ : C →+ (Fin n → ℤ_[2] ⧸ I) :=
    { toFun := fun c i => Ideal.Quotient.mk I (b.equivFun c i)
      map_zero' := by ext i; simp
      map_add' := fun c c' => by ext i; simp }
  have hsurj : Function.Surjective φ := by
    intro y
    choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
    refine ⟨b.equivFun.symm x, ?_⟩
    funext i
    change Ideal.Quotient.mk I (b.equivFun (b.equivFun.symm x) i) = y i
    rw [LinearEquiv.apply_symm_apply]
    exact hx i
  have hker : φ.ker = (Ideal.span {((2 ^ d : ℕ) : C)}).toAddSubgroup := by
    ext c
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton']
    constructor
    · intro hc
      have hc' : ∀ i, ∃ a, a * ((2 : ℕ) : ℤ_[2]) ^ d = b.equivFun c i := fun i => by
        have : Ideal.Quotient.mk I (b.equivFun c i) = 0 := congrFun hc i
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at this
        exact this
      choose a ha using hc'
      refine ⟨b.equivFun.symm a, ?_⟩
      rw [h2d, mul_comm, ← Algebra.smul_def, ← LinearEquiv.map_smul]
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext i
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ha i]
    · rintro ⟨a, rfl⟩
      funext i
      change Ideal.Quotient.mk I (b.equivFun (a * ((2 ^ d : ℕ) : C)) i) = 0
      rw [h2d, mul_comm, ← Algebra.smul_def, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
  have e := (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  have hcard : Nat.card (C ⧸ Ideal.span {((2 ^ d : ℕ) : C)}) =
      Nat.card (Fin n → ℤ_[2] ⧸ I) := Nat.card_congr e.toEquiv
  rw [hcard, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    natCard_padicInt_quot_pow, ← pow_mul]

/-- **`(R : 2^d R) = 2^{d[F:ℚ₂]}` if `p = 2`, and `1` otherwise.** -/
theorem padicIntegers_index_two_pow (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] (d : ℕ) :
    Nat.card (padicIntegers p F ⧸ Ideal.span {((2 ^ d : ℕ) : padicIntegers p F)}) =
      if p = 2 then 2 ^ (d * Module.finrank ℚ_[p] F) else 1 := by
  split_ifs with hp
  · subst hp
    exact padicIntegers_index_two_pow_two F d
  · exact padicIntegers_index_two_pow_of_ne p F hp d

end Index

end ZInQ.Contrib.OneProof.Ms7E17
