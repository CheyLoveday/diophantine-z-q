import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosGenRank
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycRing

/-!
# Appendix E: the mod-two group ring of a cyclic `2`-group is a truncated power series ring

`cycTruncAlgEquiv n : MonoidAlgebra (ZMod 2) (CycGroup n) ≃ₐ[ZMod 2] truncRing (ZMod 2) (2 ^ n)`
(PROVED), with `[γ] ↦ 1 + t` for the generator `γ`; in characteristic two `(1 + t)^{2^n} = 1 + t^{2^n}`,
so the finite cyclotomic specializations of `𝔽₂[[t]]` are the quotients by `t^{2^n}`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] Nat.fact_prime_two

/-- The image of `t` in the truncated power series ring. -/
abbrev truncT (N : ℕ) : truncRing (ZMod 2) N := Ideal.Quotient.mk _ PowerSeries.X

theorem truncT_pow (N : ℕ) : truncT N ^ N = 0 := by
  change Ideal.Quotient.mk _ (PowerSeries.X ^ N) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem nontrivial_truncRing (N : ℕ) [NeZero N] : Nontrivial (truncRing (ZMod 2) N) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  intro h
  rw [Ideal.span_singleton_eq_top] at h
  have h0 := PowerSeries.isUnit_iff_constantCoeff.mp h
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (NeZero.ne N)] at h0
  exact not_isUnit_zero h0

theorem charP_truncRing (N : ℕ) [NeZero N] : CharP (truncRing (ZMod 2) N) 2 := by
  have := nontrivial_truncRing N
  have hinj : Function.Injective (algebraMap (ZMod 2) (truncRing (ZMod 2) N)) :=
    (algebraMap (ZMod 2) (truncRing (ZMod 2) N)).injective
  exact charP_of_injective_algebraMap hinj 2

/-- `(1 + t)^{2^n} = 1` in `𝔽₂[[t]]/t^{2^n}` (PROVED). -/
theorem one_add_truncT_pow (n : ℕ) : (1 + truncT (2 ^ n)) ^ (2 ^ n) = 1 := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  have := charP_truncRing (2 ^ n)
  rw [add_pow_char_pow, one_pow, truncT_pow, add_zero]

/-- The unit `1 + t`. -/
def oneAddTruncTUnit (n : ℕ) : (truncRing (ZMod 2) (2 ^ n))ˣ where
  val := 1 + truncT (2 ^ n)
  inv := (1 + truncT (2 ^ n)) ^ (2 ^ n - 1)
  val_inv := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_two_pow), one_add_truncT_pow]
  inv_val := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow), one_add_truncT_pow]

theorem oneAddTruncTUnit_pow (n : ℕ) : oneAddTruncTUnit n ^ (2 ^ n) = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact one_add_truncT_pow n

/-- `γ ↦ 1 + t` on the cyclic group `CycGroup n = ℤ/2^n` (written multiplicatively). -/
def cycToTruncUnits (n : ℕ) : CycGroup n →* (truncRing (ZMod 2) (2 ^ n))ˣ :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift (2 ^ n)
    ⟨zmultiplesHom (Additive ((truncRing (ZMod 2) (2 ^ n))ˣ))
      (Additive.ofMul (oneAddTruncTUnit n)), by
        change (2 ^ n : ℤ) • Additive.ofMul (oneAddTruncTUnit n) = 0
        rw [← ofMul_zpow]
        exact_mod_cast congrArg Additive.ofMul (oneAddTruncTUnit_pow n)⟩)

/-- The algebra map `𝔽₂[CycGroup n] → 𝔽₂[[t]]/t^{2^n}`, `[γ] ↦ 1 + t`. -/
def cycToTrunc (n : ℕ) : MonoidAlgebra (ZMod 2) (CycGroup n) →ₐ[ZMod 2] truncRing (ZMod 2) (2 ^ n) :=
  MonoidAlgebra.lift (ZMod 2) (truncRing (ZMod 2) (2 ^ n)) (CycGroup n)
    ((Units.coeHom _).comp (cycToTruncUnits n))

theorem cycToTrunc_generator (n : ℕ) :
    cycToTrunc n (MonoidAlgebra.of (ZMod 2) (CycGroup n) (cycGenerator n)) = 1 + truncT (2 ^ n) := by
  rw [cycToTrunc, MonoidAlgebra.lift_of]
  change ((cycToTruncUnits n (Multiplicative.ofAdd 1) : (truncRing (ZMod 2) (2 ^ n))ˣ) :
    truncRing (ZMod 2) (2 ^ n)) = _
  simp only [cycToTruncUnits, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd]
  rw [show (1 : ZMod (2 ^ n)) = ((1 : ℤ) : ZMod (2 ^ n)) from Int.cast_one.symm, ZMod.lift_coe]
  simp [oneAddTruncTUnit]

theorem cycToTrunc_surjective (n : ℕ) : Function.Surjective (cycToTrunc n) := by
  have ht : truncT (2 ^ n) ∈ (cycToTrunc n).range := by
    refine ⟨MonoidAlgebra.of (ZMod 2) (CycGroup n) (cycGenerator n) - 1, ?_⟩
    change cycToTrunc n (MonoidAlgebra.of (ZMod 2) (CycGroup n) (cycGenerator n) - 1) = _
    rw [map_sub, cycToTrunc_generator, map_one, add_sub_cancel_left]
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hP : ∀ p : Polynomial (ZMod 2),
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod 2)) ^ (2 ^ n)})
        (p : PowerSeries (ZMod 2)) ∈ (cycToTrunc n).range := fun p => by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.coe_C]
      refine ⟨algebraMap (ZMod 2) _ a, ?_⟩
      change cycToTrunc n (algebraMap (ZMod 2) _ a) = _
      rw [AlgHom.commutes]
      rfl
    | add p q hp hq =>
      rw [Polynomial.coe_add, map_add]
      exact Subalgebra.add_mem _ hp hq
    | monomial k a hk =>
      rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, map_mul, Polynomial.coe_X]
      exact Subalgebra.mul_mem _ hk ht
  have hf : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod 2)) ^ (2 ^ n)}) f =
      Ideal.Quotient.mk _ ((PowerSeries.trunc (2 ^ n) f : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) := by
    rw [Ideal.Quotient.eq]
    rw [Ideal.mem_span_singleton]
    exact PowerSeries.X_pow_dvd_iff.mpr fun m hm => by
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      simp [hm]
  obtain ⟨a, ha⟩ := hP (PowerSeries.trunc (2 ^ n) f)
  exact ⟨a, ha.trans hf.symm⟩

attribute [local instance] moduleFinite_truncRing

theorem finrank_cycGroupAlgebra (n : ℕ) :
    Module.finrank (ZMod 2) (MonoidAlgebra (ZMod 2) (CycGroup n)) = 2 ^ n := by
  have hc : Fintype.card (CycGroup n) = 2 ^ n := by
    change Fintype.card (Multiplicative (ZMod (2 ^ n))) = 2 ^ n
    rw [Fintype.card_multiplicative, ZMod.card]
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (CycGroup n) (ZMod 2)), hc]

theorem cycToTrunc_bijective (n : ℕ) : Function.Bijective (cycToTrunc n) := by
  have hs := cycToTrunc_surjective n
  have hfin : Module.finrank (ZMod 2) (MonoidAlgebra (ZMod 2) (CycGroup n)) =
      Module.finrank (ZMod 2) (truncRing (ZMod 2) (2 ^ n)) :=
    (finrank_cycGroupAlgebra n).trans (finrank_truncRing (k := ZMod 2) (2 ^ n)).symm
  have hinj : Function.Injective (cycToTrunc n).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hs
  exact ⟨hinj, hs⟩

/-- **`𝔽₂[ℤ/2^n] ≅ 𝔽₂[[t]]/t^{2^n}`** (PROVED), `[γ] ↦ 1 + t`. -/
noncomputable def cycTruncAlgEquiv (n : ℕ) :
    MonoidAlgebra (ZMod 2) (CycGroup n) ≃ₐ[ZMod 2] truncRing (ZMod 2) (2 ^ n) :=
  AlgEquiv.ofBijective (cycToTrunc n) (cycToTrunc_bijective n)

theorem cycTruncAlgEquiv_generator (n : ℕ) :
    cycTruncAlgEquiv n (MonoidAlgebra.of (ZMod 2) (CycGroup n) (cycGenerator n)) = 1 + truncT (2 ^ n) :=
  cycToTrunc_generator n

end ZInQ.Manuscript.RC.Even.AppE

end
