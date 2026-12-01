import ZInQKernel.Contrib.OneProof.AppEK1.RetainedConstituent
import ZInQKernel.Contrib.OneProof.RC.Uniform.LambdaHalf

/-!
# `Λ = ℤ₂[[t]]` acting on the finite group rings of the real cyclotomic tower

The repository's `Λ` is `ZInQ.Manuscript.RC.Uniform.Lambda = ℤ_[2]⟦t⟧` (the ring used by the
Selmer-complex code, with `LambdaHalf = Λ[1/2]` and `lambdaHalfToFrac`). The manuscript writes
`Λ = ℤ₂[[Γ]] = ℤ₂[[t]]`, `Γ` the real cyclotomic Galois group (tex 6838–6840). This file fixes the
identification at every finite level:

* `Γ_n = (ℤ/2^n)ˣ/{±1}` (`GammaLevel n`), and `gammaGen n ∈ Γ_n`, the class of `5`; the classes are
  compatible along `Γ_{n+1} → Γ_n` (`gammaRed_gammaGen`), so they define one element `γ₀ ∈ Γ`;
* `t ↦ [γ₀] - 1` gives ring maps `lamLevel k i : Λ → (ℤ/2^i)[Γ_{k+2}]` (`t` maps to a nilpotent
  element, `genU_nilpotent`, so the power series is a finite sum at each level, `nilEval`);
* these maps are compatible with the precision reduction and with `Γ_{n+1} → Γ_n`
  (`precRed_lamLevel`, `levRed_lamLevel`), hence give `lamCGR : Λ → ℤ₂[[Γ]]`, where
  `ℤ₂[[Γ]] = CGR` is the ring of compatible families in `∏_{n,i} (ℤ/2^i)[Γ_n]`.

That `lamCGR` is bijective (the identification `ℤ₂[[t]] ≅ ℤ₂[[Γ]]`) is not proved here.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open ZInQ.Manuscript.RC.Uniform (Lambda)

/-! ### Evaluation of a power series at a nilpotent element -/

section NilEval

variable {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S']

theorem eval₂_trunc_of_pow_eq_zero (φ : R →+* S) {u : S} {J : ℕ} (hJ : u ^ J = 0)
    (p : Polynomial R) :
    (PowerSeries.trunc J (p : PowerSeries R)).eval₂ φ u = p.eval₂ φ u := by
  rw [PowerSeries.eval₂_trunc_eq_sum_range, Polynomial.eval₂_eq_sum_range]
  simp_rw [Polynomial.coeff_coe]
  have h1 : ∑ i ∈ Finset.range J, φ (p.coeff i) * u ^ i =
      ∑ i ∈ Finset.range (max J (p.natDegree + 1)), φ (p.coeff i) * u ^ i :=
    Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => by
      rw [Finset.mem_range, not_lt] at hi
      rw [pow_eq_zero_of_le hi hJ, mul_zero]
  have h2 : ∑ i ∈ Finset.range (p.natDegree + 1), φ (p.coeff i) * u ^ i =
      ∑ i ∈ Finset.range (max J (p.natDegree + 1)), φ (p.coeff i) * u ^ i :=
    Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => by
      rw [Finset.mem_range, not_lt] at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  rw [h1, h2]

/-- Evaluation `R⟦t⟧ → S`, `t ↦ u`, along `φ : R → S`, for a nilpotent `u`: the power series is
truncated below a nilpotency exponent of `u` (any one gives the same value, `nilEval_eq`). -/
def nilEval (φ : R →+* S) (u : S) (hu : IsNilpotent u) : PowerSeries R →+* S where
  toFun f := (PowerSeries.trunc hu.choose f).eval₂ φ u
  map_one' := by
    show (PowerSeries.trunc hu.choose 1).eval₂ φ u = 1
    rw [show (1 : PowerSeries R) = ((1 : Polynomial R) : PowerSeries R) from Polynomial.coe_one.symm,
      eval₂_trunc_of_pow_eq_zero φ hu.choose_spec, Polynomial.eval₂_one]
  map_mul' f g := by
    show (PowerSeries.trunc hu.choose (f * g)).eval₂ φ u =
      (PowerSeries.trunc hu.choose f).eval₂ φ u * (PowerSeries.trunc hu.choose g).eval₂ φ u
    rw [← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul,
      eval₂_trunc_of_pow_eq_zero φ hu.choose_spec, Polynomial.eval₂_mul]
  map_zero' := by simp
  map_add' f g := by
    show (PowerSeries.trunc hu.choose (f + g)).eval₂ φ u =
      (PowerSeries.trunc hu.choose f).eval₂ φ u + (PowerSeries.trunc hu.choose g).eval₂ φ u
    rw [map_add, Polynomial.eval₂_add]

theorem nilEval_eq (φ : R →+* S) (u : S) (hu : IsNilpotent u) {J : ℕ} (hJ : u ^ J = 0)
    (f : PowerSeries R) : nilEval φ u hu f = (PowerSeries.trunc J f).eval₂ φ u := by
  change (PowerSeries.trunc hu.choose f).eval₂ φ u = _
  rw [← PowerSeries.trunc_trunc_of_le f (le_max_left hu.choose J),
    eval₂_trunc_of_pow_eq_zero φ hu.choose_spec,
    ← PowerSeries.trunc_trunc_of_le f (le_max_right hu.choose J), eval₂_trunc_of_pow_eq_zero φ hJ]

theorem nilEval_congr {φ φ' : R →+* S} {u u' : S} (hφ : φ = φ') (hu : u = u') (h : IsNilpotent u)
    (h' : IsNilpotent u') (f : PowerSeries R) : nilEval φ u h f = nilEval φ' u' h' f := by
  subst hφ hu
  rfl

theorem nilEval_comp (φ : R →+* S) (u : S) (hu : IsNilpotent u) (h : S →+* S')
    (f : PowerSeries R) : h (nilEval φ u hu f) = nilEval (h.comp φ) (h u) (hu.map h) f := by
  rw [nilEval_eq (h.comp φ) (h u) (hu.map h) (J := hu.choose)
    (by rw [← map_pow, hu.choose_spec, map_zero])]
  change h ((PowerSeries.trunc hu.choose f).eval₂ φ u) = _
  rw [Polynomial.hom_eval₂]

theorem nilEval_X (φ : R →+* S) (u : S) (hu : IsNilpotent u) :
    nilEval φ u hu PowerSeries.X = u := by
  rw [nilEval_eq φ u hu (J := hu.choose + 2) (by rw [pow_add, hu.choose_spec, zero_mul]),
    PowerSeries.trunc_X, Polynomial.eval₂_X]

theorem nilEval_C (φ : R →+* S) (u : S) (hu : IsNilpotent u) (r : R) :
    nilEval φ u hu (PowerSeries.C r) = φ r := by
  rw [nilEval_eq φ u hu (J := hu.choose + 1) (by rw [pow_add, hu.choose_spec, zero_mul]),
    PowerSeries.trunc_C, Polynomial.eval₂_C]

/-- If `x^{2^m} = 1` and `2^i = 0` then `(x - 1)^{2^m i} = 0`. -/
theorem sub_one_pow_eq_zero {x : S} {m i : ℕ} (hx : x ^ 2 ^ m = 1) (h2 : (2 : S) ^ i = 0) :
    (x - 1) ^ (2 ^ m * i) = 0 := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq Nat.prime_two (x - 1) 1 m
  rw [sub_add_cancel, hx, one_pow] at hr
  push_cast at hr
  have h : (x - 1) ^ 2 ^ m = 2 * (-((x - 1) * r)) := by linear_combination (-1 : S) * hr
  rw [pow_mul, h, mul_pow, h2, zero_mul]

end NilEval

/-! ### The generator `γ₀` and the finite levels -/

theorem coprime_five_two_pow (n : ℕ) : Nat.Coprime 5 (2 ^ n) :=
  Nat.Coprime.pow_right n (by norm_num)

/-- The class of `5` in `Γ_n = (ℤ/2^n)ˣ/{±1}`. -/
def gammaGen (n : ℕ) : GammaLevel n := gammaProj n (ZMod.unitOfCoprime 5 (coprime_five_two_pow n))

theorem gammaRed_gammaGen (n : ℕ) : gammaRed n (gammaGen (n + 1)) = gammaGen n := by
  rw [gammaGen, gammaRed_gammaProj, gammaGen]
  congr 1
  apply Units.ext
  rw [unitsRed, Units.coe_map, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
  exact map_natCast (ZMod.castHom _ _) 5

theorem gammaGen_pow (k : ℕ) : gammaGen (k + 2) ^ 2 ^ (k + 1) = 1 := by
  have ht : (2 ^ (k + 2)).totient = 2 ^ (k + 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp [show k + 2 - 1 = k + 1 by omega]
  have h := ZMod.pow_totient (ZMod.unitOfCoprime 5 (coprime_five_two_pow (k + 2)))
  rw [ht] at h
  rw [gammaGen, ← map_pow, h, map_one]

/-- The finite group ring `(ℤ/2^i)[Γ_n]`, `n = k + 2`. -/
abbrev GRing (k i : ℕ) : Type := MonoidAlgebra (ZMod (2 ^ i)) (GammaLevel (k + 2))

/-- The image `[γ₀] - 1` of `t`. -/
def genU (k i : ℕ) : GRing k i := MonoidAlgebra.single (gammaGen (k + 2)) 1 - 1

theorem two_pow_GRing (k i : ℕ) : (2 : GRing k i) ^ i = 0 := by
  have : ((2 ^ i : ℕ) : GRing k i) = 0 := by
    rw [MonoidAlgebra.natCast_def, ZMod.natCast_self, MonoidAlgebra.single_zero]
  exact_mod_cast this

theorem genU_nilpotent (k i : ℕ) : IsNilpotent (genU k i) :=
  ⟨2 ^ (k + 1) * i, sub_one_pow_eq_zero (by
    rw [MonoidAlgebra.single_pow, one_pow, gammaGen_pow, ← MonoidAlgebra.one_def]) (two_pow_GRing k i)⟩

/-- Coefficients `ℤ₂ → (ℤ/2^i)[Γ_n]`. -/
abbrev coefLevel (k i : ℕ) : ℤ_[2] →+* GRing k i :=
  (algebraMap (ZMod (2 ^ i)) (GRing k i)).comp (PadicInt.toZModPow i)

/-- **`Λ → (ℤ/2^i)[Γ_n]`**, `t ↦ [γ₀] - 1`, `n = k + 2`. -/
def lamLevel (k i : ℕ) : Lambda →+* GRing k i :=
  nilEval (coefLevel k i) (genU k i) (genU_nilpotent k i)

theorem lamLevel_X (k i : ℕ) : lamLevel k i PowerSeries.X = genU k i :=
  nilEval_X _ _ _

theorem lamLevel_C (k i : ℕ) (a : ℤ_[2]) :
    lamLevel k i (PowerSeries.C a) = MonoidAlgebra.single 1 (PadicInt.toZModPow i a) := by
  rw [lamLevel, nilEval_C]
  rfl

/-! ### Transition maps of the finite group rings -/

/-- Precision reduction `(ℤ/2^{i+1})[Γ_n] → (ℤ/2^i)[Γ_n]`. -/
def precRed (k i : ℕ) : GRing k (i + 1) →+* GRing k i :=
  MonoidAlgebra.liftNCRingHom
    ((algebraMap (ZMod (2 ^ i)) (GRing k i)).comp
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ i)) (ZMod (2 ^ i))))
    (MonoidAlgebra.of (ZMod (2 ^ i)) (GammaLevel (k + 2))) fun _ _ => Commute.all _ _

theorem precRed_single (k i : ℕ) (g : GammaLevel (k + 2)) (a : ZMod (2 ^ (i + 1))) :
    precRed k i (MonoidAlgebra.single g a) =
      MonoidAlgebra.single g (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ i)) (ZMod (2 ^ i)) a) := by
  rw [precRed, MonoidAlgebra.liftNCRingHom_single, MonoidAlgebra.single_eq_algebraMap_mul_of]
  rfl

/-- Level reduction `(ℤ/2^i)[Γ_{n+1}] → (ℤ/2^i)[Γ_n]`. -/
def levRed (k i : ℕ) : GRing (k + 1) i →+* GRing k i :=
  MonoidAlgebra.mapDomainRingHom _ (gammaRed (k + 2))

theorem levRed_single (k i : ℕ) (g : GammaLevel (k + 1 + 2)) (a : ZMod (2 ^ i)) :
    levRed k i (MonoidAlgebra.single g a) = MonoidAlgebra.single (gammaRed (k + 2) g) a := by
  simp [levRed]

theorem precRed_coefLevel (k i : ℕ) :
    (precRed k i).comp (coefLevel k (i + 1)) = coefLevel k i := by
  ext a
  simp only [RingHom.comp_apply, coefLevel, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [precRed_single, ← RingHom.comp_apply,
    PadicInt.zmod_cast_comp_toZModPow i (i + 1) (Nat.le_succ i)]

theorem precRed_genU (k i : ℕ) : precRed k i (genU k (i + 1)) = genU k i := by
  rw [genU, genU, map_sub, map_one, precRed_single, map_one]

theorem levRed_coefLevel (k i : ℕ) :
    (levRed k i).comp (coefLevel (k + 1) i) = coefLevel k i := by
  ext a
  simp only [RingHom.comp_apply, coefLevel, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [levRed_single, map_one]

theorem levRed_genU (k i : ℕ) : levRed k i (genU (k + 1) i) = genU k i := by
  rw [genU, genU, map_sub, map_one, levRed_single]
  congr 2
  exact gammaRed_gammaGen (k + 2)

theorem precRed_lamLevel (k i : ℕ) (f : Lambda) :
    precRed k i (lamLevel k (i + 1) f) = lamLevel k i f := by
  rw [lamLevel, nilEval_comp, lamLevel]
  exact nilEval_congr (precRed_coefLevel k i) (precRed_genU k i) _ _ f

theorem levRed_lamLevel (k i : ℕ) (f : Lambda) :
    levRed k i (lamLevel (k + 1) i f) = lamLevel k i f := by
  rw [lamLevel, nilEval_comp, lamLevel]
  exact nilEval_congr (levRed_coefLevel k i) (levRed_genU k i) _ _ f

/-! ### The completed group ring `ℤ₂[[Γ]]` and `Λ → ℤ₂[[Γ]]` -/

/-- **`ℤ₂[[Γ]] = lim_{n,i} (ℤ/2^i)[Γ_n]`**: the compatible families. -/
def CGR : Subring (∀ k i : ℕ, GRing k i) where
  carrier := {r | ∀ k i, precRed k i (r k (i + 1)) = r k i ∧ levRed k i (r (k + 1) i) = r k i}
  mul_mem' {r s} hr hs k i :=
    ⟨by simp only [Pi.mul_apply, map_mul, (hr k i).1, (hs k i).1],
     by simp only [Pi.mul_apply, map_mul, (hr k i).2, (hs k i).2]⟩
  one_mem' k i := ⟨map_one _, map_one _⟩
  add_mem' {r s} hr hs k i :=
    ⟨by simp only [Pi.add_apply, map_add, (hr k i).1, (hs k i).1],
     by simp only [Pi.add_apply, map_add, (hr k i).2, (hs k i).2]⟩
  zero_mem' k i := ⟨map_zero _, map_zero _⟩
  neg_mem' {r} hr k i :=
    ⟨by simp only [Pi.neg_apply, map_neg, (hr k i).1], by simp only [Pi.neg_apply, map_neg, (hr k i).2]⟩

/-- **`Λ = ℤ₂[[t]] → ℤ₂[[Γ]]`**, `t ↦ [γ₀] - 1`. -/
def lamCGR : Lambda →+* CGR :=
  RingHom.codRestrict (RingHom.pi fun k => RingHom.pi fun i => lamLevel k i) CGR fun f k i =>
    ⟨precRed_lamLevel k i f, levRed_lamLevel k i f⟩

theorem lamCGR_apply (f : Lambda) (k i : ℕ) : (lamCGR f : ∀ k i, GRing k i) k i = lamLevel k i f :=
  rfl

end ZInQ.Manuscript.AppEK1
