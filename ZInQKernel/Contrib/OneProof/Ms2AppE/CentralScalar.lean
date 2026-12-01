import ZInQKernel.Contrib.OneProof.MsAppELengths.GoodPlaceInactive
import ZInQKernel.Contrib.OneProof.Ms2AppE.HGlobZ2

/-!
# The central character of `ℤ₂[[Γ]]` and the central Euler factors

Manuscript App. E, paragraph 6 (tex 7108–7204), last step (tex 7199–7204): "At a good active prime
the local `L`-factor is one; at an unused good prime (K9) at `t = 0` is `#E^h(𝔽_q)/q`."

At the central level `n = 2` the group `Γ_2 = (ℤ/4)ˣ/{±1}` is trivial (`GammaLevel 2` is a
subsingleton), so `(ℤ/2^i)[Γ_2] = ℤ/2^i` through the augmentation, and these maps are compatible
with the precision reductions. This file defines

* `centCGR : ℤ₂[[Γ]] →+* ℤ₂`, the central character (evaluation at the trivial character of
  `Γ`, i.e. at `t = 0`): the inverse limit over the precision `i` (`PadicInt.lift`) of the
  augmentations at level `k = 0`;
* `cgr_smul_central`: on the primitive limit, `r ∈ ℤ₂[[Γ]]` acts on the central components
  `y_{0,i}` through `centCGR r` (by `centCGR r mod 2^i`);
* `centCGR_lamCGR`: for `f ∈ Λ = ℤ₂[[t]]`, `centCGR f = f(0)`;
* `eulerCentral q = E_q(χ_x)(0)` (the value at the centre of the Euler factor (K9)), the
  explicit form `1 − a_q χ(q) q⁻¹ + q⁻¹` (`eulerCentral_eq`), and
  `centCGR_eulerCGR`: `centCGR (∏_{q unused} E_q(χ_x)) = ∏_{q unused} E_q(χ_x)(0)`;
* `valuation_eulerCentral`: `v₂ E_q(χ_x)(0) = v₂(q + 1 − χ(q) a_q)` (cf. `unusedFactor_central`),
  and `eulerCentral_ne_zero` under the leaf `LFunctionCoeffBound` (see its docstring).

Here `a_q = E.LFunction q` (the coefficient in `katoP`) and `χ(q) = χ_x(q)` is the genuine value of
the primitive character `primChar` on the class of `q` at level `d·2²` (`centChar`).

Kinds: definitions and PROVED; one isolated leaf `LFunctionCoeffBound`.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open NumberField IsDedekindDomain
open ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
  ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.MsAppELengths
open ZInQ.Manuscript.RC.Uniform (Lambda)

/-! ### The augmentation at the central level -/

/-- The augmentation `(ℤ/2^i)[Γ_2] → ℤ/2^i` (an isomorphism, `Γ_2 = 1`). -/
def augLev (i : ℕ) : GRing 0 i →+* ZMod (2 ^ i) :=
  MonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : GammaLevel (0 + 2) →* ZMod (2 ^ i))
    fun _ _ => Commute.all _ _

theorem augLev_single (i : ℕ) (g : GammaLevel (0 + 2)) (c : ZMod (2 ^ i)) :
    augLev i (MonoidAlgebra.single g c) = c := by
  rw [augLev, MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply, MonoidHom.one_apply, mul_one]

/-- Every element of `(ℤ/2^i)[Γ_2]` is a scalar, since `Γ_2` is trivial. -/
theorem eq_single_augLev (i : ℕ) (a : GRing 0 i) : a = MonoidAlgebra.single 1 (augLev i a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, MonoidAlgebra.single_zero]
  | add a b ha hb => rw [map_add, MonoidAlgebra.single_add, ← ha, ← hb]
  | single g c => rw [augLev_single, Subsingleton.elim g 1]

theorem single_one_eq_algebraMap (i : ℕ) (c : ZMod (2 ^ i)) :
    (MonoidAlgebra.single 1 c : GRing 0 i) = algebraMap (ZMod (2 ^ i)) (GRing 0 i) c := by
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem augLev_precRed (i : ℕ) (a : GRing 0 (i + 1)) :
    augLev i (precRed 0 i a) =
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ i)) (ZMod (2 ^ i)) (augLev (i + 1) a) := by
  conv_lhs => rw [eq_single_augLev (i + 1) a]
  rw [precRed_single, augLev_single]

/-! ### The central character -/

/-- The central character at precision `i`: `r ↦ aug(r_{0,i})`. -/
def centLev (i : ℕ) : CGR →+* ZMod (2 ^ i) :=
  (augLev i).comp ((Pi.evalRingHom (fun j => GRing 0 j) i).comp
    ((Pi.evalRingHom (fun k => ∀ j, GRing k j) 0).comp CGR.subtype))

theorem centLev_apply (i : ℕ) (r : CGR) : centLev i r = augLev i ((r : ∀ k j, GRing k j) 0 i) :=
  rfl

theorem centLev_succ (i : ℕ) :
    (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ i)) (ZMod (2 ^ i))).comp (centLev (i + 1)) =
      centLev i := by
  ext r
  rw [RingHom.comp_apply, centLev_apply, centLev_apply, ← augLev_precRed, (r.2 0 i).1]

theorem centLev_compat (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2 ^ k1))).comp (centLev k2) = centLev k1 := by
  induction k2, hk using Nat.le_induction with
  | base => rw [ZMod.castHom_self, RingHom.id_comp]
  | succ n hn ih =>
    rw [← ih, ← centLev_succ n, ← RingHom.comp_assoc, ZMod.castHom_comp]

/-- **The central character `ℤ₂[[Γ]] → ℤ₂`** (evaluation at `t = 0`): the inverse limit over the
precision of the augmentations of `(ℤ/2^i)[Γ_2] = ℤ/2^i`. -/
def centCGR : CGR →+* ℤ_[2] := PadicInt.lift centLev_compat

theorem toZModPow_centCGR (i : ℕ) (r : CGR) : PadicInt.toZModPow i (centCGR r) = centLev i r :=
  RingHom.congr_fun (PadicInt.lift_spec centLev_compat i) r

/-! ### The action on the central components -/

theorem padicRepTwo_smul_coefH1 {S : Set (HeightOneSpectrum (𝓞 ℚ))} {E : WeierstrassCurve ℚ}
    {B : Type} [CommRing B] (β : GKS ℚ S →* Bˣ) [IsOpenKer β] (i : ℕ) (a : ℤ_[2])
    (z : CoefH1 E β i) :
    padicRepTwo i a • z =
      zmodRingHom (2 ^ i) (natCast_two_pow_end E β i) (PadicInt.toZModPow i a) z := by
  rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow i a), map_natCast, Module.End.natCast_apply]
  rfl

section Constituent

variable {E : WeierstrassCurve ℚ} {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **`ℤ₂[[Γ]]` acts on the central components through the central character**:
`(r · y)_{0,i} = (centCGR r mod 2^i) · y_{0,i}`. PROVED. -/
theorem cgr_smul_central (r : CGR) (y : PrimLimH1 E fam hN x) (i : ℕ) :
    (r • y).1 0 i = padicRepTwo i (centCGR r) • y.1 0 i := by
  rw [cgr_smul_apply_prim, eq_single_augLev i ((r : ∀ k j, GRing k j) 0 i),
    padicRepTwo_smul_coefH1 (primAction fam hN x 0), toZModPow_centCGR, centLev_apply,
    single_one_eq_algebraMap]
  exact congrArg (fun f : Module.End ℤ _ => f (y.1 0 i))
    (gammaH1_algebraMap (primAction fam hN x 0) i (primGamma 0) _)

end Constituent

/-! ### The central character on `Λ` -/

theorem augLev_genU (i : ℕ) : augLev i (genU 0 i) = 0 := by
  rw [genU, map_sub, map_one, augLev_single, sub_self]

theorem augLev_coefLevel (i : ℕ) (a : ℤ_[2]) :
    augLev i (coefLevel 0 i a) = PadicInt.toZModPow i a := by
  rw [coefLevel, RingHom.comp_apply, ← single_one_eq_algebraMap, augLev_single]

theorem centLev_lamCGR (i : ℕ) (f : Lambda) :
    centLev i (lamCGR f) = PadicInt.toZModPow i (PowerSeries.constantCoeff f) := by
  rw [centLev_apply, lamCGR_apply, lamLevel, nilEval_comp,
    nilEval_eq _ _ _ (J := 1) (by rw [augLev_genU, pow_one]), augLev_genU,
    Polynomial.eval₂_at_zero, PowerSeries.coeff_trunc]
  simp only [Nat.zero_lt_one, ↓reduceIte]
  rw [RingHom.comp_apply, augLev_coefLevel, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- **`centCGR f = f(0)` for `f ∈ Λ = ℤ₂[[t]]`** (`t ↦ [γ₀] − 1` has central value `0`). PROVED. -/
theorem centCGR_lamCGR (f : Lambda) : centCGR (lamCGR f) = PowerSeries.constantCoeff f :=
  PadicInt.ext_of_toZModPow.mp fun i => by rw [toZModPow_centCGR, centLev_lamCGR]

/-! ### The central Euler factors -/

section Euler

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **`χ(q) = χ_x(q) ∈ {±1}`**: the primitive character of the constituent on the class of `q`
modulo `d·2²` (the genuine value used in the weighted map (K9)). -/
def centChar (q : ℕ) : ℤ :=
  ((primChar fam hN x (Nat.le_add_left 2 0) (frobUnit (primLevel fam x (0 + 2)) q) : ℤˣ) : ℤ)

/-- **`E_q(χ_x)(0)`**: the Euler factor (K9) `P_q(q⁻¹ χ_x(q) [q̄]⁻¹)`, `P_q = 1 − a_q X + q X²`
(`katoP`), at the centre `[q̄] = 1`. -/
def eulerCentral (q : ℕ) : ℤ_[2] :=
  (katoP E q).eval (invNat ℤ_[2] q * (centChar fam hN x q : ℤ_[2]))

theorem augLev_primWeightZ_single (i : ℕ) (s : (ZMod (primLevel fam x (0 + 2)))ˣ) (a : ℤ_[2]) :
    augLev i (primWeightZ fam hN x 0 i (MonoidAlgebra.single s a)) =
      PadicInt.toZModPow i a *
        (((primChar fam hN x (Nat.le_add_left 2 0) s : ℤˣ) : ℤ) : ZMod (2 ^ i)) := by
  rw [primWeightZ_single, map_mul, augLev_coefLevel]
  congr 1
  exact augLev_single _ _ _

theorem augLev_eulerFactor (q i : ℕ) :
    augLev i (primWeightZ fam hN x 0 i
      (eulerFactor (katoP E q) (invNat ℤ_[2] q) (frobUnit (primLevel fam x (0 + 2)) q))) =
      PadicInt.toZModPow i (eulerCentral E fam hN x q) := by
  rw [eulerFactor_eq_aeval, Polynomial.aeval_def, ← RingHom.comp_apply, Polynomial.hom_eval₂,
    eulerCentral, Polynomial.eval, Polynomial.hom_eval₂]
  congr 1
  · ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply,
      primWeightZ_algebraMap, augLev_coefLevel]
  · rw [RingHom.comp_apply, augLev_primWeightZ_single, map_inv, Int.units_inv_eq_self, map_mul,
      map_intCast]
    rfl

/-- **`centCGR (∏_{q unused} E_q(χ_x)) = ∏_{q unused} E_q(χ_x)(0)`**. PROVED. -/
theorem centCGR_eulerCGR :
    centCGR (eulerCGR E fam hN x) =
      ∏ q ∈ unusedPrimes fam.support (fam.h x), eulerCentral E fam hN x q :=
  PadicInt.ext_of_toZModPow.mp fun i => by
    rw [toZModPow_centCGR, centLev_apply, eulerCGR_apply, map_prod, map_prod, map_prod]
    exact Finset.prod_congr rfl fun q _ => augLev_eulerFactor E fam hN x q i

/-! ### The explicit value and its valuation -/

theorem centChar_cases (q : ℕ) : centChar fam hN x q = 1 ∨ centChar fam hN x q = -1 := by
  rcases Int.units_eq_one_or
    (primChar fam hN x (Nat.le_add_left 2 0) (frobUnit (primLevel fam x (0 + 2)) q)) with h | h
  · left
    rw [centChar, h, Units.val_one]
  · right
    rw [centChar, h, Units.val_neg, Units.val_one]

theorem centChar_sq (q : ℕ) : centChar fam hN x q ^ 2 = 1 := by
  rcases centChar_cases fam hN x q with h | h <;> rw [h] <;> norm_num

theorem isUnit_natCast_of_odd {q : ℕ} (hq : Odd q) : IsUnit (q : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => ?_)
  have h1 : ‖((q : ℤ) : ℤ_[2])‖ < 1 := by exact_mod_cast h
  have h2 := (PadicInt.norm_int_lt_one_iff_dvd (q : ℤ)).mp h1
  have h3 : 2 ∣ q := by exact_mod_cast h2
  exact (Nat.not_even_iff_odd.mpr hq) (even_iff_two_dvd.mpr h3)

theorem natCast_mul_invNat {q : ℕ} (hq : Odd q) : (q : ℤ_[2]) * invNat ℤ_[2] q = 1 := by
  rw [invNat, dite_eq_left_of_eq_true (eq_true (isUnit_natCast_of_odd hq))]
  exact (isUnit_natCast_of_odd hq).mul_val_inv

theorem coe_invNat {q : ℕ} (hq : Odd q) :
    ((invNat ℤ_[2] q : ℤ_[2]) : ℚ_[2]) = (q : ℚ_[2])⁻¹ := by
  have h := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) (natCast_mul_invNat hq)
  simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_one] at h
  exact eq_inv_of_mul_eq_one_right h

/-- **`E_q(χ_x)(0) = 1 − a_q χ(q) q⁻¹ + q⁻¹`** for odd `q` (`q⁻¹ = invNat ℤ₂ q`). PROVED. -/
theorem eulerCentral_eq {q : ℕ} (hq : Odd q) :
    eulerCentral E fam hN x q =
      1 - ((E.LFunction q * centChar fam hN x q : ℤ) : ℤ_[2]) * invNat ℤ_[2] q +
        invNat ℤ_[2] q := by
  have hql := natCast_mul_invNat hq
  have hc2 : ((centChar fam hN x q : ℤ) : ℤ_[2]) ^ 2 = 1 := by
    rw [← Int.cast_pow, centChar_sq, Int.cast_one]
  rw [eulerCentral, katoP]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Int.cast_mul]
  linear_combination (invNat ℤ_[2] q * ((centChar fam hN x q : ℤ) : ℤ_[2]) ^ 2) * hql +
    invNat ℤ_[2] q * hc2

/-- `E_q(χ_x)(0) = (q + 1 − χ(q) a_q)/q = #E^h(𝔽_q)/q` in `ℚ₂`, for odd `q`. PROVED. -/
theorem coe_eulerCentral {q : ℕ} (hq : Odd q) :
    ((eulerCentral E fam hN x q : ℤ_[2]) : ℚ_[2]) =
      ((((q : ℚ) + 1 - (centChar fam hN x q * E.LFunction q : ℤ)) / q : ℚ) : ℚ_[2]) := by
  have hq0 : (q : ℚ_[2]) ≠ 0 := by
    have : q ≠ 0 := fun h => by simp [h] at hq
    exact_mod_cast this
  rw [eulerCentral_eq E fam hN x hq]
  push_cast
  rw [coe_invNat hq]
  field_simp
  ring

/-- **`v₂ E_q(χ_x)(0) = v₂(q + 1 − χ(q) a_q)`** for odd `q` (the `v₂ #E^h(𝔽_q)` of (K3)).
PROVED (from `unusedFactor_central`). -/
theorem valuation_eulerCentral {q : ℕ} (hq : Odd q) :
    ((eulerCentral E fam hN x q : ℤ_[2]) : ℚ_[2]).valuation =
      padicValInt 2 ((q : ℤ) + 1 - centChar fam hN x q * E.LFunction q) := by
  rw [coe_eulerCentral E fam hN x hq, Padic.valuation_ratCast,
    (unusedFactor_central hq (E.LFunction q) (centChar fam hN x q)).2, ← padicValRat.of_int]
  push_cast
  rfl

/-- **Leaf — the trivial bound on the Frobenius traces**: `|a_q| ≤ q` for every prime `q`, where
`a_q = E.LFunction q` is the coefficient of `q^{-s}` of the Euler product of Mathlib's
`WeierstrassCurve.LFunction`.

Printed source (UNREAD): J. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106:
at good reduction `a_q = q + 1 − #Ẽ(𝔽_q)` and `1 ≤ #Ẽ(𝔽_q) ≤ 2q + 1` (each `x ∈ 𝔽_q` gives at
most two points, plus the point at infinity; Hasse's Thm. V.1.1 gives the sharper
`|a_q| ≤ 2√q`); at bad reduction `a_q ∈ {0, ±1}` (the local polynomials `1`, `1 ∓ T`).
What is missing to prove it here: (1) the coefficient at a prime `q` of the Euler product
`ArithmeticFunction.eulerProduct` is the coefficient of `T` of the local power series at the place
`q`; (2) the residue field of the `q`-adic completion of `𝓞 ℚ` has `q` elements; (3) the count
`1 ≤ #Ẽ(𝔽_q) ≤ 2q + 1` for Mathlib's points of the reduced minimal model. -/
def LFunctionCoeffBound (E : WeierstrassCurve ℚ) : Prop :=
  ∀ q : ℕ, q.Prime → |E.LFunction q| ≤ (q : ℤ)

theorem card_twist_ne_zero (hb : LFunctionCoeffBound E) {q : ℕ} (hqp : q.Prime) :
    (q : ℤ) + 1 - centChar fam hN x q * E.LFunction q ≠ 0 := by
  have h := abs_le.mp (hb q hqp)
  rcases centChar_cases fam hN x q with hc | hc <;> rw [hc] <;> omega

/-- **`E_q(χ_x)(0) ≠ 0`** at odd primes, under `LFunctionCoeffBound`. PROVED. -/
theorem eulerCentral_ne_zero (hb : LFunctionCoeffBound E) {q : ℕ} (hqp : q.Prime) (hq : Odd q) :
    eulerCentral E fam hN x q ≠ 0 := by
  intro h0
  have h1 := coe_eulerCentral E fam hN x hq
  rw [h0, PadicInt.coe_zero] at h1
  have h2 : (((q : ℚ) + 1 - (centChar fam hN x q * E.LFunction q : ℤ)) / q : ℚ) = 0 := by
    exact_mod_cast h1.symm
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  rw [div_eq_zero_iff, or_iff_left hq0] at h2
  exact card_twist_ne_zero E fam hN x hb hqp (by exact_mod_cast h2)

/-- The unused primes are odd primes. PROVED. -/
theorem prime_odd_of_mem_unused {q : ℕ} (hq : q ∈ unusedPrimes fam.support (fam.h x)) :
    q.Prime ∧ Odd q := by
  have hsupp : q ∈ fam.support := (Finset.mem_filter.mp hq).1
  obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp hsupp
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hy
  have hdvd : q ∣ (fam.h y).natAbs := Nat.dvd_of_mem_primeFactors hy
  refine ⟨hqp, hqp.odd_of_ne_two fun h2 => ?_⟩
  rw [h2] at hdvd
  have : (2 : ℤ) ∣ fam.h y := Int.natCast_dvd.mpr hdvd
  exact (Int.not_even_iff_odd.mpr (fam.odd y)) (even_iff_two_dvd.mpr this)

end Euler

end ZInQ.Manuscript.Ms2AppE
