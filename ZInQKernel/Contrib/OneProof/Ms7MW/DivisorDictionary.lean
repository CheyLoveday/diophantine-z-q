import ZInQKernel.Contrib.OneProof.Ms7MW.WeilBaseFinie
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_WeierstrassCurve_Affine_CoordinateRing_exists_eq_XYIdeal
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_WeierstrassCurve_Affine_CoordinateRing_XYIdeal_isMaximal

/-!
# Degree-zero virtual systems: trivial affine class iff divisor of a function

For an elliptic curve `E : W` over a field `K` and `K̄ = AlgebraicClosure K`:

* `K̄[E]` is a Dedekind domain (`wbar_isDedekindDomain`, from the tree's
  `CoordinateRing.isDedekindDomain`). Its nonzero primes are the ideals `𝔪_P` of the affine points
  (`ptPrime`, and `exists_ptPrime_eq` via `CoordinateRing.exists_eq_XYIdeal`).
* `ordAff f P` is the exponent of `𝔪_P` in the fractional ideal `(f)`, the order of `f` at an
  affine point `P`. `divAff f` collects these orders.
* `divisorOf f = divAff f - (deg divAff f) • (O)` is the divisor of `f ∈ K̄(E)ˣ`. Its
  coefficient at `O` is the one forced by `deg div(f) = 0` (`degree_divisorOf`).

Main results (PROVED):

* **`sysClass_eq_zero_iff_eq_divisorOf`**: for a virtual system `D` of degree `0`, the class of
  its affine part in `Cl(K̄[E])` is trivial iff `D = div(f)` for some `f ≠ 0` in `K̄(E)`;
* **`isPrincipalBar_iff_eq_divisorOf`**: the same with `IsPrincipalBar`;
* **`toClass_eq_zero_iff_eq_divisorOf`**: for `P ∈ E(K̄)`, `Point.toClass P = 0` iff
  `(P) - (O) = div(f)` for some `f ≠ 0`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7MW

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain Polynomial
open scoped nonZeroDivisors

attribute [local instance] Classical.propDecidable

variable {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- `E_K̄` is elliptic. -/
theorem wbar_isElliptic : (WBar W).IsElliptic := by
  refine ⟨?_⟩
  change IsUnit (W.map (algebraMap K (AlgebraicClosure K))).Δ
  rw [WeierstrassCurve.map_Δ]
  exact W.isUnit_Δ.map _

/-- **`K̄[E]` is a Dedekind domain** (the tree's `CoordinateRing.isDedekindDomain` over the
algebraically closed field `K̄`). -/
theorem wbar_isDedekindDomain : IsDedekindDomain (WBar W).CoordinateRing := by
  have := wbar_isElliptic W
  exact CoordinateRing.isDedekindDomain (W.baseChange (AlgebraicClosure K))

attribute [local instance] wbar_isDedekindDomain

/-- The maximal ideal `𝔪_P` of an affine point `P = (x, y)` of `E_K̄`, as a height-one prime
of `K̄[E]`. -/
def ptPrime {x y : AlgebraicClosure K} (h : (WBar W).Nonsingular x y) :
    HeightOneSpectrum (WBar W).CoordinateRing where
  asIdeal := CoordinateRing.XYIdeal (WBar W) x (C y)
  isPrime := (P2M.Dup.WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal_aflt h.1).isPrime
  ne_bot := by
    intro h0
    have hmem : CoordinateRing.XClass (WBar W) x ∈ CoordinateRing.XYIdeal (WBar W) x (C y) :=
      Ideal.subset_span (Set.mem_insert _ _)
    rw [h0, Submodule.mem_bot] at hmem
    exact CoordinateRing.XClass_ne_zero (W' := WBar W) x hmem

omit [W.IsElliptic] in
/-- The fractional ideal of `𝔪_P` is the unit `XYIdeal'` used by `Point.toClass`. -/
theorem coe_ptPrime {x y : AlgebraicClosure K} (h : (WBar W).Nonsingular x y) :
    ((ptPrime W h).asIdeal : FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField) =
      ((CoordinateRing.XYIdeal' h : (FractionalIdeal (WBar W).CoordinateRing⁰
        (WBar W).FunctionField)ˣ) : FractionalIdeal (WBar W).CoordinateRing⁰
          (WBar W).FunctionField) :=
  (CoordinateRing.XYIdeal'_eq h).symm

omit [W.IsElliptic] in
/-- **Distinct affine points have distinct primes** (by the injectivity of `Point.toClass`). -/
theorem ptPrime_inj {x y x' y' : AlgebraicClosure K} (h : (WBar W).Nonsingular x y)
    (h' : (WBar W).Nonsingular x' y') (he : ptPrime W h = ptPrime W h') :
    (Point.some x y h : (WBar W).Point) = Point.some x' y' h' := by
  have hu : CoordinateRing.XYIdeal' h = CoordinateRing.XYIdeal' h' :=
    Units.ext (by rw [← coe_ptPrime, ← coe_ptPrime, he])
  apply Point.toClass_injective
  rw [Point.toClass_some, Point.toClass_some, hu]

/-- **Every nonzero prime of `K̄[E]` is `𝔪_P` for an affine point `P`** (the tree's
`CoordinateRing.exists_eq_XYIdeal` over `K̄`, and nonsingularity of points of an elliptic
curve). -/
theorem exists_ptPrime_eq (v : HeightOneSpectrum (WBar W).CoordinateRing) :
    ∃ (x y : AlgebraicClosure K) (h : (WBar W).Nonsingular x y), ptPrime W h = v := by
  have := wbar_isElliptic W
  obtain ⟨a, b, hab, hv⟩ :=
    P2M.Dup.WeierstrassCurve.Affine.CoordinateRing.exists_eq_XYIdeal (W := WBar W) v.ne_bot
  exact ⟨a, b, equation_iff_nonsingular.mp hab, HeightOneSpectrum.ext hv.symm⟩

/-- The order `ord_P(f)` of `f ∈ K̄(E)` at a point `P` of `E_K̄`: the exponent of `𝔪_P` in the
fractional ideal `(f)` at an affine point, and `0` at `O` (whose order enters `divisorOf` through
the degree). -/
def ordAff (f : (WBar W).FunctionField) : (WBar W).Point → ℤ
  | .zero => 0
  | .some _ _ h =>
    FractionalIdeal.count (WBar W).FunctionField (ptPrime W h)
      (FractionalIdeal.spanSingleton (WBar W).CoordinateRing⁰ f)

/-- The points of `E_K̄` as an optional prime: `O ↦ none`, `P ↦ some 𝔪_P`. -/
def ptPrimeOpt : (WBar W).Point → Option (HeightOneSpectrum (WBar W).CoordinateRing)
  | .zero => none
  | .some _ _ h => some (ptPrime W h)

omit [W.IsElliptic] in
/-- `ptPrimeOpt` is injective. -/
theorem ptPrimeOpt_injective : Function.Injective (ptPrimeOpt W) := by
  intro P Q hPQ
  cases P with
  | zero => cases Q with
    | zero => rfl
    | some x y h => exact absurd hPQ (by simp [ptPrimeOpt])
  | some x y h => cases Q with
    | zero => exact absurd hPQ (by simp [ptPrimeOpt])
    | some x' y' h' => exact ptPrime_inj W h h' (Option.some_injective _ hPQ)

/-- `ord_P(f) ≠ 0` for only finitely many points `P`. -/
theorem ordAff_support_finite (f : (WBar W).FunctionField) :
    (Function.support (ordAff W f)).Finite := by
  have hfin := Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors
    (K := (WBar W).FunctionField) (FractionalIdeal.spanSingleton (WBar W).CoordinateRing⁰ f))
  refine ((hfin.image some).preimage (ptPrimeOpt_injective W).injOn).subset ?_
  intro P hP
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨ptPrime W h, hP, rfl⟩

/-- The affine part of the divisor of `f`: `Σ_P ord_P(f) (P)` over the affine points. -/
def divAff (f : (WBar W).FunctionField) : VirtualSystem W :=
  Finsupp.ofSupportFinite (ordAff W f) (ordAff_support_finite W f)

/-- **The divisor of `f ∈ K̄(E)ˣ`**: the affine orders, and at `O` the coefficient forced by
`deg div(f) = 0`. -/
def divisorOf (f : (WBar W).FunctionField) : VirtualSystem W :=
  divAff W f - Finsupp.single 0 (degree W (divAff W f))

/-- `deg div(f) = 0`. -/
theorem degree_divisorOf (f : (WBar W).FunctionField) : degree W (divisorOf W f) = 0 := by
  rw [divisorOf, map_sub, degree, Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply,
    sub_self]

/-- The class of `𝔪_P` counts `1` at `P` and `0` elsewhere. -/
theorem count_ptIdeal {x y : AlgebraicClosure K} (h : (WBar W).Nonsingular x y)
    (Q : (WBar W).Point) :
    FractionalIdeal.count (WBar W).FunctionField (ptPrime W h)
        ((ptIdeal W Q : (FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField)ˣ) :
          FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField) =
      (Finsupp.single Q (1 : ℤ)) (Point.some x y h) := by
  cases Q with
  | zero =>
    rw [ptIdeal, Units.val_one, FractionalIdeal.count_one, Finsupp.single_apply]
    simp
  | some x' y' h' =>
    rw [ptIdeal, ← coe_ptPrime, FractionalIdeal.count_maximal, Finsupp.single_apply]
    by_cases he : ptPrime W h' = ptPrime W h
    · simp only [he, ptPrime_inj W h' h he, ↓reduceIte]
    · have hne : (Point.some x' y' h' : (WBar W).Point) ≠ Point.some x y h :=
        fun hQ => he (by cases hQ; rfl)
      simp only [he, hne, ↓reduceIte]

/-- **The exponent of `𝔪_P` in the fractional ideal of `D` is the coefficient of `D` at `P`.** -/
theorem count_sysIdeal {x y : AlgebraicClosure K} (h : (WBar W).Nonsingular x y)
    (D : VirtualSystem W) :
    FractionalIdeal.count (WBar W).FunctionField (ptPrime W h)
        ((sysIdeal W D : (FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField)ˣ) :
          FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField) =
      D (Point.some x y h) := by
  induction D using Finsupp.induction with
  | zero => rw [sysIdeal, Finsupp.prod_zero_index, Units.val_one, FractionalIdeal.count_one,
      Finsupp.zero_apply]
  | single_add Q n D _ _ ih =>
    rw [sysIdeal, Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
      Finsupp.prod_single_index (zpow_zero _), Units.val_mul,
      FractionalIdeal.count_mul _ _ (Units.ne_zero _) (Units.ne_zero _),
      Units.val_zpow_eq_zpow_val, FractionalIdeal.count_zpow, count_ptIdeal, ← sysIdeal, ih,
      Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

/-- **The fractional ideal `(f)` is the product `∏ 𝔪_P ^ {ord_P(f)}`** (unique factorization in
the Dedekind domain `K̄[E]`, whose height-one primes are the `𝔪_P`). -/
theorem spanSingleton_eq_sysIdeal_divAff {f : (WBar W).FunctionField} (hf : f ≠ 0) :
    FractionalIdeal.spanSingleton (WBar W).CoordinateRing⁰ f =
      ((sysIdeal W (divAff W f) :
        (FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField)ˣ) :
          FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField) := by
  have hI : FractionalIdeal.spanSingleton (WBar W).CoordinateRing⁰ f ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hf
  have hcount : ∀ v : HeightOneSpectrum (WBar W).CoordinateRing,
      FractionalIdeal.count (WBar W).FunctionField v
          (FractionalIdeal.spanSingleton (WBar W).CoordinateRing⁰ f) =
        FractionalIdeal.count (WBar W).FunctionField v
          ((sysIdeal W (divAff W f) :
            (FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField)ˣ) :
              FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField) := by
    intro v
    obtain ⟨x, y, h, rfl⟩ := exists_ptPrime_eq W v
    rw [count_sysIdeal]
    rfl
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' _ hI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' _ (Units.ne_zero _)]
  simp_rw [hcount]

omit [W.IsElliptic] in
/-- The class of a unit mass at a point is the class of the point. -/
theorem sysClass_single (Q : (WBar W).Point) (n : ℤ) :
    sysClass W (Finsupp.single Q n) = n • Point.toClass Q := by
  change Additive.ofMul (ClassGroup.mk _ (sysIdeal W (Finsupp.single Q n))) = _
  rw [sysIdeal, Finsupp.prod_single_index (zpow_zero _), map_zpow, ofMul_zpow]
  congr 1
  cases Q with
  | zero => simp [ptIdeal]
  | some x y h => rw [ptIdeal, Point.toClass_some]; rfl

/-- **For a virtual system `D` of degree `0`, the class of its affine part in `Cl(K̄[E])` is
trivial iff `D` is the divisor of a function**: `sysClass D = 0 ↔ ∃ f ≠ 0, D = div(f)`.
PROVED. -/
theorem sysClass_eq_zero_iff_eq_divisorOf (D : VirtualSystem W) (hD : degree W D = 0) :
    sysClass W D = 0 ↔ ∃ f : (WBar W).FunctionField, f ≠ 0 ∧ D = divisorOf W f := by
  constructor
  · intro h0
    obtain ⟨f, hf⟩ := (FractionalIdeal.isPrincipal_iff _).mp ((isPrincipalBar_iff W D).mpr h0)
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact Units.ne_zero _ (hf.trans (map_zero _))
    refine ⟨f, hf0, ?_⟩
    have haff : D - Finsupp.single 0 (D 0) = divAff W f := by
      ext P
      cases P with
      | zero =>
        change D 0 - (Finsupp.single 0 (D 0)) 0 = divAff W f 0
        rw [Finsupp.single_eq_same, sub_self]
        rfl
      | some x y h =>
        have hne : (0 : (WBar W).Point) ≠ Point.some x y h := fun h0 => by cases h0
        rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne.symm, sub_zero, ← count_sysIdeal W h D,
          hf]
        rfl
    have hdeg : degree W (divAff W f) = - D 0 := by
      rw [← haff, map_sub, hD, degree, Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply,
        zero_sub]
    rw [divisorOf, hdeg, ← haff, Finsupp.single_neg, sub_neg_eq_add, sub_add_cancel]
  · rintro ⟨f, hf0, rfl⟩
    rw [divisorOf, map_sub, sysClass_single, Point.toClass_zero, smul_zero, sub_zero,
      ← isPrincipalBar_iff, IsPrincipalBar, FractionalIdeal.isPrincipal_iff]
    exact ⟨f, (spanSingleton_eq_sysIdeal_divAff W hf0).symm⟩

/-- **`IsPrincipalBar` on degree-zero systems is "divisor of a function".** PROVED. -/
theorem isPrincipalBar_iff_eq_divisorOf (D : VirtualSystem W) (hD : degree W D = 0) :
    IsPrincipalBar W D ↔ ∃ f : (WBar W).FunctionField, f ≠ 0 ∧ D = divisorOf W f :=
  (isPrincipalBar_iff W D).trans (sysClass_eq_zero_iff_eq_divisorOf W D hD)

/-- **For `P ∈ E(K̄)`, `Point.toClass P = 0` iff `(P) - (O)` is the divisor of a function.**
PROVED. -/
theorem toClass_eq_zero_iff_eq_divisorOf (P : (WBar W).Point) :
    Point.toClass P = 0 ↔ ∃ f : (WBar W).FunctionField, f ≠ 0 ∧
      Finsupp.single P 1 - Finsupp.single 0 1 = divisorOf W f := by
  have hdeg : degree W (Finsupp.single P 1 - Finsupp.single 0 1) = 0 := by
    simp only [map_sub, degree, Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply, sub_self]
  rw [← sysClass_eq_zero_iff_eq_divisorOf W _ hdeg, map_sub, sysClass_single, sysClass_single,
    Point.toClass_zero, smul_zero, sub_zero, one_smul]

end ZInQ.Contrib.OneProof.Ms7MW
