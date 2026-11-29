import ZInQKernel.Contrib.OneProof.HRankTwist.LocalPrints
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong

/-!
# Good reduction and the arithmetic Frobenius polynomial

This file proves `traceB_serre1972Sec41Rem2_of_tateThm2 : TateThm2 → Serre1972Sec41Rem2`, both
propositions from `ZInQKernel.Contrib.OneProof.HRankTwist.LocalPrints`: Tate's finite-field
identity `det(1 − πX) = 1 − (Tr π)X + qX²` (Tate, Invent. Math. 23 (1974), display (28), p. 187)
implies the good-prime clauses of Serre, Invent. Math. 15 (1972), §4.1, Remarques 2), p. 294,
over `ℚ`.

Fix `E/ℚ` with integral coefficients `a₁, …, a₆` whose reduction `Ẽ_p` over `ZMod p` is
elliptic, a prime `ℓ ≠ p`, and a valuation subring `v` of `Qbar` lying over `p`.

* The residue field of `v` is an algebraic closure of `ZMod p`, hence isomorphic to
  `AlgebraicClosure (ZMod p)`; under this isomorphism the integral model of `E` at `v` reduces
  to `Ẽ_p`.
* Reduction is injective on `ℓⁿ`-torsion: a nonzero torsion point in its kernel would have a
  non-integral `x`-coordinate, while `x` is a root of `ψ_n²`, whose leading coefficient is a
  unit. Both `ℓⁿ`-torsion groups have `ℓ^(2n)` elements, so reduction induces a `ℤ_ℓ`-linear
  bijection `T_ℓ(E) ≃ T_ℓ(Ẽ_p)`.
* Inertia at `v` acts trivially on reductions, hence on `T_ℓ(E)`, so `ρ_ℓ` is unramified at `p`.
  This clause does not use `TateThm2`.
* An arithmetic Frobenius `σ` at `v` acts on the residue field as `x ↦ x^p`, so the bijection
  intertwines `ρ_ℓ(σ)` with the action of `σ_p` on `T_ℓ(Ẽ_p)`. The reversed characteristic
  polynomials therefore agree, and the third clause of `TateThm2` at `k = ZMod p` evaluates the
  right-hand side.

The minimality and good-reduction hypotheses of `Serre1972Sec41Rem2` are not used:
ellipticity of `Ẽ_p`, an instance binder there, suffices.
-/

set_option autoImplicit false

noncomputable section

namespace ZInQ.SerreTate.TraceB

open IsLocalRing Polynomial WeierstrassCurve TauCeti PkgI4
open scoped WeierstrassCurve

private theorem traceB_mem_of_integral {K : Type*} [Field K]
    (v : ValuationSubring K) {x : K} (hx : IsIntegral v x) : x ∈ v := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx
  exact hy ▸ y.property

private theorem traceB_isAlgClosed_residue {K : Type*} [Field K] [IsAlgClosed K]
    (v : ValuationSubring K) : IsAlgClosed (ResidueField v) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro f hfm hfi
  let s := Function.surjInv (residue_surjective (R := v))
  have hs (a : ResidueField v) : residue v (s a) = a :=
    Function.rightInverse_surjInv (residue_surjective (R := v)) a
  let d := f.natDegree
  let g : v[X] := X ^ d + ∑ i ∈ Finset.range d, C (s (f.coeff i)) * X ^ i
  have hgm : g.Monic := by
    apply monic_X_pow_add
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by exact WithBot.bot_lt_coe _)]
    exact fun i hi => (degree_C_mul_X_pow_le i _).trans_lt (by
      exact_mod_cast Finset.mem_range.mp hi)
  have hgf : g.map (residue v) = f := by
    calc
      g.map (residue v) = X ^ d + ∑ i ∈ Finset.range d, C (f.coeff i) * X ^ i := by
        simp [g, Polynomial.map_sum, hs]
      _ = f := by
        conv_rhs => rw [f.as_sum_range_C_mul_X_pow, Finset.sum_range_succ]
        rw [hfm.coeff_natDegree, C_1, one_mul, add_comm]
  have hpos : 0 < f.natDegree := hfi.natDegree_pos
  have hgd : g.natDegree = d := by
    have heq : (g.map (residue v)).natDegree = g.natDegree := hgm.natDegree_map _
    rw [hgf] at heq
    exact heq.symm
  let i := algebraMap v K
  have hgn : (g.map i).degree ≠ 0 := by
    rw [degree_eq_natDegree (hgm.map i).ne_zero, hgm.natDegree_map, hgd]
    exact_mod_cast hpos.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (g.map i) hgn
  have hx0 : aeval x g = 0 := by
    simpa [Polynomial.IsRoot, eval_map, aeval_def, i] using hx
  have hxin : x ∈ v := traceB_mem_of_integral v ⟨g, hgm, hx0⟩
  let z : v := ⟨x, hxin⟩
  have hz : g.eval z = 0 := by
    apply (FaithfulSMul.algebraMap_injective v K)
    rw [map_zero]
    exact (eval₂_at_apply (p := g) (algebraMap v K) z).symm.trans hx0
  refine ⟨residue v z, ?_⟩
  rw [← hgf, eval_map]
  have he := congrArg (residue v) hz
  simpa only [Polynomial.hom_eval₂, Polynomial.eval₂_at_apply, RingHom.comp_id, map_zero] using he

open scoped Classical in
private theorem traceB_no_kernel_torsion {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {W : WeierstrassCurve K} [W.IsIntegral v.valuationSubring]
    [(W.integralModel v.valuationSubring).IsElliptic]
    {n : ℤ} (hn : (residue v.valuationSubring) (n : v.valuationSubring) ≠ 0)
    {P : W.toAffine.Point} (ht : n • P = 0) (hred : Affine.Point.reductionHom v P = 0) :
    P = 0 := by
  classical
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  let O := v.valuationSubring
  let U := W.integralModel O
  let f := U.ΨSq n
  have hn' : IsUnit (n : O) := (residue_ne_zero_iff_isUnit _).1 hn
  have hunit : IsUnit f.leadingCoeff := by
    rw [U.leadingCoeff_ΨSq hn'.ne_zero]
    exact hn'.pow 2
  have hroot : (aeval x) f = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, ← map_ΨSq]
    change eval x ((U⁄K).ΨSq n) = 0
    rw [baseChange_integralModel_eq O W]
    exact (W.eval_ΨSq_eq_zero_iff_zsmul_eq_zero hxy n).2
      (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.2 ht)
  have hxint : IsIntegral O x := by
    refine ⟨_, monic_of_isUnit_leadingCoeff_inv_smul hunit, ?_⟩
    have he := eval₂_smul (algebraMap O K) f x (s := (↑(hunit.unit⁻¹) : O))
    exact he.trans (mul_eq_zero_of_right _ hroot)
  have hxle : v x ≤ 1 :=
    (v.mem_valuationSubring_iff x).1 (traceB_mem_of_integral O hxint)
  rcases (Affine.Point.reductionHom_eq_zero_iff v _).1 hred with h | h
  · exact h
  · rw [Affine.Point.xCoord_some] at h
    exact (h.not_ge hxle).elim

private theorem traceB_charP (v : ValuationSubring Qbar) {p : ℕ} [Fact p.Prime]
    (hv : LiesOver v p) : CharP (ResidueField v) p := by
  obtain ⟨hp, hpm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 hv
  have he : (p : v) = ⟨(p : Qbar), hp⟩ := by ext; rfl
  have hz : (p : ResidueField v) = 0 := by
    rw [← map_natCast (residue v), he]
    exact (residue_eq_zero_iff _).2 hpm
  exact ringChar.of_eq (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) hz)

private theorem traceB_residue_isAlgebraic (v : ValuationSubring Qbar) {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField v) p] :
    let := ZMod.algebra (ResidueField v) p
    Algebra.IsAlgebraic (ZMod p) (ResidueField v) := by
  let := ZMod.algebra (ResidueField v) p
  refine Algebra.isAlgebraic_def.2 fun x => ?_
  obtain ⟨y, rfl⟩ := residue_surjective (R := v) x
  obtain ⟨f, hf, hr⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y : Qbar)
  let g := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  have hg : g ≠ 0 := fun h => hf (IsFractionRing.integerNormalization_eq_zero_iff.1 h)
  have hy : aeval (y : Qbar) g.primPart = 0 :=
    aeval_primPart_eq_zero hg (IsLocalization.integerNormalization_aeval_eq_zero _ f hr)
  let red := Int.castRingHom (ZMod p)
  refine ⟨g.primPart.map red, ?_, ?_⟩
  · intro h
    have hdiv : (p : ℤ) ∣ g.primPart.content := dvd_content_iff_C_dvd.2 <|
      (C_dvd_iff_dvd_coeff _ _).2 fun i => by
        have he := congrArg (fun F : (ZMod p)[X] => F.coeff i) h
        rw [coeff_map, coeff_zero] at he
        exact (CharP.intCast_eq_zero_iff (ZMod p) p _).1 he
    rw [content_primPart] at hdiv
    exact (Fact.out : p.Prime).not_dvd_one (Int.natCast_dvd_natCast.1 (by exact_mod_cast hdiv))
  · have hy' : (g.primPart.map (Int.castRingHom v)).eval y = 0 := by
      apply FaithfulSMul.algebraMap_injective v Qbar
      rw [map_zero, ← eval₂_at_apply, ← eval_map, Polynomial.map_map]
      have he : (algebraMap v Qbar).comp (Int.castRingHom v) = Int.castRingHom Qbar :=
        RingHom.ext_int _ _
      rw [he, eval_map]
      exact hy
    have he : (algebraMap (ZMod p) (ResidueField v)).comp red =
        (residue v).comp (Int.castRingHom v) := RingHom.ext_int _ _
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, he, ← Polynomial.map_map, eval_map,
      eval₂_at_apply, hy', map_zero]

private def traceB_residueEquiv (v : ValuationSubring Qbar) {p : ℕ} [Fact p.Prime]
    (hv : LiesOver v p) : ResidueField v ≃+* AlgebraicClosure (ZMod p) := by
  letI := traceB_charP v hv
  letI := ZMod.algebra (ResidueField v) p
  letI : IsAlgClosure (ZMod p) (ResidueField v) :=
    ⟨traceB_isAlgClosed_residue v, traceB_residue_isAlgebraic v⟩
  exact (IsAlgClosure.equiv (ZMod p) (ResidueField v) (AlgebraicClosure (ZMod p))).toRingEquiv

open scoped Classical in
private theorem traceB_level_bijective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {ℓ : ℕ} [Fact ℓ.Prime] (f : A →+ B)
    (hf : ∀ n, Function.Injective (TateModule.levelMap (p := ℓ) f n))
    (hA : ∀ n, Nat.card (TateModuleLevel ℓ A n) = (ℓ ^ n) ^ 2)
    (hB : ∀ n, Nat.card (TateModuleLevel ℓ B n) = (ℓ ^ n) ^ 2) :
    Function.Bijective (TateModule.mapLinearMap (p := ℓ) f) := by
  have hb (n : ℕ) : Function.Bijective (TateModule.levelMap (p := ℓ) f n) := by
    have hfin : Finite (TateModuleLevel ℓ B n) := (Nat.card_ne_zero.1 (by
      rw [hB]; exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero))).2
    exact (Nat.bijective_iff_injective_and_card _).2 ⟨hf n, (hA n).trans (hB n).symm⟩
  constructor
  · intro x y h
    apply TateModule.ext
    intro n
    apply hf n
    exact congrArg (TateModule.proj n) h
  · intro y
    choose x hx using fun n => (hb n).2 (TateModule.proj n y)
    have hc (n : ℕ) : tateModuleTransition ℓ A n (x (n + 1)) = x n := by
      apply hf n
      apply Subtype.ext
      change f (ℓ • (x (n + 1) : A)) = f (x n : A)
      rw [map_nsmul]
      rw [← TateModule.levelMap_apply (p := ℓ) f (n + 1), hx (n + 1),
        ← TateModule.levelMap_apply (p := ℓ) f n, hx n]
      exact congrArg Subtype.val (TateModule.proj_succ y n)
    refine ⟨TateModule.mk x hc, TateModule.ext fun n => ?_⟩
    exact hx n

open scoped Classical in
private theorem traceB_charpolyRev_of_intertwining {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (b : Module.Basis (Fin 2) R M) (b' : Module.Basis (Fin 2) R N)
    (e : M ≃ₗ[R] N) (f : Module.End R M) (g : Module.End R N)
    (h : ∀ x, e (f x) = g (e x)) :
    (LinearMap.toMatrix b b f).charpolyRev = (LinearMap.toMatrix b' b' g).charpolyRev := by
  have : Module.Free R M := Module.Free.of_basis b
  have : Module.Finite R M := Module.Finite.of_basis b
  have : Module.Free R N := Module.Free.of_basis b'
  have : Module.Finite R N := Module.Finite.of_basis b'
  have hg : e.conj f = g := by
    apply LinearMap.ext
    intro y
    rw [LinearEquiv.conj_apply_apply, h, e.apply_symm_apply]
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix, ← hg, LinearEquiv.charpoly_conj]

open scoped Classical in
private theorem traceB_reduction_some {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {W : WeierstrassCurve K} [W.IsIntegral v.valuationSubring]
    [(W.integralModel v.valuationSubring).IsElliptic]
    {x y : K} (h : W.toAffine.Nonsingular x y) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    ∃ h', Affine.Point.reductionHom v (Affine.Point.some x y h) =
      Affine.Point.some (residue _ ⟨x, (v.mem_valuationSubring_iff _).2 hx⟩)
        (residue _ ⟨y, (v.mem_valuationSubring_iff _).2 hy⟩) h' := by
  classical
  let O := v.valuationSubring
  let a : O := ⟨x, (v.mem_valuationSubring_iff _).2 hx⟩
  let b : O := ⟨y, (v.mem_valuationSubring_iff _).2 hy⟩
  let U := W.integralModel O
  have hu : U.toAffine.Equation a b := by
    apply (U.toAffine.map_equation (FaithfulSMul.algebraMap_injective O K) a b).1
    change (U⁄K).toAffine.Equation x y
    rw [baseChange_integralModel_eq O W]
    exact h.1
  let V := U.map (residue O)
  have h' : V.toAffine.Nonsingular (residue O a) (residue O b) :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero (W := V)
      (V.isUnit_Δ.ne_zero)).1 (hu.map (residue O))
  exact ⟨h', Affine.Point.reductionHom_some_of_valuation_le_one v h hx h'⟩

open scoped Classical in
private def traceB_transport {K L : Type*} [Field K] [Field L]
    (W : WeierstrassCurve K) (V : WeierstrassCurve L) (e : K ≃+* L)
    (h : W.map e.toRingHom = V) : W.toAffine.Point →+ V.toAffine.Point :=
  h ▸ AddMonoidHom.mk' (Affine.Point.mapAlong e.toRingHom e.injective)
    (Affine.Point.mapAlong_add e.toRingHom e.injective)

open scoped Classical in
private theorem traceB_transport_some {K L : Type*} [Field K] [Field L]
    (W : WeierstrassCurve K) (V : WeierstrassCurve L) (e : K ≃+* L)
    (h : W.map e.toRingHom = V) {x y : K} (hxy : W.toAffine.Nonsingular x y) :
    ∃ h', traceB_transport W V e h (Affine.Point.some x y hxy) =
      Affine.Point.some (e x) (e y) h' := by
  subst V
  exact ⟨_, Affine.Point.mapAlong_some e.toRingHom e.injective hxy⟩

open scoped Classical in
private theorem traceB_transport_injective {K L : Type*} [Field K] [Field L]
    (W : WeierstrassCurve K) (V : WeierstrassCurve L) (e : K ≃+* L)
    (h : W.map e.toRingHom = V) : Function.Injective (traceB_transport W V e h) := by
  subst V
  exact Affine.Point.mapAlong_injective e.toRingHom e.injective

open scoped Classical in
private theorem traceB_frob_compat {E : WeierstrassCurve ℚ} {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation Qbar Γ)
    [(E⁄Qbar).IsIntegral w.valuationSubring]
    [((E⁄Qbar).integralModel w.valuationSubring).IsElliptic]
    {p : ℕ} [Fact p.Prime] {V : WeierstrassCurve (ZMod p)}
    (e : ResidueField w.valuationSubring ≃+* AlgebraicClosure (ZMod p))
    (he : (((E⁄Qbar).integralModel w.valuationSubring).map
        (residue w.valuationSubring)).map e.toRingHom = V⁄(AlgebraicClosure (ZMod p)))
    (σ : GQ) (hσ : IsArithFrob σ w.valuationSubring p)
    (σp : AlgebraicClosure (ZMod p) ≃ₐ[ZMod p] AlgebraicClosure (ZMod p))
    (hσp : ∀ x, σp x = x ^ p) :
    let r := (traceB_transport _ _ e he).comp (Affine.Point.reductionHom w)
    ∀ P : (E⁄Qbar).toAffine.Point,
      r (Affine.Point.map (W' := E) σ.toAlgHom P) =
        Affine.Point.map (W' := V) σp.toAlgHom (r P) := by
  classical
  let O := w.valuationSubring
  let τ : O.decompositionSubgroup ℚ := ⟨σ, hσ.1⟩
  let t := traceB_transport _ _ e he
  have hmem (x : Qbar) : w (σ x) ≤ 1 ↔ w x ≤ 1 := by
    rw [← w.mem_valuationSubring_iff, ← w.mem_valuationSubring_iff]
    exact ValuationSubring.decompositionSubgroup_apply_mem_iff O τ
  have hres (x : O) : e (residue O (τ • x)) = σp (e (residue O x)) := by
    have hs : τ • x - x ^ p ∈ maximalIdeal O := by
      apply (Valuation.mem_maximalIdeal_iff Qbar w).2
      change w ((↑(τ • x) : Qbar) - (x : Qbar) ^ p) < 1
      rw [ValuationSubring.coe_decompositionSubgroup_smul]
      exact (Valuation.mem_maximalIdeal_iff Qbar w).1
        ((ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1
          (hσ.2 x x.property)).choose_spec)
    have hz := (residue_eq_zero_iff _).2 hs
    rw [map_sub, map_pow, sub_eq_zero] at hz
    rw [hσp, hz, map_pow]
  intro r P
  rcases P with _ | ⟨x, y, h⟩
  · change r (Affine.Point.map (W' := E) σ.toAlgHom 0) =
      Affine.Point.map (W' := V) σp.toAlgHom (r 0)
    simp only [map_zero]
  rw [Affine.Point.map_some]
  have h' : (E⁄Qbar).toAffine.Nonsingular (σ x) (σ y) :=
    (Affine.baseChange_nonsingular E σ.toAlgHom.toRingHom.injective x y).2 h
  change t (Affine.Point.reductionHom (W := (E⁄Qbar).toAffine) w
      (Affine.Point.some (σ x) (σ y) h')) =
    Affine.Point.map (W' := V) σp.toAlgHom
      (t (Affine.Point.reductionHom w (Affine.Point.some x y h)))
  by_cases hx : w x ≤ 1
  · have hy := Affine.valuation_y_le_one_of_valuation_x_le_one w h.1 hx
    obtain ⟨hr, er⟩ := traceB_reduction_some w h hx hy
    obtain ⟨hs, es⟩ := traceB_reduction_some w h' ((hmem x).2 hx) ((hmem y).2 hy)
    have el := congrArg t es
    have er' := congrArg (fun Q => Affine.Point.map (W' := V) σp.toAlgHom (t Q)) er
    obtain ⟨_, ht⟩ := traceB_transport_some _ _ e he hr
    obtain ⟨_, ht'⟩ := traceB_transport_some _ _ e he hs
    refine el.trans (?_ : t _ = _) |>.trans er'.symm
    change traceB_transport _ _ e he _ = _
    rw [ht']
    change _ = Affine.Point.map (W' := V) σp.toAlgHom (traceB_transport _ _ e he _)
    rw [ht, Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hres ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩,
      hres ⟨y, (w.mem_valuationSubring_iff y).2 hy⟩⟩
  · have hσx : 1 < w (σ x) := lt_of_not_ge fun hle => hx ((hmem x).1 hle)
    have e₁ := Affine.Point.reductionHom_some_of_one_lt w h' hσx
    have e₂ := Affine.Point.reductionHom_some_of_one_lt w h (lt_of_not_ge hx)
    have zeroEq : t 0 = Affine.Point.map (W' := V) σp.toAlgHom (t 0) := by
      simp only [map_zero]
    exact (congrArg t e₁).trans <| zeroEq.trans <|
      (congrArg (fun Q => Affine.Point.map (W' := V) σp.toAlgHom (t Q)) e₂).symm

open scoped Classical in
private theorem traceB_reduction_injective {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {W : WeierstrassCurve K} [W.IsIntegral v.valuationSubring]
    [(W.integralModel v.valuationSubring).IsElliptic] {n : ℤ}
    (hn : (residue v.valuationSubring) (n : v.valuationSubring) ≠ 0)
    {P Q : W.toAffine.Point} (hP : n • P = 0) (hQ : n • Q = 0)
    (hPQ : Affine.Point.reductionHom v P = Affine.Point.reductionHom v Q) : P = Q := by
  apply sub_eq_zero.1
  apply traceB_no_kernel_torsion v hn
  · rw [smul_sub, hP, hQ, sub_self]
  · rw [map_sub, hPQ, sub_self]

open scoped Classical in
private theorem traceB_inertia {E : WeierstrassCurve ℚ} {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation Qbar Γ)
    [(E⁄Qbar).IsIntegral w.valuationSubring]
    [((E⁄Qbar).integralModel w.valuationSubring).IsElliptic]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : ResidueField w.valuationSubring) ≠ 0)
    (σ : w.valuationSubring.decompositionSubgroup ℚ)
    (hσ : σ ∈ w.valuationSubring.inertiaSubgroup ℚ) :
    E.tateModuleGaloisRepresentation ℓ (σ : GQ) = 1 := by
  apply LinearMap.ext
  intro x
  apply TateModule.ext
  intro n
  apply Subtype.ext
  rw [E.coe_proj_tateModuleGaloisRepresentation, Module.End.one_apply]
  let P : (E⁄Qbar).toAffine.Point := TateModule.proj n x
  let s := Affine.Point.map (W' := E) (σ : GQ).toAlgHom
  let k := ((ℓ ^ n : ℕ) : ℤ)
  have hP : k • P = 0 := (Submodule.mem_torsionBy_iff k P).1 (TateModule.proj n x).2
  have hs : k • s P = 0 := by rw [← map_zsmul, hP, map_zero]
  have hk : (residue w.valuationSubring) (k : w.valuationSubring) ≠ 0 := by
    simpa [k] using pow_ne_zero n hℓ
  exact traceB_reduction_injective w hk hs hP
    (Affine.Point.reductionHom_map_of_mem_inertiaSubgroup w hσ P)

open scoped Classical in
private theorem traceB_frob_charpoly {E : WeierstrassCurve ℚ} [E.IsElliptic] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation Qbar Γ)
    [(E⁄Qbar).IsIntegral w.valuationSubring]
    [((E⁄Qbar).integralModel w.valuationSubring).IsElliptic]
    {p : ℕ} [Fact p.Prime] {V : WeierstrassCurve (ZMod p)} [V.IsElliptic]
    (e : ResidueField w.valuationSubring ≃+* AlgebraicClosure (ZMod p))
    (he : (((E⁄Qbar).integralModel w.valuationSubring).map
        (residue w.valuationSubring)).map e.toRingHom = V⁄(AlgebraicClosure (ZMod p)))
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : ResidueField w.valuationSubring) ≠ 0)
    (σ : GQ) (hσ : IsArithFrob σ w.valuationSubring p)
    (σp : AlgebraicClosure (ZMod p) ≃ₐ[ZMod p] AlgebraicClosure (ZMod p))
    (hσp : ∀ x, σp x = x ^ p)
    (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateModule ℓ (E⁄Qbar).toAffine.Point))
    (b' : Module.Basis (Fin 2) ℤ_[ℓ]
      (TateModule ℓ (V⁄(AlgebraicClosure (ZMod p))).toAffine.Point)) :
    (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation ℓ σ)).charpolyRev =
      (LinearMap.toMatrix b' b' (V.tateModuleGaloisRepresentation ℓ σp)).charpolyRev := by
  classical
  let t := traceB_transport _ _ e he
  let r := t.comp (Affine.Point.reductionHom (W := (E⁄Qbar).toAffine) w)
  have hA (n : ℕ) : Nat.card (TateModuleLevel ℓ (E⁄Qbar).toAffine.Point n) = (ℓ ^ n) ^ 2 :=
    (E⁄Qbar).natCard_tateModuleLevel (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) n
  have hl' : (ℓ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    simpa only [map_natCast, map_zero] using e.injective.ne hℓ
  have hB (n : ℕ) :
      Nat.card (TateModuleLevel ℓ (V⁄(AlgebraicClosure (ZMod p))).toAffine.Point n) =
        (ℓ ^ n) ^ 2 := (V⁄(AlgebraicClosure (ZMod p))).natCard_tateModuleLevel hl' n
  have hinj (n : ℕ) : Function.Injective (TateModule.levelMap (p := ℓ) r n) := by
    intro P Q h
    have heq := congrArg Subtype.val h
    change t (Affine.Point.reductionHom w P) = t (Affine.Point.reductionHom w Q) at heq
    have hred := traceB_transport_injective _ _ e he heq
    have hk : (residue w.valuationSubring) (((ℓ ^ n : ℕ) : ℤ) : w.valuationSubring) ≠ 0 := by
      simpa using pow_ne_zero n hℓ
    exact Subtype.ext (traceB_reduction_injective w hk P.2 Q.2 hred)
  let Φ := LinearEquiv.ofBijective _ (traceB_level_bijective r hinj hA hB)
  apply traceB_charpolyRev_of_intertwining b b' Φ
  intro x
  apply TateModule.ext
  intro n
  apply Subtype.ext
  change r (TateModule.proj n (E.tateModuleGaloisRepresentation ℓ σ x)) =
    (TateModule.proj n (V.tateModuleGaloisRepresentation ℓ σp (Φ x)) :
      (V⁄(AlgebraicClosure (ZMod p))).toAffine.Point)
  rw [E.coe_proj_tateModuleGaloisRepresentation, V.coe_proj_tateModuleGaloisRepresentation]
  exact traceB_frob_compat w e he σ hσ σp hσp (TateModule.proj n x)

open scoped Classical in
private theorem traceB_specialize (A : WeierstrassCurve ℤ)
    [(A⁄ℚ).IsElliptic] {p : ℕ} [Fact p.Prime] [(A⁄(ZMod p)).IsElliptic]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : ZMod p) ≠ 0) (v : ValuationSubring Qbar)
    (hv : LiesOver v p) :
    (∀ σ ∈ v.inertiaSubgroup ℚ,
      (A⁄ℚ).tateModuleGaloisRepresentation (K := Qbar) ℓ (σ : GQ) = 1) ∧
    ∀ (σ : GQ), IsArithFrob σ v p →
      ∀ (σp : AlgebraicClosure (ZMod p) ≃ₐ[ZMod p] AlgebraicClosure (ZMod p)),
        (∀ x, σp x = x ^ p) →
        ∀ (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateModule ℓ ((A⁄ℚ)⁄Qbar).toAffine.Point))
          (b' : Module.Basis (Fin 2) ℤ_[ℓ]
            (TateModule ℓ ((A⁄(ZMod p))⁄(AlgebraicClosure (ZMod p))).toAffine.Point)),
          (LinearMap.toMatrix b b ((A⁄ℚ).tateModuleGaloisRepresentation ℓ σ)).charpolyRev =
            (LinearMap.toMatrix b' b'
              ((A⁄(ZMod p)).tateModuleGaloisRepresentation ℓ σp)).charpolyRev := by
  classical
  -- Generalize the place so the valuation ring is the one appearing in the reduction APIs.
  let w := v.valuation
  have hw : w.valuationSubring = v := v.valuationSubring_valuation
  revert hv
  rw [← hw]
  intro hv
  let O := w.valuationSubring
  let V := A⁄(ZMod p)
  let U := A⁄O
  let E := A⁄ℚ
  let e := traceB_residueEquiv O hv
  have hU : U⁄Qbar = E⁄Qbar := by
    change (A.map (Int.castRingHom O)).map (algebraMap O Qbar) =
      (A.map (Int.castRingHom ℚ)).map (algebraMap ℚ Qbar)
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    rw [RingHom.ext_int ((algebraMap O Qbar).comp (Int.castRingHom O))
      ((algebraMap ℚ Qbar).comp (Int.castRingHom ℚ))]
  have hV : (U.map (residue O)).map e.toRingHom = V⁄(AlgebraicClosure (ZMod p)) := by
    change ((A.map (Int.castRingHom O)).map (residue O)).map e.toRingHom =
      (A.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) _)
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    exact congrArg A.map (RingHom.ext_int _ _)
  have hUE : U.IsElliptic := by
    have hu₁ : ((U.map (residue O)).map e.toRingHom).IsElliptic := hV ▸ inferInstanceAs
      (V⁄(AlgebraicClosure (ZMod p))).IsElliptic
    have hu₂ : e.toRingHom ((residue O) U.Δ) ≠ 0 := by
      simpa only [map_Δ] using hu₁.isUnit.ne_zero
    exact ⟨(residue_ne_zero_iff_isUnit _).1 (fun h => hu₂ (by rw [h, map_zero]))⟩
  have hI : (E⁄Qbar).IsIntegral O := ⟨U, hU⟩
  have hmodel : (E⁄Qbar).integralModel O = U := integralModel_eq_of_baseChange_eq hU
  have hIE : ((E⁄Qbar).integralModel O).IsElliptic := hmodel.symm ▸ hUE
  have hV' : (((E⁄Qbar).integralModel O).map (residue O)).map e.toRingHom =
      V⁄(AlgebraicClosure (ZMod p)) := by rw [hmodel, hV]
  have hchar := traceB_charP O hv
  have hℓ' : (ℓ : ResidueField O) ≠ 0 := by
    intro h
    apply hℓ
    exact (ZMod.natCast_eq_zero_iff ℓ p).2 ((CharP.cast_eq_zero_iff _ p ℓ).1 h)
  exact ⟨fun σ hσ => traceB_inertia w hℓ' σ hσ,
    fun σ hσ σp hσp b b' => traceB_frob_charpoly w e hV' hℓ' σ hσ σp hσp b b'⟩

open ZInQ.Manuscript.PoleS12.HRankTwist.Local in
/-- Tate's finite-field Frobenius identity `TateThm2`, used only through its third clause at
`k = ZMod p`, implies Serre's good-prime statement `Serre1972Sec41Rem2`. That statement says `ρ_ℓ`
is unramified at `p` (this part is proved outright) and that
`det(1 − T·ρ_ℓ(σ)) = 1 − Tr(σ_p | T_ℓ(Ẽ_p))·T + p·T²`. -/
theorem traceB_serre1972Sec41Rem2_of_tateThm2 :
    ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2 →
    ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec41Rem2 := by
  classical
  intro hT E hE a₁ a₂ a₃ a₄ a₆ ha _ p hp _ hV ℓ hℓ hpℓ
  let A : WeierstrassCurve ℤ := ⟨a₁, a₂, a₃, a₄, a₆⟩
  have he : E = A⁄ℚ := WeierstrassCurve.ext ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  subst E
  have hV' : (A⁄(ZMod p)).IsElliptic := hV
  have hℓ0 : (ℓ : ZMod p) ≠ 0 := by
    intro h
    exact hpℓ (((Fact.out : ℓ.Prime).dvd_iff_eq (Fact.out : p.Prime).ne_one).1
      ((ZMod.natCast_eq_zero_iff ℓ p).1 h))
  refine ⟨fun v hv σ hσ => (traceB_specialize A hℓ0 v hv).1 σ hσ, ?_⟩
  intro v σ hv hσ σp hσp b b'
  refine ((traceB_specialize A hℓ0 v hv).2 σ hσ σp hσp b b').trans ?_
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hh := (hT (ZMod p) (A⁄(ZMod p)) ℓ hℓ0 σp
    (fun x => by rw [hcard]; exact hσp x) b').2.2
  rw [hcard] at hh
  exact hh

end ZInQ.SerreTate.TraceB
