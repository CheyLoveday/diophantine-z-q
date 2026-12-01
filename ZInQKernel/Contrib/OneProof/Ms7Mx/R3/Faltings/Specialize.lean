import ZInQKernel.Contrib.OneProof.HRankTwist.LocalPrints
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong

/-!
# Frobenius on the Tate module of a rational Weierstrass curve at a prime of good integral reduction

Let `E/ℚ` be a Weierstrass equation whose coefficients are `p`-integral and whose discriminant is
a `p`-adic unit, and let `Ẽ` be its reduction over `ZMod p` (`redCurve p E`). For a prime `ℓ ≠ p`,
a place `v` of `ℚ̄` above `p` and an arithmetic Frobenius `σ` at `v`, the reversed characteristic
polynomial of `σ` on `T_ℓ(E)` equals that of the Frobenius automorphism `x ↦ x^p` of `𝔽̄_p` on
`T_ℓ(Ẽ)` (`frobCharpolyRev_eq_redCurve`).

The proof is the argument of `ZInQ.SerreTate.TraceB` (module `SerreTate.TraceOfTate`), whose
helper lemmas are private there; they are reproduced below with the prefix `r3_`. The only change
is the final specialization: the equation may have rational `p`-integral coefficients (no global
integral or minimal model is required), which is what the comparison with Mathlib's
`WeierstrassCurve.LFunction` needs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R3

open IsLocalRing Polynomial WeierstrassCurve TauCeti PkgI4
open scoped WeierstrassCurve

theorem r3_mem_of_integral {K : Type*} [Field K]
    (v : ValuationSubring K) {x : K} (hx : IsIntegral v x) : x ∈ v := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx
  exact hy ▸ y.property

theorem r3_isAlgClosed_residue {K : Type*} [Field K] [IsAlgClosed K]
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
  have hxin : x ∈ v := r3_mem_of_integral v ⟨g, hgm, hx0⟩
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
theorem r3_no_kernel_torsion {K Γ : Type*} [Field K]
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
    (v.mem_valuationSubring_iff x).1 (r3_mem_of_integral O hxint)
  rcases (Affine.Point.reductionHom_eq_zero_iff v _).1 hred with h | h
  · exact h
  · rw [Affine.Point.xCoord_some] at h
    exact (h.not_ge hxle).elim

theorem r3_charP (v : ValuationSubring Qbar) {p : ℕ} [Fact p.Prime]
    (hv : LiesOver v p) : CharP (ResidueField v) p := by
  obtain ⟨hp, hpm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 hv
  have he : (p : v) = ⟨(p : Qbar), hp⟩ := by ext; rfl
  have hz : (p : ResidueField v) = 0 := by
    rw [← map_natCast (residue v), he]
    exact (residue_eq_zero_iff _).2 hpm
  exact ringChar.of_eq (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) hz)

theorem r3_residue_isAlgebraic (v : ValuationSubring Qbar) {p : ℕ}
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

def r3_residueEquiv (v : ValuationSubring Qbar) {p : ℕ} [Fact p.Prime]
    (hv : LiesOver v p) : ResidueField v ≃+* AlgebraicClosure (ZMod p) := by
  letI := r3_charP v hv
  letI := ZMod.algebra (ResidueField v) p
  letI : IsAlgClosure (ZMod p) (ResidueField v) :=
    ⟨r3_isAlgClosed_residue v, r3_residue_isAlgebraic v⟩
  exact (IsAlgClosure.equiv (ZMod p) (ResidueField v) (AlgebraicClosure (ZMod p))).toRingEquiv

open scoped Classical in
theorem r3_level_bijective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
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
theorem r3_charpolyRev_of_intertwining {R M N : Type*} [CommRing R]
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
theorem r3_reduction_some {K Γ : Type*} [Field K]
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
def r3_transport {K L : Type*} [Field K] [Field L]
    (W : WeierstrassCurve K) (V : WeierstrassCurve L) (e : K ≃+* L)
    (h : W.map e.toRingHom = V) : W.toAffine.Point →+ V.toAffine.Point :=
  h ▸ AddMonoidHom.mk' (Affine.Point.mapAlong e.toRingHom e.injective)
    (Affine.Point.mapAlong_add e.toRingHom e.injective)

open scoped Classical in
theorem r3_transport_some {K L : Type*} [Field K] [Field L]
    (W : WeierstrassCurve K) (V : WeierstrassCurve L) (e : K ≃+* L)
    (h : W.map e.toRingHom = V) {x y : K} (hxy : W.toAffine.Nonsingular x y) :
    ∃ h', r3_transport W V e h (Affine.Point.some x y hxy) =
      Affine.Point.some (e x) (e y) h' := by
  subst V
  exact ⟨_, Affine.Point.mapAlong_some e.toRingHom e.injective hxy⟩

open scoped Classical in
theorem r3_transport_injective {K L : Type*} [Field K] [Field L]
    (W : WeierstrassCurve K) (V : WeierstrassCurve L) (e : K ≃+* L)
    (h : W.map e.toRingHom = V) : Function.Injective (r3_transport W V e h) := by
  subst V
  exact Affine.Point.mapAlong_injective e.toRingHom e.injective

open scoped Classical in
theorem r3_frob_compat {E : WeierstrassCurve ℚ} {Γ : Type*}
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
    let r := (r3_transport _ _ e he).comp (Affine.Point.reductionHom w)
    ∀ P : (E⁄Qbar).toAffine.Point,
      r (Affine.Point.map (W' := E) σ.toAlgHom P) =
        Affine.Point.map (W' := V) σp.toAlgHom (r P) := by
  classical
  let O := w.valuationSubring
  let τ : O.decompositionSubgroup ℚ := ⟨σ, hσ.1⟩
  let t := r3_transport _ _ e he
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
    obtain ⟨hr, er⟩ := r3_reduction_some w h hx hy
    obtain ⟨hs, es⟩ := r3_reduction_some w h' ((hmem x).2 hx) ((hmem y).2 hy)
    have el := congrArg t es
    have er' := congrArg (fun Q => Affine.Point.map (W' := V) σp.toAlgHom (t Q)) er
    obtain ⟨_, ht⟩ := r3_transport_some _ _ e he hr
    obtain ⟨_, ht'⟩ := r3_transport_some _ _ e he hs
    refine el.trans (?_ : t _ = _) |>.trans er'.symm
    change r3_transport _ _ e he _ = _
    rw [ht']
    change _ = Affine.Point.map (W' := V) σp.toAlgHom (r3_transport _ _ e he _)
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
theorem r3_reduction_injective {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {W : WeierstrassCurve K} [W.IsIntegral v.valuationSubring]
    [(W.integralModel v.valuationSubring).IsElliptic] {n : ℤ}
    (hn : (residue v.valuationSubring) (n : v.valuationSubring) ≠ 0)
    {P Q : W.toAffine.Point} (hP : n • P = 0) (hQ : n • Q = 0)
    (hPQ : Affine.Point.reductionHom v P = Affine.Point.reductionHom v Q) : P = Q := by
  apply sub_eq_zero.1
  apply r3_no_kernel_torsion v hn
  · rw [smul_sub, hP, hQ, sub_self]
  · rw [map_sub, hPQ, sub_self]

open scoped Classical in
theorem r3_inertia {E : WeierstrassCurve ℚ} {Γ : Type*}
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
  exact r3_reduction_injective w hk hs hP
    (Affine.Point.reductionHom_map_of_mem_inertiaSubgroup w hσ P)

open scoped Classical in
theorem r3_frob_charpoly {E : WeierstrassCurve ℚ} [E.IsElliptic] {Γ : Type*}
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
  let t := r3_transport _ _ e he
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
    have hred := r3_transport_injective _ _ e he heq
    have hk : (residue w.valuationSubring) (((ℓ ^ n : ℕ) : ℤ) : w.valuationSubring) ≠ 0 := by
      simpa using pow_ne_zero n hℓ
    exact Subtype.ext (r3_reduction_injective w hk P.2 Q.2 hred)
  let Φ := LinearEquiv.ofBijective _ (r3_level_bijective r hinj hA hB)
  apply r3_charpolyRev_of_intertwining b b' Φ
  intro x
  apply TateModule.ext
  intro n
  apply Subtype.ext
  change r (TateModule.proj n (E.tateModuleGaloisRepresentation ℓ σ x)) =
    (TateModule.proj n (V.tateModuleGaloisRepresentation ℓ σp (Φ x)) :
      (V⁄(AlgebraicClosure (ZMod p))).toAffine.Point)
  rw [E.coe_proj_tateModuleGaloisRepresentation, V.coe_proj_tateModuleGaloisRepresentation]
  exact r3_frob_compat w e he σ hσ σp hσp (TateModule.proj n x)

/-! ## `p`-integral rational numbers and their reductions -/

/-- The reduction modulo `p` of a rational number, `num · den⁻¹` in `ZMod p`; it is the residue
class of the number when `p ∤ den`. -/
def redQ (p : ℕ) (x : ℚ) : ZMod p := (x.num : ZMod p) * ((x.den : ℕ) : ZMod p)⁻¹

/-- The coefficientwise reduction modulo `p` of a Weierstrass equation over `ℚ`. -/
def redCurve (p : ℕ) (E : WeierstrassCurve ℚ) : WeierstrassCurve (ZMod p) :=
  ⟨redQ p E.a₁, redQ p E.a₂, redQ p E.a₃, redQ p E.a₄, redQ p E.a₆⟩

/-- `E` has `p`-integral coefficients and a discriminant that is a `p`-adic unit. -/
structure IntegralUnitAt (E : WeierstrassCurve ℚ) (p : ℕ) : Prop where
  den₁ : ¬ p ∣ E.a₁.den
  den₂ : ¬ p ∣ E.a₂.den
  den₃ : ¬ p ∣ E.a₃.den
  den₄ : ¬ p ∣ E.a₄.den
  den₆ : ¬ p ∣ E.a₆.den
  numΔ : ¬ (p : ℤ) ∣ E.Δ.num
  denΔ : ¬ p ∣ E.Δ.den

/-- In a local ring in which `p` is not a unit, every integer prime to `p` is a unit. -/
theorem isUnit_intCast_of_not_dvd {A : Type*} [CommRing A] [IsLocalRing A] {p : ℕ}
    [Fact p.Prime] (hp : (p : A) ∈ maximalIdeal A) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) :
    IsUnit (n : A) := by
  have hirr : Irreducible (p : ℤ) :=
    (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).irreducible
  obtain ⟨a, b, hab⟩ := (Irreducible.coprime_iff_not_dvd hirr).2 hn
  have h := congrArg (Int.cast : ℤ → A) hab
  push_cast at h
  have hm : (a : A) * (p : A) ∈ maximalIdeal A := Ideal.mul_mem_left _ _ hp
  have hu : IsUnit (1 - (a : A) * (p : A)) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((IsLocalRing.mem_maximalIdeal _).1 hm)
  have hbn : (b : A) * (n : A) = 1 - (a : A) * (p : A) := by rw [← h]; ring
  rw [← hbn] at hu
  exact isUnit_of_mul_isUnit_right hu

/-- The natural-number form of `isUnit_intCast_of_not_dvd`. -/
theorem isUnit_natCast_of_not_dvd {A : Type*} [CommRing A] [IsLocalRing A] {p : ℕ}
    [Fact p.Prime] (hp : (p : A) ∈ maximalIdeal A) {n : ℕ} (hn : ¬ p ∣ n) :
    IsUnit (n : A) := by
  have h := isUnit_intCast_of_not_dvd hp (n := (n : ℤ)) (by exact_mod_cast hn)
  simpa only [Int.cast_natCast] using h

/-- A `p`-integral rational number lifts to a local ring in which `p` is not a unit, inside any
field of characteristic zero containing it. -/
theorem exists_lift_rat {A L : Type*} [CommRing A] [IsLocalRing A] [Field L] [CharZero L]
    [Algebra A L] {p : ℕ} [Fact p.Prime] (hp : (p : A) ∈ maximalIdeal A) {x : ℚ}
    (hx : ¬ p ∣ x.den) :
    ∃ y : A, algebraMap A L y = (x : L) ∧ y * (x.den : A) = (x.num : A) := by
  have hd : IsUnit ((x.den : ℕ) : A) := isUnit_natCast_of_not_dvd hp hx
  refine ⟨(x.num : A) * ↑hd.unit⁻¹, ?_, ?_⟩
  · have h1 : algebraMap A L (↑hd.unit⁻¹) * (x.den : L) = 1 := by
      rw [← map_natCast (algebraMap A L), ← map_mul, IsUnit.val_inv_mul, map_one]
    rw [map_mul, map_intCast, eq_inv_of_mul_eq_one_left h1, Rat.cast_def, div_eq_mul_inv]
  · rw [mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- The value of a ring homomorphism to a field at a lift `y` with `y · d = n`, `d` a unit. -/
theorem ringHom_eq_of_mul_eq {A F : Type*} [CommRing A] [Field F] (g : A →+* F) {y : A}
    {n : ℤ} {d : ℕ} (hyd : y * (d : A) = (n : A)) (hd : IsUnit (d : A)) :
    g y = (n : F) * (d : F)⁻¹ := by
  have hgd : (d : F) ≠ 0 := by
    have h := hd.map g
    rw [map_natCast] at h
    exact h.ne_zero
  have h := congrArg g hyd
  rw [map_mul, map_natCast, map_intCast] at h
  rw [← h, mul_assoc, mul_inv_cancel₀ hgd, mul_one]

/-- The value of `algebraMap (ZMod p) F` at a reduction `redQ p x`. -/
theorem algebraMap_redQ (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (x : ℚ) :
    algebraMap (ZMod p) F (redQ p x) = (x.num : F) * (x.den : F)⁻¹ := by
  rw [redQ, map_mul, map_intCast]
  exact congrArg _ ((map_inv₀ (algebraMap (ZMod p) F) ((x.den : ℕ) : ZMod p)).trans
    (congrArg _ (map_natCast _ _)))

/-! ## The Frobenius polynomial at a prime of good integral reduction -/

open scoped Classical in
/-- **Frobenius on `T_ℓ(E)` versus the Frobenius automorphism on `T_ℓ(Ẽ)`.** For `E/ℚ` with
`p`-integral coefficients and a `p`-adic unit discriminant, a prime `ℓ` with `ℓ ≠ p` in `ZMod p`,
a place `v` of `ℚ̄` above `p`, an arithmetic Frobenius `σ` at `v` and the Frobenius automorphism
`σ_p` of `𝔽̄_p`, the reversed characteristic polynomials of `σ` on `T_ℓ(E)` and of `σ_p` on
`T_ℓ(redCurve p E)` agree (in any `ℤ_ℓ`-bases). -/
theorem frobCharpolyRev_eq_redCurve (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ}
    [Fact p.Prime] (hE : IntegralUnitAt E p) [(redCurve p E).IsElliptic]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : ZMod p) ≠ 0) (v : ValuationSubring Qbar)
    (hv : LiesOver v p) (σ : GQ) (hσ : IsArithFrob σ v p)
    (σp : AlgebraicClosure (ZMod p) ≃ₐ[ZMod p] AlgebraicClosure (ZMod p))
    (hσp : ∀ x, σp x = x ^ p)
    (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateModule ℓ (E⁄Qbar).toAffine.Point))
    (b' : Module.Basis (Fin 2) ℤ_[ℓ]
      (TateModule ℓ ((redCurve p E)⁄(AlgebraicClosure (ZMod p))).toAffine.Point)) :
    (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation ℓ σ)).charpolyRev =
      (LinearMap.toMatrix b' b'
        ((redCurve p E).tateModuleGaloisRepresentation ℓ σp)).charpolyRev := by
  classical
  let w := v.valuation
  have hw : w.valuationSubring = v := v.valuationSubring_valuation
  revert hv hσ
  rw [← hw]
  intro hv hσ
  let O := w.valuationSubring
  have hpO : (p : O) ∈ maximalIdeal O := by
    obtain ⟨h, hm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 hv
    have he : (p : O) = ⟨(p : Qbar), h⟩ := by ext; rfl
    rw [he]
    exact hm
  obtain ⟨y₁, hy₁, hd₁⟩ := exists_lift_rat (L := Qbar) hpO hE.den₁
  obtain ⟨y₂, hy₂, hd₂⟩ := exists_lift_rat (L := Qbar) hpO hE.den₂
  obtain ⟨y₃, hy₃, hd₃⟩ := exists_lift_rat (L := Qbar) hpO hE.den₃
  obtain ⟨y₄, hy₄, hd₄⟩ := exists_lift_rat (L := Qbar) hpO hE.den₄
  obtain ⟨y₆, hy₆, hd₆⟩ := exists_lift_rat (L := Qbar) hpO hE.den₆
  obtain ⟨yΔ, hyΔ, hdΔ⟩ := exists_lift_rat (L := Qbar) hpO hE.denΔ
  let U : WeierstrassCurve O := ⟨y₁, y₂, y₃, y₄, y₆⟩
  have hU : U⁄Qbar = E⁄Qbar := by
    ext
    · change algebraMap O Qbar y₁ = algebraMap ℚ Qbar E.a₁
      rw [hy₁, eq_ratCast]
    · change algebraMap O Qbar y₂ = algebraMap ℚ Qbar E.a₂
      rw [hy₂, eq_ratCast]
    · change algebraMap O Qbar y₃ = algebraMap ℚ Qbar E.a₃
      rw [hy₃, eq_ratCast]
    · change algebraMap O Qbar y₄ = algebraMap ℚ Qbar E.a₄
      rw [hy₄, eq_ratCast]
    · change algebraMap O Qbar y₆ = algebraMap ℚ Qbar E.a₆
      rw [hy₆, eq_ratCast]
  have : (E⁄Qbar).IsIntegral O := ⟨⟨U, hU.symm⟩⟩
  have hmodel : (E⁄Qbar).integralModel O = U := integralModel_eq_of_baseChange_eq hU
  have hUΔ : U.Δ = yΔ := by
    apply FaithfulSMul.algebraMap_injective O Qbar
    have h1 : (U⁄Qbar).Δ = algebraMap O Qbar U.Δ := by
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have h2 : (E⁄Qbar).Δ = algebraMap ℚ Qbar E.Δ := by
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [← h1, hU, h2, eq_ratCast, hyΔ]
  have hΔunit : IsUnit U.Δ := by
    rw [hUΔ]
    have hn : IsUnit ((E.Δ.num : ℤ) : O) := isUnit_intCast_of_not_dvd hpO hE.numΔ
    rw [← hdΔ] at hn
    exact isUnit_of_mul_isUnit_left hn
  have : ((E⁄Qbar).integralModel O).IsElliptic := by
    have hUE : U.IsElliptic := ⟨hΔunit⟩
    exact hmodel ▸ hUE
  let e := r3_residueEquiv O hv
  let g : O →+* AlgebraicClosure (ZMod p) := e.toRingHom.comp (residue O)
  have hg (y : O) {x : ℚ} (hx : ¬ p ∣ x.den) (hyx : y * (x.den : O) = (x.num : O)) :
      e.toRingHom (residue O y) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (redQ p x) := by
    rw [algebraMap_redQ]
    exact ringHom_eq_of_mul_eq g hyx (isUnit_natCast_of_not_dvd hpO hx)
  have hV : (((E⁄Qbar).integralModel O).map (residue O)).map e.toRingHom =
      (redCurve p E)⁄(AlgebraicClosure (ZMod p)) := by
    rw [hmodel]
    ext
    · exact hg y₁ hE.den₁ hd₁
    · exact hg y₂ hE.den₂ hd₂
    · exact hg y₃ hE.den₃ hd₃
    · exact hg y₄ hE.den₄ hd₄
    · exact hg y₆ hE.den₆ hd₆
  have hchar := r3_charP O hv
  have hℓ' : (ℓ : ResidueField O) ≠ 0 := by
    intro h
    apply hℓ
    exact (ZMod.natCast_eq_zero_iff ℓ p).2 ((CharP.cast_eq_zero_iff _ p ℓ).1 h)
  exact r3_frob_charpoly w e hV hℓ' σ hσ σp hσp b b'

end ZInQ.Contrib.OneProof.Ms7Mx.R3
