import ZInQKernel.Contrib.OneProof.RC.CMBranch.OrbitRational
import ZInQKernel.Contrib.OneProof.RC.CMBranch.Generic

/-! The Galois-point lemma: a field automorphism fixing `j(τ)` moves the values at `τ` of finitely
many holomorphic level-`N` functions with a common denominator in `ℚ[j]`, together with `j(Nτ)`,
to their values at one common translate `γτ`. -/

noncomputable section

open Filter Topology Function UpperHalfPlane Polynomial Matrix ModularCurve IntermediateField
open scoped MatrixGroups
open ZInQ.Manuscript.RC.ModFnField ZInQ.Manuscript.RC.ModFnClassify

namespace ZInQ.Manuscript.RC.CMBranch

/-- A holomorphic level-`N` function with growth at every cusp, realized by a rational series of the
level-`N` field. -/
structure LevelFn (N : ℕ) [NeZero N] where
  /-- The function on the upper half-plane. -/
  g : ℂ → ℂ
  /-- Its rational expansion at the cusp. -/
  s : LaurentSeries ℚ
  analytic : AnalyticOnNhd ℂ g upperDomain
  invariant : LevelInvariant N g
  growth : ∀ σ : SL(2, ℤ), CuspGrowth 1 (fun τ => g (σ • τ : ℍ))
  realizes : Realizes (complexify s) (fun τ => g τ)
  mem : s ∈ modularFunctionField N

theorem cuspGrowth_add {f g : ℍ → ℂ} (hf : CuspGrowth 1 f) (hg : CuspGrowth 1 g) :
    CuspGrowth 1 (fun τ => f τ + g τ) := by
  have h := cuspGrowth_sub one_pos hf (cuspGrowth_sub one_pos (cuspGrowth_const 0) hg)
  have he : (fun τ => f τ - (0 - g τ)) = fun τ => f τ + g τ := by
    funext τ
    ring
  rwa [he] at h

theorem cuspGrowth_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, CuspGrowth 1 (f i)) : CuspGrowth 1 (fun τ => ∑ i ∈ s, f i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cuspGrowth_const (h := 1) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact cuspGrowth_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem realizes_natCast_pow (x n : ℕ) :
    Realizes ((x : LaurentSeries ℂ) ^ n) (fun _ => (x : ℂ) ^ n) := by
  have h := Realizes.const ((x : ℂ) ^ n)
  rwa [map_pow, map_natCast] at h

/-- `p(j)` has growth at every cusp. -/
theorem cuspGrowth_polyJ (p : ℂ[X]) : CuspGrowth 1 (fun τ : ℍ => p.eval (jFunction τ)) := by
  have hj : CuspGrowth 1 (fun τ : ℍ => jFunction τ) :=
    cuspGrowth_root_of_monic (X - C X) (monic_X_sub_C X) fun τ => by simp [IsRoot]
  induction p using Polynomial.induction_on with
  | C a => simpa using cuspGrowth_const (h := 1) a
  | add p q hp hq => simpa using cuspGrowth_add hp hq
  | monomial n a ih =>
    have h := cuspGrowth_mul ih hj
    simp only [eval_mul, eval_C, eval_pow, eval_X] at h ⊢
    simpa only [pow_succ, mul_assoc] using h

namespace LevelFn

variable {N : ℕ} [NeZero N]

/-- `j(Nτ)` as a level function. -/
def jN (N : ℕ) [NeZero N] : LevelFn N where
  g := jNFunction N
  s := jqN N
  analytic := X0Model.analyticOn_jN N
  invariant := jNFunction_invariant N
  growth := jN_translate_growth N
  realizes := by rw [complexify_jqN]; exact realizes_jN N
  mem := jqN_mem N

theorem aeval_jq_mem (p : ℚ[X]) : aeval jq p ∈ modularFunctionField N :=
  Algebra.adjoin_le (S := (modularFunctionField N).toSubalgebra)
    (Set.singleton_subset_iff.mpr (jq_mem N)) (p.aeval_mem_adjoin_singleton ℚ jq)

/-- `p(j) · a` for a rational polynomial `p`. -/
def polyJMul (p : ℚ[X]) (a : LevelFn N) : LevelFn N where
  g := fun z => (p.map (Rat.castHom ℂ)).eval (jFunction z) * a.g z
  s := aeval jq p * a.s
  analytic := fun z hz => (polyJ_analytic _ z hz).mul (a.analytic z hz)
  invariant := fun σ hσ τ => by simp only [jFunction_invariant σ τ, a.invariant σ hσ τ]
  growth := fun σ => by
    have he : (fun τ : ℍ => (p.map (Rat.castHom ℂ)).eval (jFunction (σ • τ : ℍ)) *
        a.g (σ • τ : ℍ)) = fun τ : ℍ => (p.map (Rat.castHom ℂ)).eval (jFunction τ) *
        a.g (σ • τ : ℍ) := funext fun τ => by rw [jFunction_invariant σ τ]
    rw [he]
    exact cuspGrowth_mul (cuspGrowth_polyJ _) (a.growth σ)
  realizes := by
    rw [map_mul, complexify_aeval, complexify_jq]
    exact (realizes_complexPolynomial realizes_j _).mul a.realizes
  mem := mul_mem (aeval_jq_mem p) a.mem

/-- The generic combination `Σ_k x^k a_k + x^(m+1) b`. -/
def generic (m : ℕ) (a : Fin (m + 1) → LevelFn N) (b : LevelFn N) (x : ℕ) : LevelFn N where
  g := fun z => (∑ k : Fin (m + 1), (x : ℂ) ^ (k : ℕ) * (a k).g z) + (x : ℂ) ^ (m + 1) * b.g z
  s := genericMember b.s m (fun k => (a k).s) x
  analytic := by
    intro z hz
    refine AnalyticAt.add ?_ (analyticAt_const.mul (b.analytic z hz))
    have := Finset.analyticOnNhd_sum (𝕜 := ℂ) (s := upperDomain) Finset.univ
      (f := fun (k : Fin (m + 1)) (w : ℂ) => (x : ℂ) ^ (k : ℕ) * (a k).g w)
      (fun k _ w hw => analyticAt_const.mul ((a k).analytic w hw))
    rw [Finset.sum_fn] at this
    exact this z hz
  invariant := by
    intro σ hσ τ
    simp only [(a _).invariant σ hσ τ, b.invariant σ hσ τ]
  growth := by
    intro σ
    refine cuspGrowth_add ?_ (cuspGrowth_mul (cuspGrowth_const _) (b.growth σ))
    exact cuspGrowth_sum Finset.univ _ fun k _ =>
      cuspGrowth_mul (cuspGrowth_const _) ((a k).growth σ)
  realizes := by
    simp only [genericMember, map_add, map_sum, map_mul, map_pow, map_natCast]
    refine Realizes.add ?_ ((realizes_natCast_pow x (m + 1)).mul b.realizes)
    exact realizes_finsetSum Finset.univ fun k _ =>
      (realizes_natCast_pow x k).mul (a k).realizes
  mem := by
    refine add_mem (sum_mem fun k _ => mul_mem (pow_mem (_root_.natCast_mem _ x) _) (a k).mem)
      (mul_mem (pow_mem (_root_.natCast_mem _ x) _) b.mem)

end LevelFn

/-- Coefficients of `∏ (X - u v_i)` against `∏ (X - v_i)`. -/
theorem coeff_prod_X_sub_C_mul {ι : Type*} (s : Finset ι) (v : ι → ℂ) (u : ℂ) (k : ℕ) :
    (∏ i ∈ s, (X - C (u * v i))).coeff k * u ^ k =
      u ^ s.card * (∏ i ∈ s, (X - C (v i))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    by_cases hk : k = 0
    · simp [hk]
    · simp [coeff_one, hk]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      mul_comm (X - C (u * v a)), mul_comm (X - C (v a))]
    cases k with
    | zero =>
      have h0 := ih 0
      simp only [pow_zero, mul_one] at h0
      simp only [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, pow_zero,
        mul_one]
      linear_combination (-(u * v a)) * h0
    | succ k =>
      rw [coeff_mul_X_sub_C, coeff_mul_X_sub_C]
      linear_combination u * ih k - u * v a * ih (k + 1)

/-- Holomorphic level-`N` functions `g_k` with a common denominator: each `Q(j) · g_k` is a level
function. -/
structure SecFamily (N : ℕ) [NeZero N] (m : ℕ) where
  /-- The functions. -/
  g : Fin (m + 1) → ℂ → ℂ
  analytic : ∀ k, AnalyticOnNhd ℂ (g k) upperDomain
  invariant : ∀ k, LevelInvariant N (g k)
  /-- The common denominator. -/
  den : ℚ[X]
  den_ne : den ≠ 0
  /-- The numerators. -/
  num : Fin (m + 1) → LevelFn N
  num_eq : ∀ k, ∀ z ∈ upperDomain,
    (num k).g z = (den.map (Rat.castHom ℂ)).eval (jFunction z) * g k z

namespace SecFamily

variable {N m : ℕ} [NeZero N] (F : SecFamily N m)

/-- The combination `Σ_k x^k g_k + x^(m+1) j(Nτ)`. -/
def combo (x : ℕ) : ℂ → ℂ := fun z =>
  (∑ k : Fin (m + 1), (x : ℂ) ^ (k : ℕ) * F.g k z) + (x : ℂ) ^ (m + 1) * jNFunction N z

theorem combo_analytic (x : ℕ) : AnalyticOnNhd ℂ (F.combo x) upperDomain := by
  intro z hz
  refine AnalyticAt.add ?_ (analyticAt_const.mul (X0Model.analyticOn_jN N z hz))
  have := Finset.analyticOnNhd_sum (𝕜 := ℂ) (s := upperDomain) Finset.univ
    (f := fun (k : Fin (m + 1)) (w : ℂ) => (x : ℂ) ^ (k : ℕ) * F.g k w)
    (fun k _ w hw => analyticAt_const.mul (F.analytic k w hw))
  rw [Finset.sum_fn] at this
  exact this z hz

theorem combo_invariant (x : ℕ) : LevelInvariant N (F.combo x) := by
  intro σ hσ τ
  simp only [combo, F.invariant _ σ hσ τ, jNFunction_invariant N σ hσ τ]

/-- The numerator `Q(j) · combo`, a level function. -/
def numCombo (x : ℕ) : LevelFn N :=
  LevelFn.generic m F.num (LevelFn.polyJMul F.den (LevelFn.jN N)) x

theorem numCombo_eq (x : ℕ) (z : ℂ) (hz : z ∈ upperDomain) :
    (F.numCombo x).g z = (F.den.map (Rat.castHom ℂ)).eval (jFunction z) * F.combo x z := by
  simp only [numCombo, LevelFn.generic, LevelFn.polyJMul, LevelFn.jN, combo, mul_add,
    Finset.mul_sum, F.num_eq _ z hz]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · ring

theorem orbitCoeff_numCombo (x : ℕ) (τ : ℍ) (k : ℕ) :
    (orbitPoly (F.numCombo x).invariant τ).coeff k *
        ((F.den.map (Rat.castHom ℂ)).eval (jFunction τ)) ^ k =
      ((F.den.map (Rat.castHom ℂ)).eval (jFunction τ)) ^ Nat.card (LevelCosets N) *
        (orbitPoly (F.combo_invariant x) τ).coeff k := by
  classical
  let := Fintype.ofFinite (LevelCosets N)
  have hv (c : LevelCosets N) : orbitValue (F.numCombo x).invariant c τ =
      (F.den.map (Rat.castHom ℂ)).eval (jFunction τ) * orbitValue (F.combo_invariant x) c τ := by
    induction c using Quotient.inductionOn with
    | _ σ =>
      change (F.numCombo x).g (σ • τ : ℍ) = _ * F.combo x (σ • τ : ℍ)
      rw [F.numCombo_eq x _ (σ • τ).im_pos, jFunction_invariant σ τ]
  unfold orbitPoly
  simp only [hv]
  rw [coeff_prod_X_sub_C_mul, Finset.card_univ, Nat.card_eq_fintype_card]

/-- For a generating combination, the orbit coefficients at `τ` lie in `ℚ(j(τ))`. -/
theorem orbitCoeff_mem (x : ℕ)
    (hgen : jqN N ∈ IntermediateField.adjoin ℚ ({jq, (F.numCombo x).s} : Set (LaurentSeries ℚ)))
    (τ : ℍ) (k : ℕ) :
    (orbitPoly (F.combo_invariant x) τ).coeff k ∈
      IntermediateField.adjoin ℚ ({X0Model.analyticJ τ} : Set ℂ) := by
  set H := F.numCombo x
  have hmer : MeromorphicOn H.g upperDomain := fun z hz => (H.analytic z hz).meromorphicAt
  have ha' : ∀ σ : SL(2, ℤ), ∀ᶠ z : ℂ in comap Complex.im atTop,
      DifferentiableAt ℂ (fun w => H.g (σ • ofComplex w : ℍ)) z := fun σ =>
    ((eventually_gt_atTop (0 : ℝ)).comap Complex.im).mono fun z hz =>
      (translate_analytic H.analytic σ z hz).differentiableAt
  obtain ⟨b, hb, hR⟩ := orbitCoeff_realized_rat hmer H.invariant ha' H.growth H.realizes H.mem hgen k
  obtain ⟨P, D, hD, hid⟩ := identity_of_realized (orbitCoeff_analytic H.analytic H.invariant k) hb
    (hR.mono fun τ hτ => by simpa only [ofComplex_apply] using hτ)
  suffices hid' : ∀ z ∈ upperDomain, (orbitPoly (F.combo_invariant x) (ofComplex z)).coeff k *
      ((F.den ^ Nat.card (LevelCosets N) * D).map (Rat.castHom ℂ)).eval (jFunction z) =
      ((F.den ^ k * P).map (Rat.castHom ℂ)).eval (jFunction z) by
    simpa only [ofComplex_apply] using mem_adjoin_of_identity
      (orbitCoeff_analytic (F.combo_analytic x) (F.combo_invariant x) k)
      (mul_ne_zero (pow_ne_zero _ F.den_ne) hD) hid' τ
  intro z hz
  have h1 := hid z hz
  have h2 := F.orbitCoeff_numCombo x (ofComplex z) k
  simp only [jFunction, ofComplex_apply] at h1 h2 ⊢
  simp only [Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow]
  linear_combination (D.map (Rat.castHom ℂ)).eval (X0Model.analyticJ (ofComplex z)) * h2.symm +
    ((F.den.map (Rat.castHom ℂ)).eval (X0Model.analyticJ (ofComplex z))) ^ k * h1

end SecFamily

/-- A generator of `ℚ(j(q))(γ)` over `ℚ(j(q))` gives the rational adjunction statement. -/
theorem mem_adjoin_pair_of_mem_ratJ_adjoin {N : ℕ} [NeZero N] {γ : LaurentSeries ℚ}
    (h : jqN N ∈ ratJField⟮γ⟯) :
    jqN N ∈ IntermediateField.adjoin ℚ ({jq, γ} : Set (LaurentSeries ℚ)) := by
  let S := IntermediateField.adjoin ℚ ({jq, γ} : Set (LaurentSeries ℚ))
  have hJS : ratJField ≤ S := IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _))
  let T : IntermediateField ratJField (LaurentSeries ℚ) :=
    S.toSubfield.toIntermediateField fun x => hJS x.2
  have hle : ratJField⟮γ⟯ ≤ T := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)
  exact hle h

/-- The elements of `K` fixed by `σ`, as an intermediate field of `ℂ`. -/
def fixedIn (K : IntermediateField ℚ ℂ) (σ : K ≃ₐ[ℚ] K) : IntermediateField ℚ ℂ where
  carrier := {y | ∃ h : y ∈ K, σ ⟨y, h⟩ = ⟨y, h⟩}
  mul_mem' := by
    rintro a b ⟨ha, hsa⟩ ⟨hb, hsb⟩
    refine ⟨K.mul_mem ha hb, ?_⟩
    have : (⟨a * b, K.mul_mem ha hb⟩ : K) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul, hsa, hsb]
  one_mem' := ⟨K.one_mem, by
    have : (⟨1, K.one_mem⟩ : K) = 1 := rfl
    rw [this, map_one]⟩
  add_mem' := by
    rintro a b ⟨ha, hsa⟩ ⟨hb, hsb⟩
    refine ⟨K.add_mem ha hb, ?_⟩
    have : (⟨a + b, K.add_mem ha hb⟩ : K) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add, hsa, hsb]
  zero_mem' := ⟨K.zero_mem, by
    have : (⟨0, K.zero_mem⟩ : K) = 0 := rfl
    rw [this, map_zero]⟩
  algebraMap_mem' := fun r => by
    refine ⟨K.algebraMap_mem r, ?_⟩
    have : (⟨algebraMap ℚ ℂ r, K.algebraMap_mem r⟩ : K) = (r : K) := by
      apply Subtype.ext
      change algebraMap ℚ ℂ r = ((r : K) : ℂ)
      rw [SubfieldClass.coe_ratCast]
      exact eq_ratCast (algebraMap ℚ ℂ) r
    rw [this, map_ratCast]
  inv_mem' := by
    rintro a ⟨ha, hsa⟩
    refine ⟨K.inv_mem ha, ?_⟩
    have : (⟨a⁻¹, K.inv_mem ha⟩ : K) = (⟨a, ha⟩ : K)⁻¹ := rfl
    rw [this, map_inv₀, hsa]

/-- A polynomial whose coefficients are fixed by `σ` keeps its roots in `K` under `σ`. -/
theorem eval_algEquiv_eq_zero {K : IntermediateField ℚ ℂ} (σ : K ≃ₐ[ℚ] K) (P : ℂ[X])
    (hP : ∀ n, P.coeff n ∈ fixedIn K σ) (r : K) (hr : P.eval (r : ℂ) = 0) :
    P.eval ((σ r : K) : ℂ) = 0 := by
  choose hK hfix using hP
  let S : K → K := fun y => ∑ n ∈ Finset.range (P.natDegree + 1), ⟨P.coeff n, hK n⟩ * y ^ n
  have hS (y : K) : (S y : ℂ) = P.eval (y : ℂ) := by
    rw [eval_eq_sum_range]
    simp only [S, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  have hσS (y : K) : σ (S y) = S (σ y) := by
    simp only [S, map_sum, map_mul, map_pow, hfix]
  have hr0 : S r = 0 := Subtype.ext (by rw [hS, hr]; rfl)
  rw [← hS, ← hσS, hr0, map_zero]
  rfl

/-- Roots of an orbit polynomial are orbit values. -/
theorem eq_orbitValue_of_eval_eq_zero {N : ℕ} [NeZero N] {g : ℂ → ℂ} (hi : LevelInvariant N g)
    (τ : ℍ) {y : ℂ} (hy : (orbitPoly hi τ).eval y = 0) :
    ∃ c : LevelCosets N, y = orbitValue hi c τ := by
  classical
  let := Fintype.ofFinite (LevelCosets N)
  unfold orbitPoly at hy
  rw [eval_prod, Finset.prod_eq_zero_iff] at hy
  obtain ⟨c, _, hc⟩ := hy
  refine ⟨c, ?_⟩
  simpa [sub_eq_zero] using hc

theorem orbitValue_eq_out {N : ℕ} {g : ℂ → ℂ} (hi : LevelInvariant N g)
    (c : LevelCosets N) (τ : ℍ) : orbitValue hi c τ = g (Quotient.out c • τ : ℍ) := by
  conv_lhs => rw [← Quotient.out_eq c]
  rfl

/-- **Galois-point lemma.** Let `K ⊆ ℂ` contain `j(τ)` and the values at every translate `γτ` of a
family `g_k` with a common denominator and of `j(Nτ)`. Then every `ℚ`-automorphism of `K` fixing
`j(τ)` acts on the values at `τ` as one common translate `γ`. -/
theorem galois_point {N : ℕ} [NeZero N] {m : ℕ} (F : SecFamily N m) (τ : ℍ)
    (K : IntermediateField ℚ ℂ) (hjK : X0Model.analyticJ τ ∈ K)
    (hval : ∀ (k : Fin (m + 1)) (γ : SL(2, ℤ)), F.g k (γ • τ : ℍ) ∈ K)
    (hjN : ∀ γ : SL(2, ℤ), jNFunction N (γ • τ : ℍ) ∈ K)
    (σ : K ≃ₐ[ℚ] K) (hσ : σ ⟨X0Model.analyticJ τ, hjK⟩ = ⟨X0Model.analyticJ τ, hjK⟩) :
    ∃ γ : SL(2, ℤ),
      (∀ k, ((σ ⟨F.g k τ, by simpa using hval k 1⟩ : K) : ℂ) = F.g k (γ • τ : ℍ)) ∧
      ((σ ⟨jNFunction N τ, by simpa using hjN 1⟩ : K) : ℂ) = jNFunction N (γ • τ : ℍ) := by
  classical
  have hv0 (k : Fin (m + 1)) : F.g k τ ∈ K := by simpa using hval k 1
  have hj0 : jNFunction N τ ∈ K := by simpa using hjN 1
  -- the series of the last slot of the numerators, `Q(j(q)) j(Nq)`
  set α := aeval jq F.den * jqN N with hα
  have hQ0 : aeval jq F.den ≠ 0 := by
    intro h
    have h' := congrArg complexify h
    rw [complexify_aeval, complexify_jq, map_zero] at h'
    exact transcendental_jqModC ℂ ⟨_, Polynomial.map_ne_zero F.den_ne, h'⟩
  have hQJ : aeval jq F.den ∈ ratJField :=
    (IntermediateField.mem_adjoin_simple_iff (F := ℚ) (α := jq) _).mpr ⟨F.den, 1, by simp⟩
  have hjN_of {E : IntermediateField ratJField (LaurentSeries ℚ)} (h : α ∈ E) : jqN N ∈ E := by
    have he : jqN N = (aeval jq F.den)⁻¹ * α := by
      rw [hα, ← mul_assoc, inv_mul_cancel₀ hQ0, one_mul]
    rw [he]
    exact E.mul_mem (E.inv_mem (E.algebraMap_mem ⟨_, hQJ⟩)) h
  have hint : IsIntegral ratJField α :=
    (minpoly_ratJ_natDegree_le (mul_mem (LevelFn.aeval_jq_mem F.den) (jqN_mem N))).1
  have hle : ratJField⟮jqN N⟯ ≤ ratJField⟮α⟯ := IntermediateField.adjoin_simple_le_iff.mpr
    (hjN_of (IntermediateField.mem_adjoin_simple_self _ α))
  have hbad := finite_bad_generic (F := ratJField) α hint m (fun k => (F.num k).s)
    (fun k => hle (mem_ratJ_adjoin_jqN (F.num k).mem))
  let G := {x : ℕ | α ∉ ratJField⟮genericMember α m (fun k => (F.num k).s) x⟯}ᶜ
  have hG : G.Infinite := hbad.infinite_compl
  -- the fixed field contains `ℚ(j(τ))`
  have hfixJ : IntermediateField.adjoin ℚ ({X0Model.analyticJ τ} : Set ℂ) ≤ fixedIn K σ :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨hjK, hσ⟩
  -- the value of a combination at `τ`, as an element of `K`
  let r (x : ℕ) : K := (∑ k : Fin (m + 1), (x : K) ^ (k : ℕ) * ⟨F.g k τ, hv0 k⟩) +
    (x : K) ^ (m + 1) * ⟨jNFunction N τ, hj0⟩
  have hr (x : ℕ) : (r x : ℂ) = F.combo x τ := by
    simp only [r, SecFamily.combo, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
      SubmonoidClass.coe_pow, AddMemClass.coe_add, SubringClass.coe_natCast]
  have hσr (x : ℕ) : ((σ (r x) : K) : ℂ) =
      (∑ k : Fin (m + 1), (x : ℂ) ^ (k : ℕ) * ((σ ⟨F.g k τ, hv0 k⟩ : K) : ℂ)) +
        (x : ℂ) ^ (m + 1) * ((σ ⟨jNFunction N τ, hj0⟩ : K) : ℂ) := by
    simp only [r, map_add, map_sum, map_mul, map_pow, map_natCast,
      AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      AddMemClass.coe_add, SubringClass.coe_natCast]
  -- for good `x`, `σ` sends the value to an orbit value
  have hcos (x : G) : ∃ c : LevelCosets N,
      ((σ (r x) : K) : ℂ) = orbitValue (F.combo_invariant x) c τ := by
    have hgen : jqN N ∈ IntermediateField.adjoin ℚ
        ({jq, (F.numCombo x).s} : Set (LaurentSeries ℚ)) :=
      mem_adjoin_pair_of_mem_ratJ_adjoin (hjN_of (not_not.mp x.2))
    have hcoeff (n : ℕ) := hfixJ (F.orbitCoeff_mem x hgen τ n)
    have hroot := orbitPoly_root (F.combo_invariant x) τ
    rw [IsRoot, ← hr] at hroot
    exact eq_orbitValue_of_eval_eq_zero _ τ (eval_algEquiv_eq_zero σ _ hcoeff (r x) hroot)
  choose c hc using hcos
  have : Infinite G := hG.to_subtype
  obtain ⟨c₀, hc₀⟩ := Finite.exists_infinite_fiber c
  let γ₀ := Quotient.out c₀
  refine ⟨γ₀, ?_⟩
  -- the difference polynomial vanishes at infinitely many naturals
  let D : ℂ[X] := (∑ k : Fin (m + 1),
      C (((σ ⟨F.g k τ, hv0 k⟩ : K) : ℂ) - F.g k (γ₀ • τ : ℍ)) * X ^ (k : ℕ)) +
    C (((σ ⟨jNFunction N τ, hj0⟩ : K) : ℂ) - jNFunction N (γ₀ • τ : ℍ)) * X ^ (m + 1)
  have hD (x : G) (hx : c x = c₀) : D.IsRoot (x : ℂ) := by
    have h1 := hc x
    rw [hx, orbitValue_eq_out, hσr] at h1
    simp only [IsRoot, D, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    simp only [SecFamily.combo] at h1
    rw [show Quotient.out c₀ = γ₀ from rfl] at h1
    have hsum : (∑ k : Fin (m + 1), (((σ ⟨F.g k τ, hv0 k⟩ : K) : ℂ) - F.g k (γ₀ • τ : ℍ)) *
        ((x : ℕ) : ℂ) ^ (k : ℕ)) =
        (∑ k : Fin (m + 1), ((x : ℕ) : ℂ) ^ (k : ℕ) * ((σ ⟨F.g k τ, hv0 k⟩ : K) : ℂ)) -
          ∑ k : Fin (m + 1), ((x : ℕ) : ℂ) ^ (k : ℕ) * F.g k (γ₀ • τ : ℍ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    linear_combination h1
  have hinf : {y : ℂ | D.IsRoot y}.Infinite := by
    have hsub : (fun x : G => ((x : ℕ) : ℂ)) '' (c ⁻¹' {c₀}) ⊆ {y : ℂ | D.IsRoot y} := by
      rintro _ ⟨x, hx, rfl⟩
      exact hD x hx
    refine Set.Infinite.mono hsub (Set.Infinite.image ?_ (Set.infinite_coe_iff.mp hc₀))
    intro x _ y _ hxy
    exact Subtype.ext (Nat.cast_injective hxy)
  have hD0 := Polynomial.eq_zero_of_infinite_isRoot D hinf
  have hcoeffD (n : ℕ) : D.coeff n = 0 := by rw [hD0, coeff_zero]
  refine ⟨fun k => ?_, ?_⟩
  · have h := hcoeffD k
    simp only [D, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow] at h
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [Fin.val_inj, Ne.symm hi])
      (fun hk => absurd (Finset.mem_univ k) hk)] at h
    have hk : (k : ℕ) ≠ m + 1 := by omega
    simp only [↓reduceIte, mul_one, hk, mul_zero, add_zero] at h
    exact sub_eq_zero.mp h
  · have h := hcoeffD (m + 1)
    simp only [D, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow] at h
    rw [Finset.sum_eq_zero (fun i _ => by
      have : m + 1 ≠ (i : ℕ) := by omega
      simp [this])] at h
    simp only [↓reduceIte, mul_one, zero_add] at h
    exact sub_eq_zero.mp h

end ZInQ.Manuscript.RC.CMBranch
