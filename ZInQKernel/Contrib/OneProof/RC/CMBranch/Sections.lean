import ZInQKernel.Contrib.OneProof.RC.CMBranch.GaloisPoint
import ZInQKernel.Contrib.OneProof.RC.X0Model2.SectionExpansion
import ZInQKernel.Contrib.OneProof.RC.X0Model2.ChartReparam
import ZInQKernel.Contrib.OneProof.RC.CMField2.Descent

/-! Finite-chart sections of the level-`N` model as holomorphic level functions with a denominator in
`ℚ[j]`, and the Galois-point lemma for section values. -/

noncomputable section

open Filter Topology Function UpperHalfPlane Polynomial Matrix ModularCurve IntermediateField
open AlgebraicGeometry CategoryTheory
open scoped MatrixGroups
open ZInQ.Manuscript.RC.ModFnField ZInQ.Manuscript.RC.ModFnClassify

namespace ZInQ.Manuscript.RC.CMBranch

/-- The ring of sections over the finite chart. -/
abbrev ChartSections (N : ℕ) [NeZero N] :=
  ↑((X0Model.curve N).presheaf.obj (Opposite.op (X0Branch.finiteChart N)))

theorem qParam_one_zpow (τ : ℍ) (n : ℤ) :
    Function.Periodic.qParam 1 (τ : ℂ) ^ n =
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑τ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- A finite-chart section is a holomorphic level-`N` function realized by a rational series of the
level-`N` field; its values are the finite-chart evaluations. -/
theorem section_function (N : ℕ) [NeZero N] (r : ChartSections N) :
    ∃ (g : ℂ → ℂ) (s : LaurentSeries ℚ), AnalyticOnNhd ℂ g upperDomain ∧ LevelInvariant N g ∧
      Realizes (complexify s) (fun τ => g τ) ∧ s ∈ modularFunctionField N ∧
      ∀ τ : ℍ, X0Branch.finitePointEval N τ r = g τ := by
  have : Nonempty ↥(X0Branch.finiteChart N) :=
    ⟨⟨(X0Model.complexPoint N UpperHalfPlane.I) default, CMField2.chart_mem N _⟩⟩
  obtain ⟨g, T, -, hsum, hval⟩ := X0Model2.sectionExpansion N (X0Branch.finiteChart N) r
  have heval (τ : ℍ) : X0Branch.finitePointEval N τ r = g τ := (hval τ (CMField2.chart_mem N τ)).2
  refine ⟨g, _, ?_, ?_, ?_, ((X0Model.functionField N) ((ConcreteCategory.hom
    ((X0Model.curve N).germToFunctionField (X0Branch.finiteChart N))) r)).2, heval⟩
  · intro z hz
    exact (hval ⟨z, hz⟩ (CMField2.chart_mem N _)).1
  · intro γ hγ τ
    rw [← heval, ← heval, X0Branch.finitePointEval_eq N _ _ (X0Model2.complexPoint_smul N γ hγ τ)]
  · filter_upwards [(eventually_gt_atTop T).comap UpperHalfPlane.im] with τ hτ
    convert hsum τ hτ using 1
    funext n
    rw [complexify_coeff, qParam_one_zpow]

/-- Every element of the level-`N` field is `P(j(q), j(Nq)) / Q(j(q))` with `Q ≠ 0`. -/
theorem exists_poly_rep {N : ℕ} [NeZero N] {s : LaurentSeries ℚ}
    (hs : s ∈ modularFunctionField N) :
    ∃ (Q : ℚ[X]) (n : ℕ) (c : ℕ → ℚ[X]), Q ≠ 0 ∧
      aeval jq Q * s = ∑ i ∈ Finset.range n, aeval jq (c i) * jqN N ^ i := by
  classical
  have hint : IsIntegral ratJField (jqN N) := (minpoly_ratJ_natDegree_le (jqN_mem N)).1
  have hmem := mem_ratJ_adjoin_jqN hs
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hc (i : ℕ) : ∃ a b : ℚ[X], aeval jq b ≠ 0 ∧
      ((p.coeff i : ratJField) : LaurentSeries ℚ) * aeval jq b = aeval jq a := by
    obtain ⟨a, b, hab⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (F := ℚ) (α := jq) _).mp (p.coeff i).2
    by_cases hb : aeval jq b = 0
    · exact ⟨0, 1, by simp, by rw [hab, hb, div_zero, zero_mul, map_zero]⟩
    · exact ⟨a, b, hb, by rw [hab, div_mul_cancel₀ _ hb]⟩
  choose a b hb hab using hc
  let n := p.natDegree + 1
  refine ⟨∏ i ∈ Finset.range n, b i, n, fun i => a i * ∏ j ∈ (Finset.range n).erase i, b j,
    ?_, ?_⟩
  · intro h0
    have h1 : aeval jq (∏ i ∈ Finset.range n, b i) = 0 := by rw [h0, map_zero]
    rw [map_prod, Finset.prod_eq_zero_iff] at h1
    obtain ⟨i, _, hi⟩ := h1
    exact hb i hi
  · rw [← hp]
    change aeval jq (∏ i ∈ Finset.range n, b i) * (aeval (jqN N) p) = _
    rw [aeval_eq_sum_range (p := p) (jqN N), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_prod, map_prod, ← Finset.mul_prod_erase _ _ hi, ← hab i,
      Algebra.smul_def]
    change _ * (((p.coeff i : ratJField) : LaurentSeries ℚ) * _) = _
    ring

theorem cuspGrowth_pow {f : ℍ → ℂ} (hf : CuspGrowth 1 f) (n : ℕ) :
    CuspGrowth 1 (fun τ => f τ ^ n) := by
  induction n with
  | zero => simpa using cuspGrowth_const (h := 1) 1
  | succ n ih => simpa only [pow_succ] using cuspGrowth_mul ih hf

/-- `Σ_{i<n} c_i(j) j(Nτ)^i` as a level function. -/
def LevelFn.ofPoly (N : ℕ) [NeZero N] (n : ℕ) (c : ℕ → ℚ[X]) : LevelFn N where
  g := fun z => ∑ i ∈ Finset.range n,
    ((c i).map (Rat.castHom ℂ)).eval (jFunction z) * jNFunction N z ^ i
  s := ∑ i ∈ Finset.range n, aeval jq (c i) * jqN N ^ i
  analytic := by
    intro z hz
    have := Finset.analyticOnNhd_sum (𝕜 := ℂ) (s := upperDomain) (Finset.range n)
      (f := fun (i : ℕ) (w : ℂ) => ((c i).map (Rat.castHom ℂ)).eval (jFunction w) *
        jNFunction N w ^ i)
      (fun i _ w hw => (polyJ_analytic _ w hw).mul ((X0Model.analyticOn_jN N w hw).pow i))
    rw [Finset.sum_fn] at this
    exact this z hz
  invariant := fun σ hσ τ => by
    simp only [jFunction_invariant σ τ, jNFunction_invariant N σ hσ τ]
  growth := fun σ => by
    have he : (fun τ : ℍ => ∑ i ∈ Finset.range n, ((c i).map (Rat.castHom ℂ)).eval
        (jFunction (σ • τ : ℍ)) * jNFunction N (σ • τ : ℍ) ^ i) = fun τ : ℍ =>
        ∑ i ∈ Finset.range n, ((c i).map (Rat.castHom ℂ)).eval (jFunction τ) *
          jNFunction N (σ • τ : ℍ) ^ i :=
      funext fun τ => by rw [jFunction_invariant σ τ]
    rw [he]
    exact cuspGrowth_sum _ _ fun i _ =>
      cuspGrowth_mul (cuspGrowth_polyJ _) (cuspGrowth_pow (jN_translate_growth N σ) i)
  realizes := by
    simp only [map_sum, map_mul, map_pow, complexify_aeval, complexify_jq, complexify_jqN]
    exact realizes_finsetSum _ fun i _ =>
      (realizes_complexPolynomial realizes_j _).mul ((realizes_jN N).pow i)
  mem := sum_mem fun i _ => mul_mem (LevelFn.aeval_jq_mem _) (pow_mem (jqN_mem N) i)

/-- A section together with finitely many level functions forms a family with a common
denominator; the section's member evaluates the section. -/
theorem exists_secFamily (N : ℕ) [NeZero N] (r : ChartSections N) {m : ℕ}
    (Φ : Fin m → LevelFn N) :
    ∃ F : SecFamily N m, (∀ τ : ℍ, X0Branch.finitePointEval N τ r = F.g 0 τ) ∧
      ∀ k : Fin m, F.g k.succ = (Φ k).g := by
  obtain ⟨g, s, hg, hi, hR, hs, heval⟩ := section_function N r
  obtain ⟨Q, n, c, hQ, hrep⟩ := exists_poly_rep hs
  have hid : ∀ z ∈ upperDomain, (LevelFn.ofPoly N n c).g z =
      (Q.map (Rat.castHom ℂ)).eval (jFunction z) * g z := by
    refine eqOn_of_eventuallyEq (LevelFn.ofPoly N n c).analytic
      (fun z hz => (polyJ_analytic _ z hz).mul (hg z hz)) ?_
    have h1 := (LevelFn.ofPoly N n c).realizes
    have h2 := (realizes_complexPolynomial realizes_j (Q.map (Rat.castHom ℂ))).mul hR
    have hs' : complexify (LevelFn.ofPoly N n c).s =
        aeval (jqModC ℂ) (Q.map (Rat.castHom ℂ)) * complexify s := by
      rw [← complexify_jq, ← complexify_aeval, ← map_mul, hrep]
      rfl
    rw [hs'] at h1
    filter_upwards [h1, h2] with τ h1 h2
    exact h1.unique h2
  refine ⟨{ g := Fin.cons g fun k => (Φ k).g
            analytic := fun k => Fin.cases hg (fun k => (Φ k).analytic) k
            invariant := fun k => Fin.cases hi (fun k => (Φ k).invariant) k
            den := Q
            den_ne := hQ
            num := Fin.cons (LevelFn.ofPoly N n c) fun k => LevelFn.polyJMul Q (Φ k)
            num_eq := fun k => Fin.cases hid (fun k z _ => rfl) k }, heval, fun k => rfl⟩

/-- **Galois-point lemma for sections.** Let `K ⊆ ℂ` contain `j(τ)` and, at every translate `γτ`,
the value of a finite-chart section `r`, of finitely many level functions `Φ_k` and of `j(Nτ)`.
Every `ℚ`-automorphism of `K` fixing `j(τ)` acts on these values at `τ` as one translate `γ`. -/
theorem galois_point_section (N : ℕ) [NeZero N] (r : ChartSections N) {m : ℕ}
    (Φ : Fin m → LevelFn N) (τ : ℍ) (K : IntermediateField ℚ ℂ)
    (hjK : X0Model.analyticJ τ ∈ K)
    (hr : ∀ γ : SL(2, ℤ), X0Branch.finitePointEval N (γ • τ) r ∈ K)
    (hΦ : ∀ (k : Fin m) (γ : SL(2, ℤ)), (Φ k).g (γ • τ : ℍ) ∈ K)
    (hjN : ∀ γ : SL(2, ℤ), jNFunction N (γ • τ : ℍ) ∈ K)
    (σ : K ≃ₐ[ℚ] K) (hσ : σ ⟨X0Model.analyticJ τ, hjK⟩ = ⟨X0Model.analyticJ τ, hjK⟩) :
    ∃ γ : SL(2, ℤ),
      ((σ ⟨X0Branch.finitePointEval N τ r, by simpa using hr 1⟩ : K) : ℂ) =
        X0Branch.finitePointEval N (γ • τ) r ∧
      (∀ k, ((σ ⟨(Φ k).g τ, by simpa using hΦ k 1⟩ : K) : ℂ) = (Φ k).g (γ • τ : ℍ)) ∧
      ((σ ⟨jNFunction N τ, by simpa using hjN 1⟩ : K) : ℂ) = jNFunction N (γ • τ : ℍ) := by
  obtain ⟨F, hF0, hFs⟩ := exists_secFamily N r Φ
  have hval : ∀ (k : Fin (m + 1)) (γ : SL(2, ℤ)), F.g k (γ • τ : ℍ) ∈ K := by
    intro k γ
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [← hF0]
      exact hr γ
    · rw [hFs]
      exact hΦ k γ
  obtain ⟨γ, hγ, hγN⟩ := galois_point F τ K hjK hval hjN σ hσ
  refine ⟨γ, ?_, fun k => ?_, hγN⟩
  · have e0 : (⟨X0Branch.finitePointEval N τ r, by simpa using hr 1⟩ : K) =
        ⟨F.g 0 τ, by simpa using hval 0 1⟩ := Subtype.ext (hF0 τ)
    rw [e0, hγ 0, ← hF0]
  · have ek : (⟨(Φ k).g τ, by simpa using hΦ k 1⟩ : K) =
        ⟨F.g k.succ τ, by simpa using hval k.succ 1⟩ :=
      Subtype.ext (congrFun (hFs k) (τ : ℂ)).symm
    rw [ek, hγ k.succ, hFs]

end ZInQ.Manuscript.RC.CMBranch
