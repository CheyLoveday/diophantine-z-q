import ZInQKernel.Contrib.OneProof.Ms2Constituents.Decompose
import ZInQKernel.Contrib.TauCeti.Backport.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Across
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.RingEigenvalue
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.CharacterDecomp

/-!
# The Atkin–Lehner–Li basis in weight two, proved

`AtkinLehnerLiBasis` (the binder `mglE.newformBasis` of the Theorem 5.3 leaves) asks, for every
level `N` and Dirichlet character `χ` modulo `N`, that the degeneracies `f(dz)` of the newforms
`f` of levels `M ∣ N` whose character induces `χ`, `d ∣ N/M`,

1. are coefficient sequences of cusp forms of `S_2(N, χ)`;
2. are linearly independent at the positive indices;
3. span the positive coefficient sequences of `S_2(N, χ)`.

It is proved here from the tree's newform theory:

1. the level raise `V_d f` lies in the character space, with coefficients `a_{n/d}(f)`;
2. the `V_d f` are joint eigenvectors of the `T_p`, `p ∤ N`, with the eigenvalues of `f`; joint
   eigenvectors with distinct eigenvalue systems are independent (`linearIndependent_of_eigen`);
   within one system strong multiplicity one fixes the newform, and distinct `d` are independent
   by the coefficient at the least `d`; the coefficient map is injective on cusp forms;
3. the level raises of newforms span all cusp forms of level `Γ₁(N)`, and the character spaces
   are independent, so a form of `S_2(N, χ)` is a combination of the level raises whose
   character is `χ`.

Main result: **`atkinLehnerLiBasis_proved`**.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R1

open ZInQ.Manuscript.RC.Ms2Constituents HeckeRing.GL2 CongruenceSubgroup Matrix
open ZInQ.Contrib.G9.PkgI4 (CF coeff)
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA (degen)

section Eigen

/-- **Joint eigenvectors with distinct eigenvalue systems are independent**, given independence
within each system. -/
theorem linearIndependent_of_eigen {ι P V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : P → V →ₗ[ℂ] V) (v : ι → V) (lam : ι → P → ℂ)
    (hT : ∀ i p, T p (v i) = lam i p • v i)
    (hblock : ∀ i₀ : ι, LinearIndependent ℂ (fun j : {j // lam j = lam i₀} => v j)) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hsum i₀ hi₀
    by_contra hg0
    by_cases hall : ∀ j ∈ s, lam j = lam i₀
    · have hb := linearIndependent_iff'.mp (hblock i₀)
      have hsum' : ∑ j ∈ s.subtype (fun j => lam j = lam i₀), g j • v j = 0 := by
        rw [Finset.sum_subtype_of_mem (fun j => g j • v j) hall]
        exact hsum
      exact hg0 (hb _ (fun j => g j) hsum' ⟨i₀, rfl⟩ (by simp [hi₀]))
    · push Not at hall
      obtain ⟨j, hj, hne⟩ := hall
      obtain ⟨p, hp⟩ : ∃ p, lam j p ≠ lam i₀ p := by
        by_contra h
        push Not at h
        exact hne (funext h)
      have happ : ∑ i ∈ s, (g i * (lam i p - lam j p)) • v i = 0 := by
        have h1 := congrArg (fun x => T p x - lam j p • x) hsum
        simp only [map_sum, map_smul, hT, Finset.smul_sum, smul_zero, sub_zero, map_zero] at h1
        rw [← Finset.sum_sub_distrib] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      set s' := s.filter (fun i => lam i p ≠ lam j p)
      have hs' : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have : j ∈ s' := h ▸ hj
        exact (Finset.mem_filter.mp this).2 rfl
      have hsum' : ∑ i ∈ s', (g i * (lam i p - lam j p)) • v i = 0 := by
        rw [← happ, Finset.sum_filter_of_ne]
        intro i _ h hc
        apply h
        rw [hc, sub_self, mul_zero, zero_smul]
      have hi₀' : i₀ ∈ s' := Finset.mem_filter.mpr ⟨hi₀, fun h => hp h.symm⟩
      have := ih s' hs' (fun i => g i * (lam i p - lam j p)) hsum' i₀ hi₀'
      exact hg0 ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (fun h => hp h.symm)))

/-- **Degeneracies of one sequence with `a(1) = 1` are independent.** -/
theorem linearIndependent_degen (a : ℕ → ℂ) (ha : a 1 = 1) :
    LinearIndependent ℂ (fun d : {d : ℕ // 0 < d} => pos (degen a d)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum d hd
  by_contra hg
  set T := s.filter (fun d => g d ≠ 0)
  have hT : T.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hd, hg⟩⟩
  obtain ⟨d₀, hd₀T, hmin⟩ := T.exists_min_image (fun d => (d : ℕ)) hT
  obtain ⟨hd₀s, hg₀⟩ := Finset.mem_filter.mp hd₀T
  have hev := congrFun hsum ⟨(d₀ : ℕ), d₀.2.ne'⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, pos, degen] at hev
  rw [Finset.sum_eq_single d₀] at hev
  · simp only [dvd_refl, ↓reduceIte, Nat.div_self d₀.2, ha, mul_one] at hev
    exact hg₀ hev
  · intro e he hne
    by_cases hdiv : (e : ℕ) ∣ (d₀ : ℕ)
    · simp only [hdiv, ↓reduceIte]
      have hle : (e : ℕ) ≤ d₀ := Nat.le_of_dvd d₀.2 hdiv
      have hlt : (e : ℕ) < d₀ := lt_of_le_of_ne hle (fun h => hne (Subtype.ext h))
      have hge : g e = 0 := by
        by_contra hge
        exact absurd (hmin e (Finset.mem_filter.mpr ⟨he, hge⟩)) (not_le.mpr hlt)
      rw [hge, zero_mul]
    · simp only [hdiv, ↓reduceIte, mul_zero]
  · intro h
    exact absurd hd₀s h

end Eigen

section Index

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

theorem allD_pos (i : ALLIndex N χ) : 0 < i.d := by
  have hM : 0 < i.M := Nat.pos_of_ne_zero (NeZero.ne i.M)
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hq : 0 < N / i.M := Nat.div_pos (Nat.le_of_dvd hN i.hM) hM
  exact Nat.pos_of_dvd_of_pos i.hd hq

omit [NeZero N] in
theorem allDM_dvd (i : ALLIndex N χ) : i.d * i.M ∣ N := by
  have h := Nat.mul_dvd_mul_right i.hd i.M
  rwa [Nat.div_mul_cancel i.hM] at h

local instance allNeZero_d (i : ALLIndex N χ) : NeZero i.d := ⟨(allD_pos i).ne'⟩

/-- The level raise `V_d f` of an index. -/
def allRaise (i : ALLIndex N χ) : CF N 2 :=
  TauCeti.CuspForm.levelRaise i.d (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd (allDM_dvd i))
    i.f.toCuspForm

omit [NeZero N] in
theorem allInduces_comp (i : ALLIndex N χ) :
    i.f.χ.comp (ZMod.unitsMap i.hM) = MulChar.toUnitHom χ := by
  ext u
  rw [MonoidHom.comp_apply, i.induces u, MulChar.coe_toUnitHom]

theorem allRaise_mem (i : ALLIndex N χ) :
    allRaise i ∈ cuspFormCharSpace 2 (MulChar.toUnitHom χ) := by
  have h := TauCeti.CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd (allDM_dvd i) i.f.χ
    i.f.mem_charSpace
  rw [← allInduces_comp i]
  exact h

theorem allCoeff_raise (i : ALLIndex N χ) : coeff (allRaise i) = i.seq := by
  funext n
  simp only [coeff, allRaise, ALLIndex.seq, degen]
  rw [TauCeti.CuspForm.qExpansion_levelRaise_coeff (TauCeti.one_mem_strictPeriods_Gamma1_map _)
    (TauCeti.one_mem_strictPeriods_Gamma1_map _)]

end Index

attribute [local instance] allNeZero_d

section Injective

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **The positive coefficients determine a cusp form.** -/
theorem eq_zero_of_pos_coeff (g : CF N 2) (h : pos (coeff g) = 0) : g = 0 := by
  have hq : UpperHalfPlane.qExpansion 1 ⇑g = 0 := by
    ext n
    rw [map_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact CuspFormClass.qExpansion_coeff_zero g one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map N)
    · exact congrFun h ⟨n, hn.ne'⟩
  have h0 : CuspForm.toModularFormₗ g = 0 := by
    apply ModularForm.qExpansion_injective one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)
    have e1 : ⇑(CuspForm.toModularFormₗ g) = ⇑g := funext (CuspForm.toModularFormₗ_apply g)
    simp only
    rw [e1, hq]
    simp only [FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
  ext z
  have e := congrArg (fun F : ModularForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) 2 => F z) h0
  simpa [CuspForm.toModularFormₗ_apply] using e

theorem ker_posLM_comp_coeffLM : (posLM ∘ₗ coeffLM N).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro g hg
  exact eq_zero_of_pos_coeff g hg

end Injective

section Clause2

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- The primes away from the level. -/
abbrev GoodPrime (N : ℕ) := {p : ℕ // p.Prime ∧ p.Coprime N}

/-- The Hecke operator `T_p`, `p ∤ N`, on `S_2(Γ₁(N))`. -/
def goodT (p : GoodPrime N) : CF N 2 →ₗ[ℂ] CF N 2 :=
  haveI : NeZero p.1 := ⟨p.2.1.ne_zero⟩
  heckeTCuspNat 2 p.1

/-- The `T_p`-eigenvalue of the newform of an index. -/
def goodLam (i : ALLIndex N χ) (p : GoodPrime N) : ℂ :=
  i.f.eigenvalue ⟨p.1, p.2.1.pos⟩ (Nat.Coprime.coprime_dvd_right i.hM p.2.2)

theorem goodT_raise (i : ALLIndex N χ) (p : GoodPrime N) :
    goodT p (allRaise i) = goodLam i p • allRaise i := by
  have : NeZero p.1 := ⟨p.2.1.ne_zero⟩
  exact EigenformAwayFromLevel.heckeTCuspNat_levelRaise_eq_eigenvalue_smul
    i.f.toEigenformAwayFromLevel (allDM_dvd i) p.2.1 p.2.2

/-- **Strong multiplicity one on the index set**: equal eigenvalue systems force equal level
and equal newform. -/
theorem level_eq_and_coe_eq_of_goodLam_eq {i j : ALLIndex N χ} (h : goodLam i = goodLam j) :
    i.M = j.M ∧ ⇑i.f.toCuspForm = ⇑j.f.toCuspForm :=
  Newform.level_eq_and_coe_eq_of_comp_unitsMap_eq (χ := MulChar.toUnitHom χ) i.f j.f i.hM j.hM
    (allInduces_comp i) (allInduces_comp j) (S := ∅) (fun p hp hpN _ => congrFun h ⟨p, hp, hpN⟩)

omit [NeZero N] in
theorem allIndex_ext {i j : ALLIndex N χ} (hM : i.M = j.M)
    (hf : ⇑i.f.toCuspForm = ⇑j.f.toCuspForm) (hd : i.d = j.d) : i = j := by
  obtain ⟨M, hM₁, f, ind, d, hd₁⟩ := i
  obtain ⟨M', hM₁', f', ind', d', hd₁'⟩ := j
  simp only at hM hf hd
  subst hM
  subst hd
  have hff : f = f' := by
    apply Newform.ext
    exact DFunLike.coe_injective hf
  subst hff
  rfl

theorem coeff_newform_eq {M M' : ℕ} (f : CF M 2) (f' : CF M' 2) (h : ⇑f = ⇑f') :
    coeff f = coeff f' := by
  funext n
  simp only [coeff, h]

/-- **Independence within one eigenvalue system.** -/
theorem linearIndependent_block (i₀ : ALLIndex N χ) :
    LinearIndependent ℂ (fun j : {j : ALLIndex N χ // goodLam j = goodLam i₀} => allRaise j.1) := by
  apply LinearIndependent.of_comp (posLM ∘ₗ coeffLM N)
  set a : ℕ → ℂ := coeff (i₀.f.toCuspForm : CF i₀.M 2) with ha_def
  have ha : a 1 = 1 := i₀.f.isNorm
  have hcoeff : ∀ j : {j : ALLIndex N χ // goodLam j = goodLam i₀},
      coeff (j.1.f.toCuspForm : CF j.1.M 2) = a := fun j =>
    coeff_newform_eq _ _ (level_eq_and_coe_eq_of_goodLam_eq j.2).2
  have hfam : (⇑(posLM ∘ₗ coeffLM N) ∘ fun j : {j : ALLIndex N χ // goodLam j = goodLam i₀} =>
      allRaise j.1) = (fun d : {d : ℕ // 0 < d} => pos (degen a d)) ∘
        (fun j : {j : ALLIndex N χ // goodLam j = goodLam i₀} => ⟨j.1.d, allD_pos j.1⟩) := by
    funext j
    simp only [Function.comp, LinearMap.coe_comp, posLM_apply, coeffLM_apply, allCoeff_raise,
      ALLIndex.seq]
    rw [hcoeff j]
  rw [hfam]
  refine (linearIndependent_degen a ha).comp _ fun j j' hjj => ?_
  have hd : j.1.d = j'.1.d := congrArg Subtype.val hjj
  have h1 := level_eq_and_coe_eq_of_goodLam_eq (j.2.trans j'.2.symm)
  exact Subtype.ext (allIndex_ext h1.1 h1.2 hd)

/-- **Clause 2: the degenerate newform sequences are independent.** -/
theorem linearIndependent_seq :
    LinearIndependent ℂ (fun i : ALLIndex N χ => pos i.seq) := by
  have h1 := linearIndependent_of_eigen (ι := ALLIndex N χ) (fun p : GoodPrime N => goodT p)
    (fun i : ALLIndex N χ => allRaise i)
    goodLam (fun i p => goodT_raise i p) linearIndependent_block
  have h2 := h1.map' (posLM ∘ₗ coeffLM N) ker_posLM_comp_coeffLM
  convert h2 using 1
  funext i
  simp [Function.comp, posLM_apply, coeffLM_apply, allCoeff_raise]

end Clause2

section Clause3

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- **Clause 3: the degenerate newform sequences span `S_2(N, χ)`.** -/
theorem mem_span_seq (g : CF N 2) (hg : g ∈ cuspFormCharSpace 2 (MulChar.toUnitHom χ)) :
    pos (coeff g) ∈ Submodule.span ℂ (Set.range fun i : ALLIndex N χ => pos i.seq) := by
  classical
  have hspan : g ∈ Submodule.span ℂ {F : CF N 2 |
      ∃ (M d : ℕ) (_ : NeZero M) (_ : NeZero d) (h : d * M ∣ N) (f : Newform M 2),
        TauCeti.CuspForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd h)
          f.toCuspForm = F} := by
    rw [Newform.span_levelRaise_eq_top]
    trivial
  obtain ⟨n, c, u, hu⟩ := Submodule.mem_span_set'.mp hspan
  choose M d hM0 hd0 hdvd f hf using fun k : Fin n => (u k).2
  have hMN : ∀ k, M k ∣ N := fun k => Nat.dvd_trans (Nat.dvd_mul_left (M k) (d k)) (hdvd k)
  set ψ : Fin n → ((ZMod N)ˣ →* ℂˣ) := fun k => (f k).χ.comp (ZMod.unitsMap (hMN k)) with hψ
  have hmem : ∀ k, ((u k : CF N 2)) ∈ cuspFormCharSpace 2 (ψ k) := fun k => by
    rw [← hf k]
    exact TauCeti.CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd (hdvd k) (f k).χ
      (f k).mem_charSpace
  set good := Finset.univ.filter (fun k => ψ k = MulChar.toUnitHom χ)
  set A := ∑ k ∈ good, c k • (u k : CF N 2) with hA_def
  set B := ∑ k ∈ Finset.univ.filter (fun k => ¬ ψ k = MulChar.toUnitHom χ),
    c k • (u k : CF N 2) with hB_def
  have hAB : g = A + B := by
    rw [← hu, hA_def, hB_def, Finset.sum_filter_add_sum_filter_not]
  have hA : A ∈ cuspFormCharSpace 2 (MulChar.toUnitHom χ) := by
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
    have h := hmem k
    rwa [(Finset.mem_filter.mp hk).2] at h
  have hB : B ∈ ⨆ (j : (ZMod N)ˣ →* ℂˣ) (_ : j ≠ MulChar.toUnitHom χ),
      cuspFormCharSpace 2 j := by
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
    exact (le_iSup₂ (f := fun (j : (ZMod N)ˣ →* ℂˣ) (_ : j ≠ MulChar.toUnitHom χ) =>
      cuspFormCharSpace 2 j) (ψ k) (Finset.mem_filter.mp hk).2) (hmem k)
  have hB' : B ∈ cuspFormCharSpace 2 (MulChar.toUnitHom χ) := by
    have e : B = g - A := by
      rw [hAB]
      abel
    rw [e]
    exact Submodule.sub_mem _ hg hA
  have hB0 : B = 0 :=
    Submodule.disjoint_def.mp (iSupIndep_cuspFormCharSpace 2 (MulChar.toUnitHom χ)) B hB' hB
  have hgA : g = A := by rw [hAB, hB0, add_zero]
  -- each surviving term is an index of the basis
  have hidx : ∀ k ∈ good, pos (coeff (u k : CF N 2)) ∈
      Set.range fun i : ALLIndex N χ => pos i.seq := by
    intro k hk
    have hk' : ψ k = MulChar.toUnitHom χ := (Finset.mem_filter.mp hk).2
    have : NeZero (M k) := hM0 k
    have : NeZero (d k) := hd0 k
    refine ⟨⟨M k, hMN k, f k, fun v => ?_, d k,
      Nat.dvd_div_of_mul_dvd (by rw [mul_comm]; exact hdvd k)⟩, ?_⟩
    · have e := congrArg (fun φ : (ZMod N)ˣ →* ℂˣ => ((φ v : ℂˣ) : ℂ)) hk'
      simpa [hψ, MulChar.coe_toUnitHom] using e
    · simp only
      rw [← hf k, ← allCoeff_raise]
      rfl
  have key : (posLM ∘ₗ coeffLM N) A ∈
      Submodule.span ℂ (Set.range fun i : ALLIndex N χ => pos i.seq) := by
    rw [hA_def, map_sum]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hidx k hk))
  rw [hgA]
  exact key

end Clause3

/-- **`AtkinLehnerLiBasis` (PROVED).** -/
theorem atkinLehnerLiBasis_proved : AtkinLehnerLiBasis := by
  intro N _ χ
  exact ⟨fun i => ⟨allRaise i, allRaise_mem i, allCoeff_raise i⟩, linearIndependent_seq,
    fun g hg => mem_span_seq g hg⟩

end ZInQ.Contrib.OneProof.Ms7Mx.R1
