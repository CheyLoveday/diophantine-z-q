import ZInQKernel.Contrib.EisensteinWt2.Engine
import ZInQKernel.Contrib.EisensteinWt2.Separation
import ZInQKernel.Contrib.EisensteinWt2.Growth
import ZInQKernel.Contrib.EisensteinWt2.Hecke

/-!
# Independence of the Eisenstein coefficient sequences, and their disjointness from cusp forms

Index data as in Diamond–Shurman §4.5–4.6: `EisIdx N χ` (primitive `ψ` modulo `u`, `φ` modulo `v`, not
both trivial, `ψφ` inducing `χ`, `tuv ∣ N`) for the series `E₂^{ψ,φ,t}`, and `TrivIdx N χ`
(`1 < t ∣ N`, `χ` trivial) for `E₂ − t E₂(t ·)`. The sequences `keySeq k` are their coefficients:
`σ^{ψ,φ}(n/t)` and `σ(n) − tσ(n/t)`.

The Hecke operators `T_p`, `p ∤ N`, act on these sequences with eigenvalues `ψ(p) + φ(p)p` and
`1 + p`; different index data with the same eigenvalues differ only in `t`. Inside one eigenvalue
system, a nonzero combination grows too fast in mean square (`coeff_eq_zero_of_mem_msBound`). Hence:

* `eq_zero_of_sum_mem_msBound`: a combination of the sequences of mean-square growth `O(M²)` is the
  trivial combination;
* `linearIndependent_posSeq_keySeq`: the sequences are linearly independent at the positive indices;
* `posSeq_coeff_eq_zero`: the positive coefficients of a cusp form of weight two for `Γ₁(N)` lying in
  their span vanish.
-/

noncomputable section

open Finset

namespace ZInQ.Contrib.EisensteinWt2

/-- Index data of the series `E₂^{ψ,φ,t}` of `E₂(N, χ)`. -/
structure EisIdx (N : ℕ) (χ : DirichletCharacter ℂ N) where
  u : ℕ
  v : ℕ
  t : ℕ
  ψ : DirichletCharacter ℂ u
  φ : DirichletCharacter ℂ v
  primψ : ψ.IsPrimitive
  primφ : φ.IsPrimitive
  hu : u ∣ N
  hv : v ∣ N
  ht : 0 < t
  hdiv : t * u * v ∣ N
  parity : ψ (-1) * φ (-1) = 1
  char : DirichletCharacter.changeLevel hu ψ * DirichletCharacter.changeLevel hv φ = χ
  nontrivial : ¬ (u = 1 ∧ v = 1)

/-- Index data of the series `E₂ − t E₂(t ·)` of `E₂(N, χ)`. -/
def TrivIdx (N : ℕ) (χ : DirichletCharacter ℂ N) : Type := {t : ℕ // 1 < t ∧ t ∣ N ∧ χ = 1}

/-- All index data of the Eisenstein series of `E₂(N, χ)`. -/
abbrev EisKeyW (N : ℕ) (χ : DirichletCharacter ℂ N) : Type := EisIdx N χ ⊕ TrivIdx N χ

variable {N : ℕ} {χ : DirichletCharacter ℂ N}

/-- The coefficient sequence attached to index data. -/
def keySeq : EisKeyW N χ → ℕ → ℂ
  | .inl i => degenSeq (sigmaChar i.ψ i.φ) i.t
  | .inr t => trivSeq t.1

/-- The Hecke eigenvalue at `p`. -/
def keyEig : EisKeyW N χ → ℕ → ℂ
  | .inl i => fun p => i.ψ (p : ZMod i.u) + i.φ (p : ZMod i.v) * p
  | .inr _ => fun p => 1 + p

/-- The degeneracy parameter `t`. -/
def keyT : EisKeyW N χ → ℕ
  | .inl i => i.t
  | .inr t => t.1

theorem keyT_dvd (k : EisKeyW N χ) : keyT k ∣ N := by
  rcases k with i | t
  · exact dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) i.hdiv
  · exact t.2.2.1

/-- The primes not dividing `N`. -/
def PrimeTo (N : ℕ) : Type := {p : ℕ // p.Prime ∧ p.Coprime N}

theorem degenSeq_smul' (c : ℂ) (a : ℕ → ℂ) (t : ℕ) : degenSeq (c • a) t = c • degenSeq a t := by
  funext n
  rw [degenSeq_smul]
  rfl

/-- **The coefficient sequences are Hecke eigenvectors.** -/
theorem hecke_keySeq (k : EisKeyW N χ) (p : PrimeTo N) :
    heckeSeq (χ (p.1 : ZMod N)) p.1 (keySeq k) = keyEig k p.1 • keySeq k := by
  have hpt : Nat.Coprime p.1 (keyT k) := Nat.Coprime.coprime_dvd_right (keyT_dvd k) p.2.2
  rcases k with i | t
  · have hpt' : Nat.Coprime p.1 i.t := hpt
    have hχ := mul_apply_of_changeLevel i.ψ i.φ i.hu i.hv i.char p.2.2
    simp only [keySeq, keyEig]
    rw [← hχ, heckeSeq_degenSeq _ p.2.1 i.ht hpt', heckeSeq_sigmaChar _ _ p.2.1, degenSeq_smul']
  · have hpt' : Nat.Coprime p.1 t.1 := hpt
    have hχ1 : χ (p.1 : ZMod N) = 1 := by
      rw [t.2.2.2]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime p.1 N).mpr p.2.2)
    simp only [keySeq, keyEig]
    rw [hχ1]
    exact heckeSeq_trivSeq p.2.1 (lt_trans zero_lt_one t.2.1) hpt'

theorem heckeSeq_mem_msBound (c : ℂ) {p : ℕ} (hp : 0 < p) {a : ℕ → ℂ} (ha : a ∈ msBound) :
    heckeSeq c p a ∈ msBound := by
  have h : heckeSeq c p a = (fun n => a (p * n)) + (c * p) • degenSeq a p := by
    funext n
    simp [heckeSeq_apply, mul_assoc]
  rw [h]
  exact msBound.add_mem (comp_mul_mem_msBound ha hp) (msBound.smul_mem _ (degenSeq_mem_msBound ha hp))

/-! ## Reindexing by the degeneracy parameter -/

theorem filter_eq_singleton_of_injOn {ι : Type*} [DecidableEq ι] {s : Finset ι} {τ : ι → ℕ}
    (hτ : Set.InjOn τ s) {k : ι} (hk : k ∈ s) : s.filter (fun k' => τ k' = τ k) = {k} := by
  ext k'
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hk', h⟩
    exact hτ hk' hk h
  · rintro rfl
    exact ⟨hk, rfl⟩

theorem sum_reindex {ι : Type*} [DecidableEq ι] (s : Finset ι) (τ : ι → ℕ) (hτ : Set.InjOn τ s)
    (D : ℕ → ℕ → ℂ) (e : ι → ℕ → ℂ) (he : ∀ k ∈ s, e k = D (τ k)) (g : ι → ℂ) :
    ∑ k ∈ s, g k • e k = ∑ t ∈ s.image τ, (∑ k ∈ s.filter (fun k' => τ k' = t), g k) • D t := by
  rw [sum_image hτ]
  refine sum_congr rfl fun k hk => ?_
  rw [filter_eq_singleton_of_injOn hτ hk, sum_singleton, he k hk]

theorem sum_filter_eq_of_injOn {ι : Type*} [DecidableEq ι] {s : Finset ι} {τ : ι → ℕ}
    (hτ : Set.InjOn τ s) (g : ι → ℂ) {k : ι} (hk : k ∈ s) :
    ∑ k' ∈ s.filter (fun k' => τ k' = τ k), g k' = g k := by
  rw [filter_eq_singleton_of_injOn hτ hk, sum_singleton]

/-! ## One eigenvalue system -/

theorem EisIdx.ext_of {i j : EisIdx N χ} (hu : i.u = j.u) (hv : i.v = j.v) (ht : i.t = j.t)
    (hψ : HEq i.ψ j.ψ) (hφ : HEq i.φ j.φ) : i = j := by
  rcases i with ⟨u, v, t, ψ, φ, _, _, _, _, _, _, _, _, _⟩
  rcases j with ⟨u', v', t', ψ', φ', _, _, _, _, _, _, _, _, _⟩
  dsimp only at hu hv ht hψ hφ
  subst hu hv ht
  cases hψ
  cases hφ
  rfl

theorem sigmaChar_congr {u v u' v' : ℕ} {ψ : DirichletCharacter ℂ u} {ψ' : DirichletCharacter ℂ u'}
    {φ : DirichletCharacter ℂ v} {φ' : DirichletCharacter ℂ v'} (hu : u = u') (hv : v = v')
    (hψ : HEq ψ ψ') (hφ : HEq φ φ') : sigmaChar ψ φ = sigmaChar ψ' φ' := by
  subst hu hv
  cases hψ
  cases hφ
  rfl

/-- `σ` as a complex sequence, written as `σ^{1,1}`. -/
abbrev sigmaOne : ℕ → ℂ := sigmaChar (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)

theorem trivSeq_eq (t : ℕ) : trivSeq t = degenSeq sigmaOne 1 - (t : ℂ) • degenSeq sigmaOne t := by
  funext n
  have h : sigmaOne = fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) :=
    funext sigmaChar_one_one
  rw [degenSeq_one, h]
  simp [trivSeq, smul_eq_mul]

/-- The trivial system, rewritten through degenerate copies of `σ`. -/
theorem sum_trivSeq_eq (T : Finset ℕ) (h1 : (1 : ℕ) ∉ T) (G : ℕ → ℂ) :
    ∑ t ∈ T, G t • trivSeq t = ∑ s ∈ insert 1 T,
      (if s = 1 then ∑ t ∈ T, G t else -((s : ℂ) * G s)) • degenSeq sigmaOne s := by
  rw [sum_insert h1]
  simp only [↓reduceIte]
  have hT : ∀ s ∈ T, (if s = 1 then ∑ t ∈ T, G t else -((s : ℂ) * G s)) = -((s : ℂ) * G s) :=
    fun s hs => by
      have : s ≠ 1 := fun h => h1 (h ▸ hs)
      simp [this]
  have hR : ∑ s ∈ T, (if s = 1 then ∑ t ∈ T, G t else -((s : ℂ) * G s)) • degenSeq sigmaOne s =
      ∑ s ∈ T, (-((s : ℂ) * G s)) • degenSeq sigmaOne s :=
    sum_congr rfl fun s hs => by rw [hT s hs]
  rw [hR]
  have hL : ∑ t ∈ T, G t • trivSeq t = ∑ t ∈ T, (G t • degenSeq sigmaOne 1 -
      (G t * t) • degenSeq sigmaOne t) :=
    sum_congr rfl fun t _ => by rw [trivSeq_eq, smul_sub, smul_smul]
  rw [hL, sum_sub_distrib, ← sum_smul, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [← neg_smul]
  congr 1
  ring

/-- **One eigenvalue system**: a combination in `msBound` of index data sharing their eigenvalues is
the trivial combination. -/
theorem block [NeZero N] (s : Finset (EisKeyW N χ)) (g : EisKeyW N χ → ℂ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, (fun p : PrimeTo N => keyEig i p.1) = (fun p => keyEig j p.1))
    (h : ∑ k ∈ s, g k • keySeq k ∈ msBound) : ∀ k ∈ s, g k = 0 := by
  classical
  have hprime : ∀ i ∈ s, ∀ j ∈ s, ∀ p : ℕ, p.Prime → ¬ p ∣ N → keyEig i p = keyEig j p :=
    fun i hi j hj p hp hpN =>
      congrFun (hs i hi j hj) ⟨p, hp, (Nat.Prime.coprime_iff_not_dvd hp).mpr hpN⟩
  by_cases hinl : ∃ i, (Sum.inl i : EisKeyW N χ) ∈ s
  · obtain ⟨i₀, hi₀⟩ := hinl
    -- no index of the trivial kind
    have hnoinr : ∀ t, (Sum.inr t : EisKeyW N χ) ∉ s := by
      intro t ht
      apply not_forall_prime_eigen_one i₀.ψ i₀.φ i₀.hu i₀.hv i₀.primψ i₀.primφ i₀.nontrivial
      intro p hp hpN
      simpa [keyEig] using hprime _ hi₀ _ ht p hp hpN
    -- every index has the characters of `i₀`
    have hsame : ∀ i, (Sum.inl i : EisKeyW N χ) ∈ s →
        i.u = i₀.u ∧ i.v = i₀.v ∧ HEq i.ψ i₀.ψ ∧ HEq i.φ i₀.φ := by
      intro i hi
      exact eq_of_forall_prime_eigen i.ψ i.φ i₀.ψ i₀.φ i.hu i.hv i₀.hu i₀.hv i.primψ i.primφ
        i₀.primψ i₀.primφ fun p hp hpN => by simpa [keyEig] using hprime _ hi _ hi₀ p hp hpN
    have he : ∀ k ∈ s, keySeq k = degenSeq (sigmaChar i₀.ψ i₀.φ) (keyT k) := by
      intro k hk
      rcases k with i | t
      · obtain ⟨h1, h2, h3, h4⟩ := hsame i hk
        simp only [keySeq, keyT]
        rw [sigmaChar_congr h1 h2 h3 h4]
      · exact absurd hk (hnoinr t)
    have hinj : Set.InjOn keyT (s : Set (EisKeyW N χ)) := by
      intro k hk k' hk' hkk
      rcases k with i | t
      · rcases k' with j | t'
        · obtain ⟨h1, h2, h3, h4⟩ := hsame i hk
          obtain ⟨h1', h2', h3', h4'⟩ := hsame j hk'
          congr 1
          exact EisIdx.ext_of (h1.trans h1'.symm) (h2.trans h2'.symm) hkk
            (h3.trans h3'.symm) (h4.trans h4'.symm)
        · exact absurd hk' (hnoinr t')
      · exact absurd hk (hnoinr t)
    have hre := sum_reindex s keyT hinj (fun t => degenSeq (sigmaChar i₀.ψ i₀.φ) t) keySeq he g
    rw [hre] at h
    have hzero := coeff_eq_zero_of_mem_msBound i₀.ψ i₀.φ i₀.hv (s.image keyT)
      (fun t ht => by
        obtain ⟨k, -, rfl⟩ := mem_image.mp ht
        exact keyT_dvd k) _ h
    intro k hk
    rw [← sum_filter_eq_of_injOn hinj g hk]
    exact hzero _ (mem_image_of_mem keyT hk)
  · push Not at hinl
    have he : ∀ k ∈ s, keySeq k = trivSeq (keyT k) := by
      intro k hk
      rcases k with i | t
      · exact absurd hk (hinl i)
      · rfl
    have hinj : Set.InjOn keyT (s : Set (EisKeyW N χ)) := by
      intro k hk k' hk' hkk
      rcases k with i | t
      · exact absurd hk (hinl i)
      · rcases k' with j | t'
        · exact absurd hk' (hinl j)
        · exact congrArg Sum.inr (Subtype.ext hkk)
    have hre := sum_reindex s keyT hinj (fun t => trivSeq t) keySeq he g
    rw [hre] at h
    set T := s.image keyT with hTdef
    have hgt : ∀ t ∈ T, 1 < t := by
      intro t ht
      obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
      rcases k with i | t'
      · exact absurd hk (hinl i)
      · exact t'.2.1
    have h1 : (1 : ℕ) ∉ T := fun h1T => lt_irrefl 1 (hgt 1 h1T)
    rw [sum_trivSeq_eq T h1] at h
    have hzero := coeff_eq_zero_of_mem_msBound (1 : DirichletCharacter ℂ 1)
      (1 : DirichletCharacter ℂ 1) (one_dvd N) (insert 1 T)
      (fun t ht => by
        rcases mem_insert.mp ht with rfl | ht'
        · exact one_dvd N
        · obtain ⟨k, -, rfl⟩ := mem_image.mp ht'
          exact keyT_dvd k) _ h
    intro k hk
    rw [← sum_filter_eq_of_injOn hinj g hk]
    have hkT : keyT k ∈ T := mem_image_of_mem keyT hk
    have hne : keyT k ≠ 1 := fun h => h1 (h ▸ hkT)
    have := hzero (keyT k) (mem_insert_of_mem hkT)
    simp only [hne, ↓reduceIte, neg_eq_zero] at this
    have hpos : ((keyT k : ℕ) : ℂ) ≠ 0 := by
      have := hgt _ hkT
      exact_mod_cast (by omega : keyT k ≠ 0)
    exact (mul_eq_zero.mp this).resolve_left hpos

/-! ## The main results -/

/-- **A combination of the Eisenstein coefficient sequences of mean-square growth `O(M²)` is the
trivial combination.** -/
theorem eq_zero_of_sum_mem_msBound [NeZero N] (s : Finset (EisKeyW N χ)) (g : EisKeyW N χ → ℂ)
    (h : ∑ k ∈ s, g k • keySeq k ∈ msBound) : ∀ k ∈ s, g k = 0 :=
  coeff_eq_zero_of_sum_mem (fun p : PrimeTo N => heckeSeq (χ (p.1 : ZMod N)) p.1) keySeq
    (fun k p => keyEig k p.1) (fun k p => hecke_keySeq k p) msBound
    (fun p _ hx => heckeSeq_mem_msBound _ p.2.1.pos hx) (fun s g hs h => block s g hs h) s g h

/-- The restriction of a sequence to the positive indices. -/
def posSeq (a : ℕ → ℂ) : {n : ℕ // n ≠ 0} → ℂ := fun n => a n

theorem posSeq_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ) (a : ι → ℕ → ℂ) :
    ∑ k ∈ s, g k • posSeq (a k) = posSeq (∑ k ∈ s, g k • a k) := by
  funext n
  simp [posSeq, Finset.sum_apply]

/-- **The Eisenstein coefficient sequences are linearly independent at the positive indices.** -/
theorem linearIndependent_posSeq_keySeq [NeZero N] :
    LinearIndependent ℂ (fun k : EisKeyW N χ => posSeq (keySeq k)) := by
  rw [linearIndependent_iff']
  intro s g hsum
  rw [posSeq_sum] at hsum
  refine eq_zero_of_sum_mem_msBound s g (mem_msBound_of_eq (b := 0) (fun n hn => ?_) msBound.zero_mem)
  have := congrFun hsum ⟨n, hn⟩
  simpa [posSeq] using this

/-- **Cusp forms and Eisenstein series**: if the positive coefficients of a cusp form of weight two
for `Γ₁(N)` lie in the span of the Eisenstein coefficient sequences, they vanish. -/
theorem posSeq_coeff_eq_zero [NeZero N]
    (g : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (h : posSeq (fun n => PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 g)) ∈
      Submodule.span ℂ (Set.range (fun k : EisKeyW N χ => posSeq (keySeq k)))) :
    posSeq (fun n => PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 g)) = 0 := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  have hc' : posSeq (∑ k ∈ c.support, c k • keySeq k) =
      posSeq (fun n => PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 g)) := by
    rw [← posSeq_sum, ← hc, Finsupp.sum]
  have hmem : ∑ k ∈ c.support, c k • keySeq k ∈ msBound := by
    refine mem_msBound_of_eq (fun n hn => ?_) (coeff_mem_msBound g)
    have := congrFun hc' ⟨n, hn⟩
    simpa [posSeq] using this
  have hzero := eq_zero_of_sum_mem_msBound c.support c hmem
  rw [← hc', sum_eq_zero fun k hk => by rw [hzero k hk, zero_smul]]
  funext n
  simp [posSeq]

end ZInQ.Contrib.EisensteinWt2
