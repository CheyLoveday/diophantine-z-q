import ZInQKernel.Contrib.OneProof.K16InvLift

/-!
# K16 bad places: `2`-adic completeness inputs for `InvLift`

The lifting theorem `invLift_of_hasTwoAdicFrobenius` uses two completeness properties of `T`,
stated with `pw T k = 2ᵏ T`:

* Hausdorff: `∀ t, (∀ k, t ∈ pw T k) → t = 0`;
* precomplete: a sequence with `s (k+1) - s k ∈ pw T k` has a limit `L` with
  `L - s k ∈ pw T k` for all `k`.

Here they are derived

* from Mathlib's `IsHausdorff` / `IsPrecomplete` for the ideal `(2)` of any commutative ring `R`
  over which `T` is a module (`twoAdicHaus_of_isHausdorff`, `twoAdicPrec_of_isPrecomplete`);
* for `ℤ₂` itself (`twoAdicHaus_padicInt`, `twoAdicPrec_padicInt`), from
  `IsAdicComplete (maximalIdeal ℤ₂) ℤ₂` and `maximalIdeal ℤ₂ = (2)`;
* for a free `ℤ₂`-module with a finite basis (`twoAdicHaus_of_basis`, `twoAdicPrec_of_basis`),
  coordinatewise.

The headline corollary `invLift_of_hasTwoAdicFrobenius_of_basis` discharges `InvLift` for a
finite free `ℤ₂`-module `T` (such as `T₂E`) whose levels `T/2ᵏ` are realised by finite discrete
`G`-modules, under `HasTwoAdicFrobenius N F`.
-/

universe u v w

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Contrib.TwoAdicCohomology

section Ring

variable {R : Type*} [CommRing R] {T : Type v} [AddCommGroup T] [Module R T]

theorem two_pow_smul_eq_nsmul (k : ℕ) (b : T) : ((2 : R) ^ k) • b = 2 ^ k • b := by
  rw [← Nat.cast_smul_eq_nsmul R (2 ^ k) b, Nat.cast_pow, Nat.cast_ofNat]

theorem mem_span_two_pow_smul_top_iff (k : ℕ) (t : T) :
    t ∈ ((Ideal.span {(2 : R)}) ^ k • ⊤ : Submodule R T) ↔ t ∈ pw T k := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨b, -, rfl⟩
    exact ⟨b, two_pow_smul_eq_nsmul k b⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, Submodule.mem_top, two_pow_smul_eq_nsmul k b⟩

theorem twoAdicHaus_of_isHausdorff (R : Type*) [CommRing R] [Module R T]
    [IsHausdorff (Ideal.span {(2 : R)}) T] :
    ∀ t : T, (∀ k : ℕ, t ∈ pw T k) → t = 0 := fun t h =>
  IsHausdorff.haus' (I := Ideal.span {(2 : R)}) t fun k =>
    SModEq.sub_mem.mpr (by rw [sub_zero, mem_span_two_pow_smul_top_iff]; exact h k)

/-- Telescoping: successive differences in `2ᵏ T` give `s (m + j) - s m ∈ 2ᵐ T`. -/
theorem pw_telescope {X : Type v} [AddCommGroup X] (s : ℕ → X)
    (hs : ∀ k : ℕ, s (k + 1) - s k ∈ pw X k) (m j : ℕ) : s (m + j) - s m ∈ pw X m := by
  induction j with
  | zero => rw [Nat.add_zero, sub_self]; exact (pw X m).zero_mem
  | succ j ih =>
    have e : s (m + (j + 1)) - s m = (s (m + j + 1) - s (m + j)) + (s (m + j) - s m) := by
      rw [← Nat.add_assoc]
      abel
    rw [e]
    exact (pw X m).add_mem (invLiftPw_mono (Nat.le_add_right m j) (hs (m + j))) ih

theorem twoAdicPrec_of_isPrecomplete (R : Type*) [CommRing R] [Module R T]
    [IsPrecomplete (Ideal.span {(2 : R)}) T] :
    ∀ s : ℕ → T, (∀ k : ℕ, s (k + 1) - s k ∈ pw T k) →
      ∃ L : T, ∀ k : ℕ, L - s k ∈ pw T k := by
  intro s hs
  have hc : ∀ {m n : ℕ}, m ≤ n →
      s m ≡ s n [SMOD ((Ideal.span {(2 : R)}) ^ m • ⊤ : Submodule R T)] := by
    intro m n hmn
    rw [SModEq.sub_mem, mem_span_two_pow_smul_top_iff, ← neg_sub]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact (pw T m).neg_mem (pw_telescope s hs m j)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(2 : R)}) s hc
  refine ⟨L, fun k => ?_⟩
  have h := hL k
  rw [SModEq.sub_mem, mem_span_two_pow_smul_top_iff, ← neg_sub] at h
  simpa using (pw T k).neg_mem h

end Ring

section PadicInt

theorem span_two_eq_maximalIdeal_padicInt :
    Ideal.span {(2 : ℤ_[2])} = IsLocalRing.maximalIdeal ℤ_[2] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  norm_num

theorem twoAdicHaus_padicInt : ∀ t : ℤ_[2], (∀ k : ℕ, t ∈ pw ℤ_[2] k) → t = 0 := by
  have : IsHausdorff (Ideal.span {(2 : ℤ_[2])}) ℤ_[2] := by
    rw [span_two_eq_maximalIdeal_padicInt]
    infer_instance
  exact twoAdicHaus_of_isHausdorff ℤ_[2]

theorem twoAdicPrec_padicInt : ∀ s : ℕ → ℤ_[2], (∀ k : ℕ, s (k + 1) - s k ∈ pw ℤ_[2] k) →
    ∃ L : ℤ_[2], ∀ k : ℕ, L - s k ∈ pw ℤ_[2] k := by
  have : IsPrecomplete (Ideal.span {(2 : ℤ_[2])}) ℤ_[2] := by
    rw [span_two_eq_maximalIdeal_padicInt]
    infer_instance
  exact twoAdicPrec_of_isPrecomplete ℤ_[2]

end PadicInt

section Basis

variable {T : Type v} [AddCommGroup T] [Module ℤ_[2] T] {ι : Type*}

theorem repr_mem_pw (b : Module.Basis ι ℤ_[2] T) {k : ℕ} {t : T} (ht : t ∈ pw T k) (i : ι) :
    b.repr t i ∈ pw ℤ_[2] k := by
  obtain ⟨u, rfl⟩ := ht
  exact ⟨b.repr u i, by rw [map_nsmul, Finsupp.smul_apply]⟩

theorem twoAdicHaus_of_basis (b : Module.Basis ι ℤ_[2] T) : ∀ t : T, (∀ k : ℕ, t ∈ pw T k) → t = 0 := by
  intro t h
  have hr : b.repr t = 0 := by
    refine Finsupp.ext fun i => ?_
    rw [Finsupp.zero_apply]
    exact twoAdicHaus_padicInt _ fun k => repr_mem_pw b (h k) i
  simpa using hr

theorem twoAdicPrec_of_basis [Finite ι] (b : Module.Basis ι ℤ_[2] T) :
    ∀ s : ℕ → T, (∀ k : ℕ, s (k + 1) - s k ∈ pw T k) →
      ∃ L : T, ∀ k : ℕ, L - s k ∈ pw T k := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro s hs
  have hco : ∀ i : ι, ∃ l : ℤ_[2], ∀ k : ℕ, l - b.repr (s k) i ∈ pw ℤ_[2] k := by
    intro i
    refine twoAdicPrec_padicInt (fun k => b.repr (s k) i) fun k => ?_
    have h := repr_mem_pw b (hs k) i
    rwa [map_sub, Finsupp.sub_apply] at h
  choose l hl using hco
  refine ⟨∑ i, l i • b i, fun k => ?_⟩
  have e : ∑ i, l i • b i - s k = ∑ i, (l i - b.repr (s k) i) • b i := by
    conv_lhs => rw [← b.sum_repr (s k)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [e]
  refine (pw T k).sum_mem fun i _ => ?_
  obtain ⟨u, hu⟩ := hl i k
  rw [hu]
  exact ⟨u • b i, smul_assoc _ _ _⟩

end Basis

section Corollary

variable {G : Type u} [Group G] [TopologicalSpace G]
  {T : Type v} [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction G T]

/-- **`InvLift` for a finite free `ℤ₂`-module.** Under `HasTwoAdicFrobenius N F`, if `T` has a
finite `ℤ₂`-basis and each level `T/2ᵏ` is realised by a finite discrete `G`-module, then every
level-`n` reduction `red` satisfies `InvLift N red`. -/
theorem invLift_of_hasTwoAdicFrobenius_of_basis {N : Subgroup G} {F : G}
    (hq : HasTwoAdicFrobenius N F) {ι : Type*} [Finite ι] (b : Module.Basis ι ℤ_[2] T)
    (M : ℕ → Type w) [∀ k, AddCommGroup (M k)] [∀ k, DistribMulAction G (M k)]
    [∀ k, Finite (M k)] (redk : ∀ k : ℕ, T →+ M k)
    (hrk : ∀ k : ℕ, IsLevelReduction (G := G) k (redk k))
    (hdisck : ∀ k : ℕ, IsDiscreteAction G (M k))
    {Mn : Type w} [AddCommGroup Mn] [DistribMulAction G Mn]
    {n : ℕ} {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red) : InvLift N red :=
  invLift_of_hasTwoAdicFrobenius hq M redk hrk hdisck (twoAdicHaus_of_basis b)
    (twoAdicPrec_of_basis b) hr

end Corollary

end ZInQ.Contrib.K16LocalCone
