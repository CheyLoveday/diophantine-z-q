import Mathlib

/-!
# Completion of a number field along a dense norm-compatible embedding

For a number field `K`, a complete normed field `L` and a ring map `f : K → L` with dense
range, which is bounded by `1` on the integers of `K` and whose "small" integers form the
prime `w`, the completion `K_w` is isomorphic to `L` by a ring isomorphism extending `f`.
This is the uniqueness of completions (the universal property of `UniformSpace.Completion`),
applied after comparing the `w`-adic topology on `K` with the topology pulled back by `f`.

Kind: PROVED (Mathlib only). Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open NumberField IsDedekindDomain Filter Topology

section Generic

variable {K : Type*} [Field K] [NumberField K] {L : Type*} [NormedField L]

/-- **The `w`-adic and the `f`-pulled-back unit balls agree on `K`.** PROVED. -/
theorem valuation_lt_one_iff_norm_lt_one (f : K →+* L) (w : HeightOneSpectrum (𝓞 K))
    (hint : ∀ r : 𝓞 K, ‖f (algebraMap (𝓞 K) K r)‖ ≤ 1)
    (hw : ∀ r : 𝓞 K, ‖f (algebraMap (𝓞 K) K r)‖ < 1 ↔ r ∈ w.asIdeal) (x : K) :
    w.valuation K x < 1 ↔ ‖f x‖ < 1 := by
  have hval : ∀ r : 𝓞 K, w.valuation K (algebraMap (𝓞 K) K r) = w.intValuation r :=
    fun r => w.valuation_of_algebraMap r
  have hone : ∀ r : 𝓞 K, r ∉ w.asIdeal → ‖f (algebraMap (𝓞 K) K r)‖ = 1 := fun r hr =>
    le_antisymm (hint r) (not_lt.mp fun h => hr ((hw r).mp h))
  have fwd : ∀ y : K, w.valuation K y < 1 → ‖f y‖ < 1 := by
    intro y hy
    obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer y hy.le
    have hd : (d : 𝓞 K) ∉ w.asIdeal := d.2
    have hn : n ∈ w.asIdeal := by
      rw [← w.intValuation_lt_one_iff_mem, ← hval, ← hnd, map_mul, hval,
        HeightOneSpectrum.intValuation_eq_one_iff.mpr hd, mul_one]
      exact hy
    have h2 := congrArg (fun z => ‖f z‖) hnd
    simp only [map_mul, norm_mul, hone _ hd, mul_one] at h2
    rw [h2]
    exact (hw n).mpr hn
  refine ⟨fwd x, fun hx => ?_⟩
  by_contra hcon
  push Not at hcon
  rcases hcon.eq_or_lt with h1 | h1
  · obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer x h1.symm.le
    have hd : (d : 𝓞 K) ∉ w.asIdeal := d.2
    have hn : n ∉ w.asIdeal := by
      rw [← w.intValuation_lt_one_iff_mem, ← hval, ← hnd, map_mul, hval,
        HeightOneSpectrum.intValuation_eq_one_iff.mpr hd, mul_one, ← h1]
      exact lt_irrefl _
    have h2 := congrArg (fun z => ‖f z‖) hnd
    simp only [map_mul, norm_mul, hone _ hd, mul_one, hone _ hn] at h2
    rw [h2] at hx
    exact lt_irrefl _ hx
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h1
    have h3 := fwd x⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1)
    rw [map_inv₀, norm_inv] at h3
    have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr ((map_ne_zero f).mpr hx0)
    exact lt_asymm h3 ((one_lt_inv₀ hpos).mpr hx)

/-- The norm of `K_w` on `K` is below `1` exactly where the `w`-adic valuation is. PROVED. -/
theorem norm_algebraMap_lt_one_iff (w : HeightOneSpectrum (𝓞 K)) (x : K) :
    ‖algebraMap K (w.adicCompletion K) x‖ < 1 ↔ w.valuation K x < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff, HeightOneSpectrum.algebraMap_adicCompletion]
  exact (congrArg (· < 1) (HeightOneSpectrum.adicCompletion.valued_coe K w x)).to_iff

/-- **Comparison of the two norms on `K`.** PROVED. -/
theorem norm_lt_norm_iff (f : K →+* L) (w : HeightOneSpectrum (𝓞 K))
    (hint : ∀ r : 𝓞 K, ‖f (algebraMap (𝓞 K) K r)‖ ≤ 1)
    (hw : ∀ r : 𝓞 K, ‖f (algebraMap (𝓞 K) K r)‖ < 1 ↔ r ∈ w.asIdeal) (x y : K) (hy : y ≠ 0) :
    ‖algebraMap K (w.adicCompletion K) x‖ < ‖algebraMap K (w.adicCompletion K) y‖ ↔
      ‖f x‖ < ‖f y‖ := by
  have h := (norm_algebraMap_lt_one_iff w (x / y)).trans
    (valuation_lt_one_iff_norm_lt_one f w hint hw (x / y))
  rwa [map_div₀, map_div₀, norm_div, norm_div,
    div_lt_one (norm_pos_iff.mpr ((map_ne_zero _).mpr hy)),
    div_lt_one (norm_pos_iff.mpr ((map_ne_zero _).mpr hy))] at h

/-- An additive map of uniform additive groups that pulls the neighbourhoods of `0` back
to the neighbourhoods of `0` is uniformly inducing. PROVED. -/
theorem isUniformInducing_of_comap_nhds_zero {A B : Type*} [AddGroup A] [UniformSpace A]
    [IsUniformAddGroup A] [AddGroup B] [UniformSpace B] [IsUniformAddGroup B] (g : A →+ B)
    (h : comap g (𝓝 0) = 𝓝 0) : IsUniformInducing g := by
  rw [isUniformInducing_iff, uniformity_eq_comap_nhds_zero B, uniformity_eq_comap_nhds_zero A,
    ← h, comap_comap, comap_comap]
  congr 1
  funext x
  simp [map_sub]

/-- In an ultrametric normed field, an element integral over `ℤ` has norm at most `1`.
PROVED. -/
theorem norm_le_one_of_isIntegral_int {L : Type*} [NormedField L] [IsUltrametricDist L] (y : L)
    (hy : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  have h := (Valuation.integer.integers (NormedField.valuation (K := L))).isIntegral_iff_v_le_one
    (x := y)
  rw [NormedField.valuation_apply] at h
  exact_mod_cast h.mp hy.tower_top

variable [CompleteSpace L]

/-- **Completion match from a dense norm-compatible embedding.** If `f : K → L` has dense range
in the complete normed field `L`, is bounded by `1` on `𝓞 K`, and `w` is the prime of integers
with `‖f r‖ < 1`, then there is a ring isomorphism `K_w ≃ L` extending `f`. PROVED. -/
theorem exists_completion_equiv (f : K →+* L) (w : HeightOneSpectrum (𝓞 K))
    (hint : ∀ r : 𝓞 K, ‖f (algebraMap (𝓞 K) K r)‖ ≤ 1)
    (hw : ∀ r : 𝓞 K, ‖f (algebraMap (𝓞 K) K r)‖ < 1 ↔ r ∈ w.asIdeal)
    (hd : DenseRange f) :
    ∃ j : w.adicCompletion K ≃+* L, ∀ x : K, j (algebraMap K (w.adicCompletion K) x) = f x := by
  set V := WithVal (w.valuation K)
  -- a nonzero element of `w`
  obtain ⟨c, hcw, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  set c' : K := algebraMap (𝓞 K) K c
  have hc'0 : c' ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hc0
  let ι : K →+* w.adicCompletion K := algebraMap K (w.adicCompletion K)
  let e : V →+* w.adicCompletion K := ι.comp (WithVal.equiv (w.valuation K)).toRingHom
  let g : V →+* L := f.comp (WithVal.equiv (w.valuation K)).toRingHom
  have he_apply : ∀ a : V, e a = HeightOneSpectrum.adicCompletion.ofCompletion (a : _) := by
    intro a
    change algebraMap K (w.adicCompletion K) (WithVal.equiv _ a) = _
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply, WithVal.equiv_apply,
      Algebra.algebraMap_self, RingHom.id_apply, WithVal.toVal_ofVal]
  have heU : IsUniformInducing e := by
    rw [← IsUniformInducing.of_comp_iff
      (HeightOneSpectrum.adicCompletion.isUniformInducing_toCompletion K w)]
    have : (HeightOneSpectrum.adicCompletion.toCompletion ∘ e) =
        (UniformSpace.Completion.coe' : V → _) := by
      funext a
      rw [Function.comp_apply, he_apply]
    rw [this]
    exact UniformSpace.Completion.isUniformInducing_coe V
  -- the radii
  have hr1 : 0 < ‖ι c'‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hc'0)
  have hr1' : ‖ι c'‖ < 1 := by
    rw [norm_algebraMap_lt_one_iff, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact hcw
  have hr2 : 0 < ‖f c'‖ := norm_pos_iff.mpr ((map_ne_zero f).mpr hc'0)
  have hr2' : ‖f c'‖ < 1 := (hw c).mpr hcw
  have hnhds : comap g (𝓝 0) = 𝓝 (0 : V) := by
    rw [heU.isInducing.nhds_eq_comap, map_zero]
    refine Filter.HasBasis.eq_of_same_basis
      ((Metric.nhds_basis_ball_pow hr2 hr2').comap g)
      (((Metric.nhds_basis_ball_pow hr1 hr1').comap e).congr (fun _ => Iff.rfl) ?_)
    intro n _
    ext a
    rw [Set.mem_preimage, Set.mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff]
    show ‖ι (WithVal.equiv _ a)‖ < ‖ι c'‖ ^ n ↔ ‖f (WithVal.equiv _ a)‖ < ‖f c'‖ ^ n
    have h4 := norm_lt_norm_iff f w hint hw (WithVal.equiv _ a) (c' ^ n) (pow_ne_zero n hc'0)
    rw [map_pow, map_pow, norm_pow, norm_pow] at h4
    exact h4
  have hgU : IsUniformInducing g :=
    isUniformInducing_of_comap_nhds_zero g.toAddMonoidHom hnhds
  let j0 : UniformSpace.Completion V →+* L :=
    UniformSpace.Completion.extensionHom g hgU.uniformContinuous.continuous
  have hj0U : IsUniformInducing (j0 : UniformSpace.Completion V → L) :=
    UniformSpace.Completion.isUniformInducing_extension hgU
  have hj0coe : ∀ a : V, j0 a = g a := fun a =>
    UniformSpace.Completion.extensionHom_coe g hgU.uniformContinuous.continuous a
  have hgrange : Set.range g = Set.range f := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨WithVal.toVal _ x, by
        change f (WithVal.equiv _ (WithVal.toVal _ x)) = f x
        rw [WithVal.equiv_apply, WithVal.ofVal_toVal]⟩
  have hj0surj : Function.Surjective j0 := by
    intro y
    have hcl : IsClosed (Set.range j0) := hj0U.isComplete_range.isClosed
    have hsub : Set.range g ⊆ Set.range j0 := by
      rintro _ ⟨a, rfl⟩
      exact ⟨a, hj0coe a⟩
    have : y ∈ closure (Set.range g) := by
      rw [hgrange]
      exact hd y
    exact (closure_minimal hsub hcl) this
  let jh : w.adicCompletion K →+* L :=
    { toFun := fun z => j0 z.toCompletion
      map_one' := by simp [HeightOneSpectrum.adicCompletion.toCompletion_one]
      map_mul' := fun x y => by simp [HeightOneSpectrum.adicCompletion.toCompletion_mul]
      map_zero' := by simp [HeightOneSpectrum.adicCompletion.toCompletion_zero]
      map_add' := fun x y => by simp [HeightOneSpectrum.adicCompletion.toCompletion_add] }
  have hjsurj : Function.Surjective jh := by
    intro y
    obtain ⟨z, hz⟩ := hj0surj y
    obtain ⟨u, hu⟩ := (HeightOneSpectrum.adicCompletion.equivCompletion K w).surjective z
    refine ⟨u, ?_⟩
    change j0 u.toCompletion = y
    rw [← HeightOneSpectrum.adicCompletion.equivCompletion_apply, hu, hz]
  refine ⟨RingEquiv.ofBijective jh ⟨jh.injective, hjsurj⟩, fun x => ?_⟩
  change j0 (algebraMap K (w.adicCompletion K) x).toCompletion = f x
  rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HeightOneSpectrum.adicCompletion.coe_toCompletion, hj0coe]
  change f (WithVal.equiv _ (WithVal.toVal _ x)) = f x
  rw [WithVal.equiv_apply, WithVal.ofVal_toVal]

end Generic

end ZInQ.Contrib.OneProof.Ms7E17
