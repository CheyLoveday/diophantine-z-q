import ZInQKernel.Contrib.OneProof.RC.Even.AppEResModTwo
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# E7, the S-unit count: `d₂(O_{K,S}^×) = r + s`

For a number field `K` with a real embedding and a finite set `S` of maximal ideals of `𝓞 K`, the
group of `S`-units `O_{K,S}^× = S.unit K` (Mathlib: the `x ∈ Kˣ` with `v(x) = 1` for every `v ∉ S`)
has

  `d₂(O_{K,S}^×) = dim_{𝔽₂} O_{K,S}^×/(O_{K,S}^×)² = #{infinite places of K} + #S`   (`d2_sUnit`).

Proof, from Mathlib's Dirichlet unit theorem and the finiteness of the class group:
* `μ(K) = {±1}` (a real embedding), and `𝓞_K^×/μ(K)` is free of rank `r - 1`
  (`NumberField.Units.basisModTorsion`), so `d₂(𝓞_K^×) = 1 + (r - 1) = r` (`d2_units`);
* the valuations at `S` give `0 → 𝓞_K^× → O_{K,S}^× → Λ → 0` with `Λ ⊆ ℤ^S` (`sVal`,
  `sVal_eq_zero_iff`); for each `v ∈ S` a generator `π_v` of `v^h` (`h` the class number) is an
  `S`-unit whose valuation vector is supported exactly at `v`, so `Λ` is free of rank `#S`;
* `d₂` is additive on such sequences (`d2_exact`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open IsDedekindDomain NumberField

section Units

variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
/-- With a real embedding, the roots of unity of `K` are `±1`. -/
theorem torsion_eq_one_or_neg_one (φ : K →+* ℝ) (ζ : Units.torsion K) :
    (ζ : (𝓞 K)ˣ) = 1 ∨ (ζ : (𝓞 K)ˣ) = -1 := by
  obtain ⟨n, hn, hζn⟩ := (isOfFinOrder_iff_pow_eq_one).1 ((CommGroup.mem_torsion _).1 ζ.2)
  set ψ : 𝓞 K →+* ℝ := φ.comp (algebraMap (𝓞 K) K)
  have hψ : Function.Injective ψ := φ.injective.comp (RingOfIntegers.coe_injective)
  have hx : ψ ((ζ : (𝓞 K)ˣ) : 𝓞 K) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hζn, Units.val_one, map_one]
  have habs : |ψ ((ζ : (𝓞 K)ˣ) : 𝓞 K)| = 1 := by
    have h1 : |ψ ((ζ : (𝓞 K)ˣ) : 𝓞 K)| ^ n = 1 := by rw [← abs_pow, hx, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn.ne').1 h1
  rcases (abs_eq zero_le_one).1 habs with h | h
  · left
    exact Units.ext (hψ (by rw [h, Units.val_one, map_one]))
  · right
    exact Units.ext (hψ (by rw [h, Units.val_neg, Units.val_one, map_neg, map_one]))

theorem card_torsion_eq_two (φ : K →+* ℝ) : Nat.card (Units.torsion K) = 2 := by
  have hneg : (-1 : (𝓞 K)ˣ) ∈ Units.torsion K :=
    (CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simp⟩)
  have hne : (1 : (𝓞 K)ˣ) ≠ -1 := by
    intro h
    have h2 := congrArg (fun u : (𝓞 K)ˣ => ((u : 𝓞 K) : K)) h
    simp only [Units.val_one, Units.val_neg, map_one, map_neg] at h2
    norm_num at h2
  rw [Nat.card_eq_two_iff]
  refine ⟨1, ⟨-1, hneg⟩, fun h => hne (congrArg Subtype.val h), ?_⟩
  ext ζ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases torsion_eq_one_or_neg_one K φ ζ with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

theorem d2_torsion (φ : K →+* ℝ) : d2 (Additive (Units.torsion K)) = 1 := by
  refine d2_of_card_two (by rw [Nat.card_congr Additive.toMul]; exact card_torsion_eq_two K φ) ?_
  intro t
  rcases torsion_eq_one_or_neg_one K φ t.toMul with h | h
  · rw [show t = Additive.ofMul t.toMul from rfl, ← ofMul_pow]
    rw [show (t.toMul : Units.torsion K) ^ 2 = 1 from Subtype.ext (by
      rw [Subgroup.coe_pow, h, one_pow]; rfl)]
    rfl
  · rw [show t = Additive.ofMul t.toMul from rfl, ← ofMul_pow]
    rw [show (t.toMul : Units.torsion K) ^ 2 = 1 from Subtype.ext (by
      rw [Subgroup.coe_pow, h, neg_one_sq]; rfl)]
    rfl

/-- `μ(K) → 𝓞_K^×`, additively. -/
abbrev fTors : Additive (Units.torsion K) →+ Additive (𝓞 K)ˣ := (Units.torsion K).subtype.toAdditive

/-- `𝓞_K^× → 𝓞_K^×/μ(K)`, additively. -/
abbrev gTors : Additive (𝓞 K)ˣ →+ Additive ((𝓞 K)ˣ ⧸ Units.torsion K) :=
  (QuotientGroup.mk' (Units.torsion K)).toAdditive

omit [NumberField K] in
theorem fTors_injective : Function.Injective (fTors K) := fun _ _ h =>
  Additive.toMul.injective (Subtype.ext (Additive.ofMul.injective h))

omit [NumberField K] in
theorem gTors_surjective : Function.Surjective (gTors K) := by
  intro y
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (Units.torsion K) y.toMul
  exact ⟨Additive.ofMul x, by rw [MonoidHom.toAdditive_apply_apply, toMul_ofMul, hx]; rfl⟩

omit [NumberField K] in
theorem gTors_exact (a : Additive (𝓞 K)ˣ) : gTors K a = 0 ↔ ∃ b, fTors K b = a := by
  rw [MonoidHom.toAdditive_apply_apply, ofMul_eq_zero, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  exact ⟨fun h => ⟨Additive.ofMul ⟨_, h⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.toMul.2⟩

theorem finite_modTwo_units (φ : K →+* ℝ) : Finite (ModTwo (Additive (𝓞 K)ˣ)) := by
  have : Finite (Additive (Units.torsion K)) :=
    Nat.finite_of_card_ne_zero (by
      rw [Nat.card_congr Additive.toMul, card_torsion_eq_two K φ]; exact two_ne_zero)
  have := finite_modTwo_of_finite (T := Additive (Units.torsion K))
  have := finite_modTwo_of_basis (Units.basisModTorsion K)
  exact finite_modTwo_of_exact (C := Additive ((𝓞 K)ˣ ⧸ Units.torsion K)) (fTors K) (gTors K)
    (gTors_surjective K) (gTors_exact K)

/-- **`d₂(𝓞_K^×) = #{infinite places}`** for a number field with a real embedding. -/
theorem d2_units (φ : K →+* ℝ) : d2 (Additive (𝓞 K)ˣ) = Fintype.card (InfinitePlace K) := by
  have := finite_modTwo_units K φ
  rw [d2_exact (C := Additive ((𝓞 K)ˣ ⧸ Units.torsion K)) (fTors K) (gTors K)
    (fTors_injective K) (gTors_surjective K) (gTors_exact K)
    (fun c hc => eq_zero_of_two_nsmul_of_basis (Units.basisModTorsion K) hc),
    d2_torsion K φ, d2_of_basis (Units.basisModTorsion K), Fintype.card_fin, Units.rank]
  have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  omega

end Units

section SUnits

variable (K : Type*) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

theorem valuation_units_map_eq_one (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
    v.valuation K ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u : Kˣ) : K) = 1 := by
  rw [← HeightOneSpectrum.valuationOfNeZero_eq, HeightOneSpectrum.valuation_of_unit_eq]
  rfl

/-- `𝓞_K^× → O_{K,S}^×`. -/
def unitsToSUnit : (𝓞 K)ˣ →* S.unit K where
  toFun u := ⟨Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u,
    fun v _ => valuation_units_map_eq_one K v u⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem unitsToSUnit_injective : Function.Injective (unitsToSUnit K S) := by
  intro u u' h
  have h' := congrArg (fun x : S.unit K => ((x : Kˣ) : K)) h
  exact Units.ext (RingOfIntegers.coe_injective h')

/-- **The valuations at `S`**, `O_{K,S}^× → ℤ^S`. -/
def sVal : Additive (S.unit K) →+ (S → ℤ) where
  toFun x v := Multiplicative.toAdd ((v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero
    ((x.toMul : S.unit K) : Kˣ))
  map_zero' := by
    funext v
    simp
  map_add' x y := by
    funext v
    simp

/-- An element of `Kˣ` with valuation `1` everywhere is a unit of `𝓞 K`. -/
theorem exists_unit_of_valuation_eq_one (y : Kˣ)
    (hy : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (y : K) = 1) :
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u = y := by
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (y : K)
    fun v => (hy v).le
  obtain ⟨r', hr'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((y⁻¹ : Kˣ) : K)
    fun v => by rw [Units.val_inv_eq_inv_val, map_inv₀, hy v, inv_one]
  have h1 : r * r' = 1 := (IsFractionRing.injective (𝓞 K) K) (by
    rw [map_mul, hr, hr', map_one, Units.mul_inv])
  refine ⟨⟨r, r', h1, by rw [mul_comm, h1]⟩, Units.ext ?_⟩
  exact hr

theorem sVal_eq_zero_iff (x : Additive (S.unit K)) :
    sVal K S x = 0 ↔ ∃ u, (unitsToSUnit K S).toAdditive u = x := by
  constructor
  · intro hx
    have hv : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (((x.toMul : S.unit K) : Kˣ) : K) = 1 := by
      intro v
      by_cases hvS : v ∈ S
      · have h := congrFun hx ⟨v, hvS⟩
        change Multiplicative.toAdd (v.valuationOfNeZero ((x.toMul : S.unit K) : Kˣ)) = 0 at h
        rw [← HeightOneSpectrum.valuationOfNeZero_eq,
          show v.valuationOfNeZero ((x.toMul : S.unit K) : Kˣ) = 1 from h]
        rfl
      · exact (x.toMul).2 v hvS
    obtain ⟨u, hu⟩ := exists_unit_of_valuation_eq_one K _ hv
    exact ⟨Additive.ofMul u, Subtype.ext hu⟩
  · rintro ⟨u, rfl⟩
    funext v
    change Multiplicative.toAdd (v.1.valuationOfNeZero
      (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u.toMul)) = 0
    rw [HeightOneSpectrum.valuation_of_unit_eq]
    rfl

/-- For a maximal ideal `v`, a generator `π` of `v^h` (`h` the class number): `π ∈ v`, and `π`
lies in no other maximal ideal. -/
theorem exists_generator_pow (v : HeightOneSpectrum (𝓞 K)) :
    ∃ π : 𝓞 K, π ≠ 0 ∧ π ∈ v.asIdeal ∧
      ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → π ∉ w.asIdeal := by
  set h := Fintype.card (ClassGroup (𝓞 K)) with hh
  have hI : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
    mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have hIh : v.asIdeal ^ h ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hI h
  have hprinc : Submodule.IsPrincipal (v.asIdeal ^ h) := by
    rw [← ClassGroup.mk0_eq_one_iff hIh]
    have := pow_card_eq_one (G := ClassGroup (𝓞 K)) (x := ClassGroup.mk0 ⟨v.asIdeal, hI⟩)
    rw [← hh, ← map_pow] at this
    convert this using 2
  set π := Submodule.IsPrincipal.generator (v.asIdeal ^ h)
  have hspan : v.asIdeal ^ h = Ideal.span {π} :=
    (Ideal.span_singleton_generator (v.asIdeal ^ h)).symm
  have hpos : 0 < h := Fintype.card_pos
  refine ⟨π, ?_, ?_, ?_⟩
  · intro h0
    have : v.asIdeal ^ h = ⊥ := by rw [hspan, h0, Ideal.span_singleton_eq_bot.2 rfl]
    exact v.ne_bot (pow_eq_zero_iff hpos.ne' |>.1 this)
  · have hle : v.asIdeal ^ h ≤ v.asIdeal := Ideal.pow_le_self hpos.ne'
    exact hle (hspan ▸ Ideal.subset_span (Set.mem_singleton π))
  · intro w hw hπw
    have hle : v.asIdeal ^ h ≤ w.asIdeal := by
      rw [hspan, Ideal.span_le, Set.singleton_subset_iff]
      exact hπw
    have hvw : v.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le hle
    have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    exact hw (HeightOneSpectrum.ext (hmax.eq_of_le w.isPrime.ne_top hvw).symm)

variable {K} in
/-- A diagonal family with nonzero diagonal is linearly independent over `ℤ`. -/
theorem linearIndependent_diag {ι : Type*} [Fintype ι] (F : ι → ι → ℤ)
    (hdiag : ∀ i, F i i ≠ 0) (hoff : ∀ i j, i ≠ j → F i j = 0) : LinearIndependent ℤ F := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrFun hg j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [hoff i j hij, mul_zero])
    (fun hj => absurd (Finset.mem_univ j) hj)] at h
  exact (mul_eq_zero.1 h).resolve_right (hdiag j)

/-- **`d₂(O_{K,S}^×) = #{infinite places} + #S`** for a number field with a real embedding and a
finite set `S` of maximal ideals. -/
theorem d2_sUnit (φ : K →+* ℝ) (hS : S.Finite) :
    d2 (Additive (S.unit K)) = Fintype.card (InfinitePlace K) + Nat.card S := by
  classical
  have hfS : Finite S := hS.to_subtype
  have := Fintype.ofFinite S
  -- the generators
  choose π hπ0 hπv hπw using exists_generator_pow K
  have hmem : ∀ v : S, Units.mk0 (algebraMap (𝓞 K) K (π v)) ((map_ne_zero_iff _
      (RingOfIntegers.coe_injective)).2 (hπ0 v)) ∈ S.unit K := by
    intro v w hw
    change w.valuation K (algebraMap (𝓞 K) K (π v)) = 1
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hπw v w (fun h => hw (h ▸ v.2))
  set e : S → Additive (S.unit K) := fun v => Additive.ofMul ⟨_, hmem v⟩ with he
  have hval : ∀ v w : S, sVal K S (e v) w =
      Multiplicative.toAdd ((w : HeightOneSpectrum (𝓞 K)).valuationOfNeZero
        (Units.mk0 (algebraMap (𝓞 K) K (π v)) ((map_ne_zero_iff _
          (RingOfIntegers.coe_injective)).2 (hπ0 v)))) := fun _ _ => rfl
  have hdiag : ∀ v : S, sVal K S (e v) v ≠ 0 := by
    intro v h0
    rw [hval] at h0
    have h1 : (v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero (Units.mk0 (algebraMap (𝓞 K) K
        (π v)) ((map_ne_zero_iff _ (RingOfIntegers.coe_injective)).2 (hπ0 v))) = 1 := h0
    have h2 := congrArg (fun m : Multiplicative ℤ => (m : WithZero (Multiplicative ℤ))) h1
    simp only [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0, WithZero.coe_one] at h2
    have h3 := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) (v : HeightOneSpectrum (𝓞 K))
      (π v)).2 (hπv v)
    rw [h2] at h3
    exact lt_irrefl _ h3
  have hoff : ∀ v w : S, v ≠ w → sVal K S (e v) w = 0 := by
    intro v w hvw
    rw [hval]
    have h1 : (w : HeightOneSpectrum (𝓞 K)).valuation K (algebraMap (𝓞 K) K (π v)) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
      exact hπw v w (fun h => hvw (Subtype.ext h.symm))
    have h2 : (w : HeightOneSpectrum (𝓞 K)).valuationOfNeZero (Units.mk0 (algebraMap (𝓞 K) K
        (π v)) ((map_ne_zero_iff _ (RingOfIntegers.coe_injective)).2 (hπ0 v))) = 1 := by
      rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0, h1]
      rfl
    rw [h2]
    rfl
  -- the image `Λ` and its basis
  set N : Submodule ℤ (S → ℤ) := (sVal K S).range.toIntSubmodule with hN
  obtain ⟨n, bN⟩ := Submodule.basisOfPid (Pi.basisFun ℤ S) N
  have hfam : LinearIndependent ℤ (fun v : S => (⟨sVal K S (e v), ⟨e v, rfl⟩⟩ : N)) := by
    apply LinearIndependent.of_comp N.subtype
    exact linearIndependent_diag (fun v w => sVal K S (e v) w) hdiag hoff
  have hn1 : Fintype.card S ≤ n := by
    have := hfam.fintype_card_le_finrank
    rwa [Module.finrank_eq_card_basis bN, Fintype.card_fin] at this
  have hn2 : n ≤ Fintype.card S := by
    have h1 := Submodule.finrank_le N
    rwa [Module.finrank_eq_card_basis bN, Fintype.card_fin, Module.finrank_fintype_fun_eq_card]
      at h1
  have hcongr : (sVal K S).range ≃+ N := AddEquiv.refl _
  have hdN : d2 (sVal K S).range = n := by
    rw [d2_eq_of_addEquiv hcongr, d2_of_basis bN, Fintype.card_fin]
  have hfinN : Finite (ModTwo (sVal K S).range) := by
    have := finite_modTwo_of_basis bN
    exact finite_modTwo_of_addEquiv hcongr.symm
  have := finite_modTwo_units K φ
  have hex : ∀ a, (sVal K S).rangeRestrict a = 0 ↔ ∃ u, (unitsToSUnit K S).toAdditive u = a :=
    fun a => by
      rw [← sVal_eq_zero_iff]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hC : ∀ c : (sVal K S).range, 2 • c = 0 → c = 0 := by
    intro c hc
    apply Subtype.ext
    funext v
    have h : (c : S → ℤ) v + (c : S → ℤ) v = 0 := by
      have := congrArg (fun x : (sVal K S).range => (x : S → ℤ) v) hc
      simpa [two_nsmul] using this
    change (c : S → ℤ) v = 0
    omega
  have hfinA := finite_modTwo_of_exact (unitsToSUnit K S).toAdditive (sVal K S).rangeRestrict
    (AddMonoidHom.rangeRestrict_surjective _) hex
  rw [d2_exact (unitsToSUnit K S).toAdditive (sVal K S).rangeRestrict
    (unitsToSUnit_injective K S) (AddMonoidHom.rangeRestrict_surjective _) hex hC,
    d2_units K φ, hdN, Nat.card_eq_fintype_card]
  omega

end SUnits

end ZInQ.Manuscript.RC.Even.E7
