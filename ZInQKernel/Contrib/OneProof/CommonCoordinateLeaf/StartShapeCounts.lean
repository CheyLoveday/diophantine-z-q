import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeCone
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts

/-!
# The global and local terms of the residual Selmer cone

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-residual-bound` (tex 4453–4648): the global
counts (tex 4519–4533: `h⁰ = 2`, `h⁰ − h¹ + h² = −2`, `H^{>2} = 0`, and the Kummer count
`h¹(G_{K,S}, 𝔽₂) = 1 + |S| + rk₂ Cl_S`), the local counts (tex 4544–4549:
`(h⁰, h¹, h²)(K_w, W) = (2, 4 + 2d_w, 2)`) and the fundamental identity `∑_{w ∣ 2} d_w = 2`
(tex 4576–4577), for the residual module `W = E[2] = 𝔽₂²` over an imaginary quadratic field.

* `twoDeg w` (definition): `d_w = [K_w : ℚ₂] = e_w f_w` if `w ∣ 2`, `0` otherwise;
* `localTriv_dims_eq` (PROVED from Milne ADT I.2.3 and I.2.8): the local counts, exactly;
* `locAtTriv_dims` (PROVED): the same for the local complex of the inflated residual module at a
  place of `S`, with `H³ = H⁻¹ = 0` (local cohomological dimension);
* `globalTriv_dims` (PROVED from Milne ADT I.4.10 and I.5.1 and the Kummer count): the global
  counts, with `h¹ ≥ 2 + 2|S|`;
* `sum_twoDeg` (PROVED): `∑_{v ∈ S} d_v = 2` when `S` contains the places above `2`;
* `twoTerm_euler` (PROVED): a complex with terms in degrees `0, 1` only has
  `h⁰ − h¹ = dim X⁰ − dim X¹` over a field.

Kinds: definitions and PROVED (from the named prints).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape

open CategoryTheory IsLocalRing NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.GenuineInst
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Manuscript.RC.Limits (trivialGaloisRep local_cohomology_dims MilneADT_I_2_8
  MilneADT_I_2_3_trivial)

/-! ### The local degree at two -/

section Local

variable {K : Type} [Field K] [NumberField K]

open scoped Classical in
/-- **`d_w`** (tex 4544–4545): `[K_w : ℚ₂] = e_w f_w` if `w ∣ 2`, and `0` otherwise.
Kind: definition. -/
def twoDeg (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  if (2 : 𝓞 K) ∈ v.asIdeal then v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ else 0

omit [NumberField K] in
theorem twoDeg_of_not_mem {v : HeightOneSpectrum (𝓞 K)} (h : (2 : 𝓞 K) ∉ v.asIdeal) :
    twoDeg v = 0 := by
  unfold twoDeg
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

omit [NumberField K] in
/-- An odd prime and `2` do not lie in one prime ideal. Kind: PROVED. -/
theorem two_not_mem_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (v : HeightOneSpectrum (𝓞 K))
    (hv : ((p : ℤ) : 𝓞 K) ∈ v.asIdeal) : (2 : 𝓞 K) ∉ v.asIdeal := by
  intro h2
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have hc : IsCoprime ((2 : ℕ) : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨a, b, hab⟩ := hc
  have e : ((a * ((2 : ℕ) : ℤ) + b * (p : ℤ) : ℤ) : 𝓞 K) = 1 := by rw [hab]; simp
  have hmem : ((a * ((2 : ℕ) : ℤ) + b * (p : ℤ) : ℤ) : 𝓞 K) ∈ v.asIdeal := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul]
    refine v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ ?_) (v.asIdeal.mul_mem_left _ hv)
    simpa using h2
  rw [e] at hmem
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hmem)

/-- **The local counts** (tex 4544–4549, Milne ADT I.2.3 and I.2.8):
`(h⁰, h¹, h²)(K_v, 𝔽₂²) = (2, 4 + 2 d_v, 2)`. Kind: PROVED from the prints. -/
theorem localTriv_dims_eq (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (v : HeightOneSpectrum (𝓞 K)) :
    Module.finrank (ZMod 2) (continuousCohomology 0
        (trivialGaloisRep (v.adicCompletion K) (Fin 2 → ZMod 2))) = 2 ∧
      Module.finrank (ZMod 2) (continuousCohomology 1
        (trivialGaloisRep (v.adicCompletion K) (Fin 2 → ZMod 2))) = 4 + 2 * twoDeg v ∧
      Module.finrank (ZMod 2) (continuousCohomology 2
        (trivialGaloisRep (v.adicCompletion K) (Fin 2 → ZMod 2))) = 2 := by
  obtain ⟨p, hp, hP⟩ := exists_primesAbove v
  let pp : Nat.Primes := ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  have hlo := placeOf_liesOver K pp v.asIdeal hP
  let _ := qpAlg K pp (placeOf K pp.2.ne_zero v.asIdeal hP)
  have hfd := qp_finiteDimensional K pp v.asIdeal hP
  obtain ⟨h0, h1, h2⟩ := local_cohomology_dims h28 h23 p
    ((placeOf K pp.2.ne_zero v.asIdeal hP).adicCompletion K)
  have hd : (if p = 2 then Module.finrank ℚ_[p]
      ((placeOf K pp.2.ne_zero v.asIdeal hP).adicCompletion K) else 0) = twoDeg v := by
    have hpv := (natCast_mem_asIdeal_iff K hp v).mpr hP
    unfold twoDeg
    by_cases hp2 : p = 2
    · have h2v : (2 : 𝓞 K) ∈ v.asIdeal := by
        subst hp2
        simpa using hpv
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp2), ite_eq_left_of_eq_true _ _ (eq_true h2v),
        finrank_qp K pp (placeOf K pp.2.ne_zero v.asIdeal hP)]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp2),
        ite_eq_right_of_eq_false _ _ (eq_false (two_not_mem_of_odd hp hp2 v hpv))]
  refine ⟨h0, h1.trans ?_, h2⟩
  rw [hd]

open scoped Classical in
/-- **The fundamental identity at two** (tex 4576–4577): if `S` contains the places above `2`,
then `∑_{v ∈ S} d_v = 2` over a quadratic field. Kind: PROVED. -/
theorem sum_twoDeg (hK2 : Module.finrank ℚ K = 2) {S : Set (HeightOneSpectrum (𝓞 K))}
    [Fintype (Places K S)]
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    ∑ v : Places K S, twoDeg v.1 = 2 := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hpr : (Ideal.span {((2 : ℕ) : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Nat.prime_iff_prime_int.mp hp)
  let _ : Fintype ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K)) :=
    (primesAbove_finite (K := K) 2).fintype
  have hsum := sum_ramificationIdx_mul_inertiaDeg (K := K) (p := 2) hK2
  have hmem : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal ↔
      v.asIdeal ∈ primesAbove K 2 := by
    intro v
    rw [← natCast_mem_asIdeal_iff K hp v]
    simp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : Places K S => (2 : 𝓞 K) ∈ v.1.asIdeal)]
  have hz : ∑ v ∈ Finset.univ.filter (fun v : Places K S => ¬ (2 : 𝓞 K) ∈ v.1.asIdeal),
      twoDeg v.1 = 0 := Finset.sum_eq_zero fun v hv =>
    twoDeg_of_not_mem (Finset.mem_filter.mp hv).2
  rw [hz, add_zero, ← hsum]
  refine Finset.sum_bij' (fun v hv => ⟨v.1.asIdeal, (hmem v.1).mp (Finset.mem_filter.mp hv).2⟩)
    (fun q _ => ⟨⟨q.1, q.2.1, ne_bot_of_mem_primesAbove K (by norm_num) q.2⟩,
      h2 _ ((hmem ⟨q.1, q.2.1, ne_bot_of_mem_primesAbove K (by norm_num) q.2⟩).mpr q.2)⟩)
    (fun _ _ => Finset.mem_univ _) (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    (fun v _ => rfl) (fun q _ => rfl) (fun v hv => ?_)
  · exact (hmem ⟨q.1, q.2.1, ne_bot_of_mem_primesAbove K (by norm_num) q.2⟩).mpr q.2
  · unfold twoDeg
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_filter.mp hv).2)]

end Local

/-! ### The local complexes of the residual module -/

section LocalComplex

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) {W : WeierstrassCurve K}

/-- **The local complex of the inflated residual module at a place has the local counts**
(tex 4544–4549): `(2, 4 + 2 d_v, 2)` in degrees `0, 1, 2` and zero in degrees `−1` and `3`.
Kind: PROVED from Milne ADT I.2.3, I.2.8 and the local cohomological dimension. -/
theorem locAtTriv_dims (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) {e₁ e₂ e₃ : K}
    (hWc : W = cubicCurve e₁ e₂ e₃) (h2t : FullTorsion K S₀ W 2) (v : Places K S) :
    Module.finrank (ZMod 2) ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology 0)
        = 2 ∧
      Module.finrank (ZMod 2)
        ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology 1) =
        4 + 2 * twoDeg v.1 ∧
      Module.finrank (ZMod 2)
        ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology 2) = 2 ∧
      Module.finrank (ZMod 2)
        ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology 3) = 0 ∧
      Module.finrank (ZMod 2)
        ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology (-1)) = 0 := by
  have key : ∀ n : ℤ, Module.finrank (ZMod 2)
      ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology n) =
      Module.finrank (ZMod 2) ((natCx (contCochains (ZMod 2) (Gloc K v.1)
        (locMod K S (ZMod 2 × ZMod 2) v.1))).toCC.homology n) := by
    intro n
    change Module.finrank (ZMod 2) ((natCx (contCochains (ZMod 2) (Gloc K v.1)
      (ZInQ.Manuscript.RC.SelmerComplex.ResMod (locMap K S v.1)
        (inflatedResidualModule hS W)))).toCC.homology n) = _
    exact finrank_natCx_triv_eq (G := Gloc K v.1)
      (M := ZInQ.Manuscript.RC.SelmerComplex.ResMod (locMap K S v.1)
        (inflatedResidualModule hS W))
      (fun g m => inflated_smul_eq hS W hWc (locMap K S v.1 g) m)
      (fun _ _ => rfl) (N := locMod K S (ZMod 2 × ZMod 2) v.1) (torsTwoLinearL hS W h2t v) n
  have low : ∀ m : ℕ, m ≤ 2 → Module.finrank (ZMod 2)
      ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology (m : ℤ)) =
      Module.finrank (ZMod 2) (continuousCohomology m
        (trivialGaloisRep (v.1.adicCompletion K) (Fin 2 → ZMod 2))) := by
    intro m hm
    rw [key, finrank_natCx_homology, finrank_genLocH_forms K S v.1 m hm]
    exact finrank_genLocH K S W2v v.1 m hm
  obtain ⟨d0, d1, d2⟩ := localTriv_dims_eq h28 h23 v.1
  refine ⟨(low 0 (by norm_num)).trans d0, (low 1 (by norm_num)).trans d1,
    (low 2 (by norm_num)).trans d2, ?_, ?_⟩
  · rw [key]
    have : Finite (locMod K S (ZMod 2 × ZMod 2) v.1) :=
      inferInstanceAs (Finite (ZMod 2 × ZMod 2))
    have := hlcd K v.1 (ZMod 2) (locMod K S (ZMod 2 × ZMod 2) v.1) inferInstance 3 (by norm_num)
    exact Module.finrank_zero_of_subsingleton
  · rw [key]
    exact finrank_natCx_homology_neg _ _ (by norm_num)

end LocalComplex

/-! ### The global complex of the residual module -/

section Global

variable {K : Type} [Field K] [NumberField K]

/-- **The global counts** (tex 4519–4533): for an imaginary quadratic `K` and finite `S`
containing the places above `2`, `C^•(G_{K,S}, 𝔽₂²)` has `h⁰ = 2`, `h⁰ − h¹ + h² = −2`,
`h³ = h⁻¹ = 0`, and `h¹ ≥ 2 + 2|S|` (the Kummer count `h¹(G_{K,S}, 𝔽₂) = 1 + |S| + rk₂ Cl_S`).
Kind: PROVED from Milne ADT I.4.10, I.5.1 and the tree's Kummer count. -/
theorem globalTriv_dims (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (hK2 : Module.finrank ℚ K = 2)
    (hTC : IsTotallyComplex K) (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology 0) = 2 ∧
      (Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology 0) : ℤ) -
          Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology 1) +
          Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology 2) =
        -2 ∧
      Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology 3) = 0 ∧
      Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology (-1)) =
        0 ∧
      2 + 2 * S.ncard ≤
        Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology 1) := by
  have h1F := h1F2_eq K hK2 hTC S hS h2
  have hW1 : hW K S 1 = 2 * h1F2 K S := rc6H1Eq_proof K S
  obtain ⟨hW0, he, -, -, -, -⟩ := globalCountsImagQuad_proof h410 h51 K hK2 hTC S hS h2
    (ZMod 2 × ZMod 2) inferInstance inferInstance finrank_zmod2_sq
  have hW0' : hW K S 0 = 2 := hW0
  have he' : (hW K S 0 : ℤ) - hW K S 1 + hW K S 2 = -2 := he
  have g : ∀ m : ℕ, m ≤ 2 → Module.finrank (ZMod 2)
      ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology (m : ℤ)) = hW K S m := by
    intro m hm
    exact (finrank_natCx_homology _ m).trans (genHEquiv K S m hm).finrank_eq
  have g0 : Module.finrank (ZMod 2)
      ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology 0) = hW K S 0 := g 0 (by norm_num)
  have g1 : Module.finrank (ZMod 2)
      ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology 1) = hW K S 1 := g 1 (by norm_num)
  have g2 : Module.finrank (ZMod 2)
      ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology 2) = hW K S 2 := g 2 (by norm_num)
  have : Finite (Wgen K S) := inferInstanceAs (Finite (ZMod 2 × ZMod 2))
  have g3 : Module.finrank (ZMod 2)
      ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology 3) = 0 := by
    have := globalBinary_homology_range K S (Wgen K S) h410 hTC hS h2 3 (Or.inr (by norm_num))
    exact Module.finrank_zero_of_subsingleton
  have gm : Module.finrank (ZMod 2)
      ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology (-1)) = 0 := by
    have := globalBinary_homology_range K S (Wgen K S) h410 hTC hS h2 (-1) (Or.inl (by norm_num))
    exact Module.finrank_zero_of_subsingleton
  refine ⟨g0.trans hW0', ?_, g3, gm, ?_⟩
  · rw [g0, g1, g2]; exact he'
  · rw [g1, hW1, h1F]; omega

end Global

/-! ### Two-term complexes -/

section TwoTerm

variable {R : Type} [Field R]

/-- `hⁿ + rk dⁿ⁻¹ = dim ker dⁿ`. Kind: PROVED. -/
theorem finrank_homology_add (C : GCx R) (n : ℤ) [Module.Finite R (C.X n)] :
    Module.finrank R (C.toCC.homology n) +
        Module.finrank R (LinearMap.range (C.d (n - 1) n (by omega))) =
      Module.finrank R (LinearMap.ker (C.d n (n + 1) rfl)) := by
  rw [(homologySubquotEquiv C n).finrank_eq]
  have hle : LinearMap.range (C.d (n - 1) n (by omega)) ≤ LinearMap.ker (C.d n (n + 1) rfl) := by
    rintro _ ⟨y, rfl⟩
    exact C.d_d _ _ _ _ _ y
  rw [← (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- **A complex with terms in degrees `0, 1` only has `h⁰ − h¹ = dim X⁰ − dim X¹`.**
Kind: PROVED. -/
theorem twoTerm_euler (C : GCx R) (h : ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton (C.X n))
    [Module.Finite R (C.X 0)] [Module.Finite R (C.X 1)] :
    (Module.finrank R (C.toCC.homology 0) : ℤ) - Module.finrank R (C.toCC.homology 1) =
      Module.finrank R (C.X 0) - Module.finrank R (C.X 1) := by
  have e0 := finrank_homology_add C 0
  have e1 := finrank_homology_add C 1
  have hm : Subsingleton (C.X (0 - 1)) := h _ (Or.inl (by norm_num))
  have z0 := finrank_range_of_subsingleton_dom (C.d (0 - 1) 0 (by omega))
  have hr : ∀ (i : ℤ) (hi : i + 1 = 1), Module.finrank R (LinearMap.range (C.d i 1 hi)) =
      Module.finrank R (LinearMap.range (C.d 0 1 rfl)) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  have h2 : Subsingleton (C.X (1 + 1)) := h _ (Or.inr (by norm_num))
  have hk : LinearMap.ker (C.d 1 (1 + 1) rfl) = ⊤ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact Subsingleton.elim _ _
  rw [hk, finrank_top] at e1
  rw [hr] at e1
  have rn := LinearMap.finrank_range_add_finrank_ker (C.d 0 (0 + 1) rfl)
  have e0' : Module.finrank R (LinearMap.ker (C.d 0 (0 + 1) rfl)) =
      Module.finrank R (C.toCC.homology 0) := by omega
  have hr1 : Module.finrank R (LinearMap.range (C.d 0 (0 + 1) rfl)) =
      Module.finrank R (LinearMap.range (C.d 0 1 rfl)) := rfl
  omega

/-- A complex with terms in degrees `0, 1` has zero cohomology elsewhere. Kind: PROVED. -/
theorem twoTerm_finrank_zero (C : GCx R) (h : ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton (C.X n))
    (n : ℤ) (hn : n < 0 ∨ 1 < n) : Module.finrank R (C.toCC.homology n) = 0 := by
  have := homology_subsingleton_of_term C n (h n hn)
  exact Module.finrank_zero_of_subsingleton

end TwoTerm

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape
