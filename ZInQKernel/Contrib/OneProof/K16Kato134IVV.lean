import ZInQKernel.Contrib.OneProof.K16EllNoCM
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoRankTate
import Mathlib.Algebra.Group.Commutator

/-! # Kato, Theorem 13.4 (iv) and (v) for `T = T₂E(χ)` from Serre's open image

Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295 (2004),
Theorem 13.4, p. 226, hypotheses (iv) and (v), verbatim:

* "(iv) T ⊗_{O_L} L is irreducible as a representation of Gal(ℚ̄/ℚ) over L."
* "(v) There exists an element σ of Gal(ℚ̄/ℚ(ζ_{p^∞})) such that
  dim_L(Ker(1 − σ; T ⊗_{O_L} L → T ⊗_{O_L} L)) = 1."

Here `p = 2`, `L = ℚ₂`, `O_L = ℤ₂`, `T = ellTate E Ω` (`Ω = katoGTOmega`, an algebraic closure of
`ℚ`), and the Galois action is `ρ = katoRTTwistRep E χ`, `σ ↦ χ(σ) · ρ_E(σ)`, for an arbitrary
character `χ : Gal(Ω/ℚ) →* ℤˣ`.

## The leaf (stated, not proved)

`SerreOpenImage2 E` (OPEN input, a printed theorem). Serre, *Propriétés galoisiennes des points
d'ordre fini des courbes elliptiques*, Invent. Math. 15 (1972), p. 260, (4), for `E` without
complex multiplication over a number field: "(4) Pour tout l ∈ P, φ_{l^∞}(G) est un sous-groupe
ouvert de Aut(E_{l^∞}) … L'assertion (4) a déjà été démontrée: c'est le résultat principal de MG,
cf. p. IV−11".

TRANSCRIPTION: an open subgroup of `Aut(E_{2^∞}) ≅ GL₂(ℤ₂)` contains some `1 + 2^k M₂(ℤ₂)`. In
Lean: under `EllNoCMQbar E` (`End_{Ω}(E) = ℤ`, from `K16EllNoCM`) there is `k` such that every
`ℤ₂`-linear automorphism `g` of `T₂E` with `g ≡ 1 mod 2^k` (i.e. `g t - t ∈ 2^k T₂E` for all `t`)
is `ρ_E(σ)` for some `σ`.

## Results (PROVED from the leaf)

* `k134_kato_v` — (v): there is `σ` fixing every `2`-power root of unity in `Ω` with
  `finrank_{ℚ₂} ker(1 − ρ(σ) ⊗ ℚ₂) = 1` on `ℚ₂ ⊗_{ℤ₂} T`. With a `ℤ₂`-basis `e₁, e₂` of `T` and
  `a = 2^{k+1}`, take `ρ_E(σ₁) = diag(1 + a, 1)`, `ρ_E(σ₂) = 1 + a E₁₂` and `σ = ⁅σ₁, σ₂⁆`. It fixes
  `μ_{2^∞}` because `Gal` acts on `μ_{2^k}` through the abelian group `(ℤ/2^k)ˣ` (the modular
  cyclotomic character), `χ(σ) = 1` because `ℤˣ` is abelian, and `ρ_E(σ) = 1 + a² E₁₂`, whose
  fixed space over `ℚ₂` is the line `ℚ₂ e₁`.
* `k134_kato_iv` — (iv): the only `ℚ₂`-subspaces of `ℚ₂ ⊗_{ℤ₂} T` stable under every
  `ρ(σ) ⊗ ℚ₂` are `⊥` and `⊤`. Stability under `±ρ_E(σ)` for `ρ_E(σ) = 1 + a E₁₂` and
  `1 + a E₂₁` forces a nonzero stable subspace to contain `e₁` and `e₂`.

Local instances: none. Scoped instance opened: `commutatorElement` (the bracket
`⁅g, h⁆ = g h g⁻¹ h⁻¹` on a group).
-/

open WeierstrassCurve

open scoped TensorProduct commutatorElement

noncomputable section

namespace ZInQ.Contrib.K16Kato134IVV

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16KatoTwist

/-! ### Elementary endomorphisms of a free rank-two `ℤ₂`-module -/

section Lin

variable {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] (b : Module.Basis (Fin 2) ℤ_[2] M)

/-- The elementary endomorphism `E_{ij}`: `t ↦ (coefficient of e_j in t) • e_i`. -/
def k134Elem (i j : Fin 2) : Module.End ℤ_[2] M := (b.coord j).smulRight (b i)

theorem k134Elem_apply (i j : Fin 2) (t : M) : k134Elem b i j t = b.coord j t • b i := rfl

theorem k134Elem_basis (i j l : Fin 2) : k134Elem b i j (b l) = if j = l then b i else 0 := by
  rw [k134Elem_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : j = l
  · subst h; simp
  · simp [h, Ne.symm h]

theorem k134Elem_basis_self (i j : Fin 2) : k134Elem b i j (b j) = b i := by
  simp [k134Elem_basis]

theorem k134Elem_mul (i j l m : Fin 2) :
    k134Elem b i j * k134Elem b l m = if j = l then k134Elem b i m else 0 := by
  refine b.ext fun n => ?_
  rw [Module.End.mul_apply]
  by_cases hmn : m = n <;> by_cases hjl : j = l <;> simp [k134Elem_basis, hmn, hjl]

theorem k134Elem_sq_offdiag {i j : Fin 2} (hij : i ≠ j) :
    k134Elem b i j * k134Elem b i j = (0 : ℤ_[2]) • k134Elem b i j := by
  simp [k134Elem_mul, hij.symm]

theorem k134Elem_sq_diag (i : Fin 2) :
    k134Elem b i i * k134Elem b i i = (1 : ℤ_[2]) • k134Elem b i i := by
  simp [k134Elem_mul]

theorem k134_mul_one_add (P : Module.End ℤ_[2] M) (a c e : ℤ_[2]) (hP : P * P = e • P)
    (h : a + c + a * c * e = 0) : (1 + a • P) * (1 + c • P) = 1 := by
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_smul_comm, hP]
  trans 1 + (a + c + a * c * e) • P
  · module
  · rw [h, zero_smul, add_zero]

/-- The automorphism `1 + a P` with inverse `1 + c P`, for `P² = e P` and `a + c + a c e = 0`. -/
def k134Equiv (P : Module.End ℤ_[2] M) (a c e : ℤ_[2]) (hP : P * P = e • P)
    (h : a + c + a * c * e = 0) : M ≃ₗ[ℤ_[2]] M :=
  LinearEquiv.ofLinearMap (1 + a • P) (1 + c • P)
    (by rw [← Module.End.mul_eq_comp, k134_mul_one_add P a c e hP h, Module.End.one_eq_id])
    (by rw [← Module.End.mul_eq_comp, k134_mul_one_add P c a e hP (by linear_combination h),
      Module.End.one_eq_id])

theorem k134Equiv_apply (P : Module.End ℤ_[2] M) (a c e : ℤ_[2]) (hP : P * P = e • P)
    (h : a + c + a * c * e = 0) (t : M) : k134Equiv P a c e hP h t = t + a • P t := rfl

theorem k134Equiv_symm_apply (P : Module.End ℤ_[2] M) (a c e : ℤ_[2]) (hP : P * P = e • P)
    (h : a + c + a * c * e = 0) (t : M) : (k134Equiv P a c e hP h).symm t = t + c • P t := rfl

/-- The commutator of `diag(1 + a, 1)` and `1 + a E₁₂` is `1 + a² E₁₂`. -/
theorem k134_commutator (a c : ℤ_[2]) (h : a + c + a * c * 1 = 0) (t : M) :
    k134Equiv (k134Elem b 0 0) a c 1 (k134Elem_sq_diag b 0) h
      (k134Equiv (k134Elem b 0 1) a (-a) 0 (k134Elem_sq_offdiag b (by decide)) (by ring)
        ((k134Equiv (k134Elem b 0 0) a c 1 (k134Elem_sq_diag b 0) h).symm
          ((k134Equiv (k134Elem b 0 1) a (-a) 0 (k134Elem_sq_offdiag b (by decide))
            (by ring)).symm t))) =
      t + (a * a) • k134Elem b 0 1 t := by
  set gD := k134Equiv (k134Elem b 0 0) a c 1 (k134Elem_sq_diag b 0) h
  set gN := k134Equiv (k134Elem b 0 1) a (-a) 0 (k134Elem_sq_offdiag b (by decide)) (by ring)
  have key : ((gD.toLinearMap ∘ₗ gN.toLinearMap ∘ₗ gD.symm.toLinearMap ∘ₗ gN.symm.toLinearMap)
      : Module.End ℤ_[2] M) = 1 + (a * a) • k134Elem b 0 1 := by
    refine b.ext fun l => ?_
    fin_cases l
    · simp [gD, gN, k134Equiv_apply, k134Equiv_symm_apply, k134Elem_basis]
      linear_combination (norm := module) h • b 0
    · simp [gD, gN, k134Equiv_apply, k134Equiv_symm_apply, k134Elem_basis]
      linear_combination (norm := module) (-a) • h • b 0
  have := LinearMap.congr_fun key t
  simpa using this

/-- `1 + 2^{k+1}` is a unit of `ℤ₂`. -/
theorem k134_isUnit_one_add (k : ℕ) : IsUnit (1 + (2 : ℤ_[2]) ^ (k + 1)) := by
  have h : -(2 : ℤ_[2]) ^ (k + 1) ∈ nonunits ℤ_[2] := by
    rw [PadicInt.mem_nonunits, norm_neg, norm_pow]
    have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by
      have := PadicInt.norm_p (p := 2)
      simpa using this
    rw [h2]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
  simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ h

end Lin

/-! ### Two-dimensional linear algebra over a field -/

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (B : Module.Basis (Fin 2) K V)

theorem k134_decomp (w : V) : w = B.repr w 0 • B 0 + B.repr w 1 • B 1 := by
  conv_lhs => rw [← B.sum_repr w]
  rw [Fin.sum_univ_two]

/-- A transvection `e₁ ↦ e₁`, `e₂ ↦ e₂ + s e₁` (`s ≠ 0`) has a one-dimensional fixed space. -/
theorem k134_finrank_ker (F : Module.End K V) (s : K) (hs : s ≠ 0) (h0 : F (B 0) = B 0)
    (h1 : F (B 1) = B 1 + s • B 0) : Module.finrank K (LinearMap.ker (1 - F)) = 1 := by
  have hker : LinearMap.ker (1 - F) = K ∙ B 0 := by
    apply le_antisymm
    · intro w hw
      rw [LinearMap.mem_ker] at hw
      have hw' : (1 - F) w = -(s * B.repr w 1) • B 0 := by
        conv_lhs => rw [k134_decomp B w]
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_add, map_smul, h0, h1]
        module
      rw [hw, eq_comm, smul_eq_zero, neg_eq_zero, mul_eq_zero] at hw'
      have hy : B.repr w 1 = 0 := by
        rcases hw' with (h | h) | h
        · exact absurd h hs
        · exact h
        · exact absurd h (B.ne_zero 0)
      rw [k134_decomp B w, hy, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
        LinearMap.sub_apply, Module.End.one_apply, h0, sub_self]
  rw [hker]
  exact finrank_span_singleton (B.ne_zero 0)

/-- A subspace stable under the transvections `1 + s E₁₂` and `1 + s' E₂₁` (`s, s' ≠ 0`) is
`⊥` or `⊤`. -/
theorem k134_irreducible (W : Submodule K V) (U U' : Module.End K V) (s s' : K) (hs : s ≠ 0)
    (hs' : s' ≠ 0) (hU0 : U (B 0) = B 0) (hU1 : U (B 1) = B 1 + s • B 0)
    (hU'0 : U' (B 0) = B 0 + s' • B 1) (hU'1 : U' (B 1) = B 1)
    (hW : ∀ v ∈ W, U v ∈ W) (hW' : ∀ v ∈ W, U' v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hUw : U w - w = (s * B.repr w 1) • B 0 := by
    conv_lhs => rw [k134_decomp B w]
    simp only [map_add, map_smul, hU0, hU1]
    module
  have hU'w : U' w - w = (s' * B.repr w 0) • B 1 := by
    conv_lhs => rw [k134_decomp B w]
    simp only [map_add, map_smul, hU'0, hU'1]
    module
  have m1 : (s * B.repr w 1) • B 0 ∈ W := hUw ▸ W.sub_mem (hW w hwW) hwW
  have m2 : (s' * B.repr w 0) • B 1 ∈ W := hU'w ▸ W.sub_mem (hW' w hwW) hwW
  have hB0B1 : B 0 ∈ W → B 1 ∈ W := fun h0 => by
    have : U' (B 0) - B 0 ∈ W := W.sub_mem (hW' _ h0) h0
    rw [hU'0, add_sub_cancel_left] at this
    simpa [hs'] using W.smul_mem s'⁻¹ this
  have hB1B0 : B 1 ∈ W → B 0 ∈ W := fun h1 => by
    have : U (B 1) - B 1 ∈ W := W.sub_mem (hW _ h1) h1
    rw [hU1, add_sub_cancel_left] at this
    simpa [hs] using W.smul_mem s⁻¹ this
  have hboth : B 0 ∈ W ∧ B 1 ∈ W := by
    by_cases hy : B.repr w 1 = 0
    · have hx : B.repr w 0 ≠ 0 := by
        intro hx
        apply hw0
        rw [k134_decomp B w, hx, hy, zero_smul, zero_smul, add_zero]
      have h1 : B 1 ∈ W := by
        have := W.smul_mem (s' * B.repr w 0)⁻¹ m2
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hs' hx), one_smul] at this
      exact ⟨hB1B0 h1, h1⟩
    · have h0 : B 0 ∈ W := by
        have := W.smul_mem (s * B.repr w 1)⁻¹ m1
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hs hy), one_smul] at this
      exact ⟨h0, hB0B1 h0⟩
  rw [Submodule.eq_top_iff']
  intro v
  rw [k134_decomp B v]
  exact W.add_mem (W.smul_mem _ hboth.1) (W.smul_mem _ hboth.2)

end Field

/-! ### Commutators fix the `2`-power roots of unity -/

/-- `Gal(Ω/ℚ) → Aut(Ω)` as a monoid homomorphism. -/
def k134ToRingAut : Gal(katoGTOmega/ℚ) →* (katoGTOmega ≃+* katoGTOmega) where
  toFun σ := σ.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A commutator in `Gal(Ω/ℚ)` fixes every `2`-power root of unity: the action on `μ_{2^k}` factors
through the abelian group `(ℤ/d)ˣ` (`modularCyclotomicCharacter'`). -/
theorem k134_commutator_fixes_roots (σ₁ σ₂ : Gal(katoGTOmega/ℚ)) (k : ℕ) (ζ : katoGTOmega)
    (hζ : ζ ^ (2 ^ k) = 1) : ⁅σ₁, σ₂⁆ ζ = ζ := by
  have h1 : modularCyclotomicCharacter' katoGTOmega (2 ^ k) (k134ToRingAut ⁅σ₁, σ₂⁆) =
      modularCyclotomicCharacter' katoGTOmega (2 ^ k) 1 := by
    rw [map_one, map_commutatorElement, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have hz : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero k two_ne_zero)] at hζ
    exact zero_ne_one hζ
  have ht : Units.mk0 ζ hz ∈ rootsOfUnity (2 ^ k) katoGTOmega := by
    rw [mem_rootsOfUnity]
    ext
    simp [hζ]
  have e1 := modularCyclotomicCharacter'.spec' katoGTOmega (2 ^ k) (k134ToRingAut ⁅σ₁, σ₂⁆) ht
  have e2 := modularCyclotomicCharacter'.spec' katoGTOmega (2 ^ k) 1 ht
  rw [h1, ← e2] at e1
  exact e1

/-! ### The leaf and Kato 13.4 (iv), (v) -/

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- **OPEN input (Serre 1972, p. 260, (4)), stated, not proved.**
TRANSCRIPTION: "open subgroup of `Aut(E_{2^∞}) ≅ GL₂(ℤ₂)` contains some `1 + 2^k M₂(ℤ₂)`": for `E`
without CM over `Ω`, the image of `ρ_E` contains every `ℤ₂`-automorphism `g` of `T₂E` with
`g ≡ 1 mod 2^k`. -/
def SerreOpenImage2 : Prop :=
  EllNoCMQbar E → ∃ k : ℕ, ∀ g : ellTate E katoGTOmega ≃ₗ[ℤ_[2]] ellTate E katoGTOmega,
    (∀ t, ∃ u, g t = t + (2 : ℤ_[2]) ^ k • u) → ∃ σ, ellTateRep E katoGTOmega σ = g

/-- A `ℤ₂`-basis of `T₂E`. -/
def k134Basis : Module.Basis (Fin 2) ℤ_[2] (ellTate E katoGTOmega) :=
  Module.finBasisOfFinrankEq ℤ_[2] (ellTate E katoGTOmega) (finrank_ellTate E katoGTOmega)

/-- The leaf with exponent `k + 1`, applied to the automorphisms `1 + 2^{k+1} P`. -/
theorem k134_serre_elem (hS : SerreOpenImage2 E) (hN : EllNoCMQbar E) :
    ∃ k : ℕ, ∀ (P : Module.End ℤ_[2] (ellTate E katoGTOmega)) (c e : ℤ_[2])
      (hP : P * P = e • P) (h : (2 : ℤ_[2]) ^ (k + 1) + c + (2 : ℤ_[2]) ^ (k + 1) * c * e = 0),
      ∃ σ, ellTateRep E katoGTOmega σ = k134Equiv P ((2 : ℤ_[2]) ^ (k + 1)) c e hP h := by
  obtain ⟨k, hk⟩ := hS hN
  refine ⟨k, fun P c e hP h => hk _ fun t => ⟨(2 : ℤ_[2]) • P t, ?_⟩⟩
  rw [k134Equiv_apply, pow_succ, mul_smul]

omit [E.IsElliptic] in
/-- `ρ_χ(σ) = ± ρ_E(σ)`. -/
theorem k134_twist_eq_or (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (σ : Gal(katoGTOmega/ℚ)) :
    katoRTTwistRep E χ σ = (ellTateRep E katoGTOmega σ).toLinearMap ∨
      katoRTTwistRep E χ σ = -(ellTateRep E katoGTOmega σ).toLinearMap := by
  rcases Int.units_eq_one_or (χ σ) with h | h
  · left
    ext t
    rw [katoRTTwistRep_apply, h, Units.val_one, Int.cast_one, one_smul, LinearEquiv.coe_coe]
  · right
    ext t
    rw [katoRTTwistRep_apply, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul, LinearMap.neg_apply, LinearEquiv.coe_coe]

/-- **Kato 13.4 (v)** for `T = T₂E(χ)`: some `σ ∈ Gal(Ω/ℚ(μ_{2^∞}))` has
`dim_{ℚ₂} ker(1 − σ; T ⊗ ℚ₂) = 1`. -/
theorem k134_kato_v (hS : SerreOpenImage2 E) (hNoCM : EllNoCMQbar E)
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) :
    ∃ σ, (∀ (k : ℕ) (ζ : katoGTOmega), ζ ^ (2 ^ k) = 1 → σ ζ = ζ) ∧
      Module.finrank ℚ_[2] (LinearMap.ker (1 - (katoRTTwistRep E χ σ).baseChange ℚ_[2])) = 1 := by
  obtain ⟨k, hk⟩ := k134_serre_elem E hS hNoCM
  set b := k134Basis E
  set a : ℤ_[2] := (2 : ℤ_[2]) ^ (k + 1) with ha
  have hu := k134_isUnit_one_add k
  set c : ℤ_[2] := -a * ↑hu.unit⁻¹ with hc
  have hac : a + c + a * c * 1 = 0 := by
    have hw : (↑hu.unit⁻¹ : ℤ_[2]) * (1 + a) = 1 := hu.val_inv_mul
    rw [hc]
    linear_combination (-a) * hw
  obtain ⟨σ₁, h₁⟩ := hk (k134Elem b 0 0) c 1 (k134Elem_sq_diag b 0) hac
  obtain ⟨σ₂, h₂⟩ := hk (k134Elem b 0 1) (-a) 0 (k134Elem_sq_offdiag b (by decide)) (by ring)
  refine ⟨⁅σ₁, σ₂⁆, fun k ζ hζ => k134_commutator_fixes_roots σ₁ σ₂ k ζ hζ, ?_⟩
  have hχ : χ ⁅σ₁, σ₂⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have hρ : ∀ t, katoRTTwistRep E χ ⁅σ₁, σ₂⁆ t = t + (a * a) • k134Elem b 0 1 t := by
    intro t
    rw [katoRTTwistRep_apply, hχ, Units.val_one, Int.cast_one, one_smul, map_commutatorElement,
      commutatorElement_def, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
      LinearEquiv.mul_apply, h₁, h₂]
    exact k134_commutator b a c hac t
  set B := b.baseChange ℚ_[2]
  refine k134_finrank_ker B _ (algebraMap ℤ_[2] ℚ_[2] (a * a)) (by simp [ha]) ?_ ?_
  · rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, hρ, k134Elem_basis]
    simp
  · rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, hρ, k134Elem_basis_self,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, algebraMap_smul,
      Module.Basis.baseChange_apply]

/-- **Kato 13.4 (iv)** for `T = T₂E(χ)`: `T ⊗ ℚ₂` is irreducible: a `ℚ₂`-subspace stable under
every `ρ_χ(σ) ⊗ ℚ₂` is `⊥` or `⊤`. -/
theorem k134_kato_iv (hS : SerreOpenImage2 E) (hNoCM : EllNoCMQbar E)
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) :
    ∀ W : Submodule ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] ellTate E katoGTOmega),
      (∀ σ, ∀ v ∈ W, (katoRTTwistRep E χ σ).baseChange ℚ_[2] v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  obtain ⟨k, hk⟩ := k134_serre_elem E hS hNoCM
  set b := k134Basis E
  set a : ℤ_[2] := (2 : ℤ_[2]) ^ (k + 1) with ha
  obtain ⟨σ₂, h₂⟩ := hk (k134Elem b 0 1) (-a) 0 (k134Elem_sq_offdiag b (by decide)) (by ring)
  obtain ⟨σ₃, h₃⟩ := hk (k134Elem b 1 0) (-a) 0 (k134Elem_sq_offdiag b (by decide)) (by ring)
  have hE : ∀ σ, ∀ v ∈ W,
      ((ellTateRep E katoGTOmega σ).toLinearMap).baseChange ℚ_[2] v ∈ W := by
    intro σ v hv
    have := hW σ v hv
    rcases k134_twist_eq_or E χ σ with h | h
    · rwa [h] at this
    · rwa [h, LinearMap.baseChange_neg, LinearMap.neg_apply, W.neg_mem_iff] at this
  set B := b.baseChange ℚ_[2]
  have hs : algebraMap ℤ_[2] ℚ_[2] a ≠ 0 := by simp [ha]
  refine k134_irreducible B W _ _ _ _ hs hs ?_ ?_ ?_ ?_ (hE σ₂) (hE σ₃)
  · rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe, h₂,
      k134Equiv_apply, k134Elem_basis]
    simp
  · rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe, h₂,
      k134Equiv_apply, k134Elem_basis_self, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, algebraMap_smul, Module.Basis.baseChange_apply]
  · rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe, h₃,
      k134Equiv_apply, k134Elem_basis_self, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, algebraMap_smul, Module.Basis.baseChange_apply]
  · rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe, h₃,
      k134Equiv_apply, k134Elem_basis]
    simp

end ZInQ.Contrib.K16Kato134IVV
