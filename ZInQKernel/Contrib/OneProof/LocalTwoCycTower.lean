import Mathlib.Topology.Instances.ZMod
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Algebra.Polynomial.Taylor
import ZInQKernel.Contrib.OneProof.RC.Even.CycCharacter
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateModule
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycRing
import ZInQKernel.Contrib.OneProof.RC.Even.CycProjection

/-!
# The local cyclotomic tower at `2`

Let `Ω₂` be an algebraic closure of `ℚ₂`, `G₂ = Gal(Ω₂/ℚ₂)` with its Krull topology, and
`ℚ̄ = algebraicClosure ℚ Ω₂` the algebraic closure of `ℚ` inside `Ω₂`. Restriction
`G₂ → Gal(ℚ̄/ℚ)` followed by the global cyclotomic characters gives

* `localCycMod n : G₂ →* (ℤ/2^{n+2})ˣ`, the mod-`2^{n+2}` cyclotomic character of `G₂`, with
  `σ ζ = ζ^{localCycMod n σ}` for every `2^{n+2}`-th root of unity `ζ ∈ Ω₂` (`localCycMod_spec`);
* `localCycLevel n : G₂ →* Γ_n = Multiplicative (ℤ/2ⁿ)`, the projection of `localCycMod n` to the
  `n`-th layer of the cyclotomic `ℤ₂`-extension (`5^a ↦ a`, signs discarded).

Proved here:

* `Γ_n` carries Mathlib's discrete topology (`discreteTopology_cycGroup`) and is finite of order
  `2ⁿ`;
* `continuous_localCycLevel`, `continuous_localCycMod`: the characters are continuous;
* `localCycLevel_compat`, `localCycMod_compat`: they are compatible with the reductions
  `Γ_{n+1} → Γ_n` and `(ℤ/2^{n+3})ˣ → (ℤ/2^{n+2})ˣ` (this rests on the global statements
  `cycCharLevel_compat`, `cycCharMod_reduction`);
* `irreducible_cyclotomic_two_pow`: `Φ_{2^{k+1}}` is irreducible over `ℚ₂` (Eisenstein at the
  maximal ideal of `ℤ₂` after `X ↦ X + 1`, then Gauss's lemma);
* `localCycMod_surjective`, `localCycLevel_surjective`: both characters are surjective, i.e.
  `Gal(ℚ₂(μ_{2^{n+2}})/ℚ₂) ≅ (ℤ/2^{n+2})ˣ` and `G₂` surjects onto every layer `Γ_n`.
-/

noncomputable section

namespace ZInQ.Contrib.LocalTwoTower

open Polynomial IsLocalRing ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] Nat.fact_prime_two

universe u

/-! ## The layers `Γ_n` as topological groups -/

/-- `Γ_n = Multiplicative (ℤ/2ⁿ)` carries the discrete topology (Mathlib's topology on `ZMod`,
transported to `Multiplicative`). -/
theorem discreteTopology_cycGroup (n : ℕ) : DiscreteTopology (CycGroup n) := inferInstance

/-- `Γ_n` is finite. -/
theorem finite_cycGroup (n : ℕ) : Finite (CycGroup n) := inferInstance

/-- `Γ_n` has `2ⁿ` elements. -/
theorem natCard_cycGroup (n : ℕ) : Nat.card (CycGroup n) = 2 ^ n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `(ℤ/m)ˣ` is discrete, for Mathlib's topology on units (induced from `ZMod m × (ZMod m)ᵐᵒᵖ`). -/
theorem discreteTopology_units_zmod (m : ℕ) : DiscreteTopology (ZMod m)ˣ := inferInstance

/-- The generator `1 ∈ ℤ/2ⁿ` of `Γ_n` reduces to the generator of `Γ_n` from level `n + 1`. -/
theorem cycGroupReduction_cycGenerator (n : ℕ) :
    cycGroupReduction n (cycGenerator (n + 1)) = cycGenerator n :=
  cycGroupReduction_generator n

/-- A group homomorphism with open kernel into a discrete group is continuous. -/
theorem continuous_of_isOpen_ker {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [DiscreteTopology H] (f : G →* H)
    (hf : IsOpen (f.ker : Set G)) : Continuous f := by
  refine continuous_of_continuousAt_one f ?_
  rw [ContinuousAt, map_one, nhds_discrete H, Filter.tendsto_pure]
  filter_upwards [hf.mem_nhds (one_mem f.ker)] with x hx
  exact (MonoidHom.mem_ker).mp hx

/-! ## Reductions -/

theorem two_pow_dvd_two_pow_succ (n : ℕ) : 2 ^ (n + 2) ∣ 2 ^ (n + 1 + 2) :=
  pow_dvd_pow 2 (by omega)

/-- The reduction `(ℤ/2^{n+3})ˣ →* (ℤ/2^{n+2})ˣ`. -/
def unitsReduction (n : ℕ) : (ZMod (2 ^ (n + 1 + 2)))ˣ →* (ZMod (2 ^ (n + 2)))ˣ :=
  Units.map (ZMod.castHom (two_pow_dvd_two_pow_succ n) (ZMod (2 ^ (n + 2)))).toMonoidHom

theorem coe_unitsReduction (n : ℕ) (u : (ZMod (2 ^ (n + 1 + 2)))ˣ) :
    ((unitsReduction n u : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))) =
      ZMod.castHom (two_pow_dvd_two_pow_succ n) (ZMod (2 ^ (n + 2))) (u : ZMod (2 ^ (n + 1 + 2))) :=
  rfl

/-- On representatives in `[0, 2^{n+1})`, the reduction `Γ_{n+1} → Γ_n` is reduction mod `2ⁿ`. -/
theorem val_toAdd_cycGroupReduction (n : ℕ) (e : CycGroup (n + 1)) :
    (Multiplicative.toAdd (cycGroupReduction n e)).val = (Multiplicative.toAdd e).val % 2 ^ n := by
  change (ZMod.castHom (cyc_dvd n) (ZMod (2 ^ n)) (Multiplicative.toAdd e)).val = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

/-- **The projection `(ℤ/2^{n+2})ˣ → Γ_n` commutes with reduction**: reducing the image of `u`
in `Γ_{n+1}` gives the image in `Γ_n` of `u mod 2^{n+2}`. -/
theorem cycProjHom_reduction (n : ℕ) (u : (ZMod (2 ^ (n + 1 + 2)))ˣ) :
    cycGroupReduction n (cycProjHom (n + 1) u) = cycProjHom n (unitsReduction n u) := by
  obtain ⟨ε, hε, h⟩ := cycProj_spec (n + 1) u
  rw [cycProjHom_apply, cycProjHom_apply]
  apply cycProj_unique hε
  rw [val_toAdd_cycGroupReduction, five_pow_mod, coe_unitsReduction]
  have h2 := congrArg (ZMod.castHom (two_pow_dvd_two_pow_succ n) (ZMod (2 ^ (n + 2)))) h
  rw [map_pow, map_mul, map_intCast, map_ofNat] at h2
  exact h2

/-- **The projection `(ℤ/2^{n+2})ˣ → Γ_n` is surjective**: `5^k ↦ k`. -/
theorem cycProjHom_surjective (n : ℕ) : Function.Surjective (cycProjHom n) := by
  intro e
  have hcop : Nat.Coprime 5 (2 ^ (n + 2)) := Nat.Coprime.pow_right _ (by norm_num)
  refine ⟨ZMod.unitOfCoprime 5 hcop ^ (Multiplicative.toAdd e).val, ?_⟩
  rw [cycProjHom_apply]
  symm
  apply cycProj_unique (ε := 1) (Or.inl rfl)
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Int.cast_one, one_mul, Nat.cast_ofNat]

/-! ## Compatibility of the global cyclotomic characters -/

section Global

variable (Qbar : Type u) [Field Qbar] [CharZero Qbar] [IsAlgClosed Qbar]

omit [IsAlgClosed Qbar] in
/-- **The mod-`2^{n+3}` cyclotomic character reduces to the mod-`2^{n+2}` one.** -/
theorem cycCharMod_reduction (n : ℕ) (σ : Gal(Qbar/ℚ)) :
    unitsReduction n (cycCharMod Qbar (n + 1) σ) = cycCharMod Qbar n σ := by
  ext
  rw [coe_unitsReduction, cycCharMod_coe, cycCharMod_coe]
  exact RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (n + 2) (n + 1 + 2) (by omega)) _

omit [IsAlgClosed Qbar] in
/-- **Compatibility of the global characters `κ_n`**: `κ_{n+1}(σ) mod 2ⁿ = κ_n(σ)` in `Γ_n`. -/
theorem cycCharLevel_compat (n : ℕ) (σ : Gal(Qbar/ℚ)) :
    cycGroupReduction n (cycCharLevel Qbar (n + 1) σ) = cycCharLevel Qbar n σ := by
  simp only [cycCharLevel, MonoidHom.comp_apply]
  rw [cycProjHom_reduction, cycCharMod_reduction]

variable [Algebra.IsIntegral ℚ Qbar]

/-- `κ_n : Gal(ℚ̄/ℚ) → Γ_n` is continuous. -/
theorem continuous_cycCharLevel (n : ℕ) : Continuous (cycCharLevel Qbar n) :=
  continuous_of_isOpen_ker _ (isOpen_ker_cycCharLevel Qbar n)

/-- The mod-`2^{n+2}` cyclotomic character is continuous (`(ℤ/2^{n+2})ˣ` is discrete). -/
theorem continuous_cycCharMod (n : ℕ) : Continuous (cycCharMod Qbar n) :=
  continuous_of_isOpen_ker _ (isOpen_ker_cycCharMod Qbar n)

end Global

/-! ## The local setting -/

/-- `Ω₂`, an algebraic closure of `ℚ₂`. -/
abbrev Ω₂ : Type := AlgebraicClosure ℚ_[2]

/-- `G₂ = Gal(Ω₂/ℚ₂)`, with the Krull topology. -/
abbrev G₂ : Type := Ω₂ ≃ₐ[ℚ_[2]] Ω₂

/-- `ℚ̄ = algebraicClosure ℚ Ω₂`, the algebraic closure of `ℚ` inside `Ω₂`. -/
abbrev Qb₂ : Type := algebraicClosure ℚ Ω₂

/-- The algebraic closure of `ℚ` inside the algebraically closed field `Ω₂` is algebraically
closed. -/
instance isAlgClosed_Qb₂ : IsAlgClosed Qb₂ := IsAlgClosure.isAlgClosed ℚ

/-- **The local mod-`2^{n+2}` cyclotomic character** `G₂ → (ℤ/2^{n+2})ˣ`: restriction to `ℚ̄`
followed by the global character. -/
def localCycMod (n : ℕ) : G₂ →* (ZMod (2 ^ (n + 2)))ˣ :=
  (cycCharMod Qb₂ n).comp (galRestrictQbar ℚ_[2] Ω₂)

/-- **The local character to the layer `Γ_n`** of the cyclotomic `ℤ₂`-extension:
`G₂ → Gal(ℚ̄/ℚ) → Γ_n`. -/
def localCycLevel (n : ℕ) : G₂ →* CycGroup n :=
  (cycCharLevel Qb₂ n).comp (galRestrictQbar ℚ_[2] Ω₂)

/-- `localCycLevel n` is the projection of `localCycMod n` to `Γ_n`. -/
theorem localCycLevel_apply (n : ℕ) (σ : G₂) :
    localCycLevel n σ = cycProjHom n (localCycMod n σ) :=
  rfl

/-- **Continuity of the local character to `Γ_n`.** -/
theorem continuous_localCycLevel (n : ℕ) : Continuous (localCycLevel n) :=
  (continuous_cycCharLevel Qb₂ n).comp (continuous_galRestrictQbar ℚ_[2] Ω₂)

/-- **Continuity of the local mod-`2^{n+2}` character.** -/
theorem continuous_localCycMod (n : ℕ) : Continuous (localCycMod n) :=
  (continuous_cycCharMod Qb₂ n).comp (continuous_galRestrictQbar ℚ_[2] Ω₂)

/-- **Compatibility in the tower**: the local characters to `Γ_{n+1}` and `Γ_n` agree after
reduction. -/
theorem localCycLevel_compat (n : ℕ) (σ : G₂) :
    cycGroupReduction n (localCycLevel (n + 1) σ) = localCycLevel n σ :=
  cycCharLevel_compat Qb₂ n _

/-- **Compatibility of the local mod-`2^{n+2}` characters** under reduction. -/
theorem localCycMod_compat (n : ℕ) (σ : G₂) :
    unitsReduction n (localCycMod (n + 1) σ) = localCycMod n σ :=
  cycCharMod_reduction Qb₂ n _

/-- A root of unity in `Ω₂` lies in the algebraic closure of `ℚ` in `Ω₂`. -/
theorem mem_Qb₂_of_pow_eq_one {N : ℕ} (hN : 0 < N) {ζ : Ω₂} (h : ζ ^ N = 1) :
    ζ ∈ algebraicClosure ℚ Ω₂ := by
  rw [mem_algebraicClosure_iff']
  exact IsIntegral.of_pow hN (by rw [h]; exact isIntegral_one)

/-- **`σ ζ = ζ^{localCycMod n σ}`** for every `2^{n+2}`-th root of unity `ζ ∈ Ω₂`. -/
theorem localCycMod_spec (n : ℕ) (σ : G₂) {ζ : Ω₂} (hζ : ζ ^ 2 ^ (n + 2) = 1) :
    σ ζ = ζ ^ ((localCycMod n σ : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))).val := by
  have hmem := mem_Qb₂_of_pow_eq_one (by positivity) hζ
  let z : Qb₂ := ⟨ζ, hmem⟩
  have hz : z ^ 2 ^ (n + 2) = 1 := Subtype.ext (by
    change ζ ^ 2 ^ (n + 2) = 1
    exact hζ)
  have h := congrArg Subtype.val (cycCharMod_spec Qb₂ n (galRestrictQbar ℚ_[2] Ω₂ σ) hz)
  rw [coe_galRestrictQbar_apply] at h
  rw [h, SubmonoidClass.coe_pow]
  rfl

/-! ## Irreducibility of `Φ_{2^{k+1}}` over `ℚ₂` -/

/-- **`Φ_{2^{k+1}}` is irreducible over `ℚ₂`.** After `X ↦ X + 1` it is Eisenstein at the maximal
ideal `(2)` of `ℤ₂` (its constant term is `Φ_{2^{k+1}}(1) = 2`), hence irreducible over `ℤ₂`; it is
monic, so irreducible over the fraction field `ℚ₂` by Gauss's lemma. -/
theorem irreducible_cyclotomic_two_pow (k : ℕ) :
    Irreducible (cyclotomic (2 ^ (k + 1)) ℚ_[2]) := by
  have hf := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt 2 k
  set f : ℤ[X] := (cyclotomic (2 ^ (k + 1)) ℤ).comp (X + 1) with hfdef
  have hmap : f.map (Int.castRingHom ℤ_[2]) = (cyclotomic (2 ^ (k + 1)) ℤ_[2]).comp (X + 1) := by
    rw [hfdef, Polynomial.map_comp, map_cyclotomic, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one]
  have hmonic : ((cyclotomic (2 ^ (k + 1)) ℤ_[2]).comp (X + 1)).Monic := by
    rw [show (X + 1 : ℤ_[2][X]) = X + C 1 by simp]
    exact (cyclotomic.monic _ ℤ_[2]).comp (monic_X_add_C 1)
      (by rw [natDegree_X_add_C]; exact one_ne_zero)
  have hdeg : 0 < ((cyclotomic (2 ^ (k + 1)) ℤ_[2]).comp (X + 1)).natDegree := by
    rw [natDegree_comp, show (X + 1 : ℤ_[2][X]) = X + C 1 by simp, natDegree_X_add_C, mul_one,
      natDegree_cyclotomic]
    exact Nat.totient_pos.2 (by positivity)
  have hE : ((cyclotomic (2 ^ (k + 1)) ℤ_[2]).comp (X + 1)).IsEisensteinAt
      (maximalIdeal ℤ_[2]) := by
    refine hmonic.isEisensteinAt_of_mem_of_notMem (Ideal.IsMaximal.ne_top inferInstance) ?_ ?_
    · intro i hi
      have hi' : i < f.natDegree := by
        rw [← hmap, natDegree_map_eq_of_injective (Int.castRingHom ℤ_[2]).injective_int] at hi
        exact hi
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hf.mem hi')
      rw [← hmap, coeff_map, hc, map_mul, PadicInt.maximalIdeal_eq_span_p]
      refine Ideal.mul_mem_right _ _ ?_
      rw [map_natCast]
      exact Ideal.mem_span_singleton_self _
    · rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
        eval_one_cyclotomic_prime_pow, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      rintro ⟨c, hc⟩
      have h := congrArg norm hc
      rw [norm_mul, norm_pow, PadicInt.norm_p] at h
      have hc1 := PadicInt.norm_le_one c
      norm_num at h
      linarith
  have hirrZ : Irreducible ((cyclotomic (2 ^ (k + 1)) ℤ_[2]).comp (X + 1)) :=
    hE.irreducible (Ideal.IsMaximal.isPrime inferInstance) hmonic.isPrimitive hdeg
  have hirrQ := (hmonic.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[2])).mp hirrZ
  rw [Polynomial.map_comp, map_cyclotomic, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one] at hirrQ
  have htay : (cyclotomic (2 ^ (k + 1)) ℚ_[2]).comp (X + 1) =
      taylorEquiv (1 : ℚ_[2]) (cyclotomic (2 ^ (k + 1)) ℚ_[2]) := by
    change _ = taylor (1 : ℚ_[2]) (cyclotomic (2 ^ (k + 1)) ℚ_[2])
    rw [taylor_apply, C_1]
  rw [htay] at hirrQ
  exact (MulEquiv.irreducible_iff (taylorEquiv (1 : ℚ_[2]))).mp hirrQ

/-! ## Surjectivity -/

/-- **Every unit is realized on a primitive root of unity**: for a primitive `2^{n+2}`-th root of
unity `ζ ∈ Ω₂` and `u ∈ (ℤ/2^{n+2})ˣ` there is `σ ∈ G₂` with `σ ζ = ζ^u`. Indeed `ζ` and `ζ^u`
have the same minimal polynomial `Φ_{2^{n+2}}` over `ℚ₂`, and `Ω₂/ℚ₂` is normal. -/
theorem exists_algEquiv_pow (n : ℕ) (u : (ZMod (2 ^ (n + 2)))ˣ) {ζ : Ω₂}
    (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) :
    ∃ σ : G₂, σ ζ = ζ ^ (u : ZMod (2 ^ (n + 2))).val := by
  have := IsAlgClosure.normal ℚ_[2] Ω₂
  have hirr : Irreducible (cyclotomic (2 ^ (n + 2)) ℚ_[2]) := irreducible_cyclotomic_two_pow (n + 1)
  have hcop : Nat.Coprime (u : ZMod (2 ^ (n + 2))).val (2 ^ (n + 2)) := ZMod.val_coe_unit_coprime u
  have hζu := hζ.pow_of_coprime _ hcop
  have h1 := hζ.minpoly_eq_cyclotomic_of_irreducible hirr
  have h2 := hζu.minpoly_eq_cyclotomic_of_irreducible hirr
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ_[2]) (E := Ω₂)).mp (h2.symm.trans h1)
  exact ⟨σ, hσ⟩

/-- **Surjectivity of the local mod-`2^{n+2}` cyclotomic character**:
`Gal(Ω₂/ℚ₂) ↠ (ℤ/2^{n+2})ˣ`. -/
theorem localCycMod_surjective (n : ℕ) : Function.Surjective (localCycMod n) := by
  intro u
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω₂ (2 ^ (n + 2))
  obtain ⟨σ, hσ⟩ := exists_algEquiv_pow n u hζ
  refine ⟨σ, ?_⟩
  have h := localCycMod_spec n σ hζ.pow_eq_one
  rw [hσ] at h
  have h' := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h.symm
  exact Units.ext (ZMod.val_injective _ h')

/-- **Surjectivity of the local character to `Γ_n`**: `Gal(Ω₂/ℚ₂) ↠ Γ_n`, i.e. `ℚ₂` has full
local degree in every layer of the cyclotomic `ℤ₂`-extension. -/
theorem localCycLevel_surjective (n : ℕ) : Function.Surjective (localCycLevel n) := by
  intro e
  obtain ⟨u, hu⟩ := cycProjHom_surjective n e
  obtain ⟨σ, hσ⟩ := localCycMod_surjective n u
  exact ⟨σ, by rw [localCycLevel_apply, hσ, hu]⟩

end ZInQ.Contrib.LocalTwoTower
