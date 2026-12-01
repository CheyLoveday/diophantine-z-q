import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the algebra of `y ≠ 0`

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, ¶7, first bullet (tex 7209–7222):

> "There are infinitely many `ρ` of each parity. A torsion Iwasawa class can have a nonzero
> specialization at only finitely many such characters, since a nonzero annihilating power series
> has only finitely many cyclotomic zeros. Hence both generic sign components are nonzero."

This file proves the commutative algebra of that argument (all PROVED, Mathlib only).

* `irreducible_two_powerSeries`: `2` is irreducible in `ℤ₂[[T]]`.
* `exists_two_pow_mul_map_residue_ne_zero`: a nonzero `f ∈ ℤ₂[[T]]` is `2^μ g` with `g ≢ 0 mod 2`.
* `finite_setOf_ev_eq_zero`: **finitely many cyclotomic zeros**. Let `ev_i : ℤ₂[[T]] → F` be
  ring maps to a field of characteristic zero that agree with one `ι₀ : ℤ₂ → F` on constants, with
  `ev_i(T) = x_i` for pairwise distinct `x_i`. Then a nonzero `f` has `ev_i(f) = 0` for only finitely
  many `i`. The proof uses Weierstrass preparation and the finiteness of the roots of the
  distinguished polynomial. No topology is needed.
* `tmul_ne_zero_of_specializations`: **the class is not killed**. Let `sp_i : H → V_i` be
  specializations semilinear along `ev_i : Λ → F` that kill an ideal `I`. If the class `y` has
  `sp_i(y) ≠ 0` for all but finitely many of infinitely many `i`, and each `s ∈ S` has `ev_i(s) = 0`
  for only finitely many `i`, then `1 ⊗ y ≠ 0` in any `Λ`-algebra `R` whose vanishing criterion
  is `1 ⊗ m = 0 → s m ∈ I H` for some `s ∈ S` (for example `R = (Λ/I)_𝔭` up to inverting `2`).
* `finite_setOf_of_imp_finite`: transport of a finite exceptional set along an injection. This is
  the step from Rohrlich's finiteness (Kato 13.5(2)) to the finiteness of `{i | sp_i(y) = 0}`.
* `tmul_ne_zero_of_powerSeries_specializations`: the combination, for specializations through the
  quotient `π : Λ → ℤ₂[[T]]` to the relevant sign component.
* `exists_smul_eq_zero_of_tmul_eq_zero`, `tmul_ne_zero_of_localization_specializations`: the same
  when `R = S⁻¹Λ` is a localization, with the vanishing criterion of a localization proved.
* `isLocalization_comap_of_surjective`: a localization of a quotient `Λ' = Λ/I` is a localization of
  `Λ` when `I` is killed by denominators (for `KatoLam → ℤ₂[[T]]`, by `1 + δ`).

The Kato inputs (the specializations (13.7.1), their semilinearity, the 6.6 + 9.7 evaluation, and
13.5(2)) are hypotheses here. They are stated verbatim on the shared newform witness by the
citation and zeta-system lanes.
-/

universe u v w w'

namespace ZInQ.Manuscript.RC.Even.AppE

open PowerSeries

attribute [local instance] Nat.fact_prime_two

section CyclotomicZeros

/-- **`2` is irreducible in `ℤ₂[[T]]`** (PROVED). In a factorization, one constant coefficient
is a unit. -/
theorem irreducible_two_powerSeries : Irreducible (2 : PowerSeries ℤ_[2]) := by
  have h2 : Irreducible ((2 : ℕ) : ℤ_[2]) := PadicInt.irreducible_p
  have hc : constantCoeff (2 : PowerSeries ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by
    rw [map_ofNat]
    norm_num
  refine ⟨fun hu => h2.not_isUnit (hc ▸ isUnit_iff_constantCoeff.mp hu), fun a b hab => ?_⟩
  have h := congrArg (constantCoeff (R := ℤ_[2])) hab
  rw [hc, map_mul] at h
  rcases h2.isUnit_or_isUnit h with ha | hb
  · exact Or.inl (isUnit_iff_constantCoeff.mpr ha)
  · exact Or.inr (isUnit_iff_constantCoeff.mpr hb)

/-- A power series whose coefficients all lie in `2ℤ₂` is divisible by `2` (PROVED). -/
theorem two_dvd_of_map_residue_eq_zero {g : PowerSeries ℤ_[2]}
    (hg : map (IsLocalRing.residue ℤ_[2]) g = 0) : (2 : PowerSeries ℤ_[2]) ∣ g := by
  have hmem : ∀ n, ∃ c : ℤ_[2], coeff n g = 2 * c := by
    intro n
    have h := congrArg (coeff n) hg
    rw [coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [hc]; norm_num⟩
  choose c hc using hmem
  refine ⟨PowerSeries.mk c, ?_⟩
  ext n
  rw [show (2 : PowerSeries ℤ_[2]) = C (2 : ℤ_[2]) by rw [map_ofNat], coeff_C_mul, coeff_mk, hc]

/-- **The content of a nonzero power series** (PROVED): `f = 2^μ g` with `g ≢ 0 mod 2`. -/
theorem exists_two_pow_mul_map_residue_ne_zero {f : PowerSeries ℤ_[2]} (hf : f ≠ 0) :
    ∃ (μ : ℕ) (g : PowerSeries ℤ_[2]), map (IsLocalRing.residue ℤ_[2]) g ≠ 0 ∧ f = 2 ^ μ * g := by
  obtain ⟨μ, g, hg, hfg⟩ := WfDvdMonoid.max_power_factor hf irreducible_two_powerSeries
  exact ⟨μ, g, fun h0 => hg (two_dvd_of_map_residue_eq_zero h0), hfg⟩

variable {F : Type w} [Field F] [CharZero F]

omit [CharZero F] in
/-- A ring map `ℤ₂[[T]] → F` that is `ℤ₂`-linear on constants evaluates polynomials at the image of
`T` (PROVED). -/
theorem ev_coe_polynomial (ι₀ : ℤ_[2] →+* F) (ev : PowerSeries ℤ_[2] →+* F)
    (hC : ∀ a : ℤ_[2], ev (C a) = ι₀ a) (P : Polynomial ℤ_[2]) :
    ev (P : PowerSeries ℤ_[2]) = P.eval₂ ι₀ (ev X) := by
  have h : ev.comp (Polynomial.coeToPowerSeries.ringHom) =
      Polynomial.eval₂RingHom ι₀ (ev X) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [Polynomial.coeToPowerSeries.ringHom, hC]
    · simp [Polynomial.coeToPowerSeries.ringHom]
  exact congrArg (fun φ => φ P) h

/-- **Finitely many cyclotomic zeros** (PROVED; tex 7218–7221). Let `ev_i : ℤ₂[[T]] → F` be ring
maps that are `ℤ₂`-linear on constants, with `ev_i(T) = x_i` pairwise distinct. Then a nonzero
power series `f` has `ev_i(f) = 0` for only finitely many `i`. The proof writes `f = 2^μ P U` by
Weierstrass preparation, with `P` distinguished and `U` a unit, so `ev_i f = 0` forces
`P(x_i) = 0`. -/
theorem finite_setOf_ev_eq_zero {ι : Type w'} (ι₀ : ℤ_[2] →+* F) (ev : ι → PowerSeries ℤ_[2] →+* F)
    (hC : ∀ i (a : ℤ_[2]), ev i (C a) = ι₀ a)
    (hx : Function.Injective fun i => ev i X) {f : PowerSeries ℤ_[2]} (hf : f ≠ 0) :
    {i | ev i f = 0}.Finite := by
  obtain ⟨μ, g, hg, rfl⟩ := exists_two_pow_mul_map_residue_ne_zero hf
  obtain ⟨P, U, hPU⟩ := exists_isWeierstrassFactorization hg
  have hPm : (P.map ι₀) ≠ 0 :=
    (hPU.isDistinguishedAt.monic.map _).ne_zero
  have hroots := Polynomial.finite_setOfPred_isRoot hPm
  refine (hroots.preimage hx.injOn).subset fun i hi => ?_
  change ev i (2 ^ μ * g) = 0 at hi
  rw [hPU.eq_mul, map_mul, map_mul, map_pow, map_ofNat] at hi
  have h2 : (2 : F) ^ μ ≠ 0 := pow_ne_zero _ two_ne_zero
  have hU : ev i U ≠ 0 := (hPU.isUnit.map (ev i)).ne_zero
  have hP : ev i (P : PowerSeries ℤ_[2]) = 0 := by
    rcases mul_eq_zero.mp hi with h | h
    · exact absurd h h2
    · exact (mul_eq_zero.mp h).resolve_right hU
  rw [ev_coe_polynomial ι₀ (ev i) (hC i)] at hP
  change Polynomial.IsRoot (P.map ι₀) (ev i X)
  rw [Polynomial.IsRoot.def, Polynomial.eval_map]
  exact hP

end CyclotomicZeros

section Specialization

/-- **A class with only finitely many vanishing specializations is not killed** (PROVED;
tex 7209–7222). Let `sp_i : H → V_i` be specializations, semilinear along ring maps
`ev_i : Λ → F` that vanish on an ideal `I`, indexed by an infinite type. Let each `s ∈ S` have
`ev_i(s) = 0` for only finitely many `i`. Let `R` be a `Λ`-algebra in which `1 ⊗ m = 0` forces
`s m ∈ I H` for some `s ∈ S`. Then `1 ⊗ y ≠ 0` in `R ⊗_Λ H` whenever `{i | sp_i(y) = 0}` is
finite. -/
theorem tmul_ne_zero_of_specializations {Λ : Type u} [CommRing Λ] {H : Type v} [AddCommGroup H]
    [Module Λ H] {R : Type w} [CommRing R] [Algebra Λ R] (I : Ideal Λ) (S : Set Λ)
    (hvan : ∀ m : H, (1 : R) ⊗ₜ[Λ] m = 0 → ∃ s ∈ S, s • m ∈ I • (⊤ : Submodule Λ H))
    {ι : Type w'} [Infinite ι] {F : Type w} [Field F] {V : ι → Type v} [∀ i, AddCommGroup (V i)]
    [∀ i, Module F (V i)] (ev : ι → Λ →+* F) (hevI : ∀ i, ∀ l ∈ I, ev i l = 0)
    (hevS : ∀ s ∈ S, {i | ev i s = 0}.Finite) (sp : ∀ i, H →+ V i)
    (hsp : ∀ i (l : Λ) (m : H), sp i (l • m) = ev i l • sp i m) (y : H)
    (hy : {i | sp i y = 0}.Finite) : (1 : R) ⊗ₜ[Λ] y ≠ 0 := by
  intro h0
  obtain ⟨s, hs, hsy⟩ := hvan y h0
  have hkill : ∀ i, ∀ m ∈ I • (⊤ : Submodule Λ H), sp i m = 0 := by
    intro i m hm
    refine Submodule.smul_induction_on (p := fun m => sp i m = 0) hm ?_ ?_
    · intro l hl n _
      rw [hsp, hevI i l hl, zero_smul]
    · intro m₁ m₂ h₁ h₂
      rw [map_add, h₁, h₂, add_zero]
  have hcover : (Set.univ : Set ι) ⊆ {i | ev i s = 0} ∪ {i | sp i y = 0} := by
    intro i _
    have h := hkill i _ hsy
    rw [hsp] at h
    rcases smul_eq_zero.mp h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  exact Set.infinite_univ (((hevS s hs).union hy).subset hcover)

/-- **Transport of a finite exceptional set** (PROVED). Suppose every `i` with `P i` gives an
element `c i` of a finite set `T`, with `c` injective. Then `{i | P i}` is finite. This is the step
from Rohrlich's finiteness to the finiteness of `{i | sp_i(y) = 0}`, with `c i = χ_x χ_i`. -/
theorem finite_setOf_of_imp_finite {ι : Type w'} {κ : Type w} (P : ι → Prop) (c : ι → κ)
    (hc : Function.Injective c) (T : Set κ) (hT : T.Finite) (hP : ∀ i, P i → c i ∈ T) :
    {i | P i}.Finite :=
  (hT.preimage hc.injOn).subset fun i hi => hP i hi

/-- **`y ≠ 0` through the real cyclotomic quotient** (PROVED; tex 7209–7222). Let
`π : Λ → ℤ₂[[T]]` be the quotient to the relevant sign component, and `R` a `Λ`-algebra with
`1 ⊗ m = 0 → s m ∈ (ker π) H` for some `s` with `π s ≠ 0` (for example `R = A_𝔭`). Let the
specializations `sp_i` be semilinear along `ev_i ∘ π`, where the `ev_i : ℤ₂[[T]] → F` are `ℤ₂`-linear
on constants and send `T` to pairwise distinct points, indexed by an infinite type. If only finitely
many `sp_i(y)` vanish, then `1 ⊗ y ≠ 0` in `R ⊗_Λ H`. -/
theorem tmul_ne_zero_of_powerSeries_specializations {Λ : Type u} [CommRing Λ] {H : Type v}
    [AddCommGroup H] [Module Λ H] {R : Type w} [CommRing R] [Algebra Λ R]
    (π : Λ →+* PowerSeries ℤ_[2])
    (hvan : ∀ m : H, (1 : R) ⊗ₜ[Λ] m = 0 →
      ∃ s : Λ, π s ≠ 0 ∧ s • m ∈ (RingHom.ker π) • (⊤ : Submodule Λ H))
    {ι : Type w'} [Infinite ι] {F : Type w} [Field F] [CharZero F]
    {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] (ι₀ : ℤ_[2] →+* F)
    (ev : ι → PowerSeries ℤ_[2] →+* F) (hC : ∀ i (a : ℤ_[2]), ev i (C a) = ι₀ a)
    (hx : Function.Injective fun i => ev i X) (sp : ∀ i, H →+ V i)
    (hsp : ∀ i (l : Λ) (m : H), sp i (l • m) = (ev i).comp π l • sp i m) (y : H)
    (hy : {i | sp i y = 0}.Finite) : (1 : R) ⊗ₜ[Λ] y ≠ 0 :=
  tmul_ne_zero_of_specializations (RingHom.ker π) {s | π s ≠ 0}
    (fun m hm => (hvan m hm).imp fun s hs => ⟨hs.1, hs.2⟩)
    (fun i => (ev i).comp π)
    (fun i l hl => by
      rw [RingHom.comp_apply, RingHom.mem_ker.mp hl, map_zero])
    (fun s hs => finite_setOf_ev_eq_zero ι₀ ev hC hx hs) sp hsp y hy

/-- **The vanishing criterion of a localization** (PROVED): over `R = S⁻¹Λ`, `1 ⊗ m = 0` in
`R ⊗_Λ H` iff `s m = 0` for some `s ∈ S`. -/
theorem exists_smul_eq_zero_of_tmul_eq_zero {Λ : Type u} [CommRing Λ] {R : Type w} [CommRing R]
    [Algebra Λ R] (S : Submonoid Λ) [IsLocalization S R] {H : Type v} [AddCommGroup H]
    [Module Λ H] {m : H} (h : (1 : R) ⊗ₜ[Λ] m = 0) : ∃ s ∈ S, s • m = 0 := by
  have hloc : IsLocalizedModule S (TensorProduct.mk Λ R H 1) :=
    (isLocalizedModule_iff_isBaseChange S R (TensorProduct.mk Λ R H 1)).mpr
      (TensorProduct.isBaseChange Λ H R)
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S (TensorProduct.mk Λ R H 1)).mp h
  exact ⟨s, s.2, hs⟩

/-- **`y ≠ 0` at a localization** (PROVED; tex 7209–7222). Let `R = S⁻¹Λ` (for example
`A_𝔭 = Λ_{𝔓}` at the prime `𝔓` of the Iwasawa algebra below `𝔭`). Let `π : Λ → ℤ₂[[T]]` be the
quotient to the relevant sign component, and suppose no element of `S` maps to `0`. Let the
specializations `sp_i` be semilinear along `ev_i ∘ π`, with `ev_i` `ℤ₂`-linear on constants and
`T ↦ x_i` pairwise distinct, indexed by an infinite type. If only finitely many `sp_i(y)`
vanish, then `1 ⊗ y ≠ 0` in `R ⊗_Λ H`. -/
theorem tmul_ne_zero_of_localization_specializations {Λ : Type u} [CommRing Λ] {H : Type v}
    [AddCommGroup H] [Module Λ H] {R : Type w} [CommRing R] [Algebra Λ R] (S : Submonoid Λ)
    [IsLocalization S R] (π : Λ →+* PowerSeries ℤ_[2]) (hS : ∀ s ∈ S, π s ≠ 0)
    {ι : Type w'} [Infinite ι] {F : Type w} [Field F] [CharZero F]
    {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] (ι₀ : ℤ_[2] →+* F)
    (ev : ι → PowerSeries ℤ_[2] →+* F) (hC : ∀ i (a : ℤ_[2]), ev i (C a) = ι₀ a)
    (hx : Function.Injective fun i => ev i X) (sp : ∀ i, H →+ V i)
    (hsp : ∀ i (l : Λ) (m : H), sp i (l • m) = (ev i).comp π l • sp i m) (y : H)
    (hy : {i | sp i y = 0}.Finite) : (1 : R) ⊗ₜ[Λ] y ≠ 0 :=
  tmul_ne_zero_of_specializations ⊥ (S : Set Λ)
    (fun m hm => by
      obtain ⟨s, hs, hsm⟩ := exists_smul_eq_zero_of_tmul_eq_zero S hm
      exact ⟨s, hs, hsm ▸ Submodule.zero_mem _⟩)
    (fun i => (ev i).comp π)
    (fun i l hl => by rw [Ideal.mem_bot.mp hl, map_zero])
    (fun s hs => finite_setOf_ev_eq_zero ι₀ ev hC hx (hS s hs)) sp hsp y hy

/-- **Localization through a surjection** (PROVED). Let `π : Λ → Λ'` be surjective, and let the
`Λ`-algebra `R` be a localization `S'⁻¹Λ'` through `π`. If every element of `ker π` is killed by
some `s` with `π s ∈ S'`, then `R` is the localization of `Λ` at `π⁻¹ S'`. -/
theorem isLocalization_comap_of_surjective {Λ : Type u} [CommRing Λ] {Λ' : Type v} [CommRing Λ']
    {R : Type w} [CommRing R] [Algebra Λ R] [Algebra Λ' R] (π : Λ →+* Λ')
    (hπ : Function.Surjective π) (halg : ∀ a, algebraMap Λ R a = algebraMap Λ' R (π a))
    (S' : Submonoid Λ') [IsLocalization S' R]
    (hker : ∀ x, π x = 0 → ∃ s, π s ∈ S' ∧ s * x = 0) :
    IsLocalization (S'.comap π) R where
  map_units := by
    rintro ⟨s, hs⟩
    rw [halg]
    exact IsLocalization.map_units R ⟨π s, hs⟩
  surj := by
    intro z
    obtain ⟨⟨a', s'⟩, hz⟩ := IsLocalization.surj S' z
    obtain ⟨a, rfl⟩ := hπ a'
    obtain ⟨s, hs⟩ := hπ s'
    refine ⟨⟨a, ⟨s, by rw [Submonoid.mem_comap, hs]; exact s'.2⟩⟩, ?_⟩
    change z * algebraMap Λ R s = algebraMap Λ R a
    rw [halg, halg, hs]
    exact hz
  exists_of_eq := by
    intro x y h
    rw [halg, halg] at h
    obtain ⟨c', hc'⟩ := IsLocalization.exists_of_eq (M := S') h
    obtain ⟨c, hc⟩ := hπ c'
    have h0 : π (c * (x - y)) = 0 := by rw [map_mul, map_sub, hc, mul_sub, hc', sub_self]
    obtain ⟨s, hs, hsx⟩ := hker _ h0
    refine ⟨⟨s * c, ?_⟩, ?_⟩
    · rw [Submonoid.mem_comap, map_mul, hc]
      exact S'.mul_mem hs c'.2
    · change s * c * x = s * c * y
      linear_combination hsx

end Specialization

end ZInQ.Manuscript.RC.Even.AppE
