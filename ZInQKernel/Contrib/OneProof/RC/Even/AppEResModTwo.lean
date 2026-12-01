import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# E7, the S-unit count: `dim_{𝔽₂} O_{K,S}^× / (O_{K,S}^×)² = r + s`

For a number field `K` with a real embedding and a finite set `S` of maximal ideals of `𝓞 K`,
the group of `S`-units `O_{K,S}^× = S.unit K` (Mathlib: the `x ∈ Kˣ` with `v(x) = 1` for every
`v ∉ S`) satisfies

  `d₂(O_{K,S}^×) = #{infinite places of K} + #S`                 (`d2_sUnit`),

where `d₂(A) = dim_{𝔽₂} A/2A` (`d2`). This is proved from Mathlib's Dirichlet unit theorem
(`NumberField.Units.basisModTorsion`, `rank = #places - 1`) and the finiteness of the class group:

* `0 → μ(K) → 𝓞_K^× → 𝓞_K^×/μ(K) → 0` with `μ(K) = {±1}` (a real embedding) and the quotient
  free of rank `r - 1`: `d₂(𝓞_K^×) = 1 + (r - 1) = r`;
* `0 → 𝓞_K^× → O_{K,S}^× → Λ → 0` with `Λ ⊆ ℤ^S` the image of the valuations at `S`; `Λ` contains
  the vectors of generators `π_v` of `v^h` (`h` the class number), which are independent, so `Λ`
  is free of rank `#S`: `d₂(O_{K,S}^×) = r + #S`;
* `d₂` is additive on short exact sequences whose quotient has no `2`-torsion (`d2_exact`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open IsDedekindDomain NumberField

/-! ### `d₂(A) = dim_{𝔽₂} A/2A` -/

section ModTwo

variable (A : Type*) [AddCommGroup A]

/-- `2A ⊆ A`. -/
def twoA : AddSubgroup A := (2 • AddMonoidHom.id A).range

variable {A} in
theorem mem_twoA {x : A} : x ∈ twoA A ↔ ∃ y, 2 • y = x := by
  simp [twoA]

/-- `A/2A`. -/
abbrev ModTwo : Type _ := A ⧸ twoA A

theorem two_nsmul_modTwo (x : ModTwo A) : 2 • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact mem_twoA.2 ⟨a, rfl⟩

/-- The `𝔽₂`-vector space structure of `A/2A`. -/
abbrev modTwoModule : Module (ZMod 2) (ModTwo A) := AddCommGroup.zmodModule (two_nsmul_modTwo A)

/-- **`d₂(A) = dim_{𝔽₂} A/2A`.** -/
def d2 : ℕ := @Module.finrank (ZMod 2) (ModTwo A) _ _ (modTwoModule A)

/-- An additive isomorphism of `𝔽₂`-vector spaces preserves dimension. -/
theorem finrank_eq_of_addEquiv {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod 2) X] [Module (ZMod 2) Y] (e : X ≃+ Y) :
    Module.finrank (ZMod 2) X = Module.finrank (ZMod 2) Y :=
  (LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap 2) e.bijective).finrank_eq

variable {A}

/-- `A ≃ B` induces `A/2A ≃ B/2B`. -/
def modTwoCongr {B : Type*} [AddCommGroup B] (e : A ≃+ B) : ModTwo A ≃+ ModTwo B :=
  QuotientAddGroup.congr (twoA A) (twoA B) e (by
    ext y
    simp only [AddSubgroup.mem_map, mem_twoA]
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨e z, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨2 • e.symm z, ⟨e.symm z, rfl⟩, by simp⟩)

theorem d2_eq_of_addEquiv {B : Type*} [AddCommGroup B] (e : A ≃+ B) : d2 A = d2 B := by
  let _ := modTwoModule A
  let _ := modTwoModule B
  exact finrank_eq_of_addEquiv (modTwoCongr e)

theorem finite_modTwo_of_addEquiv {B : Type*} [AddCommGroup B] (e : A ≃+ B) [Finite (ModTwo A)] :
    Finite (ModTwo B) :=
  Finite.of_equiv _ (modTwoCongr e).toEquiv

/-- `(ι → ℤ)/2 ≃ (ι → 𝔽₂)`. -/
def modTwoPiInt (ι : Type*) : ModTwo (ι → ℤ) ≃+ (ι → ZMod 2) :=
  (QuotientAddGroup.quotientAddEquivOfEq (by
    ext f
    simp only [AddMonoidHom.mem_ker, mem_twoA]
    constructor
    · intro hf
      refine ⟨fun i => f i / 2, funext fun i => ?_⟩
      have hi := congrFun hf i
      change ((f i : ℤ) : ZMod 2) = 0 at hi
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
      change 2 • (f i / 2) = f i
      rw [nsmul_eq_mul, Nat.cast_ofNat]
      exact Int.mul_ediv_cancel' hi
    · rintro ⟨g, rfl⟩
      funext i
      change (((2 • g) i : ℤ) : ZMod 2) = 0
      rw [Pi.smul_apply, two_nsmul, Int.cast_add, ← two_mul]
      exact mul_eq_zero_of_left rfl _ :
      ((Int.castAddHom (ZMod 2)).compLeft ι).ker = twoA (ι → ℤ))).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ fun f =>
      ⟨fun i => ((f i).val : ℤ), funext fun i => by simp⟩)

/-- **`d₂` of a free `ℤ`-module of rank `k` is `k`.** -/
theorem d2_of_basis {C ι : Type*} [AddCommGroup C] [Module ℤ C] [Fintype ι]
    (b : Module.Basis ι ℤ C) : d2 C = Fintype.card ι := by
  rw [d2_eq_of_addEquiv b.equivFun.toAddEquiv]
  let _ := modTwoModule (ι → ℤ)
  rw [d2, finrank_eq_of_addEquiv (modTwoPiInt ι), Module.finrank_fintype_fun_eq_card]

theorem finite_modTwo_of_basis {C ι : Type*} [AddCommGroup C] [Module ℤ C] [Finite ι]
    (b : Module.Basis ι ℤ C) : Finite (ModTwo C) := by
  have : Finite (ModTwo (ι → ℤ)) := Finite.of_equiv _ (modTwoPiInt ι).symm.toEquiv
  exact finite_modTwo_of_addEquiv b.equivFun.toAddEquiv.symm

/-- A free `ℤ`-module has no `2`-torsion. -/
theorem eq_zero_of_two_nsmul_of_basis {C ι : Type*} [AddCommGroup C] [Module ℤ C]
    (b : Module.Basis ι ℤ C) {c : C} (hc : 2 • c = 0) : c = 0 := by
  apply b.repr.injective
  ext i
  have h := congrArg (fun x => b.repr x i) hc
  simp only [map_nsmul, Finsupp.smul_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [two_nsmul] at h
  omega

/-- **`d₂` of a group of order two killed by `2` is `1`.** -/
theorem d2_of_card_two {T : Type*} [AddCommGroup T] (hcard : Nat.card T = 2)
    (h2 : ∀ t : T, 2 • t = 0) : d2 T = 1 := by
  have hbot : twoA T = ⊥ := by
    ext x
    simp only [mem_twoA, AddSubgroup.mem_bot]
    constructor
    · rintro ⟨y, rfl⟩
      exact h2 y
    · rintro rfl
      exact ⟨0, smul_zero _⟩
  let _ := modTwoModule T
  let _ : Module (ZMod 2) T := AddCommGroup.zmodModule h2
  have hfin : Finite T := Nat.finite_of_card_ne_zero (by rw [hcard]; exact two_ne_zero)
  have e : ModTwo T ≃+ T := (QuotientAddGroup.quotientAddEquivOfEq hbot).trans
    (QuotientAddGroup.quotientBot)
  rw [d2, finrank_eq_of_addEquiv e]
  have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := T)
  rw [hcard, Nat.card_zmod] at hc
  have h1 : (2 : ℕ) ^ 1 = 2 ^ Module.finrank (ZMod 2) T := by rw [pow_one]; exact hc
  exact (Nat.pow_right_injective le_rfl h1).symm

theorem finite_modTwo_of_finite {T : Type*} [AddCommGroup T] [Finite T] : Finite (ModTwo T) :=
  Finite.of_surjective _ (QuotientAddGroup.mk'_surjective (twoA T))

section Exact

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]
  (f : B →+ A) (g : A →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
  (hex : ∀ a, g a = 0 ↔ ∃ b, f b = a)

include hex in
/-- `B/2B → A/2A` induced by `f`. -/
def modTwoMap (φ : B →+ A) : ModTwo B →+ ModTwo A :=
  QuotientAddGroup.map (twoA B) (twoA A) φ (by
    rintro x hx
    obtain ⟨y, rfl⟩ := mem_twoA.1 hx
    exact mem_twoA.2 ⟨φ y, by rw [map_nsmul]⟩)

theorem modTwoMap_mk (φ : B →+ A) (b : B) :
    modTwoMap φ (QuotientAddGroup.mk b) = QuotientAddGroup.mk (φ b) := rfl

include hf hex in
theorem modTwoMap_injective (hC : ∀ c : C, 2 • c = 0 → c = 0) :
    Function.Injective (modTwoMap f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H b =>
    rw [modTwoMap_mk, QuotientAddGroup.eq_zero_iff, mem_twoA] at hx
    obtain ⟨a, ha⟩ := hx
    have hga : g a = 0 := hC _ (by rw [← map_nsmul, ha]; exact (hex _).2 ⟨b, rfl⟩)
    obtain ⟨b', rfl⟩ := (hex a).1 hga
    rw [QuotientAddGroup.eq_zero_iff, mem_twoA]
    exact ⟨b', hf (by rw [map_nsmul, ha])⟩

include hg in
theorem modTwoMap_surjective : Function.Surjective (modTwoMap g) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    obtain ⟨a, rfl⟩ := hg c
    exact ⟨QuotientAddGroup.mk a, rfl⟩

include hg hex in
theorem modTwoMap_exact (x : ModTwo A) :
    modTwoMap g x = 0 ↔ ∃ y, modTwoMap f y = x := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    rw [modTwoMap_mk, QuotientAddGroup.eq_zero_iff, mem_twoA]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨a', rfl⟩ := hg c
      obtain ⟨b, hb⟩ := (hex (a - 2 • a')).1 (by rw [map_sub, map_nsmul, hc, sub_self])
      refine ⟨QuotientAddGroup.mk b, ?_⟩
      rw [modTwoMap_mk, QuotientAddGroup.eq]
      exact mem_twoA.2 ⟨a', by rw [hb]; abel⟩
    · rintro ⟨y, hy⟩
      induction y using QuotientAddGroup.induction_on with
      | H b =>
        rw [modTwoMap_mk, QuotientAddGroup.eq] at hy
        obtain ⟨a', ha'⟩ := mem_twoA.1 hy
        have hgb : g (f b) = 0 := (hex _).2 ⟨b, rfl⟩
        have := congrArg g ha'
        rw [map_nsmul, map_add, map_neg, hgb, neg_zero, zero_add] at this
        exact ⟨g a', this⟩

include hf hg hex in
/-- **`d₂` is additive on `0 → B → A → C → 0` when `C` has no `2`-torsion.** -/
theorem d2_exact (hC : ∀ c : C, 2 • c = 0 → c = 0) [Finite (ModTwo A)] :
    d2 A = d2 B + d2 C := by
  let _ := modTwoModule A
  let _ := modTwoModule B
  let _ := modTwoModule C
  set F := (modTwoMap f).toZModLinearMap 2
  set G := (modTwoMap g).toZModLinearMap 2
  have hrn := LinearMap.finrank_range_add_finrank_ker G
  have hGr : LinearMap.range G = ⊤ := LinearMap.range_eq_top.2 (modTwoMap_surjective g hg)
  have hker : LinearMap.ker G = LinearMap.range F := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    exact modTwoMap_exact f g hg hex x
  rw [hGr, finrank_top, hker, LinearMap.finrank_range_of_inj
    (modTwoMap_injective f g hf hex hC)] at hrn
  rw [d2, d2, d2, ← hrn, add_comm]

include hg hex in
theorem finite_modTwo_of_exact [Finite (ModTwo B)] [Finite (ModTwo C)] : Finite (ModTwo A) := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : ModTwo C → ModTwo A, Function.RightInverse σ (modTwoMap g) :=
    ⟨Function.surjInv (modTwoMap_surjective g hg), Function.rightInverse_surjInv _⟩
  have hinj : Function.Injective fun x : ModTwo A =>
      (modTwoMap g x, (⟨x - σ (modTwoMap g x), (modTwoMap_exact f g hg hex _).1 (by
        rw [map_sub, hσ, sub_self])⟩ : {y // ∃ z, modTwoMap f z = y})) := by
    intro x y h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    rw [h.1] at h
    exact sub_left_injective h.2
  have : Finite {y : ModTwo A // ∃ z, modTwoMap f z = y} :=
    Finite.of_surjective (fun z => ⟨modTwoMap f z, z, rfl⟩) fun ⟨_, z, hz⟩ => ⟨z, by simp [hz]⟩
  exact Finite.of_injective _ hinj

end Exact

end ModTwo

end ZInQ.Manuscript.RC.Even.E7
