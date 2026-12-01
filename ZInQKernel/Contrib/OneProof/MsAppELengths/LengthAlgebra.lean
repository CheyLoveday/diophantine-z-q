import Mathlib.RingTheory.Length
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.CharacterModule

/-!
# Length algebra for the central calibration (App. E, (E.6)–(E.8))

The manuscript's proof of Proposition `ex:app-central-calibration` (tex 7614–7779) derives all
of its numerical identities from three kinds of statements: alternating lengths of exact
sequences ("Its alternating lengths are exactly (E.6)", tex 7726), the length of a cokernel in
terms of torsion lengths and a free index ("exactness gives", tex 7648–7651 and 7743–7745), and
the decomposition `k = p₀ + a_s` of the torsion of `K = P/T⁺` (tex 7743–7745). This file proves
these facts for arbitrary modules with Mathlib's `Module.length` (values in `ℕ∞`, so no
finiteness hypothesis is needed for the additive forms).

* `length_four_term`: `0 → A → B → C → D → 0` exact gives `ℓA + ℓC = ℓB + ℓD`;
* `length_five_term`: `0 → A → B → C → D → F → 0` exact gives `ℓA + ℓC + ℓF = ℓB + ℓD`;
* `length_quot_add_torsion`: for `K ≤ H` over a commutative ring `R` (used with `R = ℤ`), with `T = H_tors`,
  `ℓ(H/K) + ℓ(K ∩ T) = ℓT + ℓ(H/(K + T))` (the free index of `K` is `ℓ(H/(K+T))`,
  the length of `(H/H_tors)/(image of K)`);
* `length_coker_add`: for `φ : H → R` with kernel `K`,
  `ℓ coker φ + ℓT + ℓ(H/(K+T)) = ℓR + ℓ(K ∩ T)`;
* `length_torsion_quot`: for `A ≤ P` over `R` with `A ∩ P_tors = 0`,
  `ℓ tors(P/A) = ℓ P_tors + ℓ tors(P/(A + P_tors))` (the last term is the saturation index of
  the image of `A` in `P/P_tors`).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open Module

section Exact

variable {R : Type*} [Ring R]
  {A B C D F : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup F] [Module R A] [Module R B] [Module R C] [Module R D] [Module R F]

/-- **Four-term exact sequences.** `0 → A → B → C → D → 0` exact gives `ℓA + ℓC = ℓB + ℓD`. -/
theorem length_four_term (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hh : Function.Surjective h) :
    length R A + length R C = length R B + length R D := by
  have e1 : length R B = length R A + length R (LinearMap.range g) := by
    refine length_eq_add_of_exact f g.rangeRestrict hf g.surjective_rangeRestrict ?_
    intro y
    rw [← hfg y]
    constructor
    · intro hy
      exact congrArg Subtype.val hy
    · intro hy
      exact Subtype.ext hy
  have e2 : length R C = length R (LinearMap.range g) + length R D := by
    refine length_eq_add_of_exact (LinearMap.range g).subtype h (Submodule.subtype_injective _)
      hh ?_
    intro c
    rw [hgh c]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨⟨g b, b, rfl⟩, rfl⟩
    · rintro ⟨⟨_, b, rfl⟩, rfl⟩
      exact ⟨b, rfl⟩
  rw [e1, e2, add_assoc]

/-- **Five-term exact sequences** (the cone sequence of (E.6)).
`0 → A → B → C → D → F → 0` exact gives `ℓA + ℓC + ℓF = ℓB + ℓD`. -/
theorem length_five_term (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D) (k : D →ₗ[R] F)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hhk : Function.Exact h k) (hk : Function.Surjective k) :
    length R A + length R C + length R F = length R B + length R D := by
  have e1 : length R B = length R A + length R (LinearMap.range g) := by
    refine length_eq_add_of_exact f g.rangeRestrict hf g.surjective_rangeRestrict ?_
    intro y
    rw [← hfg y]
    constructor
    · intro hy
      exact congrArg Subtype.val hy
    · intro hy
      exact Subtype.ext hy
  have e2 := length_four_term (LinearMap.range g).subtype h k (Submodule.subtype_injective _)
    (by
      intro c
      rw [hgh c]
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨⟨g b, b, rfl⟩, rfl⟩
      · rintro ⟨⟨_, b, rfl⟩, rfl⟩
        exact ⟨b, rfl⟩) hhk hk
  rw [e1, add_assoc, ← e2, ← add_assoc]

end Exact

section Torsion

variable {R : Type*} [CommRing R] {H : Type*} [AddCommGroup H] [Module R H]

/-- **Cokernel lengths through torsion and the free index.** For `K ≤ H` over `R`, with
`T = H_tors`: `ℓ(H/K) + ℓ(K ∩ T) = ℓT + ℓ(H/(K + T))`. Here `K ∩ T = K_tors` and
`H/(K + T) = (H/H_tors)/(image of K)`, whose length is the free index of `K` in `H`. -/
theorem length_quot_add_torsion (K : Submodule R H) :
    length R (H ⧸ K) + length R (K ⊓ Submodule.torsion R H : Submodule R H) =
      length R (Submodule.torsion R H) +
        length R (H ⧸ (K ⊔ Submodule.torsion R H)) := by
  set T := Submodule.torsion R H
  have h4 := length_four_term (R := R)
    (Submodule.inclusion (inf_le_right : K ⊓ T ≤ T))
    (K.mkQ ∘ₗ T.subtype) (Submodule.factor (le_sup_left : K ≤ K ⊔ T))
    (Submodule.inclusion_injective _)
    (by
      intro t
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.subtype_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro ht
        exact ⟨⟨t.1, ht, t.2⟩, rfl⟩
      · rintro ⟨s, rfl⟩
        exact s.2.1)
    (by
      intro y
      obtain ⟨y, rfl⟩ := K.mkQ_surjective y
      · rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        constructor
        · intro hy
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
          refine ⟨⟨b, hb⟩, ?_⟩
          simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
            Submodule.subtype_apply]
          rw [Submodule.Quotient.eq]
          simpa using K.neg_mem ha
        · rintro ⟨t, ht⟩
          simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
            Submodule.subtype_apply] at ht
          rw [Submodule.Quotient.eq] at ht
          have : y = t.1 - (t.1 - y) := by abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_right t.2) (Submodule.mem_sup_left ht))
    (Submodule.factor_surjective _)
  rw [add_comm (length R (H ⧸ K))]
  exact h4

/-- **The cokernel formula** (tex 7648–7651, 7743–7745). For `φ : H → R` over `R` with kernel
`K` and `T = H_tors`:
`ℓ(coker φ) + ℓT + ℓ(H/(K+T)) = ℓR + ℓ(K ∩ T)`; with all terms finite this is
`ℓ coker = ℓR − g + k − m`, `g = ℓT`, `k = ℓ K_tors`, `m` the free index of `K`. -/
theorem length_coker_add {Q : Type*} [AddCommGroup Q] [Module R Q] (φ : H →ₗ[R] Q) :
    length R (Q ⧸ LinearMap.range φ) + length R (Submodule.torsion R H) +
        length R (H ⧸ (LinearMap.ker φ ⊔ Submodule.torsion R H)) =
      length R Q + length R (LinearMap.ker φ ⊓ Submodule.torsion R H : Submodule R H) := by
  have e1 : length R Q = length R (LinearMap.range φ) + length R (Q ⧸ LinearMap.range φ) :=
    length_eq_add_of_exact (LinearMap.range φ).subtype (LinearMap.range φ).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _)
  have e2 : length R (H ⧸ LinearMap.ker φ) = length R (LinearMap.range φ) :=
    (φ.quotKerEquivRange).length_eq
  have e3 := length_quot_add_torsion (LinearMap.ker φ)
  rw [e2] at e3
  rw [e1, add_assoc, ← e3]
  ac_rfl

/-- **`k = p₀ + a_s`** (tex 7743–7745). For `A ≤ P` over `R` with `A ∩ P_tors = 0` (the image
of the free line `T⁺`): `ℓ tors(P/A) = ℓ P_tors + ℓ tors(P/(A + P_tors))`. The last module is
the torsion of `(P/P_tors)/(image of A)`, the saturation index `a_s` of the image of `A`. -/
theorem length_torsion_quot {P : Type*} [AddCommGroup P] [Module R P] (A : Submodule R P)
    (hA : A ⊓ Submodule.torsion R P = ⊥) :
    length R (Submodule.torsion R (P ⧸ A)) =
      length R (Submodule.torsion R P) +
        length R (Submodule.torsion R (P ⧸ (A ⊔ Submodule.torsion R P))) := by
  set T := Submodule.torsion R P
  set q : P ⧸ A →ₗ[R] P ⧸ (A ⊔ T) := Submodule.factor (le_sup_left : A ≤ A ⊔ T) with hqdef
  have hq : ∀ p, q (A.mkQ p) = (A ⊔ T).mkQ p := fun p => by
    rw [hqdef, Submodule.factor_mk]
  -- `T → tors(P/A)`
  have hf : ∀ t : T, A.mkQ t.1 ∈ Submodule.torsion R (P ⧸ A) := by
    intro t
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp t.2
    refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
    rw [Submonoid.smul_def] at ha ⊢
    rw [← map_smul, ha, map_zero]
  let f : T →ₗ[R] Submodule.torsion R (P ⧸ A) :=
    LinearMap.codRestrict _ (A.mkQ ∘ₗ T.subtype) hf
  have hg : ∀ y : Submodule.torsion R (P ⧸ A), q y.1 ∈ Submodule.torsion R (P ⧸ (A ⊔ T)) := by
    intro y
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp y.2
    refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
    rw [Submonoid.smul_def] at ha ⊢
    rw [← map_smul, ha, map_zero]
  let g : Submodule.torsion R (P ⧸ A) →ₗ[R] Submodule.torsion R (P ⧸ (A ⊔ T)) :=
    LinearMap.codRestrict _ (q ∘ₗ (Submodule.torsion R (P ⧸ A)).subtype) hg
  refine length_eq_add_of_exact f g ?_ ?_ ?_
  · intro s t hst
    have h1 := congrArg Subtype.val hst
    change A.mkQ s.1 = A.mkQ t.1 at h1
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h1
    have h2 : s.1 - t.1 ∈ A ⊓ T := ⟨h1, T.sub_mem s.2 t.2⟩
    rw [hA, Submodule.mem_bot, sub_eq_zero] at h2
    exact Subtype.ext h2
  · rintro ⟨y, hy⟩
    obtain ⟨p, rfl⟩ := (A ⊔ T).mkQ_surjective y
    obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp hy
    rw [Submonoid.smul_def, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hn
    obtain ⟨a, ha, t, ht, hat⟩ := Submodule.mem_sup.mp hn
    obtain ⟨m, hm⟩ := (Submodule.mem_torsion_iff _).mp ht
    rw [Submonoid.smul_def] at hm
    refine ⟨⟨A.mkQ p, (Submodule.mem_torsion_iff _).mpr ⟨m * n, ?_⟩⟩, rfl⟩
    rw [Submonoid.smul_def, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submonoid.coe_mul, mul_smul, ← hat, smul_add, hm, add_zero]
    exact A.smul_mem _ ha
  · rintro ⟨y, hy⟩
    obtain ⟨p, rfl⟩ := A.mkQ_surjective y
    constructor
    · intro h0
      have h1 : q (A.mkQ p) = 0 := congrArg Subtype.val h0
      rw [hq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      obtain ⟨a, ha, t, ht, rfl⟩ := Submodule.mem_sup.mp h1
      refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
      change A.mkQ t = A.mkQ (a + t)
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      simpa using A.neg_mem ha
    · rintro ⟨t, ht⟩
      rw [← ht]
      apply Subtype.ext
      change q (A.mkQ t.1) = 0
      rw [hq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_right t.2

/-- **The torsion of a submodule** `K ≤ H` has the length of `K ∩ H_tors`. -/
theorem length_torsion_submodule (K : Submodule R H) :
    length R (Submodule.torsion R K) =
      length R (K ⊓ Submodule.torsion R H : Submodule R H) := by
  refine LinearEquiv.length_eq
    { toFun := fun y => ⟨y.1.1, y.1.2, ?_⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, ?_⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp y.2
    refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
    have h := congrArg Subtype.val ha
    exact h
  · obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp z.2.2
    refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
    exact Subtype.ext ha

/-- **Torsion lengths are invariant under linear equivalences.** -/
theorem length_torsion_congr {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (e : M ≃ₗ[R] M') :
    length R (Submodule.torsion R M) = length R (Submodule.torsion R M') := by
  refine LinearEquiv.length_eq
    { toFun := fun y => ⟨e y.1, ?_⟩
      invFun := fun z => ⟨e.symm z.1, ?_⟩
      map_add' := fun y y' => Subtype.ext (map_add e y.1 y'.1)
      map_smul' := fun r y => Subtype.ext (map_smul e r y.1)
      left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
      right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1) }
  · obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp y.2
    refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
    rw [Submonoid.smul_def] at ha ⊢
    rw [← map_smul, ha, map_zero]
  · obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp z.2
    refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
    rw [Submonoid.smul_def] at ha ⊢
    rw [← map_smul, ha, map_zero]

/-- **The cokernel formula for additive maps** (`ℤ`-modules, quotient by `φ.range`). -/
theorem length_coker_add' {H' Q : Type*} [AddCommGroup H'] [AddCommGroup Q] (φ : H' →+ Q) :
    length ℤ (Q ⧸ φ.range) + length ℤ (Submodule.torsion ℤ H') +
        length ℤ (H' ⧸ (LinearMap.ker φ.toIntLinearMap ⊔ Submodule.torsion ℤ H')) =
      length ℤ Q + length ℤ (LinearMap.ker φ.toIntLinearMap ⊓ Submodule.torsion ℤ H' :
        Submodule ℤ H') := by
  have e : (Q ⧸ φ.range) ≃ₗ[ℤ] (Q ⧸ LinearMap.range φ.toIntLinearMap) :=
    (QuotientAddGroup.quotientAddEquivOfEq (by ext; simp)).toIntLinearEquiv
  rw [e.length_eq]
  exact length_coker_add φ.toIntLinearMap

end Torsion

end ZInQ.Manuscript.MsAppELengths
