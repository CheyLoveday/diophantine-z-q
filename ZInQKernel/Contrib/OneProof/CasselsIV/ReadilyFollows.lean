import Mathlib

/-!
# Cassels IV, p. 105: the step "It now readily follows"

Source: J. W. S. Cassels, *Arithmetic on curves of genus 1. IV. Proof of the Hauptvermutung*,
J. reine angew. Math. 211 (1962), pp. 104–105.

Lemma 4.1 (p. 104) characterizes divisibility of ξ by a prime q in Ш by the vanishing
of l(ξ, η) for every η in Ш killed by q. On p. 105, Cassels invokes the finiteness of
Ш/qШ (footnote 26), passes to the finite q-primary part Ц(q) of Ш/Ч, and extends the
character-map isomorphism from its q-torsion to the whole group. The Lean argument
below proves the resulting divisibility criterion by a different route.

## What is proved

`criterion_of_lemma41`: let `S` be an abelian group with a pairing
`l : S →+ S →+ ℚ/ℤ` such that `l ξ ξ = 0`, such that `S/qS` is finite for every prime `q`,
and such that the nontrivial direction of Lemma 4.1 holds for every prime `q`. Then for every
natural `m > 0` and every `η`, if `l ξ η = 0` for all `ξ` with `m • ξ = 0`, then `η = m • H`
for some `H`. This is the criterion of Theorem 1.1 (p. 95) with `η` in the second slot.

`cassels_thm11_criterion` keeps the torsion hypothesis natural for Ш, although this
proof does not use it. Its conclusion is the criterion clause of the project row;
the supplied pairing and its alternation proof give the other components of that row.

The target type is written literally as `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)`, so the
statements apply to the project's `QZ` (an `abbrev` for that type) by `rfl`.

## Route

The mechanised route does not form the groups Ч, Ц and Ц(q). It proves the criterion for
each prime power `q ^ a` by induction on `a`, and then combines coprime factors by Bezout.

* `exists_eq_of_nondegenerate`: a finite duality statement. For groups `X`, `Y` killed by a
  prime `q`, with `Y` finite and a pairing nondegenerate on both sides, every character of
  `X` comes from `Y`. This is a dimension count over `ZMod q`.
* `exists_eq_of_finite_quotient`: the same after dividing out both kernels.
* `crit_pow_succ`: from the criterion for `q ^ a` to `q ^ (a + 1)`. The pairing is taken
  between `S[q]` and `S[q ^ a]`. Its kernel on the `S[q ^ a]` side contains `S[q ^ a] ∩ qS`,
  so that side is finite modulo the kernel because `S/qS` is finite. Lemma 4.1 is used at
  the end of each step.
* `crit_mul`: the Bezout combination of coprime factors.

The first step of the printed argument, that infinitely divisible elements lie in the
radical of `l`, is recorded as `l_eq_zero_of_infDivisible_left` and
`l_eq_zero_of_infDivisible_right`; the final theorem does not depend on it.
-/

set_option autoImplicit false

namespace ZInQ.CasselsIV.Readily

open Function

/-- The group `ℚ/ℤ`, spelled as the project's `QZ`. -/
abbrev Circ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

section Emb

variable (q : ℕ) [NeZero q]

/-- The embedding `ZMod q → ℚ/ℤ`, `k ↦ k / q`. -/
def zmodEmb : ZMod q →+ Circ :=
  ZMod.lift q ⟨(QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
      ((AddMonoidHom.mulRight ((q : ℚ)⁻¹)).comp (Int.castAddHom ℚ)), by
    have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
    simp only [AddMonoidHom.coe_comp, comp_apply, Int.coe_castAddHom, AddMonoidHom.coe_mulRight,
      Int.cast_natCast, QuotientAddGroup.mk'_apply]
    rw [mul_inv_cancel₀ hq, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples 1⟩

theorem zmodEmb_intCast (n : ℤ) :
    zmodEmb q (n : ZMod q) = ((n * (q : ℚ)⁻¹ : ℚ) : Circ) := by
  rw [zmodEmb, ZMod.lift_coe]
  rfl

theorem zmodEmb_injective : Injective (zmodEmb q) := by
  rw [injective_iff_map_eq_zero]
  intro k hk
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective k
  rw [zmodEmb_intCast, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hk
  obtain ⟨m, hm⟩ := hk
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨m, ?_⟩
  have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  rw [zsmul_eq_mul, mul_one] at hm
  have h : (n : ℚ) = (q : ℚ) * m := by
    rw [hm]
    field_simp
  exact_mod_cast h

theorem exists_zmodEmb_eq (x : Circ) (hx : q • x = 0) : ∃ k, zmodEmb q k = x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hx
  obtain ⟨m, hm⟩ := hx
  refine ⟨(m : ZMod q), ?_⟩
  rw [zmodEmb_intCast]
  have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
  congr 1
  rw [hm]
  field_simp

end Emb

/-- An additive map whose values lie in the image of an injective additive map factors
through it. -/
theorem exists_lift_hom {Y A A' : Type*} [AddCommGroup Y] [AddCommGroup A] [AddCommGroup A']
    (j : A →+ A') (hj : Injective j) (F : Y →+ A') (hF : ∀ y, ∃ a, j a = F y) :
    ∃ G : Y →+ A, ∀ y, j (G y) = F y := by
  choose g hg using hF
  refine ⟨AddMonoidHom.mk' g (fun a b => hj ?_), hg⟩
  rw [map_add, hg, hg, hg, map_add]

/-- A bilinear form over a field, injective on both sides, with one side finite
dimensional, identifies that side with the dual of the other. -/
theorem surjective_of_injective_flip {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] (B : Y →ₗ[K] X →ₗ[K] K)
    (h1 : Injective B) (h2 : Injective B.flip) : Surjective B := by
  have : FiniteDimensional K X := Module.Finite.of_injective B.flip h2
  have e1 : Module.finrank K Y ≤ Module.finrank K (Module.Dual K X) :=
    LinearMap.finrank_le_finrank_of_injective h1
  have e2 : Module.finrank K X ≤ Module.finrank K (Module.Dual K Y) :=
    LinearMap.finrank_le_finrank_of_injective h2
  rw [Subspace.dual_finrank_eq] at e1 e2
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]; omega)).1 h1

/-- The finite duality statement below, with the `ZMod q`-module structures given. -/
theorem exists_eq_of_nondegenerate_aux (q : ℕ) [Fact q.Prime] {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] [Module (ZMod q) X] [Module (ZMod q) Y] [Finite Y]
    (hX : ∀ x : X, q • x = 0)
    (B : Y →+ X →+ Circ) (h1 : ∀ y, B y = 0 → y = 0) (h2 : ∀ x, (∀ y, B y x = 0) → x = 0)
    (φ : X →+ Circ) : ∃ y, B y = φ := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hval : ∀ (g : X →+ Circ) (x : X), ∃ k, zmodEmb q k = g x := fun g x =>
    exists_zmodEmb_eq q _ (by rw [← map_nsmul, hX, map_zero])
  have hpost : Injective
      (AddMonoidHom.compHom (zmodEmb q) : (X →+ ZMod q) →+ (X →+ Circ)) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    ext x
    apply zmodEmb_injective q
    have hx := DFunLike.congr_fun hg x
    rw [AddMonoidHom.zero_apply, map_zero]
    exact hx
  obtain ⟨B₁, hB₁⟩ := exists_lift_hom _ hpost B (fun y => by
    obtain ⟨g, hg⟩ := exists_lift_hom (zmodEmb q) (zmodEmb_injective q) (B y) (hval (B y))
    exact ⟨g, AddMonoidHom.ext hg⟩)
  have hB : ∀ y x, zmodEmb q (B₁ y x) = B y x := fun y x => DFunLike.congr_fun (hB₁ y) x
  obtain ⟨φ₁, hφ₁⟩ := exists_lift_hom (zmodEmb q) (zmodEmb_injective q) φ (hval φ)
  let B' : Y →ₗ[ZMod q] X →ₗ[ZMod q] ZMod q := LinearMap.mk₂ (ZMod q)
    (fun (y : Y) (x : X) => (B₁ y x : ZMod q))
    (fun y y' x => by rw [map_add, AddMonoidHom.add_apply])
    (fun c y x => (AddMonoidHom.toZModLinearMap q (B₁.flip x)).map_smul c y)
    (fun y x x' => map_add (B₁ y) x x')
    (fun c y x => (AddMonoidHom.toZModLinearMap q (B₁ y)).map_smul c x)
  have hB' : ∀ y x, B' y x = B₁ y x := fun y x => rfl
  have : FiniteDimensional (ZMod q) Y := Module.Finite.of_finite
  have hinj1 : Injective B' := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply h1
    ext x
    have hx := LinearMap.congr_fun hy x
    rw [hB', LinearMap.zero_apply] at hx
    rw [← hB, hx, map_zero]
    rfl
  have hinj2 : Injective B'.flip := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply h2
    intro y
    have hy := LinearMap.congr_fun hx y
    rw [LinearMap.flip_apply, hB', LinearMap.zero_apply] at hy
    rw [← hB, hy, map_zero]
  obtain ⟨y, hy⟩ := surjective_of_injective_flip B' hinj1 hinj2
    (AddMonoidHom.toZModLinearMap q φ₁)
  refine ⟨y, ?_⟩
  ext x
  have hx := LinearMap.congr_fun hy x
  rw [hB'] at hx
  rw [← hB, hx]
  exact hφ₁ x

/-- Finite duality for groups killed by a prime `q`: a pairing into `ℚ/ℤ`, nondegenerate on
both sides, with `Y` finite, realises every character of `X`. -/
theorem exists_eq_of_nondegenerate (q : ℕ) [Fact q.Prime] {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] [Finite Y] (hX : ∀ x : X, q • x = 0) (hY : ∀ y : Y, q • y = 0)
    (B : Y →+ X →+ Circ) (h1 : ∀ y, B y = 0 → y = 0) (h2 : ∀ x, (∀ y, B y x = 0) → x = 0)
    (φ : X →+ Circ) : ∃ y, B y = φ :=
  @exists_eq_of_nondegenerate_aux q _ X Y _ _ (AddCommGroup.zmodModule hX)
    (AddCommGroup.zmodModule hY) _ hX B h1 h2 φ

/-- Finite duality with kernels: if the kernel of `B` on the `Y` side contains the kernel of
a map to a finite group, then every character of `X` vanishing on the kernel of `B` on the
`X` side comes from `Y`. -/
theorem exists_eq_of_finite_quotient (q : ℕ) [Fact q.Prime] {X Y T : Type*} [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup T] [Finite T] (hX : ∀ x : X, q • x = 0)
    (B : Y →+ X →+ Circ) (f : Y →+ T) (hf : ∀ y, f y = 0 → B y = 0)
    (φ : X →+ Circ) (hφ : ∀ x, (∀ y, B y x = 0) → φ x = 0) : ∃ y, B y = φ := by
  have : Finite (Y ⧸ f.ker) := Finite.of_injective _ (QuotientAddGroup.kerLift_injective f)
  have : f.ker.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have : B.ker.FiniteIndex := AddSubgroup.finiteIndex_of_le (H := f.ker)
    (fun y hy => AddMonoidHom.mem_ker.2 (hf y (AddMonoidHom.mem_ker.1 hy)))
  let B₂ : X ⧸ B.flip.ker →+ Y →+ Circ := QuotientAddGroup.lift B.flip.ker B.flip le_rfl
  have hB₂ : ∀ (x : X) (y : Y), B₂ (x : X ⧸ B.flip.ker) y = B y x := fun x y => rfl
  have hker : B.ker ≤ B₂.flip.ker := by
    intro y hy
    rw [AddMonoidHom.mem_ker] at hy ⊢
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [AddMonoidHom.flip_apply, hB₂, hy]
    rfl
  let B₃ : Y ⧸ B.ker →+ X ⧸ B.flip.ker →+ Circ := QuotientAddGroup.lift B.ker B₂.flip hker
  have hB₃ : ∀ (y : Y) (x : X), B₃ (y : Y ⧸ B.ker) (x : X ⧸ B.flip.ker) = B y x :=
    fun y x => rfl
  have hφker : B.flip.ker ≤ φ.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx ⊢
    exact hφ x fun y => by rw [← AddMonoidHom.flip_apply, hx]; rfl
  let φ₁ : X ⧸ B.flip.ker →+ Circ := QuotientAddGroup.lift B.flip.ker φ hφker
  have hX' : ∀ z : X ⧸ B.flip.ker, q • z = 0 := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [← QuotientAddGroup.mk_nsmul, hX, QuotientAddGroup.mk_zero]
  have hY' : ∀ z : Y ⧸ B.ker, q • z = 0 := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_ker]
    refine AddMonoidHom.ext fun x => ?_
    rw [map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul, hX, map_zero]
    rfl
  have h1 : ∀ z : Y ⧸ B.ker, B₃ z = 0 → z = 0 := by
    intro z hz
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_ker]
    refine AddMonoidHom.ext fun x => ?_
    rw [← hB₃, hz]
    rfl
  have h2 : ∀ w : X ⧸ B.flip.ker, (∀ z, B₃ z w = 0) → w = 0 := by
    intro w hw
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_ker]
    refine AddMonoidHom.ext fun y => ?_
    rw [AddMonoidHom.flip_apply, ← hB₃, hw]
    rfl
  obtain ⟨z, hz⟩ := exists_eq_of_nondegenerate q hX' hY' B₃ h1 h2 φ₁
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨y, AddMonoidHom.ext fun x => ?_⟩
  rw [← hB₃, hz]
  rfl

section Pairing

variable {S : Type*} [AddCommGroup S] (l : S →+ S →+ Circ)

/-- Stage (viii): `l ξ ξ = 0` makes `l` skew-symmetric. -/
theorem skew (hskew : ∀ ξ, l ξ ξ = 0) (ξ η : S) : l ξ η = -l η ξ := by
  have h := hskew (ξ + η)
  simp only [map_add, AddMonoidHom.add_apply, hskew, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

/-- Infinitely divisible elements pair to zero in the first slot (needs `S` torsion). -/
theorem l_eq_zero_of_infDivisible_left (htors : ∀ x : S, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (d : S) (hd : ∀ n : ℕ, 0 < n → ∃ d' : S, d = n • d') (y : S) : l d y = 0 := by
  obtain ⟨N, hN, hNy⟩ := htors y
  obtain ⟨d', rfl⟩ := hd N hN
  rw [map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul, hNy, map_zero]

/-- Infinitely divisible elements pair to zero in the second slot (needs `S` torsion). -/
theorem l_eq_zero_of_infDivisible_right (htors : ∀ x : S, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (d : S) (hd : ∀ n : ℕ, 0 < n → ∃ d' : S, d = n • d') (y : S) : l y d = 0 := by
  obtain ⟨N, hN, hNy⟩ := htors y
  obtain ⟨d', rfl⟩ := hd N hN
  rw [map_nsmul, ← AddMonoidHom.nsmul_apply, ← map_nsmul, hNy, map_zero]
  rfl

/-- The criterion of Theorem 1.1 for one modulus `m`, with `η` in the second slot. -/
def Crit (m : ℕ) : Prop :=
  ∀ η : S, (∀ ξ : S, m • ξ = 0 → l ξ η = 0) → ∃ H : S, η = m • H

theorem crit_one : Crit l 1 := fun η _ => ⟨η, (one_smul ℕ η).symm⟩

/-- The induction step from `q ^ a` to `q ^ (a + 1)`. -/
theorem crit_pow_succ (hskew : ∀ ξ, l ξ ξ = 0) (q : ℕ) [Fact q.Prime]
    (hfin : Finite (S ⧸ (nsmulAddMonoidHom (α := S) q).range))
    (hL : ∀ ξ : S, (∀ η : S, q • η = 0 → l ξ η = 0) → ∃ ζ : S, ξ = q • ζ)
    (a : ℕ) (ha : Crit l (q ^ a)) : Crit l (q ^ (a + 1)) := by
  intro η hη
  have hη0 : ∀ ξ : S, q ^ a • ξ = 0 → l ξ η = 0 := fun ξ hξ =>
    hη ξ (by rw [pow_succ', mul_smul, hξ, nsmul_zero])
  obtain ⟨ζ, rfl⟩ := ha η hη0
  have hζ : ∀ x s : S, q • x = 0 → x = q ^ a • s → l x ζ = 0 := by
    intro x s hx hxs
    have h1 : q ^ (a + 1) • s = 0 := by rw [pow_succ, mul_comm, mul_smul, ← hxs, hx]
    have h2 := hη s h1
    rw [hxs, map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul (l s)]
    exact h2
  let Sq : AddSubgroup S := (nsmulAddMonoidHom (α := S) q).ker
  let Sa : AddSubgroup S := (nsmulAddMonoidHom (α := S) (q ^ a)).ker
  have memSq : ∀ x : S, x ∈ Sq ↔ q • x = 0 := fun x => Iff.rfl
  have memSa : ∀ x : S, x ∈ Sa ↔ q ^ a • x = 0 := fun x => Iff.rfl
  let B : Sa →+ Sq →+ Circ :=
    AddMonoidHom.mk' (fun y => (l.flip y).comp Sq.subtype) (fun y y' => by
      ext x
      simp)
  have hB : ∀ (y : Sa) (x : Sq), B y x = l x y := fun y x => rfl
  let f : Sa →+ S ⧸ (nsmulAddMonoidHom (α := S) q).range :=
    (QuotientAddGroup.mk' _).comp Sa.subtype
  let φ : Sq →+ Circ := -((l.flip ζ).comp Sq.subtype)
  have hφ : ∀ x : Sq, φ x = -l x ζ := fun x => rfl
  have hX : ∀ x : Sq, q • x = 0 := fun x => Subtype.ext ((memSq x).1 x.2)
  have hf : ∀ y : Sa, f y = 0 → B y = 0 := by
    intro y hy
    have hy' : (y : S) ∈ (nsmulAddMonoidHom (α := S) q).range :=
      (QuotientAddGroup.eq_zero_iff _).1 hy
    obtain ⟨s, hs⟩ := hy'
    refine AddMonoidHom.ext fun x => ?_
    rw [hB, ← hs, nsmulAddMonoidHom_apply, map_nsmul, ← AddMonoidHom.nsmul_apply,
      ← map_nsmul, (memSq x).1 x.2, map_zero]
    rfl
  have hφ0 : ∀ x : Sq, (∀ y : Sa, B y x = 0) → φ x = 0 := by
    intro x hx
    obtain ⟨s, hs⟩ := ha (x : S) fun ξ hξ => by
      rw [skew l hskew, ← hB ⟨ξ, (memSa ξ).2 hξ⟩ x, hx, neg_zero]
    rw [hφ, hζ x s ((memSq x).1 x.2) hs, neg_zero]
  have := hfin
  obtain ⟨y, hy⟩ := exists_eq_of_finite_quotient q hX B f hf φ hφ0
  have hζ' : ∀ η' : S, q • η' = 0 → l (ζ + y) η' = 0 := by
    intro η' h'
    have h3 := DFunLike.congr_fun hy ⟨η', (memSq η').2 h'⟩
    rw [hB, hφ] at h3
    rw [skew l hskew, map_add, h3, add_neg_cancel, neg_zero]
  obtain ⟨w, hw⟩ := hL (ζ + y) hζ'
  refine ⟨w, ?_⟩
  have hya : q ^ a • (y : S) = 0 := (memSa y).1 y.2
  calc q ^ a • ζ = q ^ a • (ζ + y) := by rw [smul_add, hya, add_zero]
    _ = q ^ a • q • w := by rw [hw]
    _ = q ^ (a + 1) • w := by rw [pow_succ, mul_smul]

/-- The criterion for every power of a prime `q`. -/
theorem crit_prime_pow (hskew : ∀ ξ, l ξ ξ = 0) (q : ℕ) [Fact q.Prime]
    (hfin : Finite (S ⧸ (nsmulAddMonoidHom (α := S) q).range))
    (hL : ∀ ξ : S, (∀ η : S, q • η = 0 → l ξ η = 0) → ∃ ζ : S, ξ = q • ζ) :
    ∀ a : ℕ, Crit l (q ^ a)
  | 0 => by rw [pow_zero]; exact crit_one l
  | a + 1 => crit_pow_succ l hskew q hfin hL a (crit_prime_pow hskew q hfin hL a)

/-- Bezout: the criterion for coprime `a` and `b` gives it for `a * b`. -/
theorem crit_mul {a b : ℕ} (hab : a.Coprime b) (ha : Crit l a) (hb : Crit l b) :
    Crit l (a * b) := by
  intro η hη
  obtain ⟨x, hx⟩ := ha η fun ξ hξ => hη ξ (by rw [mul_comm, mul_smul, hξ, nsmul_zero])
  obtain ⟨y, hy⟩ := hb η fun ξ hξ => hη ξ (by rw [mul_smul, hξ, nsmul_zero])
  have hg := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at hg
  have e1 : ((a : ℤ) * Nat.gcdA a b) • η = (a * b) • (Nat.gcdA a b • y) := by
    rw [hy, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have e2 : ((b : ℤ) * Nat.gcdB a b) • η = (a * b) • (Nat.gcdB a b • x) := by
    rw [hx, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  refine ⟨Nat.gcdA a b • y + Nat.gcdB a b • x, ?_⟩
  calc η = (1 : ℤ) • η := (one_smul ℤ η).symm
    _ = ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) • η := by rw [← hg]
    _ = (a * b) • (Nat.gcdA a b • y + Nat.gcdB a b • x) := by
      rw [add_smul, e1, e2, smul_add]

/-- The passage from Lemma 4.1 to the criterion of Theorem 1.1, without the torsion
hypothesis. -/
theorem criterion_of_lemma41 (hskew : ∀ ξ, l ξ ξ = 0)
    (hfin : ∀ q : ℕ, q.Prime → Finite (S ⧸ (nsmulAddMonoidHom (α := S) q).range))
    (hL41 : ∀ q : ℕ, q.Prime → ∀ ξ : S, (∀ η : S, q • η = 0 → l ξ η = 0) →
      ∃ ζ : S, ξ = q • ζ) :
    ∀ m : ℕ, 0 < m → ∀ η : S, (∀ ξ : S, m • ξ = 0 → l ξ η = 0) → ∃ H : S, η = m • H := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp _ =>
    intro _
    have : Fact p.Prime := ⟨hp⟩
    exact crit_prime_pow l hskew p (hfin p hp) (hL41 p hp) n
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; exact crit_one l
  | coprime a b ha hb hab iha ihb =>
    intro _
    exact crit_mul l hab (iha (by omega)) (ihb (by omega))

end Pairing

/-- Cassels IV, pp. 104–105: the divisibility direction of Lemma 4.1 for each prime,
alternation, and finiteness of `Ш/qШ` imply the criterion clause of Theorem 1.1 for
all `m > 0`. Torsion is retained to reflect the setting of `Ш`, but the proof does
not use it. The value group is definitionally the project's `QZ`. -/
theorem cassels_thm11_criterion {S : Type*} [AddCommGroup S]
    (l : S →+ S →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))
    (hskew : ∀ ξ, l ξ ξ = 0)
    (htors : ∀ x : S, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (hfin : ∀ q : ℕ, q.Prime → Finite (S ⧸ (nsmulAddMonoidHom (α := S) q).range))
    (hL41 : ∀ q : ℕ, q.Prime → ∀ ξ : S, (∀ η : S, q • η = 0 → l ξ η = 0) →
      ∃ ζ : S, ξ = q • ζ) :
    ∀ m : ℕ, 0 < m → ∀ η : S, (∀ ξ : S, m • ξ = 0 → l ξ η = 0) → ∃ H : S, η = m • H := by
  have _hT := htors
  exact criterion_of_lemma41 l hskew hfin hL41

/-! ## Non-vacuity -/

/-- The symplectic pairing on `ZMod 2 × ZMod 2`, with values in `ℚ/ℤ`. -/
def symplecticExample : (ZMod 2 × ZMod 2) →+ (ZMod 2 × ZMod 2) →+ Circ :=
  AddMonoidHom.mk' (fun x => (zmodEmb 2).comp
      (AddMonoidHom.mk' (fun y => x.1 * y.2 + x.2 * y.1) (fun y y' => by
        simp only [Prod.fst_add, Prod.snd_add]
        ring)))
    (fun x x' => by
      ext y
      simp only [AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply, comp_apply,
        AddMonoidHom.add_apply, ← map_add, Prod.fst_add, Prod.snd_add]
      congr 1
      ring)

theorem symplecticExample_apply (x y : ZMod 2 × ZMod 2) :
    symplecticExample x y = zmodEmb 2 (x.1 * y.2 + x.2 * y.1) := rfl

/-- The hypotheses are satisfiable by a nontrivial group: `ZMod 2 × ZMod 2` with the
symplectic pairing. -/
example : ∀ m : ℕ, 0 < m → ∀ η : ZMod 2 × ZMod 2,
    (∀ ξ : ZMod 2 × ZMod 2, m • ξ = 0 → symplecticExample ξ η = 0) →
      ∃ H : ZMod 2 × ZMod 2, η = m • H := by
  have h2 : ∀ z : ZMod 2 × ZMod 2, 2 • z = 0 := by decide
  refine cassels_thm11_criterion symplecticExample ?_ ?_ ?_ ?_
  · intro x
    rw [symplecticExample_apply]
    have hx : x.1 * x.2 + x.2 * x.1 = 0 := by
      revert x
      decide
    rw [hx, map_zero]
  · intro x
    exact ⟨2, two_pos, h2 x⟩
  · intro q _
    infer_instance
  · intro q hq ξ hξ
    rcases hq.eq_two_or_odd' with rfl | hodd
    · refine ⟨0, ?_⟩
      have e1 := hξ (0, 1) (h2 _)
      have e2 := hξ (1, 0) (h2 _)
      rw [symplecticExample_apply, ← map_zero (zmodEmb 2)] at e1 e2
      have f1 := zmodEmb_injective 2 e1
      have f2 := zmodEmb_injective 2 e2
      simp only [mul_one, mul_zero, add_zero, zero_add] at f1 f2
      rw [nsmul_zero]
      exact Prod.ext f1 f2
    · obtain ⟨k, rfl⟩ := hodd
      refine ⟨ξ, ?_⟩
      rw [add_smul, one_smul, mul_comm, mul_smul, h2, nsmul_zero, zero_add]

end ZInQ.CasselsIV.Readily
