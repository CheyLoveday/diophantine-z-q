import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-! # Explicit cochains in degrees three and four, and cup products

This file extends the explicit low-degree complex of continuous inhomogeneous cochains
(`TauCeti.ContCohomology.C1`, `C2`, `d0`, `d1`, `d2`, `Z1`, `Z2`, `B1`, `B2`) by

* the continuous `3`- and `4`-cochains `C3`, `C4`, the differential
  `(d³ f) (g, h, j, k) = g • f (h, j, k) - f (g * h, j, k) + f (g, h * j, k) - f (g, h, j * k)
  + f (g, h, j)`, the cocycles `Z3 = C3 ⊓ ker d³` and the coboundaries `B3 = d²(C2)`, with
  `d³ ∘ d² = 0`, `B3 ≤ Z3` and the continuity of `d²` and `d³`;
* cup products of explicit cochains with respect to an equivariant biadditive pairing
  `β : A →+ B →+ C`, their Leibniz rules, and their compatibility with coefficient maps and with
  pullback along a group homomorphism.

The identity `d² ∘ d¹ = 0` is `TauCeti.ContCohomology.d2_comp_d1` and is not repeated here.

## Convention

We follow Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., p. 36. With
homogeneous cochains,
"(a ∪ b)(σ₀, …, σ_{p+q}) = a(σ₀, …, σ_p) ⊗ b(σ_p, …, σ_{p+q})"
and
"(1.4.1) Proposition. ∂(a ∪ b) = (∂a) ∪ b + (−1)^p(a ∪ ∂b)."

The complex used here is the inhomogeneous one. The dictionary between the two (ours, and the
standard one) sends an inhomogeneous cochain `x` to the homogeneous cochain `x̃` with
`x̃ (1, g₁, g₁g₂, …, g₁⋯gₙ) = x (g₁, …, gₙ)`, extended by equivariance. Transporting the formula
above along it gives, for `a : Gᵖ → A`, `b : G^q → B` and the pairing `β` in place of `⊗`,

```text
(a ∪ b) (g₁, …, g_{p+q}) = β (a (g₁, …, g_p)) ((g₁ ⋯ g_p) • b (g_{p+1}, …, g_{p+q})),
```

with `(a ∪ b) (g…) = β a (b (g…))` for `p = 0` and `(a ∪ b) (g…) = β (a (g…)) ((g₁ ⋯ g_p) • b)`
for `q = 0`. The sign rule is the one quoted: `∂(a ∪ b) = (∂a) ∪ b + (−1)^p (a ∪ ∂b)`.

## Degrees covered

The cup products are bundled biadditive maps `cupPQ β`, of the shapes

* `(0,1) → 1`, `(0,2) → 2`, `(0,3) → 3`;
* `(1,0) → 1`, `(1,1) → 2`, `(1,2) → 3`, `(1,3) → 4`;
* `(2,0) → 2`, `(2,1) → 3`, `(2,2) → 4`.

The Leibniz rules are proved for the shapes `(0,0)`, `(0,1)`, `(0,2)`, `(1,0)`, `(1,1)` and
`(1,2)`; the remaining shapes occur only as the targets of these rules. Consequently the shapes
`(0,1)`, `(0,2)`, `(1,1)` and `(1,2)` send pairs of continuous cocycles (an invariant in degree
`0`) to continuous cocycles, and a pair consisting of a cocycle and a coboundary to a
coboundary of a *continuous* cochain.

## Hypotheses

The pairing is assumed equivariant, `β (g • a) (g • b) = g • β a b`, for the Leibniz rules, and
jointly continuous, `Continuous fun p : A × B => β p.1 p.2`, for the continuity statements; the
latter is automatic for discrete `A` and `B` (`continuous_pairing_of_discrete`).
-/

namespace ZInQ.Contrib.GaloisPT.Cup

open TauCeti.ContCohomology

universe u v

section Cochains

variable (G : Type u) [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]

/-- The continuous `3`-cochains: the continuous elements of `G × G × G → M`. -/
def C3 : AddSubgroup (G × G × G → M) := C1 (G × G × G) M

/-- The continuous `4`-cochains: the continuous elements of `G × G × G × G → M`. -/
def C4 : AddSubgroup (G × G × G × G → M) := C1 (G × G × G × G) M

variable {G M}

/-- Membership in `C³` is continuity. -/
@[simp]
theorem mem_C3_iff {f : G × G × G → M} : f ∈ C3 G M ↔ Continuous f := mem_C1_iff

/-- Membership in `C⁴` is continuity. -/
@[simp]
theorem mem_C4_iff {f : G × G × G × G → M} : f ∈ C4 G M ↔ Continuous f := mem_C1_iff

end Cochains

section Differential

variable (G : Type u) [Mul G] (M : Type v) [AddCommGroup M] [DistribSMul G M]

/-- The degree-`3` differential
`(d³ f) (g, h, j, k) = g • f (h, j, k) - f (g * h, j, k) + f (g, h * j, k) - f (g, h, j * k)
+ f (g, h, j)`, continuing the pattern of `TauCeti.ContCohomology.d1` and `d2`. -/
def d3 : (G × G × G → M) →+ (G × G × G × G → M) where
  toFun f := fun q => q.1 • f (q.2.1, q.2.2.1, q.2.2.2) - f (q.1 * q.2.1, q.2.2.1, q.2.2.2)
    + f (q.1, q.2.1 * q.2.2.1, q.2.2.2) - f (q.1, q.2.1, q.2.2.1 * q.2.2.2)
    + f (q.1, q.2.1, q.2.2.1)
  map_zero' := by ext q; simp
  map_add' f f' := by ext q; simp only [Pi.add_apply, smul_add]; abel

variable {G M}

/-- The defining formula for `d³`. -/
@[simp]
theorem d3_apply (f : G × G × G → M) (g h j k : G) :
    d3 G M f (g, h, j, k) =
      g • f (h, j, k) - f (g * h, j, k) + f (g, h * j, k) - f (g, h, j * k) + f (g, h, j) :=
  rfl

/-- `d²` as an explicit function of its argument. -/
theorem d2_eq (f : G × G → M) :
    d2 G M f = fun q => q.1 • f (q.2.1, q.2.2) - f (q.1 * q.2.1, q.2.2) + f (q.1, q.2.1 * q.2.2)
      - f (q.1, q.2.1) :=
  funext fun ⟨g, h, j⟩ => d2_apply f g h j

end Differential

section Complex

variable (G : Type u) [Semigroup G] (M : Type v) [AddCommGroup M] [DistribSMul G M]
  [IsScalarTower G G M]

/-- `d³ ∘ d² = 0`. -/
theorem d3_comp_d2 : (d3 G M).comp (d2 G M) = 0 := by
  refine AddMonoidHom.ext fun f => funext fun q => ?_
  obtain ⟨g, h, j, k⟩ := q
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, d3_apply, d2_apply,
    AddMonoidHom.zero_apply, Pi.zero_apply, smul_sub, smul_add, ← smul_assoc, smul_eq_mul,
    mul_assoc]
  abel

variable {G M}

/-- `d³ ∘ d² = 0`, evaluated at a `2`-cochain. -/
@[simp]
theorem d3_comp_d2_apply (f : G × G → M) : d3 G M (d2 G M f) = 0 :=
  DFunLike.congr_fun (d3_comp_d2 G M) f

end Complex

section Cocycles

variable (G : Type u) [Mul G] [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribSMul G M]

/-- The continuous `3`-cocycles `Z³ = C³ ⊓ ker d³`. -/
def Z3 : AddSubgroup (G × G × G → M) := C3 G M ⊓ (d3 G M).ker

/-- The `3`-coboundaries `B³ = d²(C²)`, the image of the continuous `2`-cochains. -/
def B3 : AddSubgroup (G × G × G → M) := AddSubgroup.map (d2 G M) (C2 G M)

variable {G M}

/-- A cochain is a continuous `3`-cocycle exactly when it is continuous and killed by `d³`. -/
@[simp]
theorem mem_Z3_iff {f : G × G × G → M} : f ∈ Z3 G M ↔ Continuous f ∧ d3 G M f = 0 :=
  AddSubgroup.mem_inf.trans (and_congr mem_C3_iff AddMonoidHom.mem_ker)

/-- Membership in `B³` exhibits a continuous primitive. -/
@[simp]
theorem mem_B3_iff {f : G × G × G → M} :
    f ∈ B3 G M ↔ ∃ c : G × G → M, Continuous c ∧ d2 G M c = f := by
  simp only [B3, AddSubgroup.mem_map, mem_C2_iff]

variable (G M)

/-- Continuous `3`-cocycles are continuous `3`-cochains. -/
theorem Z3_le_C3 : Z3 G M ≤ C3 G M := inf_le_left

end Cocycles

section Continuity

variable {G : Type u} [Mul G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribSMul G M] [ContinuousSMul G M]

/-- `d²` preserves continuity. -/
theorem continuous_d2_apply {f : G × G → M} (hf : Continuous f) : Continuous (d2 G M f) := by
  rw [d2_eq]
  fun_prop

/-- `d³` preserves continuity. -/
theorem continuous_d3_apply {f : G × G × G → M} (hf : Continuous f) : Continuous (d3 G M f) := by
  change Continuous fun q : G × G × G × G =>
    q.1 • f (q.2.1, q.2.2.1, q.2.2.2) - f (q.1 * q.2.1, q.2.2.1, q.2.2.2)
      + f (q.1, q.2.1 * q.2.2.1, q.2.2.2) - f (q.1, q.2.1, q.2.2.1 * q.2.2.2)
      + f (q.1, q.2.1, q.2.2.1)
  fun_prop

/-- `d²` maps continuous `2`-cochains to continuous `3`-cochains. -/
theorem d2_mem_C3 {f : G × G → M} (hf : f ∈ C2 G M) : d2 G M f ∈ C3 G M :=
  mem_C3_iff.2 (continuous_d2_apply (mem_C2_iff.1 hf))

/-- `d³` maps continuous `3`-cochains to continuous `4`-cochains. -/
theorem d3_mem_C4 {f : G × G × G → M} (hf : f ∈ C3 G M) : d3 G M f ∈ C4 G M :=
  mem_C4_iff.2 (continuous_d3_apply (mem_C3_iff.1 hf))

end Continuity

section CoboundaryCocycle

variable (G : Type u) [Semigroup G] [TopologicalSpace G] [ContinuousMul G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribSMul G M] [IsScalarTower G G M] [ContinuousSMul G M]

/-- `d ∘ d = 0` in the form a degree-`3` quotient needs: `B³ ≤ Z³`. -/
theorem B3_le_Z3 : B3 G M ≤ Z3 G M := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := mem_B3_iff.1 hf
  exact mem_Z3_iff.2 ⟨continuous_d2_apply hc, d3_comp_d2_apply c⟩

end CoboundaryCocycle

section CupZero

/-! Cup products with a degree-`0` element on the left: `(a ∪ b) (g…) = β a (b (g…))`. -/

variable {G : Type u} {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (β : A →+ B →+ C)

/-- The cup product of shape `(0,1)`: `(a ∪ b) g = β a (b g)`. -/
def cup01 : A →+ (G → B) →+ (G → C) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b g => β a (b g))
    fun b b' => funext fun g => by simp)
    fun a a' => AddMonoidHom.ext fun b => funext fun g => by simp

/-- The cup product of shape `(0,2)`: `(a ∪ b) q = β a (b q)`. -/
def cup02 : A →+ (G × G → B) →+ (G × G → C) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b q => β a (b q))
    fun b b' => funext fun q => by simp)
    fun a a' => AddMonoidHom.ext fun b => funext fun q => by simp

/-- The cup product of shape `(0,3)`: `(a ∪ b) q = β a (b q)`. -/
def cup03 : A →+ (G × G × G → B) →+ (G × G × G → C) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b q => β a (b q))
    fun b b' => funext fun q => by simp)
    fun a a' => AddMonoidHom.ext fun b => funext fun q => by simp

@[simp]
theorem cup01_apply (a : A) (b : G → B) (g : G) : cup01 β a b g = β a (b g) := rfl

@[simp]
theorem cup02_apply (a : A) (b : G × G → B) (q : G × G) : cup02 β a b q = β a (b q) := rfl

@[simp]
theorem cup03_apply (a : A) (b : G × G × G → B) (q : G × G × G) :
    cup03 β a b q = β a (b q) := rfl

end CupZero

section CupPositive

/-! Cup products with a left factor of positive degree `p`: the right factor is translated by the
product of the first `p` arguments. -/

variable {G : Type u} [Monoid G] {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [DistribMulAction G B] (β : A →+ B →+ C)

/-- The cup product of shape `(1,0)`: `(a ∪ b) g = β (a g) (g • b)`. -/
def cup10 : (G → A) →+ B →+ (G → C) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b g => β (a g) (g • b))
    fun b b' => funext fun g => by simp)
    fun a a' => AddMonoidHom.ext fun b => funext fun g => by simp

/-- The cup product of shape `(1,1)`: `(a ∪ b) (g, h) = β (a g) (g • b h)`. -/
def cup11 : (G → A) →+ (G → B) →+ (G × G → C) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b q => β (a q.1) (q.1 • b q.2))
    fun b b' => funext fun q => by simp)
    fun a a' => AddMonoidHom.ext fun b => funext fun q => by simp

/-- The cup product of shape `(1,2)`: `(a ∪ b) (g, h, k) = β (a g) (g • b (h, k))`. -/
def cup12 : (G → A) →+ (G × G → B) →+ (G × G × G → C) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b q => β (a q.1) (q.1 • b q.2))
    fun b b' => funext fun q => by simp)
    fun a a' => AddMonoidHom.ext fun b => funext fun q => by simp

/-- The cup product of shape `(1,3)`: `(a ∪ b) (g, h, j, k) = β (a g) (g • b (h, j, k))`. -/
def cup13 : (G → A) →+ (G × G × G → B) →+ (G × G × G × G → C) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b q => β (a q.1) (q.1 • b q.2))
    fun b b' => funext fun q => by simp)
    fun a a' => AddMonoidHom.ext fun b => funext fun q => by simp

/-- The cup product of shape `(2,0)`: `(a ∪ b) (g, h) = β (a (g, h)) ((g * h) • b)`. -/
def cup20 : (G × G → A) →+ B →+ (G × G → C) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b q => β (a q) ((q.1 * q.2) • b))
    fun b b' => funext fun q => by simp)
    fun a a' => AddMonoidHom.ext fun b => funext fun q => by simp

/-- The cup product of shape `(2,1)`: `(a ∪ b) (g, h, k) = β (a (g, h)) ((g * h) • b k)`. -/
def cup21 : (G × G → A) →+ (G → B) →+ (G × G × G → C) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
    (fun b q => β (a (q.1, q.2.1)) ((q.1 * q.2.1) • b q.2.2))
    fun b b' => funext fun q => by simp)
    fun a a' => AddMonoidHom.ext fun b => funext fun q => by simp

/-- The cup product of shape `(2,2)`:
`(a ∪ b) (g, h, j, k) = β (a (g, h)) ((g * h) • b (j, k))`. -/
def cup22 : (G × G → A) →+ (G × G → B) →+ (G × G × G × G → C) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
    (fun b q => β (a (q.1, q.2.1)) ((q.1 * q.2.1) • b q.2.2))
    fun b b' => funext fun q => by simp)
    fun a a' => AddMonoidHom.ext fun b => funext fun q => by simp

@[simp]
theorem cup10_apply (a : G → A) (b : B) (g : G) : cup10 β a b g = β (a g) (g • b) := rfl

@[simp]
theorem cup11_apply (a : G → A) (b : G → B) (g h : G) :
    cup11 β a b (g, h) = β (a g) (g • b h) := rfl

@[simp]
theorem cup12_apply (a : G → A) (b : G × G → B) (g h k : G) :
    cup12 β a b (g, h, k) = β (a g) (g • b (h, k)) := rfl

@[simp]
theorem cup13_apply (a : G → A) (b : G × G × G → B) (g h j k : G) :
    cup13 β a b (g, h, j, k) = β (a g) (g • b (h, j, k)) := rfl

@[simp]
theorem cup20_apply (a : G × G → A) (b : B) (g h : G) :
    cup20 β a b (g, h) = β (a (g, h)) ((g * h) • b) := rfl

@[simp]
theorem cup21_apply (a : G × G → A) (b : G → B) (g h k : G) :
    cup21 β a b (g, h, k) = β (a (g, h)) ((g * h) • b k) := rfl

@[simp]
theorem cup22_apply (a : G × G → A) (b : G × G → B) (g h j k : G) :
    cup22 β a b (g, h, j, k) = β (a (g, h)) ((g * h) • b (j, k)) := rfl

end CupPositive

section Leibniz

/-! The Leibniz rules `∂(a ∪ b) = (∂a) ∪ b + (−1)^p (a ∪ ∂b)` for an equivariant pairing. -/

variable {G : Type u} [Monoid G] {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [DistribMulAction G A] [DistribMulAction G B] [DistribMulAction G C]
  (β : A →+ B →+ C)

/-- **Leibniz rule, shape `(0,0)`**: `d⁰ (β a b) = (d⁰ a) ∪ b + a ∪ d⁰ b`. -/
theorem d0_pairing (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (a : A) (b : B) :
    d0 G C (β a b) = cup10 β (d0 G A a) b + cup01 β a (d0 G B b) := by
  funext g
  simp only [d0_apply, cup10_apply, cup01_apply, Pi.add_apply, map_sub, AddMonoidHom.sub_apply,
    hβ]
  abel

/-- **Leibniz rule, shape `(0,1)`**: `d¹ (a ∪ b) = (d⁰ a) ∪ b + a ∪ d¹ b`. -/
theorem d1_cup01 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (a : A) (b : G → B) :
    d1 G C (cup01 β a b) = cup11 β (d0 G A a) b + cup02 β a (d1 G B b) := by
  funext ⟨g, h⟩
  simp only [d1_apply, d0_apply, cup01_apply, cup11_apply, cup02_apply, Pi.add_apply, map_add,
    map_sub, AddMonoidHom.sub_apply, hβ]
  abel

/-- **Leibniz rule, shape `(0,2)`**: `d² (a ∪ b) = (d⁰ a) ∪ b + a ∪ d² b`. -/
theorem d2_cup02 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (a : A) (b : G × G → B) :
    d2 G C (cup02 β a b) = cup12 β (d0 G A a) b + cup03 β a (d2 G B b) := by
  funext ⟨g, h, k⟩
  simp only [d2_apply, d0_apply, cup02_apply, cup12_apply, cup03_apply, Pi.add_apply, map_add,
    map_sub, AddMonoidHom.sub_apply, hβ]
  abel

/-- **Leibniz rule, shape `(1,0)`**: `d¹ (a ∪ b) = (d¹ a) ∪ b - a ∪ d⁰ b`. -/
theorem d1_cup10 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (a : G → A) (b : B) :
    d1 G C (cup10 β a b) = cup20 β (d1 G A a) b - cup11 β a (d0 G B b) := by
  funext ⟨g, h⟩
  simp only [d1_apply, d0_apply, cup10_apply, cup20_apply, cup11_apply, Pi.sub_apply, map_add,
    map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, smul_sub, mul_smul, hβ]
  abel

/-- **Leibniz rule, shape `(1,1)`**: `d² (a ∪ b) = (d¹ a) ∪ b - a ∪ d¹ b`. -/
theorem d2_cup11 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (a : G → A) (b : G → B) :
    d2 G C (cup11 β a b) = cup21 β (d1 G A a) b - cup12 β a (d1 G B b) := by
  funext ⟨g, h, k⟩
  simp only [d2_apply, d1_apply, cup11_apply, cup21_apply, cup12_apply, Pi.sub_apply, map_add,
    map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, smul_add, smul_sub, mul_smul, hβ]
  abel

/-- **Leibniz rule, shape `(1,2)`**: `d³ (a ∪ b) = (d¹ a) ∪ b - a ∪ d² b`. -/
theorem d3_cup12 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (a : G → A) (b : G × G → B) :
    d3 G C (cup12 β a b) = cup22 β (d1 G A a) b - cup13 β a (d2 G B b) := by
  funext ⟨g, h, j, k⟩
  simp only [d3_apply, d2_apply, d1_apply, cup12_apply, cup22_apply, cup13_apply, Pi.sub_apply,
    map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, smul_add, smul_sub,
    mul_smul, hβ]
  abel

/-- An invariant has vanishing `d⁰`. -/
theorem d0_eq_zero_of_mem_H0 {a : A} (ha : a ∈ H0 G A) : d0 G A a = 0 :=
  funext fun g => by
    rw [d0_apply, (FixedPoints.mem_addSubgroup G A a).1 ha g, sub_self]
    rfl

/-- For an invariant `a`, the `(0,1)` Leibniz rule reads `d¹ (a ∪ b) = a ∪ d¹ b`. -/
theorem d1_cup01_of_mem_H0 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    {a : A} (ha : a ∈ H0 G A) (b : G → B) : d1 G C (cup01 β a b) = cup02 β a (d1 G B b) := by
  rw [d1_cup01 β hβ, d0_eq_zero_of_mem_H0 ha, map_zero, AddMonoidHom.zero_apply, zero_add]

/-- For an invariant `a`, the `(0,2)` Leibniz rule reads `d² (a ∪ b) = a ∪ d² b`. -/
theorem d2_cup02_of_mem_H0 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    {a : A} (ha : a ∈ H0 G A) (b : G × G → B) :
    d2 G C (cup02 β a b) = cup03 β a (d2 G B b) := by
  rw [d2_cup02 β hβ, d0_eq_zero_of_mem_H0 ha, map_zero, AddMonoidHom.zero_apply, zero_add]

end Leibniz

section ContinuityCup

variable {G : Type u} {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] {β : A →+ B →+ C}

/-- A continuous pairing composed with a pair of continuous maps is continuous. -/
theorem continuous_pairing_comp {X : Type*} [TopologicalSpace X]
    (hβc : Continuous fun p : A × B => β p.1 p.2) {u : X → A} {w : X → B}
    (hu : Continuous u) (hw : Continuous w) : Continuous fun x => β (u x) (w x) :=
  hβc.comp (hu.prodMk hw)

/-- Over discrete coefficient groups every pairing is continuous. -/
theorem continuous_pairing_of_discrete [DiscreteTopology A]
    [DiscreteTopology B] (β : A →+ B →+ C) : Continuous fun p : A × B => β p.1 p.2 :=
  continuous_of_discreteTopology

variable [TopologicalSpace G]

/-- The `(0,1)` cup product preserves continuity. -/
theorem continuous_cup01 (hβc : Continuous fun p : A × B => β p.1 p.2) (a : A) {b : G → B}
    (hb : Continuous b) : Continuous (cup01 β a b) :=
  continuous_pairing_comp hβc continuous_const hb

/-- The `(0,2)` cup product preserves continuity. -/
theorem continuous_cup02 (hβc : Continuous fun p : A × B => β p.1 p.2) (a : A)
    {b : G × G → B} (hb : Continuous b) : Continuous (cup02 β a b) :=
  continuous_pairing_comp hβc continuous_const hb

variable [Monoid G] [DistribMulAction G B] [ContinuousSMul G B]

/-- The `(1,0)` cup product preserves continuity. -/
theorem continuous_cup10 (hβc : Continuous fun p : A × B => β p.1 p.2) {a : G → A}
    (ha : Continuous a) (b : B) : Continuous (cup10 β a b) :=
  continuous_pairing_comp hβc ha (continuous_id.smul continuous_const)

/-- The `(1,1)` cup product preserves continuity. -/
theorem continuous_cup11 (hβc : Continuous fun p : A × B => β p.1 p.2) {a : G → A}
    {b : G → B} (ha : Continuous a) (hb : Continuous b) : Continuous (cup11 β a b) :=
  continuous_pairing_comp hβc (ha.comp continuous_fst)
    (continuous_fst.smul (hb.comp continuous_snd))

/-- The `(1,2)` cup product preserves continuity. -/
theorem continuous_cup12 (hβc : Continuous fun p : A × B => β p.1 p.2) {a : G → A}
    {b : G × G → B} (ha : Continuous a) (hb : Continuous b) : Continuous (cup12 β a b) :=
  continuous_pairing_comp hβc (ha.comp continuous_fst)
    (continuous_fst.smul (hb.comp continuous_snd))

/-- The `(2,1)` cup product preserves continuity. -/
theorem continuous_cup21 [ContinuousMul G] (hβc : Continuous fun p : A × B => β p.1 p.2)
    {a : G × G → A} {b : G → B} (ha : Continuous a) (hb : Continuous b) :
    Continuous (cup21 β a b) :=
  continuous_pairing_comp hβc (ha.comp (continuous_fst.prodMk continuous_snd.fst))
    ((continuous_fst.mul continuous_snd.fst).smul (hb.comp continuous_snd.snd))

end ContinuityCup

section CupCocycles

/-! The cup product of cocycles is a cocycle, and the cup product of a cocycle with a coboundary
is the coboundary of a continuous cochain. -/

variable {G : Type u} [Monoid G] [TopologicalSpace G] {A B C : Type*} [AddCommGroup A]
  [AddCommGroup B] [AddCommGroup C] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
  [IsTopologicalAddGroup C] [DistribMulAction G A] [DistribMulAction G B] [DistribMulAction G C]
  [ContinuousSMul G B] (β : A →+ B →+ C)

omit [IsTopologicalAddGroup A] [ContinuousSMul G B] in
/-- `(0,1)`: an invariant cupped with a continuous `1`-cocycle is a continuous `1`-cocycle. -/
theorem cup01_mem_Z1 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun p : A × B => β p.1 p.2) {a : A} {b : G → B} (ha : a ∈ H0 G A)
    (hb : b ∈ Z1 G B) : cup01 β a b ∈ Z1 G C := by
  refine mem_Z1_iff.2 ⟨continuous_cup01 hβc a (mem_Z1_iff.1 hb).1, d1_apply_eq_zero_iff.1 ?_⟩
  rw [d1_cup01 β hβ, d0_eq_zero_of_mem_H0 ha, d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 hb).2]
  simp

omit [TopologicalSpace G] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalAddGroup A] [IsTopologicalAddGroup B] [IsTopologicalAddGroup C]
  [ContinuousSMul G B] in
/-- `(0,1)`: an invariant cupped with a `1`-coboundary is a `1`-coboundary. -/
theorem cup01_mem_B1 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    {a : A} {b : G → B} (ha : a ∈ H0 G A) (hb : b ∈ B1 G B) : cup01 β a b ∈ B1 G C := by
  obtain ⟨m, hm⟩ := mem_B1_iff.1 hb
  have hb' : b = d0 G B m := funext fun g => by rw [d0_apply]; exact (hm g).symm
  have h := d0_pairing β hβ a m
  rw [d0_eq_zero_of_mem_H0 ha, map_zero, AddMonoidHom.zero_apply, zero_add, ← hb'] at h
  rw [← h]
  exact d0_mem_B1 _

omit [IsTopologicalAddGroup A] [ContinuousSMul G B] in
/-- `(0,2)`: an invariant cupped with a continuous `2`-cocycle is a continuous `2`-cocycle. -/
theorem cup02_mem_Z2 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun p : A × B => β p.1 p.2) {a : A} {b : G × G → B} (ha : a ∈ H0 G A)
    (hb : b ∈ Z2 G B) : cup02 β a b ∈ Z2 G C := by
  refine mem_Z2_iff.2 ⟨continuous_cup02 hβc a (mem_Z2_iff.1 hb).1, d2_apply_eq_zero_iff.1 ?_⟩
  rw [d2_cup02 β hβ, d0_eq_zero_of_mem_H0 ha, d2_apply_eq_zero_iff.2 (mem_Z2_iff.1 hb).2]
  simp

omit [IsTopologicalAddGroup A] [ContinuousSMul G B] in
/-- `(0,2)`: an invariant cupped with a `2`-coboundary is a `2`-coboundary. -/
theorem cup02_mem_B2 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun p : A × B => β p.1 p.2) {a : A} {b : G × G → B} (ha : a ∈ H0 G A)
    (hb : b ∈ B2 G B) : cup02 β a b ∈ B2 G C := by
  obtain ⟨c, hc, rfl⟩ := mem_B2_iff.1 hb
  have h := d1_cup01 β hβ a c
  rw [d0_eq_zero_of_mem_H0 ha, map_zero, AddMonoidHom.zero_apply, zero_add] at h
  exact mem_B2_iff.2 ⟨cup01 β a c, continuous_cup01 hβc a hc, h⟩

/-- `(1,1)`: the cup product of two continuous `1`-cocycles is a continuous `2`-cocycle. -/
theorem cup11_mem_Z2 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun p : A × B => β p.1 p.2) {a : G → A} {b : G → B} (ha : a ∈ Z1 G A)
    (hb : b ∈ Z1 G B) : cup11 β a b ∈ Z2 G C := by
  refine mem_Z2_iff.2 ⟨continuous_cup11 hβc (mem_Z1_iff.1 ha).1 (mem_Z1_iff.1 hb).1,
    d2_apply_eq_zero_iff.1 ?_⟩
  rw [d2_cup11 β hβ, d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 ha).2,
    d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 hb).2]
  simp

omit [IsTopologicalAddGroup A] [ContinuousSMul G B] in
/-- `(1,1)`: a `1`-coboundary cupped with a continuous `1`-cocycle is a `2`-coboundary. -/
theorem cup11_mem_B2_of_mem_B1 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun p : A × B => β p.1 p.2) {a : G → A} {b : G → B} (ha : a ∈ B1 G A)
    (hb : b ∈ Z1 G B) : cup11 β a b ∈ B2 G C := by
  obtain ⟨m, hm⟩ := mem_B1_iff.1 ha
  have ha' : a = d0 G A m := funext fun g => by rw [d0_apply]; exact (hm g).symm
  have h := d1_cup01 β hβ m b
  rw [d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 hb).2, map_zero, add_zero, ← ha'] at h
  exact mem_B2_iff.2 ⟨cup01 β m b, continuous_cup01 hβc m (mem_Z1_iff.1 hb).1, h⟩

omit [IsTopologicalAddGroup B] in
/-- `(1,1)`: a continuous `1`-cocycle cupped with a `1`-coboundary is a `2`-coboundary. -/
theorem cup11_mem_B2_of_mem_B1_right [ContinuousMul G]
    (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun p : A × B => β p.1 p.2) {a : G → A} {b : G → B} (ha : a ∈ Z1 G A)
    (hb : b ∈ B1 G B) : cup11 β a b ∈ B2 G C := by
  obtain ⟨m, hm⟩ := mem_B1_iff.1 hb
  have hb' : b = d0 G B m := funext fun g => by rw [d0_apply]; exact (hm g).symm
  have h := d1_cup10 β hβ a m
  rw [d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 ha).2, map_zero, AddMonoidHom.zero_apply, zero_sub,
    ← hb'] at h
  refine mem_B2_iff.2 ⟨-cup10 β a m, (continuous_cup10 hβc (mem_Z1_iff.1 ha).1 m).neg, ?_⟩
  rw [map_neg, h, neg_neg]

/-- `(1,2)`: the cup product of a continuous `1`-cocycle and a continuous `2`-cocycle is a
continuous `3`-cocycle. -/
theorem cup12_mem_Z3 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun p : A × B => β p.1 p.2) {a : G → A} {b : G × G → B} (ha : a ∈ Z1 G A)
    (hb : b ∈ Z2 G B) : cup12 β a b ∈ Z3 G C := by
  refine mem_Z3_iff.2 ⟨continuous_cup12 hβc (mem_Z1_iff.1 ha).1 (mem_Z2_iff.1 hb).1, ?_⟩
  rw [d3_cup12 β hβ, d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 ha).2,
    d2_apply_eq_zero_iff.2 (mem_Z2_iff.1 hb).2]
  simp

omit [IsTopologicalAddGroup A] [ContinuousSMul G B] in
/-- `(1,2)`: a `1`-coboundary cupped with a continuous `2`-cocycle is a `3`-coboundary. -/
theorem cup12_mem_B3_of_mem_B1 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun p : A × B => β p.1 p.2) {a : G → A} {b : G × G → B}
    (ha : a ∈ B1 G A) (hb : b ∈ Z2 G B) : cup12 β a b ∈ B3 G C := by
  obtain ⟨m, hm⟩ := mem_B1_iff.1 ha
  have ha' : a = d0 G A m := funext fun g => by rw [d0_apply]; exact (hm g).symm
  have h := d2_cup02 β hβ m b
  rw [d2_apply_eq_zero_iff.2 (mem_Z2_iff.1 hb).2, map_zero, add_zero, ← ha'] at h
  exact mem_B3_iff.2 ⟨cup02 β m b, continuous_cup02 hβc m (mem_Z2_iff.1 hb).1, h⟩

/-- `(1,2)`: a continuous `1`-cocycle cupped with a `2`-coboundary is a `3`-coboundary. -/
theorem cup12_mem_B3_of_mem_B2 (hβ : ∀ (g : G) (a : A) (b : B), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun p : A × B => β p.1 p.2) {a : G → A} {b : G × G → B}
    (ha : a ∈ Z1 G A) (hb : b ∈ B2 G B) : cup12 β a b ∈ B3 G C := by
  obtain ⟨c, hc, rfl⟩ := mem_B2_iff.1 hb
  have h := d2_cup11 β hβ a c
  rw [d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 ha).2, map_zero, AddMonoidHom.zero_apply,
    zero_sub] at h
  refine mem_B3_iff.2 ⟨-cup11 β a c, (continuous_cup11 hβc (mem_Z1_iff.1 ha).1 hc).neg, ?_⟩
  rw [map_neg, h, neg_neg]

end CupCocycles

section Naturality

/-! Cup products commute with postcomposition by coefficient maps compatible with the pairings:
`fC (β a b) = β' (fA a) (fB b)`, with `fB` equivariant whenever the right factor is translated. -/

variable {G : Type u} {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  {β : A →+ B →+ C} {β' : A' →+ B' →+ C'} (fA : A →+ A') (fB : B →+ B') (fC : C →+ C')

/-- Naturality of the `(0,1)` cup product. -/
theorem map_cup01 (hpair : ∀ a b, fC (β a b) = β' (fA a) (fB b)) (a : A) (b : G → B) :
    (fun g => fC (cup01 β a b g)) = cup01 β' (fA a) (fun g => fB (b g)) :=
  funext fun g => by simp only [cup01_apply, hpair]

/-- Naturality of the `(0,2)` cup product. -/
theorem map_cup02 (hpair : ∀ a b, fC (β a b) = β' (fA a) (fB b)) (a : A) (b : G × G → B) :
    (fun q => fC (cup02 β a b q)) = cup02 β' (fA a) (fun q => fB (b q)) :=
  funext fun q => by simp only [cup02_apply, hpair]

variable [Monoid G] [DistribMulAction G B] [DistribMulAction G B']

/-- Naturality of the `(1,0)` cup product. -/
theorem map_cup10 (hpair : ∀ a b, fC (β a b) = β' (fA a) (fB b))
    (hB : ∀ (g : G) (b : B), fB (g • b) = g • fB b) (a : G → A) (b : B) :
    (fun g => fC (cup10 β a b g)) = cup10 β' (fun g => fA (a g)) (fB b) :=
  funext fun g => by simp only [cup10_apply, hpair, hB]

/-- Naturality of the `(1,1)` cup product. -/
theorem map_cup11 (hpair : ∀ a b, fC (β a b) = β' (fA a) (fB b))
    (hB : ∀ (g : G) (b : B), fB (g • b) = g • fB b) (a : G → A) (b : G → B) :
    (fun q => fC (cup11 β a b q)) = cup11 β' (fun g => fA (a g)) (fun g => fB (b g)) :=
  funext fun ⟨g, h⟩ => by simp only [cup11_apply, hpair, hB]

/-- Naturality of the `(1,2)` cup product. -/
theorem map_cup12 (hpair : ∀ a b, fC (β a b) = β' (fA a) (fB b))
    (hB : ∀ (g : G) (b : B), fB (g • b) = g • fB b) (a : G → A) (b : G × G → B) :
    (fun q => fC (cup12 β a b q)) = cup12 β' (fun g => fA (a g)) (fun q => fB (b q)) :=
  funext fun ⟨g, h, k⟩ => by simp only [cup12_apply, hpair, hB]

/-- Naturality of the `(2,1)` cup product. -/
theorem map_cup21 (hpair : ∀ a b, fC (β a b) = β' (fA a) (fB b))
    (hB : ∀ (g : G) (b : B), fB (g • b) = g • fB b) (a : G × G → A) (b : G → B) :
    (fun q => fC (cup21 β a b q)) = cup21 β' (fun q => fA (a q)) (fun g => fB (b g)) :=
  funext fun ⟨g, h, k⟩ => by simp only [cup21_apply, hpair, hB]

end Naturality

section Restriction

/-! Cup products commute with pulling cochains back along a monoid homomorphism `φ : H →* G`,
the group `H` acting on the right-hand coefficients through `φ`: `φ x • b = x • b`. These are
identities of functions and need no continuity of `φ`; for continuous `φ` the pulled-back cochains
are again continuous, by composition. -/

variable {G : Type u} [Monoid G] {H : Type*} [Monoid H] {A B C : Type*} [AddCommGroup A]
  [AddCommGroup B] [AddCommGroup C] (β : A →+ B →+ C) (φ : H →* G)

/-- Restriction of the `(0,1)` cup product. -/
theorem cup01_comp (a : A) (b : G → B) :
    cup01 β a (fun x => b (φ x)) = fun x => cup01 β a b (φ x) := rfl

/-- Restriction of the `(0,2)` cup product. -/
theorem cup02_comp (a : A) (b : G × G → B) :
    cup02 β a (fun q => b (φ q.1, φ q.2)) = fun q => cup02 β a b (φ q.1, φ q.2) := rfl

variable [DistribMulAction G B] [DistribMulAction H B]

/-- Restriction of the `(1,0)` cup product. -/
theorem cup10_comp (hφ : ∀ (x : H) (b : B), φ x • b = x • b) (a : G → A) (b : B) :
    cup10 β (fun x => a (φ x)) b = fun x => cup10 β a b (φ x) :=
  funext fun x => by simp only [cup10_apply, hφ]

/-- Restriction of the `(1,1)` cup product. -/
theorem cup11_comp (hφ : ∀ (x : H) (b : B), φ x • b = x • b) (a : G → A) (b : G → B) :
    cup11 β (fun x => a (φ x)) (fun x => b (φ x)) = fun q => cup11 β a b (φ q.1, φ q.2) :=
  funext fun ⟨x, y⟩ => by simp only [cup11_apply, hφ]

/-- Restriction of the `(1,2)` cup product. -/
theorem cup12_comp (hφ : ∀ (x : H) (b : B), φ x • b = x • b) (a : G → A) (b : G × G → B) :
    cup12 β (fun x => a (φ x)) (fun q => b (φ q.1, φ q.2)) =
      fun q => cup12 β a b (φ q.1, φ q.2.1, φ q.2.2) :=
  funext fun ⟨x, y, z⟩ => by simp only [cup12_apply, hφ]

/-- Restriction of the `(2,1)` cup product. -/
theorem cup21_comp (hφ : ∀ (x : H) (b : B), φ x • b = x • b) (a : G × G → A) (b : G → B) :
    cup21 β (fun q => a (φ q.1, φ q.2)) (fun x => b (φ x)) =
      fun q => cup21 β a b (φ q.1, φ q.2.1, φ q.2.2) :=
  funext fun ⟨x, y, z⟩ => by simp only [cup21_apply, ← map_mul, hφ]

end Restriction

end ZInQ.Contrib.GaloisPT.Cup
