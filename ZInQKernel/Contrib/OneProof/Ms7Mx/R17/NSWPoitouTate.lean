import ZInQKernel.Contrib.RC53Assist.IntegralDuality.NekovarIntegralGlobal

/-!
# Poitou–Tate for finite modules killed by two (statement only)

Neukirch–Schmidt–Wingberg, *Cohomology of number fields*, 2nd ed., (8.6.10)(i)/(ii) (p. 489,
proofs pp. 490–499), with the pairing of (8.6.7) given by the cocycle formula of (8.6.8)
(pp. 487–488), specialized to a number field `K` without real places, a finite set `S` of finite
places containing the places above two, and finite discrete coefficient modules `A`, `A'` killed
by two, paired perfectly and equivariantly into a two-element module `T` with trivial action
(the square roots of unity, `A' = Hom(A, μ₂)`).

Cohomology is that of the continuous inhomogeneous cochains of `G_{K,S}`; `P^i` is that of the
product over `v ∈ S` of the continuous local cochains (at a field without real places the infinite
places contribute nothing). Classes are represented by cocycles; a functional on `H^i` is a linear
functional on `i`-cochains killing coboundaries.

The arrows are those of the nine-term sequence:
* `λ^i : H^i(A) → P^i(A)` is restriction;
* `P^i(A) → H^{2-i}(A')^∨` is `p ↦ (y ↦ Σ_v t_v(p_v ∪ y_v))`, the dual of restriction composed
  with local duality (local cup product, then the local invariant `t_v : H²(K_v, T) ≅ ℤ/2`; over
  `ℤ/2` any isomorphism `H²(K_v, μ₂) → ℤ/2` is the invariant map);
* the two remaining arrows `H^{2}(A')^∨ → H¹(A)` and `H¹(A')^∨ → H²(A)` are, by definition,
  `H^{3-n}(A')^∨ ↠ Ш^{3-n}(A')^∨ ≅ Ш^n(A) ⊆ H^n(A)` through the pairing of (8.6.7).

Exactness at `H^{3-n}(A')^∨` and at `H^n(A)` (`n = 1, 2`) is therefore recorded as two facts: the
functionals induced from `P^{n-1}(A)` are exactly those vanishing on `Ш^{3-n}(A')`, and the pairing
`Ш^n(A) × Ш^{3-n}(A') → ℤ/2` is well defined and perfect. The pairing on `Ш¹(A') × Ш²(A)` is the
formula of (8.6.8) as proved on p. 488: for cocycles `x'`, `x` with `x'_v = ∂y'_v` and a global
`z` with `∂z = x' ∪ x`, the value is `Σ_v t_v(y'_v ∪ x_v − z_v)`; the pairing on `Ш¹(A) × Ш²(A')`
is the same formula with the roles of `A` and `A'` interchanged (p. 488). Part (ii) is the
vanishing of `H^i` for `i ≥ 3`.

Two further printed inputs are recorded with it. Local duality (NSW (7.2.6)): the pairing
`P^i(A) × P^{2-i}(A') → ℤ/2` is nondegenerate and every functional on `P^{2-i}(A')` killing
coboundaries is a pairing with `P^i(A)`; for `i` outside `[0, 2]` both clauses record the local
vanishing of NSW (7.1.8)(i). And since the groups are finite (NSW (8.3.20)), the
perfect pairings of (8.6.7) are recorded in representable form as well.

This file records the statement as a proposition with no inhabitant.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional

section Defs

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

/-- Global cochains of `G_{K,S}` with coefficients in `M` over `ℤ/2`. -/
abbrev gl (M : Type) [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) (ZMod 2) M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul (ZMod 2) M] [ContinuousSMul (GKS K S) M] : GCx (ZMod 2) :=
  globalCx (ZMod 2) (GKS K S) M

/-- The product over `v ∈ S` of the local cochains. -/
abbrev lo (M : Type) [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) (ZMod 2) M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul (ZMod 2) M] [ContinuousSMul (GKS K S) M] : GCx (ZMod 2) :=
  localSumCx (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) M

/-- The local cochains at one place `v ∈ S`. -/
abbrev lc (M : Type) [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) (ZMod 2) M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul (ZMod 2) M] [ContinuousSMul (GKS K S) M] (v : Places K S) :
    GCx (ZMod 2) :=
  localCx (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) M v

/-- Restriction from global to local cochains. -/
abbrev rs (M : Type) [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) (ZMod 2) M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul (ZMod 2) M] [ContinuousSMul (GKS K S) M] : GHom (gl K S M) (lo K S M) :=
  resS (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) M

end Defs

/-- `x` is a cocycle in degree `n`. -/
def IsCoc {R : Type} [CommRing R] (C : GCx R) (n : ℤ) (x : C.X n) : Prop :=
  C.d n (n + 1) rfl x = 0

/-- `x` is a coboundary in degree `n`. -/
def IsCob {R : Type} [CommRing R] (C : GCx R) (n : ℤ) (x : C.X n) : Prop :=
  ∃ y : C.X (n - 1), C.d (n - 1) n (sub_add_cancel n 1) y = x

section Conclusion

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {A A' T : Type}
  [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction (GKS K S) A]
  [SMulCommClass (GKS K S) (ZMod 2) A] [TopologicalSpace A] [ContinuousAdd A]
  [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul (GKS K S) A]
  [AddCommGroup A'] [Module (ZMod 2) A'] [DistribMulAction (GKS K S) A']
  [SMulCommClass (GKS K S) (ZMod 2) A'] [TopologicalSpace A'] [ContinuousAdd A']
  [ContinuousConstSMul (ZMod 2) A'] [ContinuousSMul (GKS K S) A']
  [AddCommGroup T] [Module (ZMod 2) T] [DistribMulAction (GKS K S) T]
  [SMulCommClass (GKS K S) (ZMod 2) T] [TopologicalSpace T] [ContinuousAdd T]
  [ContinuousConstSMul (ZMod 2) T] [ContinuousSMul (GKS K S) T]

/-- Local duality pairing `P^i(A) × P^{2-i}(A') → ℤ/2`: local cup product, then the sum of the
local invariants. -/
def xi (β : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] T)
    (hβ : ∀ (g : GKS K S) (a : A) (b : A'), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun x : A × A' => β x.1 x.2)
    (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2)
    (i j : ℤ) (h : i + j = 2) (p : (lo K S A).X i) (q : (lo K S A').X j) : ZMod 2 :=
  ∑ᶠ v : Places K S,
    t v (((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) β hβ hβc).P i j 2 h p q) v)

/-- The same pairing with the roles of `A` and `A'` interchanged (`A'` on the left). -/
def xi' (β : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] T)
    (hβ : ∀ (g : GKS K S) (a : A) (b : A'), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun x : A × A' => β x.1 x.2)
    (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2)
    (i j : ℤ) (h : i + j = 2) (p : (lo K S A').X i) (q : (lo K S A).X j) : ZMod 2 :=
  ∑ᶠ v : Places K S,
    t v (((localSumPair (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) β.flip (fun g b a => hβ g a b)
      (hβc.comp continuous_swap)).P i j 2 h p q) v)

/-- **The conclusion of NSW (8.6.10)(i)/(ii) with (8.6.7)–(8.6.8)** for the data above. -/
structure PoitouTateMod2 (β : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] T)
    (hβ : ∀ (g : GKS K S) (a : A) (b : A'), β (g • a) (g • b) = g • β a b)
    (hβc : Continuous fun x : A × A' => β x.1 x.2)
    (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2) : Prop where
  /-- Exactness at `H⁰(A)`: `λ⁰` is injective. -/
  exact_H0 : ∀ a : (gl K S A).X 0, IsCoc _ 0 a → (rs K S A).f 0 0 rfl a = 0 → a = 0
  /-- Exactness at `P⁰(A)`. -/
  exact_P0 : ∀ p : (lo K S A).X 0, IsCoc _ 0 p →
    ((∀ y : (gl K S A').X 2, IsCoc _ 2 y → xi β hβ hβc t 0 2 rfl p ((rs K S A').f 2 2 rfl y) = 0) ↔
      ∃ a : (gl K S A).X 0, IsCoc _ 0 a ∧ (rs K S A).f 0 0 rfl a = p)
  /-- Exactness at `H²(A')^∨`: the functionals induced from `P⁰(A)` are those vanishing on
  `Ш²(A')`. -/
  exact_H2dual : ∀ φ : (gl K S A').X 2 →ₗ[ZMod 2] ZMod 2,
    (∀ y, IsCob _ 2 y → φ y = 0) →
    ((∀ y : (gl K S A').X 2, IsCoc _ 2 y → IsCob _ 2 ((rs K S A').f 2 2 rfl y) → φ y = 0) ↔
      ∃ p : (lo K S A).X 0, IsCoc _ 0 p ∧ ∀ y : (gl K S A').X 2, IsCoc _ 2 y →
        φ y = xi β hβ hβc t 0 2 rfl p ((rs K S A').f 2 2 rfl y))
  /-- (8.6.7)–(8.6.8), roles interchanged (p. 488): on `Ш¹(A) × Ш²(A')` the value
  `Σ_v t_v(y_v ∪ x'_v − z_v)` (`∂y = x`, `∂z = x ∪ x'`) does not depend on the choices. -/
  sha12_wd : ∀ (x : (gl K S A).X 1) (x' : (gl K S A').X 2), IsCoc _ 1 x → IsCoc _ 2 x' →
    IsCob _ 2 ((rs K S A').f 2 2 rfl x') →
    ∀ (y₁ y₂ : (lo K S A).X 0) (z₁ z₂ : (gl K S T).X 2),
      (lo K S A).d 0 1 rfl y₁ = (rs K S A).f 1 1 rfl x →
      (lo K S A).d 0 1 rfl y₂ = (rs K S A).f 1 1 rfl x →
      (gl K S T).d 2 3 rfl z₁ = (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl x x' →
      (gl K S T).d 2 3 rfl z₂ = (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl x x' →
      xi β hβ hβc t 0 2 rfl y₁ ((rs K S A').f 2 2 rfl x') - ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z₁ v) =
        xi β hβ hβc t 0 2 rfl y₂ ((rs K S A').f 2 2 rfl x') -
          ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z₂ v)
  /-- The value vanishes when `x` is a coboundary or `x'` is a coboundary. -/
  sha12_cob : ∀ (x : (gl K S A).X 1) (x' : (gl K S A').X 2), IsCoc _ 1 x → IsCoc _ 2 x' →
    (IsCob _ 1 x ∨ IsCob _ 2 x') →
    ∀ (y : (lo K S A).X 0) (z : (gl K S T).X 2),
      (lo K S A).d 0 1 rfl y = (rs K S A).f 1 1 rfl x →
      (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl x x' →
      IsCob _ 2 ((rs K S A').f 2 2 rfl x') →
      xi β hβ hβc t 0 2 rfl y ((rs K S A').f 2 2 rfl x') - ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z v) = 0
  /-- Perfectness on `Ш¹(A)`. -/
  sha12_left : ∀ x : (gl K S A).X 1, IsCoc _ 1 x → IsCob _ 1 ((rs K S A).f 1 1 rfl x) →
    (∀ (x' : (gl K S A').X 2), IsCoc _ 2 x' → IsCob _ 2 ((rs K S A').f 2 2 rfl x') →
      ∀ (y : (lo K S A).X 0) (z : (gl K S T).X 2),
        (lo K S A).d 0 1 rfl y = (rs K S A).f 1 1 rfl x →
        (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl x x' →
        xi β hβ hβc t 0 2 rfl y ((rs K S A').f 2 2 rfl x') -
          ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z v) = 0) →
    IsCob _ 1 x
  /-- Perfectness on `Ш²(A')`. -/
  sha12_right : ∀ x' : (gl K S A').X 2, IsCoc _ 2 x' → IsCob _ 2 ((rs K S A').f 2 2 rfl x') →
    (∀ (x : (gl K S A).X 1), IsCoc _ 1 x → IsCob _ 1 ((rs K S A).f 1 1 rfl x) →
      ∀ (y : (lo K S A).X 0) (z : (gl K S T).X 2),
        (lo K S A).d 0 1 rfl y = (rs K S A).f 1 1 rfl x →
        (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl x x' →
        xi β hβ hβc t 0 2 rfl y ((rs K S A').f 2 2 rfl x') -
          ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z v) = 0) →
    IsCob _ 2 x'
  /-- Exactness at `P¹(A)`. -/
  exact_P1 : ∀ p : (lo K S A).X 1, IsCoc _ 1 p →
    ((∀ y : (gl K S A').X 1, IsCoc _ 1 y → xi β hβ hβc t 1 1 rfl p ((rs K S A').f 1 1 rfl y) = 0) ↔
      ∃ a : (gl K S A).X 1, IsCoc _ 1 a ∧ IsCob _ 1 (p - (rs K S A).f 1 1 rfl a))
  /-- Exactness at `H¹(A')^∨`: the functionals induced from `P¹(A)` are those vanishing on
  `Ш¹(A')`. -/
  exact_H1dual : ∀ φ : (gl K S A').X 1 →ₗ[ZMod 2] ZMod 2,
    (∀ y, IsCob _ 1 y → φ y = 0) →
    ((∀ y : (gl K S A').X 1, IsCoc _ 1 y → IsCob _ 1 ((rs K S A').f 1 1 rfl y) → φ y = 0) ↔
      ∃ p : (lo K S A).X 1, IsCoc _ 1 p ∧ ∀ y : (gl K S A').X 1, IsCoc _ 1 y →
        φ y = xi β hβ hβc t 1 1 rfl p ((rs K S A').f 1 1 rfl y))
  /-- (8.6.8) as proved on p. 488: on `Ш¹(A') × Ш²(A)` the value
  `Σ_v t_v(y'_v ∪ x_v − z_v)` (`∂y' = x'`, `∂z = x' ∪ x`) does not depend on the choices. -/
  sha21_wd : ∀ (x' : (gl K S A').X 1) (x : (gl K S A).X 2), IsCoc _ 1 x' → IsCoc _ 2 x →
    IsCob _ 2 ((rs K S A).f 2 2 rfl x) →
    ∀ (y₁ y₂ : (lo K S A').X 0) (z₁ z₂ : (gl K S T).X 2),
      (lo K S A').d 0 1 rfl y₁ = (rs K S A').f 1 1 rfl x' →
      (lo K S A').d 0 1 rfl y₂ = (rs K S A').f 1 1 rfl x' →
      (gl K S T).d 2 3 rfl z₁ = (globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
        (hβc.comp continuous_swap)).P 1 2 3 rfl x' x →
      (gl K S T).d 2 3 rfl z₂ = (globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
        (hβc.comp continuous_swap)).P 1 2 3 rfl x' x →
      xi' β hβ hβc t 0 2 rfl y₁ ((rs K S A).f 2 2 rfl x) - ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z₁ v) =
        xi' β hβ hβc t 0 2 rfl y₂ ((rs K S A).f 2 2 rfl x) -
          ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z₂ v)
  /-- The value vanishes when `x'` or `x` is a coboundary. -/
  sha21_cob : ∀ (x' : (gl K S A').X 1) (x : (gl K S A).X 2), IsCoc _ 1 x' → IsCoc _ 2 x →
    (IsCob _ 1 x' ∨ IsCob _ 2 x) →
    ∀ (y : (lo K S A').X 0) (z : (gl K S T).X 2),
      (lo K S A').d 0 1 rfl y = (rs K S A').f 1 1 rfl x' →
      (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
        (hβc.comp continuous_swap)).P 1 2 3 rfl x' x →
      IsCob _ 2 ((rs K S A).f 2 2 rfl x) →
      xi' β hβ hβc t 0 2 rfl y ((rs K S A).f 2 2 rfl x) - ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z v) = 0
  /-- Perfectness on `Ш¹(A')`. -/
  sha21_left : ∀ x' : (gl K S A').X 1, IsCoc _ 1 x' → IsCob _ 1 ((rs K S A').f 1 1 rfl x') →
    (∀ (x : (gl K S A).X 2), IsCoc _ 2 x → IsCob _ 2 ((rs K S A).f 2 2 rfl x) →
      ∀ (y : (lo K S A').X 0) (z : (gl K S T).X 2),
        (lo K S A').d 0 1 rfl y = (rs K S A').f 1 1 rfl x' →
        (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
          (hβc.comp continuous_swap)).P 1 2 3 rfl x' x →
        xi' β hβ hβc t 0 2 rfl y ((rs K S A).f 2 2 rfl x) -
          ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z v) = 0) →
    IsCob _ 1 x'
  /-- Perfectness on `Ш²(A)`. -/
  sha21_right : ∀ x : (gl K S A).X 2, IsCoc _ 2 x → IsCob _ 2 ((rs K S A).f 2 2 rfl x) →
    (∀ (x' : (gl K S A').X 1), IsCoc _ 1 x' → IsCob _ 1 ((rs K S A').f 1 1 rfl x') →
      ∀ (y : (lo K S A').X 0) (z : (gl K S T).X 2),
        (lo K S A').d 0 1 rfl y = (rs K S A').f 1 1 rfl x' →
        (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
          (hβc.comp continuous_swap)).P 1 2 3 rfl x' x →
        xi' β hβ hβc t 0 2 rfl y ((rs K S A).f 2 2 rfl x) -
          ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z v) = 0) →
    IsCob _ 2 x
  /-- Exactness at `P²(A)`. -/
  exact_P2 : ∀ p : (lo K S A).X 2, IsCoc _ 2 p →
    ((∀ y : (gl K S A').X 0, IsCoc _ 0 y → xi β hβ hβc t 2 0 rfl p ((rs K S A').f 0 0 rfl y) = 0) ↔
      ∃ a : (gl K S A).X 2, IsCoc _ 2 a ∧ IsCob _ 2 (p - (rs K S A).f 2 2 rfl a))
  /-- Exactness at `H⁰(A')^∨`: the last arrow is onto. -/
  exact_H0dual : ∀ φ : (gl K S A').X 0 →ₗ[ZMod 2] ZMod 2,
    ∃ p : (lo K S A).X 2, IsCoc _ 2 p ∧ ∀ y : (gl K S A').X 0, IsCoc _ 0 y →
      φ y = xi β hβ hβc t 2 0 rfl p ((rs K S A').f 0 0 rfl y)
  /-- (8.6.7), representable form (the groups are finite, (8.3.20)): every functional on
  `Ш²(A')` is the pairing with a class of `Ш¹(A)`. -/
  sha12_rep : ∀ φ : (gl K S A').X 2 →ₗ[ZMod 2] ZMod 2, (∀ y, IsCob _ 2 y → φ y = 0) →
    ∃ x : (gl K S A).X 1, IsCoc _ 1 x ∧ IsCob _ 1 ((rs K S A).f 1 1 rfl x) ∧
      ∀ (x' : (gl K S A').X 2), IsCoc _ 2 x' → IsCob _ 2 ((rs K S A').f 2 2 rfl x') →
        ∀ (y : (lo K S A).X 0) (z : (gl K S T).X 2),
          (lo K S A).d 0 1 rfl y = (rs K S A).f 1 1 rfl x →
          (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl x x' →
          φ x' = xi β hβ hβc t 0 2 rfl y ((rs K S A').f 2 2 rfl x') -
            ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z v)
  /-- (8.6.7), representable form: every functional on `Ш¹(A)` is the pairing with a class of
  `Ш²(A')`. -/
  sha12_rep' : ∀ φ : (gl K S A).X 1 →ₗ[ZMod 2] ZMod 2, (∀ y, IsCob _ 1 y → φ y = 0) →
    ∃ x' : (gl K S A').X 2, IsCoc _ 2 x' ∧ IsCob _ 2 ((rs K S A').f 2 2 rfl x') ∧
      ∀ (x : (gl K S A).X 1), IsCoc _ 1 x → IsCob _ 1 ((rs K S A).f 1 1 rfl x) →
        ∀ (y : (lo K S A).X 0) (z : (gl K S T).X 2),
          (lo K S A).d 0 1 rfl y = (rs K S A).f 1 1 rfl x →
          (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β hβ hβc).P 1 2 3 rfl x x' →
          φ x = xi β hβ hβc t 0 2 rfl y ((rs K S A').f 2 2 rfl x') -
            ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z v)
  /-- (8.6.7)–(8.6.8), representable form: every functional on `Ш¹(A')` is the pairing with a
  class of `Ш²(A)`. -/
  sha21_rep : ∀ φ : (gl K S A').X 1 →ₗ[ZMod 2] ZMod 2, (∀ y, IsCob _ 1 y → φ y = 0) →
    ∃ x : (gl K S A).X 2, IsCoc _ 2 x ∧ IsCob _ 2 ((rs K S A).f 2 2 rfl x) ∧
      ∀ (x' : (gl K S A').X 1), IsCoc _ 1 x' → IsCob _ 1 ((rs K S A').f 1 1 rfl x') →
        ∀ (y : (lo K S A').X 0) (z : (gl K S T).X 2),
          (lo K S A').d 0 1 rfl y = (rs K S A').f 1 1 rfl x' →
          (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
            (hβc.comp continuous_swap)).P 1 2 3 rfl x' x →
          φ x' = xi' β hβ hβc t 0 2 rfl y ((rs K S A).f 2 2 rfl x) -
            ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z v)
  /-- (8.6.7)–(8.6.8), representable form: every functional on `Ш²(A)` is the pairing with a
  class of `Ш¹(A')`. -/
  sha21_rep' : ∀ φ : (gl K S A).X 2 →ₗ[ZMod 2] ZMod 2, (∀ y, IsCob _ 2 y → φ y = 0) →
    ∃ x' : (gl K S A').X 1, IsCoc _ 1 x' ∧ IsCob _ 1 ((rs K S A').f 1 1 rfl x') ∧
      ∀ (x : (gl K S A).X 2), IsCoc _ 2 x → IsCob _ 2 ((rs K S A).f 2 2 rfl x) →
        ∀ (y : (lo K S A').X 0) (z : (gl K S T).X 2),
          (lo K S A').d 0 1 rfl y = (rs K S A').f 1 1 rfl x' →
          (gl K S T).d 2 3 rfl z = (globalPair (ZMod 2) (GKS K S) β.flip (fun g b a => hβ g a b)
            (hβc.comp continuous_swap)).P 1 2 3 rfl x' x →
          φ x = xi' β hβ hβc t 0 2 rfl y ((rs K S A).f 2 2 rfl x) -
            ∑ᶠ v, t v ((rs K S T).f 2 2 rfl z v)
  /-- Local duality (7.2.6), at every `v ∈ S` and summed over `S`: the pairing
  `P^i(A) × P^{2-i}(A') → ℤ/2` is nondegenerate on the left. For `i` outside `[0, 2]` this says
  that the local groups vanish: local cohomological dimension 2, NSW (7.1.8)(i) (equivalently
  (7.2.5)). -/
  loc_nondeg : ∀ (i : ℤ) (hi : i + (2 - i) = 2) (p : (lo K S A).X i), IsCoc _ i p →
    (∀ q : (lo K S A').X (2 - i), IsCoc _ (2 - i) q → xi β hβ hβc t i (2 - i) hi p q = 0) →
    IsCob _ i p
  /-- Local duality (7.2.6), representable form: every functional on `P^{2-i}(A')` is the
  pairing with a class of `P^i(A)`. For `i` outside `[0, 2]` this again says that the local
  groups vanish, NSW (7.1.8)(i) (equivalently (7.2.5)). -/
  loc_rep : ∀ (i : ℤ) (hi : i + (2 - i) = 2) (φ : (lo K S A').X (2 - i) →ₗ[ZMod 2] ZMod 2),
    (∀ q, IsCob _ (2 - i) q → φ q = 0) →
    ∃ p : (lo K S A).X i, IsCoc _ i p ∧
      ∀ q : (lo K S A').X (2 - i), IsCoc _ (2 - i) q → φ q = xi β hβ hβc t i (2 - i) hi p q
  /-- (8.6.10)(ii) at a field without real places: `H^i = 0` for `i ≥ 3`, for `A`, `A'`, `T`. -/
  vanish_A : ∀ (n : ℤ) (x : (gl K S A).X n), 3 ≤ n → IsCoc _ n x → IsCob _ n x
  vanish_A' : ∀ (n : ℤ) (x : (gl K S A').X n), 3 ≤ n → IsCoc _ n x → IsCob _ n x
  vanish_T : ∀ (n : ℤ) (x : (gl K S T).X n), 3 ≤ n → IsCoc _ n x → IsCob _ n x

end Conclusion

/-- **NSW (8.6.10)(i)/(ii) with (8.6.7)–(8.6.8)**, for a number field without real places, a finite
set of finite places containing those above two, finite discrete modules `A`, `A'` killed by two,
an equivariant, continuous, perfect pairing into a two-element module `T` with trivial action, and
local invariants `t_v` (functionals on local `2`-cochains of `T` killing coboundaries and inducing
an isomorphism `H²(K_v, T) ≅ ℤ/2`). It also records local duality NSW (7.2.6), with the local
vanishing of NSW (7.1.8)(i) outside degrees `[0, 2]`, and the representable form of the perfect
pairings (the groups are finite, NSW (8.3.20)). -/
def NSWPoitouTateMod2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], IsTotallyComplex K →
    ∀ (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite →
    (∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) →
    ∀ (A A' T : Type)
      [AddCommGroup A] [Module (ZMod 2) A] [Finite A]
      [DistribMulAction (GKS K S) A] [SMulCommClass (GKS K S) (ZMod 2) A]
      [TopologicalSpace A] [DiscreteTopology A] [ContinuousAdd A]
      [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul (GKS K S) A]
      [AddCommGroup A'] [Module (ZMod 2) A'] [Finite A']
      [DistribMulAction (GKS K S) A'] [SMulCommClass (GKS K S) (ZMod 2) A']
      [TopologicalSpace A'] [DiscreteTopology A'] [ContinuousAdd A']
      [ContinuousConstSMul (ZMod 2) A'] [ContinuousSMul (GKS K S) A']
      [AddCommGroup T] [Module (ZMod 2) T]
      [DistribMulAction (GKS K S) T] [SMulCommClass (GKS K S) (ZMod 2) T]
      [TopologicalSpace T] [DiscreteTopology T] [ContinuousAdd T]
      [ContinuousConstSMul (ZMod 2) T] [ContinuousSMul (GKS K S) T],
      Nonempty (T ≃ₗ[ZMod 2] ZMod 2) → (∀ (g : GKS K S) (x : T), g • x = x) →
      ∀ (β : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] T)
        (hβ : ∀ (g : GKS K S) (a : A) (b : A'), β (g • a) (g • b) = g • β a b)
        (hβc : Continuous fun x : A × A' => β x.1 x.2),
        Function.Bijective β → Function.Bijective β.flip →
        ∀ (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2),
          (∀ v (y : (lc K S T v).X 1), t v ((lc K S T v).d 1 2 rfl y) = 0) →
          (∀ v, InducesIsoH2 (t v)) →
          PoitouTateMod2 β hβ hβc t

end ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT
