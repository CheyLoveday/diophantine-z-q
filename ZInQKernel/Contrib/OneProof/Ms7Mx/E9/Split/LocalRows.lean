import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Split.TameSplit

/-!
# The local cohomology of a trivial module: degrees `0`, `1` in Lean, the rest as rows

Manuscript `diophantine_zq.tex`, the split local model at the new place (tex 4857–4863).

For a topological group `G` acting trivially on a discrete module `M` over a commutative ring `R`,
in the continuous cochain complex `C^•_cont(G, M)`:

* **`contH0Equiv`** (PROVED): `H⁰_cont(G, M) ≃ M`;
* `contHom R G M` (definition): the continuous homomorphisms `G → M`, as an `R`-module;
* **`contH1Equiv`** (PROVED): `H¹_cont(G, M) ≃ Hom_cont(G, M)` (cocycles are homomorphisms,
  coboundaries vanish).

At a finite place `w` of a number field, the remaining degrees:

* **`LocalCohomVanishGe3`** (definition; a direct row): for a finite discrete
  `G_{K_w}`-module `M`, `H^k(G_{K_w}, M) = 0` for `k ≥ 3` (Neukirch–Schmidt–Wingberg,
  *Cohomology of number fields*, 7.1.8: `cd_p G_{K_w} = 2` for every prime `p`);
* **`LocalH1HomTrivialQ1`** (definition; a statement, derived in `AbTwo` from the print-form row
  `LocalAbTwoQuotient`, NSW 7.5.9): in the setting of `LocalCohomTrivialQ1`,
  `Hom_cont(G_{K_w}, M) ≃ M × M` as `R`-modules;
* **`LocalH2TrivialQ1`** (definition; a row, a consequence of the prints): in the same setting,
  `H²(G_{K_w}, M) ≃ M` as `R`-modules;
* **`localCohomTrivialQ1_of_rows`** (PROVED): these three give `LocalCohomTrivialQ1`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open CategoryTheory NumberField IsDedekindDomain TauCeti ValuativeRel
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Local

section Generic

variable (R : Type) [CommRing R] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

/-- **The continuous homomorphisms `G → M`**, as an `R`-submodule of `G → M`.
Kind: definition. -/
def contHom : Submodule R (G → M) where
  carrier := {f | Continuous f ∧ ∀ a b : G, f (a * b) = f a + f b}
  add_mem' hf hg := ⟨hf.1.add hg.1, fun a b => by
    simp only [Pi.add_apply, hf.2 a b, hg.2 a b]; abel⟩
  zero_mem' := ⟨continuous_const, fun _ _ => (add_zero 0).symm⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun a b => by
    simp only [Pi.smul_apply, hf.2 a b, smul_add]⟩

/-- The cochain complex of the statements: continuous cochains, extended by zero. -/
abbrev contCx : GCx R := natCx (contCochains R G M)

/-- Evaluation of a `0`-cochain at the empty tuple. Kind: definition. -/
def ev0 : (contCx R G M).X 0 →ₗ[R] M where
  toFun f := asFun R G M (show contCochain R G M 0 from f).1 Fin.elim0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The constant `0`-cochain. Kind: definition. -/
def const0 : M →ₗ[R] (contCx R G M).X 0 where
  toFun m := show contCochain R G M 0 from ⟨fun _ => m, continuous_const⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of a `1`-cochain at a one-element tuple. Kind: definition. -/
def ev1 (f : (contCx R G M).X 1) (g : G) : M :=
  asFun R G M (show contCochain R G M 1 from f).1 ![g]

variable {R G M}

theorem ev0_const0 (m : M) : ev0 R G M (const0 R G M m) = m := rfl

theorem eq_of_ev0 {f f' : (contCx R G M).X 0} (h : ev0 R G M f = ev0 R G M f') : f = f' := by
  apply Subtype.ext
  funext x
  have hx : x = Fin.elim0 := Subsingleton.elim _ _
  subst hx
  exact h

theorem eq_of_ev1 {f f' : (contCx R G M).X 1} (h : ∀ g, ev1 R G M f g = ev1 R G M f' g) :
    f = f' := by
  apply Subtype.ext
  funext x
  have hx : x = ![x 0] := by
    funext i
    fin_cases i
    rfl
  rw [hx]
  exact h (x 0)

/-- The differential in degree `0`: `(d f)(g) = g • f() − f()`. Kind: PROVED. -/
theorem d0_apply (f : (contCx R G M).X 0) (g : G) :
    ev1 R G M ((contCx R G M).d 0 1 rfl f) g = g • ev0 R G M f - ev0 R G M f := by
  have e := contCochains_d_apply (k := R) (G := G) (M := M) 0 f ![g]
  rw [Fin.sum_univ_one] at e
  have e1 : asFun R G M ((contSubCx R G M).el f : contCochain R G M 0)
      (Fin.contractNth 0 (· * ·) ![g]) = ev0 R G M f :=
    congrArg (asFun R G M ((contSubCx R G M).el f : contCochain R G M 0))
      (Subsingleton.elim (Fin.contractNth 0 (· * ·) ![g]) (Fin.elim0 : Fin 0 → G))
  have e2 : asFun R G M ((contSubCx R G M).el f : contCochain R G M 0)
      (fun i => (![g] : Fin 1 → G) i.succ) = ev0 R G M f :=
    congrArg (asFun R G M ((contSubCx R G M).el f : contCochain R G M 0))
      (Subsingleton.elim (fun i => (![g] : Fin 1 → G) i.succ) (Fin.elim0 : Fin 0 → G))
  rw [e1, e2] at e
  refine e.trans ?_
  simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, Matrix.cons_val_zero]
  abel

/-- The differential in degree `1`: `(d f)(a, b) = a • f(b) − f(ab) + f(a)`. Kind: PROVED. -/
theorem d1_apply (f : (contCx R G M).X 1) (a b : G) :
    asFun R G M (show contCochain R G M 2 from (contCx R G M).d 1 2 rfl f).1 ![a, b] =
      a • ev1 R G M f b - ev1 R G M f (a * b) + ev1 R G M f a := by
  have e := contCochains_d_apply (k := R) (G := G) (M := M) 1 f ![a, b]
  rw [Fin.sum_univ_two] at e
  refine e.trans ?_
  have h0 : Fin.contractNth (0 : Fin 2) (· * ·) ![a, b] = ![a * b] := by
    funext i
    fin_cases i
    rfl
  have h1 : Fin.contractNth (1 : Fin 2) (· * ·) ![a, b] = ![a] := by
    funext i
    fin_cases i
    rfl
  have hs : (fun i : Fin 1 => (![a, b] : Fin 2 → G) i.succ) = ![b] := by
    funext i
    fin_cases i
    rfl
  rw [h0, h1, hs]
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_smul, one_smul,
    Matrix.cons_val_zero, ev1]
  rw [show (-1 : R) ^ (1 + 1) = 1 by norm_num, one_smul]
  abel

variable (htriv : ∀ (g : G) (m : M), g • m = m)
include htriv

/-- With trivial action, every `0`-cochain is a cocycle. Kind: PROVED. -/
theorem d0_eq_zero (f : (contCx R G M).X 0) : (contCx R G M).d 0 1 rfl f = 0 := by
  apply eq_of_ev1
  intro g
  rw [d0_apply, htriv, sub_self]
  rfl

omit htriv in
/-- The coboundaries in degree `0` vanish. Kind: PROVED. -/
theorem d_neg_zero (y : (contCx R G M).X (0 - 1)) :
    (contCx R G M).d (0 - 1) 0 (by omega) y = 0 := by
  have : Subsingleton ((contCx R G M).X (0 - 1)) := inferInstanceAs (Subsingleton PUnit)
  rw [Subsingleton.elim y 0, map_zero]

/-- **`H⁰_cont(G, M) ≃ M` for a trivial action.** Kind: PROVED. -/
def contH0Equiv : cohomAt (contCx R G M) 0 ≃ₗ[R] M := by
  refine LinearEquiv.ofBijective
    ((cobdAt (contCx R G M) 0).liftQ
      ((ev0 R G M).comp (LinearMap.ker ((contCx R G M).d 0 (0 + 1) rfl)).subtype) ?_) ⟨?_, ?_⟩
  · rintro x ⟨y, hy⟩
    change ev0 R G M ((LinearMap.ker ((contCx R G M).d 0 (0 + 1) rfl)).subtype x) = 0
    rw [← hy, d_neg_zero, map_zero]
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hx : ev0 R G M (x : (contCx R G M).X 0) = ev0 R G M 0 := by
      rw [map_zero]
      exact hq
    have h0 : x = 0 := Subtype.ext (eq_of_ev0 hx)
    rw [h0]
    rfl
  · intro m
    exact ⟨Submodule.Quotient.mk ⟨const0 R G M m, d0_eq_zero htriv _⟩, rfl⟩

/-- A `1`-cocycle gives a continuous homomorphism. Kind: PROVED. -/
theorem ev1_mem_contHom (f : LinearMap.ker ((contCx R G M).d 1 (1 + 1) rfl)) :
    ev1 R G M f ∈ contHom R G M := by
  refine ⟨?_, fun a b => ?_⟩
  · have hc : Continuous (asFun R G M (show contCochain R G M 1 from f.1).1) :=
      (show contCochain R G M 1 from f.1).2
    exact hc.comp (continuous_pi fun i => by fin_cases i; exact continuous_id)
  · have h := d1_apply f.1 a b
    have h0 : asFun R G M (show contCochain R G M 2 from (contCx R G M).d 1 2 rfl f.1).1 ![a, b] =
        0 := by
      rw [show (contCx R G M).d 1 2 rfl f.1 = 0 from f.2]
      rfl
    rw [h0, htriv] at h
    have h' : ev1 R G M f b + ev1 R G M f a = ev1 R G M f (a * b) := by
      rw [← sub_eq_zero, ← sub_add_eq_add_sub]
      exact h.symm
    rw [← h']
    exact add_comm _ _

omit htriv in
theorem eq_of_ev2 {f f' : (contCx R G M).X 2}
    (h : ∀ a b, asFun R G M (show contCochain R G M 2 from f).1 ![a, b] =
      asFun R G M (show contCochain R G M 2 from f').1 ![a, b]) : f = f' := by
  apply Subtype.ext
  funext x
  have hx : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact h (x 0) (x 1)

/-- A `1`-cocycle as a continuous homomorphism. Kind: definition. -/
def ev1Hom : LinearMap.ker ((contCx R G M).d 1 (1 + 1) rfl) →ₗ[R] contHom R G M where
  toFun f := ⟨ev1 R G M f, ev1_mem_contHom htriv f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `1`-cochain of a continuous homomorphism. Kind: definition. -/
def homCochain (h : contHom R G M) : (contCx R G M).X 1 :=
  show contCochain R G M 1 from ⟨fun x => (h : G → M) (x 0),
    h.2.1.comp (continuous_apply 0)⟩

/-- The `1`-cochain of a continuous homomorphism is a cocycle. Kind: PROVED. -/
theorem homCochain_cocycle (h : contHom R G M) :
    (contCx R G M).d 1 (1 + 1) rfl (homCochain h) = 0 := by
  apply eq_of_ev2
  intro a b
  refine (d1_apply (homCochain h) a b).trans ?_
  rw [htriv]
  change (h : G → M) b - (h : G → M) (a * b) + (h : G → M) a = 0
  rw [h.2.2 a b]
  abel

/-- **`H¹_cont(G, M) ≃ Hom_cont(G, M)` for a trivial action.** Kind: PROVED. -/
def contH1Equiv : cohomAt (contCx R G M) 1 ≃ₗ[R] contHom R G M := by
  refine LinearEquiv.ofBijective ((cobdAt (contCx R G M) 1).liftQ (ev1Hom htriv) ?_) ⟨?_, ?_⟩
  · rintro x ⟨y, hy⟩
    change ev1Hom htriv x = 0
    apply Subtype.ext
    funext g
    change ev1 R G M ((LinearMap.ker ((contCx R G M).d 1 (1 + 1) rfl)).subtype x) g = 0
    rw [← hy]
    exact (d0_apply y g).trans (by rw [htriv, sub_self])
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h0 : x = 0 := Subtype.ext (eq_of_ev1 fun g => congrFun (congrArg Subtype.val hq) g)
    rw [h0]
    rfl
  · intro h
    exact ⟨Submodule.Quotient.mk ⟨homCochain h, homCochain_cocycle htriv h⟩, rfl⟩

end Generic

section Rows

/-- **The vanishing of the local cohomology in degrees `≥ 3`** (a direct row; NSW 7.1.8: the
local Galois group of a `p`-adic field has cohomological dimension `2` at every prime): for a
finite discrete `G_{K_w}`-module `M`, `H^k(G_{K_w}, M) = 0` for `k ≥ 3`. Kind: definition (named
input). -/
def LocalCohomVanishGe3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    [DistribMulAction (Gloc K w) M] [SMulCommClass (Gloc K w) R M] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousSMul (Gloc K w) M] [Finite M],
    ∀ k : ℕ, 3 ≤ k → Subsingleton (cohomAt (natCx (contCochains R (Gloc K w) M)) (k : ℤ))

/-- **The continuous homomorphisms of a local Galois group into a trivial module with `q = 1`**
(a statement): in the setting of `LocalCohomTrivialQ1`, `Hom_cont(G_{K_w}, M) ≃ M × M` as
`R`-modules. Derived in `AbTwo` (`localH1HomTrivialQ1_of_ab`) from the print-form row
`LocalAbTwoQuotient` (NSW 7.5.9, p. 415: `G_{K_w}(2)^{ab} ≅ ℤ/2^s ⊕ ℤ₂`) by evaluation at the two
generators, using `M[2^s] = M` (`q ≡ 1` mod the exponent of `M`). Kind: definition (statement). -/
def LocalH1HomTrivialQ1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)), (2 : 𝓞 K) ∉ w.asIdeal →
    ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
      [DistribMulAction (Gloc K w) M] [SMulCommClass (Gloc K w) R M] [TopologicalSpace M]
      [DiscreteTopology M] [ContinuousSMul (Gloc K w) M] [Finite M] [Module.Projective R M],
      (∀ (g : Gloc K w) (m : M), g • m = m) →
      (∀ m : M, (Nat.card 𝓀[w.adicCompletion K] : R) • m = m) →
      (∃ e : ℕ, (2 : R) ^ e = 0) →
      Nonempty (contHom R (Gloc K w) M ≃ₗ[R] M × M)

/-- **The second local cohomology of a trivial module with `q = 1`** (a named input): in the
setting of `LocalCohomTrivialQ1`, `H²(G_{K_w}, M) ≃ M` as `R`-modules. A consequence of local
duality (NSW 7.2.6, with its functorial form on p. 379 and `D′ = μ`, 7.2.4): `μ_{exp M} ⊂ K_w`
since `q ≡ 1` mod the exponent of `M` (p. 410), so `Hom(M, μ)` has trivial action, and finite
biduality. Kind: definition (named input). -/
def LocalH2TrivialQ1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)), (2 : 𝓞 K) ∉ w.asIdeal →
    ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
      [DistribMulAction (Gloc K w) M] [SMulCommClass (Gloc K w) R M] [TopologicalSpace M]
      [DiscreteTopology M] [ContinuousSMul (Gloc K w) M] [Finite M] [Module.Projective R M],
      (∀ (g : Gloc K w) (m : M), g • m = m) →
      (∀ m : M, (Nat.card 𝓀[w.adicCompletion K] : R) • m = m) →
      (∃ e : ℕ, (2 : R) ^ e = 0) →
      Nonempty (cohomAt (natCx (contCochains R (Gloc K w) M)) 2 ≃ₗ[R] trivH R M 2)

/-- **The local cohomology of a trivial module with `q = 1`, from the rows**: degree `0`
(`contH0Equiv`) and degree `1` up to `Hom_cont` (`contH1Equiv`) are proved here; the rest are
`LocalH1HomTrivialQ1`, `LocalH2TrivialQ1` and `LocalCohomVanishGe3`. Kind: PROVED. -/
theorem localCohomTrivialQ1_of_rows (h3 : LocalCohomVanishGe3) (h1 : LocalH1HomTrivialQ1)
    (h2r : LocalH2TrivialQ1) : LocalCohomTrivialQ1 := by
  intro K _ _ w h2 R _ M _ _ _ _ _ _ _ _ _ htr hq he k
  match k with
  | 0 => exact ⟨contH0Equiv htr⟩
  | 1 => exact ⟨(contH1Equiv htr).trans (Classical.choice (h1 K w h2 R M htr hq he))⟩
  | 2 => exact h2r K w h2 R M htr hq he
  | k + 3 =>
    have := h3 K w R M (k + 3) (by omega)
    have : Subsingleton (trivH R M (k + 3)) := inferInstanceAs (Subsingleton PUnit)
    exact ⟨linearEquivOfSubsingleton _ _⟩

end Rows

end ZInQ.Contrib.OneProof.Ms7Mx.E9
