import ZInQKernel.Contrib.OneProof.RC.Even.EvenSource
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarCore

/-!
# Theorem 5.3, Lane RC11-even: corank-zero duality and the field `zero_iff`

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, proof of Proposition
`ex:app-central-calibration` (tex 7777–7779):

> "The central rational positive complex has only rank-two `H¹`, so this is specialization of
> (E.4). Corank-zero duality also shows `u_h^{ev}(0) = 0` if and only if `L_*(h) = 0`."

with Section 7.1 (tex 1956–1957: "At a corank-zero constituent the same coordinate vanishes
centrally if and only if the central value vanishes") and (K3)'s last sentence (tex 6886–6887: "A
zero central `L`-value gives zero dual exponential").

At a corank-zero constituent write `M = H¹(G_S, T)` (global, compact), `L` for the local `H¹` at
two, `K₂ ⊆ L` for the compact Kummer image (`= H¹_f`), `loc : M → L` for restriction and
`dexp : L → ℚ₂` for the dual exponential in the fixed basis. The route of the text is

`u_x(0) = 0 ⟺ z(0) ∈ M_tors ⟺ dexp(loc z(0)) = 0 ⟺ L_*(h) = 0`,

the first equivalence being the central specialization of the wedge (E.4) (the class `z̃₀` is
in the line of the real class `a₀` exactly when its image `z(0)` in global `H¹ ⊗ ℚ` vanishes),
the last being (K3). The middle equivalence is **corank-zero duality**, proved here:

* `dexp_eq_zero_of_mem_torsion` — torsion classes have zero dual exponential (PROVED; `ℚ₂` is
  torsion-free).
* `CompactSelmerTorsion` — at corank zero the compact Selmer group `ker(M → L ⧸ K₂)` is torsion
  (the input of corank-zero duality, see below).
* `mem_torsion_iff_dexp_eq_zero` — **corank-zero duality**: `z ∈ M_tors ↔ dexp(loc z) = 0`, from
  `CompactSelmerTorsion` and `ker dexp ≤ K₂` (PROVED).
* `compactSelmer_torsion_of_finite` — **the compact Selmer group is torsion when the discrete one
  is finite** (PROVED, route: the levels of a compact Selmer class give classes `d_n` of the
  discrete Selmer group with `d_n = 2 d_{n+1}`; finiteness kills them all, and the kernels of the
  level maps are killed by a fixed power of two (the Bockstein bound by the global torsion)).
* `compactSelmer_torsion_of_levels` — the same at finite levels, from a uniform exponent of the level
  Selmer groups (PROVED).
* `zero_iff_of_duality`, `zero_iff_of_exists` — the receivers' field
  `∀ x, CorankZero E (fam.h x) → (central (charEval u x) = 0 ↔ L.Lstar (fam.h x) = 0)`
  from the three equivalences (PROVED: assembly).
-/

universe u v w

namespace ZInQ.Manuscript.RC.Even.ZeroIff

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar

attribute [local instance] Nat.fact_prime_two

/-! ## Corank-zero duality -/

section Duality

variable {M : Type u} {L : Type v} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup L]
  [Module ℤ_[2] L]

/-- **Torsion classes have zero dual exponential** (PROVED): `dexp ∘ loc` is `ℤ₂`-linear into the
torsion-free `ℚ₂`. -/
theorem dexp_eq_zero_of_mem_torsion (loc : M →ₗ[ℤ_[2]] L) (dexp : L →ₗ[ℤ_[2]] ℚ_[2]) {z : M}
    (hz : z ∈ Submodule.torsion ℤ_[2] M) : dexp (loc z) = 0 := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff z).mp hz
  have ha' : (a : ℤ_[2]) • z = 0 := ha
  have h0 : (a : ℤ_[2]) • dexp (loc z) = 0 := by
    rw [← map_smul, ← map_smul, ha', map_zero, map_zero]
  exact (smul_eq_zero.mp h0).resolve_left (nonZeroDivisors.coe_ne_zero a)

/-- **The compact Selmer group is torsion**: every global class whose restriction at two lies in
the compact Kummer image `K₂` is a torsion class. This is the input of corank-zero duality; at a
corank-zero constituent it follows from the finiteness of the discrete Selmer group
(`compactSelmer_torsion_of_finite`). -/
def CompactSelmerTorsion (loc : M →ₗ[ℤ_[2]] L) (K₂ : Submodule ℤ_[2] L) : Prop :=
  ∀ m : M, loc m ∈ K₂ → m ∈ Submodule.torsion ℤ_[2] M

/-- **Corank-zero duality** (tex 7777–7779; PROVED from `CompactSelmerTorsion` and
`DexpKerLeKummer`, i.e. `ker dexp ≤ K₂`): a global class is torsion if and only if its dual
exponential at two vanishes. -/
theorem mem_torsion_iff_dexp_eq_zero (loc : M →ₗ[ℤ_[2]] L) (K₂ : Submodule ℤ_[2] L)
    (dexp : L →ₗ[ℤ_[2]] ℚ_[2]) (hsel : CompactSelmerTorsion loc K₂)
    (hinj : DexpKerLeKummer dexp K₂) (z : M) :
    z ∈ Submodule.torsion ℤ_[2] M ↔ dexp (loc z) = 0 :=
  ⟨dexp_eq_zero_of_mem_torsion loc dexp, fun h => hsel z (hinj (LinearMap.mem_ker.mpr h))⟩

end Duality

/-! ## The compact Selmer group from the finite discrete Selmer group -/

/-- **The compact Selmer group is torsion when the discrete Selmer group is finite** (PROVED).

Data (all levels `n` of the coefficient tower `A_n = E[2ⁿ]`):
* `p n : M → X n`, the projections of `M = lim_n H¹(G_S, A_n)`, jointly injective (`hp`);
* `ι n : X n → D`, the maps induced by `A_n ↪ A_∞` into `D = H¹(G_S, A_∞)`, whose kernels are
  killed by one fixed `2^c` (`hι`; the Bockstein bound: the kernel is the image of
  `H⁰(G_S, A_∞)`, of exponent dividing `#E(ℚ)[2^∞]`);
* the transition `A_{n+1} → A_n` is multiplication by two, so `ι_n(p_n m) = 2 ι_{n+1}(p_{n+1} m)`
  (`hcompat`);
* `Sel ⊆ D`, the discrete Selmer group, finite, with `D` two-primary (`htors`).
A class `m` whose level images all lie in `Sel` (a compact Selmer class) satisfies `2^c m = 0`. -/
theorem compactSelmer_torsion_of_finite {M : Type u} {D : Type v} [AddCommGroup M]
    [AddCommGroup D] (X : ℕ → Type w) [∀ n, AddCommGroup (X n)] (p : ∀ n, M →+ X n)
    (hp : ∀ m, (∀ n, p n m = 0) → m = 0) (ι : ∀ n, X n →+ D) (c : ℕ)
    (hι : ∀ n x, ι n x = 0 → (2 ^ c : ℕ) • x = 0)
    (hcompat : ∀ n m, ι n (p n m) = (2 : ℕ) • ι (n + 1) (p (n + 1) m))
    (Sel : AddSubgroup D) [Finite Sel] (htors : ∀ d : D, ∃ k : ℕ, (2 ^ k : ℕ) • d = 0)
    (m : M) (hm : ∀ n, ι n (p n m) ∈ Sel) : (2 ^ c : ℕ) • m = 0 := by
  classical
  -- a uniform exponent for the finite two-primary `Sel`
  have hexp : ∃ e : ℕ, ∀ s ∈ Sel, (2 ^ e : ℕ) • s = 0 := by
    have : Fintype Sel := Fintype.ofFinite Sel
    choose k hk using fun s : Sel => htors (s : D)
    refine ⟨Finset.univ.sup k, fun s hs => ?_⟩
    have hle : k ⟨s, hs⟩ ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ _)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    rw [hj, pow_add, mul_comm, mul_smul, hk ⟨s, hs⟩, smul_zero]
  obtain ⟨e, he⟩ := hexp
  -- `d_n = 2^k d_{n+k}`
  have hshift : ∀ k n, ι n (p n m) = (2 ^ k : ℕ) • ι (n + k) (p (n + k) m) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [ih n, hcompat (n + k) m, ← mul_smul, ← pow_succ, Nat.add_succ]
      rfl
  -- all `d_n` vanish
  have hzero : ∀ n, ι n (p n m) = 0 := fun n => by
    rw [hshift e n]
    exact he _ (hm (n + e))
  refine hp _ fun n => ?_
  rw [map_nsmul]
  exact hι n _ (hzero n)

/-- **Level form** (PROVED): the same conclusion without a colimit object. Here
`j n N : X n → X N` (`n ≤ N`) are the maps induced by `A_n ↪ A_N`, with kernels killed by a fixed
`2^c` (`hj`, the Bockstein bound), `j_{n,N}(p_n m) = 2 j_{n+1,N}(p_{n+1} m)` (`hcompat`), and the
level Selmer groups `Sel N ⊆ X N` have one exponent `2^e` (`hexp`; at corank zero they inject, up
to the bounded global torsion, into the finite `Sel_{2^∞}`). A class whose images all lie in the
level Selmer groups (a compact Selmer class) satisfies `2^c m = 0`. -/
theorem compactSelmer_torsion_of_levels {M : Type u} [AddCommGroup M] (X : ℕ → Type w)
    [∀ n, AddCommGroup (X n)] (p : ∀ n, M →+ X n) (hp : ∀ m, (∀ n, p n m = 0) → m = 0)
    (j : ∀ n N, n ≤ N → X n →+ X N) (c : ℕ)
    (hj : ∀ n N (h : n ≤ N) x, j n N h x = 0 → (2 ^ c : ℕ) • x = 0)
    (hcompat : ∀ n N (h : n + 1 ≤ N) m,
      j n N (Nat.le_of_succ_le h) (p n m) = (2 : ℕ) • j (n + 1) N h (p (n + 1) m))
    (Sel : ∀ N, AddSubgroup (X N)) (e : ℕ) (hexp : ∀ N, ∀ s ∈ Sel N, (2 ^ e : ℕ) • s = 0)
    (m : M) (hm : ∀ n N (h : n ≤ N), j n N h (p n m) ∈ Sel N) : (2 ^ c : ℕ) • m = 0 := by
  -- `j_{n,N}(p_n m) = 2^k j_{n+k,N}(p_{n+k} m)` whenever `n + k ≤ N`
  have hshift : ∀ k n N (h : n + k ≤ N),
      j n N (le_trans (Nat.le_add_right n k) h) (p n m) = (2 ^ k : ℕ) • j (n + k) N h (p (n + k) m) := by
    intro k
    induction k with
    | zero => intro n N h; simp
    | succ k ih =>
      intro n N h
      have h' : n + k ≤ N := le_trans (Nat.le_add_right _ 1) h
      rw [ih n N h']
      have h1 : n + k + 1 ≤ N := h
      rw [hcompat (n + k) N h1 m, ← mul_smul, ← pow_succ]
      rfl
  refine hp _ fun n => ?_
  rw [map_nsmul]
  apply hj n (n + e) (Nat.le_add_right n e)
  rw [hshift e n (n + e) le_rfl]
  exact hexp _ _ (hm _ _ _)

/-! ## The receivers' field `zero_iff` -/

/-- **`zero_iff`** (tex 7777–7779, 1956–1957, 6886–6887; PROVED: assembly). For every constituent
`x` of the family at which `E^{(h(x))}` has Selmer corank zero, given
* `hcen` — the central specialization of the wedge (E.4): `u_x(0) = 0 ↔ z_x(0) ∈ M_tors`;
* `hsel` — the compact Selmer group is torsion (`CompactSelmerTorsion`);
* `hinj` — `DexpKerLeKummer`: `ker dexp ≤ K₂` (the dual exponential is injective on `L ⧸ K₂`).
  Supplied by lane (d)'s `dexpKerLeKummer_of_printed`, from Berger, Documenta Math. Extra Volume
  Kato (2003), Prop. II.5 and the remark after it (p. 116: the kernel of the dual exponential is
  `H¹_g` for de Rham `V`, any `p`) with Bloch–Kato, Example 3.11 (3.11.2) (`H¹_g = H¹_f` for
  abelian varieties). The kernel sentence is an unproved remark in a chapter whose standing
  hypothesis is crystalline; Prop. II.5 itself is stated for de Rham `V`. Kato's Lemma 14.18 does
  not apply at `p = 2`;
* `hK3` — (K3) at the centre: `dexp(loc z_x(0)) = 0 ↔ L_*(h) = 0`;
the receivers' field holds:
`∀ x, CorankZero E (fam.h x) → (central (charEval u x) = 0 ↔ L.Lstar (fam.h x) = 0)`. -/
theorem zero_iff_of_duality {N : ℕ} {E : WeierstrassCurve ℚ} {Lc : CentralNormalization E}
    {fam : BinaryFamily N} (u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2])
    (Mt : (Fin fam.b → ZMod 2) → Type v) (Lt : (Fin fam.b → ZMod 2) → Type w)
    [∀ x, AddCommGroup (Mt x)] [∀ x, Module ℤ_[2] (Mt x)] [∀ x, AddCommGroup (Lt x)]
    [∀ x, Module ℤ_[2] (Lt x)] (loc : ∀ x, Mt x →ₗ[ℤ_[2]] Lt x)
    (K₂ : ∀ x, Submodule ℤ_[2] (Lt x)) (dexp : ∀ x, Lt x →ₗ[ℤ_[2]] ℚ_[2]) (z : ∀ x, Mt x)
    (hcen : ∀ x, CorankZero E (fam.h x) →
      (central (charEval u x) = 0 ↔ z x ∈ Submodule.torsion ℤ_[2] (Mt x)))
    (hsel : ∀ x, CorankZero E (fam.h x) → CompactSelmerTorsion (loc x) (K₂ x))
    (hinj : ∀ x, CorankZero E (fam.h x) → DexpKerLeKummer (dexp x) (K₂ x))
    (hK3 : ∀ x, CorankZero E (fam.h x) →
      (dexp x (loc x (z x)) = 0 ↔ Lc.Lstar (fam.h x) = 0)) :
    ∀ x, CorankZero E (fam.h x) → (central (charEval u x) = 0 ↔ Lc.Lstar (fam.h x) = 0) := by
  intro x hx
  rw [hcen x hx, mem_torsion_iff_dexp_eq_zero (loc x) (K₂ x) (dexp x) (hsel x hx) (hinj x hx),
    hK3 x hx]

/-- **`zero_iff`, existential form** (PROVED: assembly). As `zero_iff_of_duality`, with the global
`H¹`, the local `H¹` at two, restriction, the Kummer image, the dual exponential and the central class
chosen separately at each corank-zero constituent (e.g. after a choice of local invariant maps). -/
theorem zero_iff_of_exists {N : ℕ} {E : WeierstrassCurve ℚ} {Lc : CentralNormalization E}
    {fam : BinaryFamily N} (u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2])
    (h : ∀ x, CorankZero E (fam.h x) →
      ∃ (Mt : Type v) (Lt : Type w) (_ : AddCommGroup Mt) (_ : Module ℤ_[2] Mt)
        (_ : AddCommGroup Lt) (_ : Module ℤ_[2] Lt) (loc : Mt →ₗ[ℤ_[2]] Lt)
        (K₂ : Submodule ℤ_[2] Lt) (dexp : Lt →ₗ[ℤ_[2]] ℚ_[2]) (z : Mt),
        (central (charEval u x) = 0 ↔ z ∈ Submodule.torsion ℤ_[2] Mt) ∧
        CompactSelmerTorsion loc K₂ ∧ DexpKerLeKummer dexp K₂ ∧
        (dexp (loc z) = 0 ↔ Lc.Lstar (fam.h x) = 0)) :
    ∀ x, CorankZero E (fam.h x) → (central (charEval u x) = 0 ↔ Lc.Lstar (fam.h x) = 0) := by
  intro x hx
  obtain ⟨Mt, Lt, _, _, _, _, loc, K₂, dexp, z, hcen, hsel, hinj, hK3⟩ := h x hx
  rw [hcen, mem_torsion_iff_dexp_eq_zero loc K₂ dexp hsel hinj, hK3]

end ZInQ.Manuscript.RC.Even.ZeroIff
