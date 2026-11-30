import ZInQKernel.Contrib.OneProof.MjTorsionFreeBase
import ZInQKernel.Contrib.OneProof.AbelianTwistInvariants
import ZInQKernel.Contrib.OneProof.CoefficientTorsionLimit

/-! # Torsion-freeness of `Mj`: assembly

Manuscript argument (localization away from two of `Mj` is torsion-free): an `a`-torsion
element of `H = lim_k H¹(Y, j_*F_k)` comes from the invariants `H⁰(G, M ⊗ Λ/a)` of the
coefficient quotient, whose rationalization `(V ⊗ W)^G` vanishes because `G` acts on the
coefficient `W = (Λ/a)[1/2](κ⁻¹)(χ)` through `Gal(F/ℚ)`, `F = ℚ(√h)(μ_{2^∞})`, while
`V^{G_F} = 0` (Ribet).

* `RibetVanishing σ H` — the literature input (Ribet, Theorem 3), stated for a given action
  `σ` of `G` on `V` and subgroup `H`; `RibetVanishing.mono` passes to larger subgroups
  (`G_F ⊇ Gal(k̄/k(μ_∞))` for `F ⊆ k(μ_∞)`).
* `tensor_invariants_eq_zero`: if a subgroup `H` acts trivially on `W` and `V^H = 0`, then
  `(V ⊗ W)^G = 0` (indeed `(V ⊗ W)^H = 0`).
* `CoeffSequenceData T a`: the coefficient sequences `X_k →a X_k` on `H¹(Y, j_*·)` with
  kernels `K_k` (pro-zero) and cokernels `C_k` (finite `H⁰`), as levelwise data on the tower.
* **`mj_noZeroSMulDivisors_of_coeff`**: `NoZeroSMulDivisors R (R ⊗[O] T.limHj1)` from the
  coefficient data and a finitely generated `ℤ₂`-module `N` (`= H⁰(G, M ⊗ Λ/a)`) receiving
  `lim_k H⁰(C_k)` injectively in its invariants, with `ker (N → N') ⊆ torsion` and
  `N'^G = 0`.
* **`mj_noZeroSMulDivisors_of_ribet`**: the same with `N' = V ⊗[ℚ₂] W` and `N'^G = 0`
  derived from `RibetVanishing` and the triviality of the action of `G_F` on `W`.
-/

universe u v w₁ w₂ w₃

open TensorProduct

noncomputable section

namespace ZInQ.Contrib.MjTorsionFree

section Ribet

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V]

/-- **Ribet's vanishing, consumed form**: `V^H = 0` for the action `σ` of `G` on `V`.

Literature input: K. A. Ribet, *Appendix: Torsion points of abelian varieties in cyclotomic
extensions*, in N. Katz and S. Lang, *Finiteness theorems in geometric classfield theory*,
L'Enseignement Math. 27 (1981), p. 315. Setting: k a number field; K the field obtained by
adjoining to k all roots of unity in k̄; A an abelian variety over k; H = Gal(k̄/K).
"THEOREM 1. The torsion subgroup A(K)_tors of A(K) is finite."
"THEOREM 3. For each prime p, we have V_p^H = 0." (V_p the ℚ_p-adic Tate module.)
Used with `A = E` base-changed to `k = ℚ(√h)`, `p = 2`, `V = V₂(E)`. -/
def RibetVanishing (σ : G → V →+ V) (H : Subgroup G) : Prop :=
  ∀ v : V, (∀ h ∈ H, σ h v = v) → v = 0

/-- Vanishing for `H` gives vanishing for every larger subgroup. -/
lemma RibetVanishing.mono {σ : G → V →+ V} {H H' : Subgroup G} (hH : H ≤ H')
    (h : RibetVanishing σ H) : RibetVanishing σ H' :=
  fun v hv => h v (fun g hg => hv g (hH hg))

end Ribet

section Twist

variable {k : Type*} [Field k] {G : Type*} [Group G] {V : Type*} {W : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- **`(V ⊗ W)^G = 0`** when a subgroup `H` acts trivially on `W` and `V^H = 0`. -/
theorem tensor_invariants_eq_zero (σV : G → V →ₗ[k] V) (σW : G → W →ₗ[k] W) (H : Subgroup G)
    (hW : ∀ h ∈ H, σW h = LinearMap.id)
    (hV : RibetVanishing (fun g => (σV g).toAddMonoidHom) H) (t : V ⊗[k] W)
    (ht : ∀ g, TensorProduct.map (σV g) (σW g) t = t) : t = 0 :=
  map_invariants_eq_zero (H : Set G) σV σW hW (fun v hv => hV v hv) t (fun c _ => ht c)

end Twist

section Coeff

variable {O : Type u} [CommRing O]

/-- **Coefficient sequences on the tower**: for `a ∈ O`, the sequences `X_k →a X_k`
(`X_k = F_k`) give, on `H¹(Y, j_*·)`, groups `I_k = H¹(aX_k)`, `K_k = H¹(ker a)`,
`C_k = H⁰(coker a)` with `H¹(X) → H¹(aX) → H¹(X)` composing to `a`, exactness at `H¹(X)`
and `H¹(aX)`, naturality for the transitions, pro-zero `K`, and finite `C_k`. -/
structure CoeffSequenceData (T : ZInQ.Manuscript.RC.IwasawaLimit.K16Tower.{u, v} O) (a : O) where
  /-- `H¹(aX_k)` -/
  I : ℕ → Type w₁
  /-- `H¹(ker a)` -/
  K : ℕ → Type w₂
  /-- `H⁰(coker a)` -/
  C : ℕ → Type w₃
  [instI : ∀ n, AddCommGroup (I n)]
  [instK : ∀ n, AddCommGroup (K n)]
  [instC : ∀ n, AddCommGroup (C n)]
  [finC : ∀ n, Finite (C n)]
  tI : ∀ n, I (n + 1) →+ I n
  tK : ∀ n, K (n + 1) →+ K n
  tC : ∀ n, C (n + 1) →+ C n
  p : ∀ n, (T.E n).Hj1 →+ I n
  j : ∀ n, I n →+ (T.E n).Hj1
  kk : ∀ n, K n →+ (T.E n).Hj1
  δ : ∀ n, C n →+ I n
  hμ : ∀ n x, j n (p n x) = a • x
  hpk : ∀ n x, p n x = 0 → ∃ y, kk n y = x
  hjδ : ∀ n i, j n i = 0 → ∃ c, δ n c = i
  hp : ∀ n x, tI n (p (n + 1) x) = p n (T.pHj1 n x)
  hk : ∀ n y, T.pHj1 n (kk (n + 1) y) = kk n (tK n y)
  hδ : ∀ n c, tI n (δ (n + 1) c) = δ n (tC n c)
  hpro : ∀ n, ∃ m, ∀ y : K (n + m), iterT tK m n y = 0

attribute [instance] CoeffSequenceData.instI CoeffSequenceData.instK CoeffSequenceData.instC
  CoeffSequenceData.finC

variable {T : ZInQ.Manuscript.RC.IwasawaLimit.K16Tower.{u, v} O} {a : O}

/-- Compatible families of `C`: `lim_k H⁰(coker a)`. -/
def CoeffSequenceData.compatC (D : CoeffSequenceData.{u, v, w₁, w₂, w₃} T a) :
    AddSubgroup (∀ n, D.C n) where
  carrier := {c | ∀ n, D.tC n (c (n + 1)) = c n}
  zero_mem' := fun n => map_zero _
  add_mem' := fun {x y} hx hy n => by
    change D.tC n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  neg_mem' := fun {x} hx n => by
    change D.tC n (-x (n + 1)) = -x n
    rw [map_neg, hx n]

/-- The `a`-torsion of `lim H¹(Y, j_*F_k)` is killed by whatever kills `lim H⁰(coker a)`. -/
theorem CoeffSequenceData.torsion (D : CoeffSequenceData.{u, v, w₁, w₂, w₃} T a) (M : ℕ)
    (hC : ∀ c ∈ D.compatC, ∀ n, M • c n = 0) (x : ∀ k, (T.E k).Hj1)
    (hx : ∀ k, T.pHj1 k (x (k + 1)) = x k) (hax : ∀ k, a • x k = 0) :
    ∀ k, M • x k = 0 :=
  torsion_of_coeff_sequence (X := fun k => (T.E k).Hj1) (fun n => (T.pHj1 n).toAddMonoidHom)
    D.tI D.tK D.tC D.p D.j D.kk D.δ (fun n => AddMonoidHom.mk' (fun x : (T.E n).Hj1 => a • x) (smul_add a)) D.hμ
    D.hpk D.hjδ D.hp D.hk D.hδ D.hpro M (fun c hc => hC c hc) x hx hax

end Coeff

section Assembly

variable {O : Type u} [CommRing O] (R : Type*) [CommRing R] [Algebra O R] [Module.Flat O R]
  [IsDomain R] [IsDiscreteValuationRing R]
  {T : ZInQ.Manuscript.RC.IwasawaLimit.K16Tower.{u, v} O} {a : O}

/-- **Torsion-freeness of `Mj = R ⊗[O] T.limHj1`** from the coefficient sequences and the
degree-zero input: a finitely generated `ℤ₂`-module `N` (`H⁰(G, M ⊗ Λ/a)` as a module with
its `G`-action `σ`) into whose invariants `lim_k H⁰(coker a)` injects (`φ`), an equivariant
`ι : N → N'` with torsion kernel (rationalization), and `N'^G = 0`. -/
theorem mj_noZeroSMulDivisors_of_coeff (ha : Irreducible (algebraMap O R a))
    (h2 : IsUnit (2 : R)) (D : CoeffSequenceData.{u, v, w₁, w₂, w₃} T a)
    {G : Type*} {N : Type*} {N' : Type*} [AddCommGroup N] [Module ℤ_[2] N]
    [Module.Finite ℤ_[2] N] [AddCommGroup N'] [Module ℚ_[2] N']
    (σ : G → N →ₗ[ℤ_[2]] N) (σ' : G → N' →ₗ[ℚ_[2]] N') (ι : N →+ N')
    (hι : ∀ g m, ι (σ g m) = σ' g (ι m))
    (hker : ∀ m, ι m = 0 → ∃ r : ℤ_[2], r ≠ 0 ∧ r • m = 0)
    (hN' : ∀ v, (∀ g, σ' g v = v) → v = 0)
    (φ : D.compatC →+ N) (hφ : Function.Injective φ) (hφfix : ∀ c, φ c ∈ fixedSubmodule σ) :
    NoZeroSMulDivisors R (R ⊗[O] T.limHj1) := by
  obtain ⟨k, hk⟩ := exists_two_pow_smul_eq_zero_of_fixed_of_finite_linear σ σ' ι hι hker hN'
  have hC : ∀ c ∈ D.compatC, ∀ n, (2 ^ k : ℕ) • c n = 0 := by
    intro c hc n
    have h0 : φ ((2 ^ k : ℕ) • ⟨c, hc⟩) = 0 := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat]
      exact hk _ (hφfix _)
    have h1 : (2 ^ k : ℕ) • (⟨c, hc⟩ : D.compatC) = 0 := hφ (h0.trans (map_zero φ).symm)
    exact congrFun (congrArg (fun y : D.compatC => (y : ∀ n, D.C n)) h1) n
  refine mj_noZeroSMulDivisors R T a ha h2 k (fun x hx hax n => ?_)
  rw [← Nat.cast_ofNat (R := O), ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact D.torsion (2 ^ k) hC x hx hax n

/-- **Torsion-freeness of `Mj` via Ribet**: as `mj_noZeroSMulDivisors_of_coeff` with
`N' = V ⊗[ℚ₂] W` (`V = V₂(E)` with the twisted Galois action, `W = (Λ/a)[1/2](κ⁻¹)`), where
`N'^G = 0` follows from `RibetVanishing` for `V` on a subgroup `H` (`G_F`) acting trivially
on `W`. -/
theorem mj_noZeroSMulDivisors_of_ribet (ha : Irreducible (algebraMap O R a))
    (h2 : IsUnit (2 : R)) (D : CoeffSequenceData.{u, v, w₁, w₂, w₃} T a)
    {G : Type*} [Group G] {N : Type*} [AddCommGroup N] [Module ℤ_[2] N]
    [Module.Finite ℤ_[2] N] {V W : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    [AddCommGroup W] [Module ℚ_[2] W]
    (σ : G → N →ₗ[ℤ_[2]] N) (σV : G → V →ₗ[ℚ_[2]] V) (σW : G → W →ₗ[ℚ_[2]] W)
    (H : Subgroup G) (hW : ∀ h ∈ H, σW h = LinearMap.id)
    (hV : RibetVanishing (fun g => (σV g).toAddMonoidHom) H)
    (ι : N →+ V ⊗[ℚ_[2]] W)
    (hι : ∀ g m, ι (σ g m) = TensorProduct.map (σV g) (σW g) (ι m))
    (hker : ∀ m, ι m = 0 → ∃ r : ℤ_[2], r ≠ 0 ∧ r • m = 0)
    (φ : D.compatC →+ N) (hφ : Function.Injective φ) (hφfix : ∀ c, φ c ∈ fixedSubmodule σ) :
    NoZeroSMulDivisors R (R ⊗[O] T.limHj1) :=
  mj_noZeroSMulDivisors_of_coeff R ha h2 D σ (fun g => TensorProduct.map (σV g) (σW g)) ι hι
    hker (fun t ht => tensor_invariants_eq_zero σV σW H hW hV t ht) φ hφ hφfix

end Assembly

end ZInQ.Contrib.MjTorsionFree
