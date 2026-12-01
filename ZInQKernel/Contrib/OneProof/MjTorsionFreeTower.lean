import ZInQKernel.Contrib.OneProof.MjTorsionFreeAssembly
import ZInQKernel.Contrib.OneProof.ProZeroOfFiniteLimit
import ZInQKernel.Contrib.OneProof.RC.Even.K16ConeData

/-! # Torsion-freeness of `Mj` through `Mfull`: the generic tower form

The coefficient argument is run on the `U`-tower `H¹(U, X_k)` (where `H¹(U, −)` is a genuine
δ-functor) instead of `H¹(Y, j_*X_k)`, and transferred to `Mj` along the injective map
`f₁ : Mj → Mfull` of the cone data.

* `TowerCoeffData X tX a`: for an inverse tower `(X k, tX k)` of `O`-modules and `a ∈ O`, the
  coefficient sequences `0 → K_k → X_k → I_k → 0`, `0 → I_k → X_k → C_k → 0` (`X_k →a X_k`
  factored through its image) on `H¹`, with `H⁰(C_k)` finite and `K` pro-zero. The pro-zero
  hypothesis can be given as "finite levels with zero limit" (`TowerCoeffData.ofLimitZero`
  input `proZero_of_limit_zero`).
* `TowerCoeffData.torsion`: the `a`-torsion of `lim_k H¹` is killed by whatever kills
  `lim_k H⁰(C_k)`.
* `noZeroSMulDivisors_seqLim_of_coeff`: `NoZeroSMulDivisors R (R ⊗[O] seqLim tX)` for `R` a DVR,
  flat over `O`, `2` a unit, `a` a uniformizer, if `lim H⁰(C_k)` has bounded `2`-exponent.
* `fixed_two_pow_of_rational`: bounded exponent of the invariants without finite generation:
  if `ι : N → N'` is equivariant, `N'^G = 0`, and `ker ι` is killed by `2^e`, then `N^G` is
  killed by `2^e`.
* **`K16ConeData.noZeroSMulDivisors_Mj`**: `NoZeroSMulDivisors R C.Mfull → NoZeroSMulDivisors R C.Mj`
  for any cone data `C` (via the injective `C.f₁`).
* `exists_uniformizer_image`: a uniformizer of `R` in the image of `O`, up to a unit.
-/

universe u v w₁ w₂ w₃

open TensorProduct ZInQ.Manuscript.RC.IwasawaLimit

noncomputable section

namespace ZInQ.Contrib.MjTorsionFree

section Transfer

/-- **`Mj` is torsion-free if `Mfull` is**, along the injective `f₁ : Mj → Mfull`. -/
theorem _root_.ZInQ.Manuscript.RC.Even.K16ConeData.noZeroSMulDivisors_Mj {R : Type} [CommRing R]
    (C : ZInQ.Manuscript.RC.Even.K16ConeData R) [NoZeroSMulDivisors R C.Mfull] :
    NoZeroSMulDivisors R C.Mj :=
  Function.Injective.noZeroSMulDivisors C.f₁ C.hf₁ (map_zero _) (fun c x => map_smul C.f₁ c x)

end Transfer

section Tower

variable {O : Type u} [CommRing O]

/-- **Coefficient sequences on a tower**: `X : ℕ → Type` with `O`-module structures and
transitions `tX`; for `a ∈ O`, the groups `I_k = H¹(aX_k)`, `K_k = H¹(ker a)`,
`C_k = H⁰(coker a)` with `H¹(X) → H¹(aX) → H¹(X)` composing to `a`, exactness at `H¹(X)` and
`H¹(aX)`, naturality, pro-zero `K` and finite `C`. -/
structure TowerCoeffData (X : ℕ → Type w₁) [∀ n, AddCommGroup (X n)] [∀ n, Module O (X n)]
    (tX : ∀ n, X (n + 1) →ₗ[O] X n) (a : O) where
  /-- `H¹(aX_k)` -/
  I : ℕ → Type w₂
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
  p : ∀ n, X n →+ I n
  j : ∀ n, I n →+ X n
  kk : ∀ n, K n →+ X n
  δ : ∀ n, C n →+ I n
  hμ : ∀ n x, j n (p n x) = a • x
  hpk : ∀ n x, p n x = 0 → ∃ y, kk n y = x
  hjδ : ∀ n i, j n i = 0 → ∃ c, δ n c = i
  hp : ∀ n x, tI n (p (n + 1) x) = p n (tX n x)
  hk : ∀ n y, tX n (kk (n + 1) y) = kk n (tK n y)
  hδ : ∀ n c, tI n (δ (n + 1) c) = δ n (tC n c)
  hpro : ∀ n, ∃ m, ∀ y : K (n + m), iterT tK m n y = 0

attribute [instance] TowerCoeffData.instI TowerCoeffData.instK TowerCoeffData.instC
  TowerCoeffData.finC

variable {X : ℕ → Type w₁} [∀ n, AddCommGroup (X n)] [∀ n, Module O (X n)]
  {tX : ∀ n, X (n + 1) →ₗ[O] X n} {a : O}

omit [∀ n, Module O (X n)] in
/-- `iterT` and `iterT'` agree. -/
theorem iterT_eq_iterT' {A : ℕ → Type w₂} [∀ n, AddCommGroup (A n)] (t : ∀ n, A (n + 1) →+ A n) :
    ∀ m n (y : A (n + m)), iterT t m n y = iterT' t m n y
  | 0, _, _ => rfl
  | m + 1, n, y => iterT_eq_iterT' t m n (t (n + m) y)

/-- **Pro-zero from finite levels with zero limit** (in the form `TowerCoeffData.hpro` asks). -/
theorem hpro_of_limit_zero {A : ℕ → Type w₂} [∀ n, AddCommGroup (A n)] [∀ n, Finite (A n)]
    (t : ∀ n, A (n + 1) →+ A n)
    (hlim : ∀ x : ∀ k, A k, (∀ k, t k (x (k + 1)) = x k) → ∀ k, x k = 0) :
    ∀ n, ∃ m, ∀ y : A (n + m), iterT t m n y = 0 := by
  intro n
  obtain ⟨m, hm⟩ := proZero_of_limit_zero t hlim n
  exact ⟨m, fun y => (iterT_eq_iterT' t m n y).trans (hm y)⟩

/-- Compatible families of `C`: `lim_k H⁰(coker a)`. -/
def TowerCoeffData.compatC (D : TowerCoeffData.{u, w₁, w₂, w₃} X tX a) :
    AddSubgroup (∀ n, D.C n) where
  carrier := {c | ∀ n, D.tC n (c (n + 1)) = c n}
  zero_mem' := fun n => map_zero _
  add_mem' := fun {x y} hx hy n => by
    change D.tC n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  neg_mem' := fun {x} hx n => by
    change D.tC n (-x (n + 1)) = -x n
    rw [map_neg, hx n]

/-- **The `a`-torsion of `lim_k H¹` is killed by whatever kills `lim_k H⁰(coker a)`.** -/
theorem TowerCoeffData.torsion (D : TowerCoeffData.{u, w₁, w₂, w₃} X tX a) (M : ℕ)
    (hC : ∀ c ∈ D.compatC, ∀ n, M • c n = 0) (x : ∀ k, X k)
    (hx : ∀ k, tX k (x (k + 1)) = x k) (hax : ∀ k, a • x k = 0) : ∀ k, M • x k = 0 :=
  torsion_of_coeff_sequence (X := X) (fun n => (tX n).toAddMonoidHom)
    D.tI D.tK D.tC D.p D.j D.kk D.δ (fun n => AddMonoidHom.mk' (fun x : X n => a • x) (smul_add a))
    D.hμ D.hpk D.hjδ D.hp D.hk D.hδ D.hpro M (fun c hc => hC c hc) x hx hax

variable (R : Type*) [CommRing R] [Algebra O R] [Module.Flat O R] [IsDomain R]
  [IsDiscreteValuationRing R]

/-- **`R ⊗[O] lim_k X_k` is torsion-free** if `lim_k H⁰(coker a)` has bounded `2`-exponent. -/
theorem noZeroSMulDivisors_seqLim_of_coeff (ha : Irreducible (algebraMap O R a))
    (h2 : IsUnit (2 : R)) (D : TowerCoeffData.{u, w₁, w₂, w₃} X tX a) (e : ℕ)
    (hC : ∀ c ∈ D.compatC, ∀ n, (2 ^ e : ℕ) • c n = 0) :
    NoZeroSMulDivisors R (R ⊗[O] seqLim tX) :=
  noZeroSMulDivisors_baseChange (H := seqLim tX) a ha h2 e
    (seqLim_smul_eq_zero (A := X) tX a _ (fun x hx hax n => by
      rw [← Nat.cast_ofNat (R := O), ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      exact D.torsion (2 ^ e) hC x hx hax n))

/-- The same with the bound coming from an injection of `lim H⁰(coker a)` into the invariants
of a group whose invariants are killed by `2^e`. -/
theorem noZeroSMulDivisors_seqLim_of_inj (ha : Irreducible (algebraMap O R a))
    (h2 : IsUnit (2 : R)) (D : TowerCoeffData.{u, w₁, w₂, w₃} X tX a) {N : Type*}
    [AddCommGroup N] (Nfix : AddSubgroup N) (e : ℕ) (hN : ∀ m ∈ Nfix, (2 ^ e : ℕ) • m = 0)
    (φ : D.compatC →+ N) (hφ : Function.Injective φ) (hφfix : ∀ c, φ c ∈ Nfix) :
    NoZeroSMulDivisors R (R ⊗[O] seqLim tX) := by
  refine noZeroSMulDivisors_seqLim_of_coeff R ha h2 D e (fun c hc n => ?_)
  have h1 : (2 ^ e : ℕ) • (⟨c, hc⟩ : D.compatC) = 0 :=
    hφ (by rw [map_nsmul, map_zero]; exact hN _ (hφfix _))
  exact congrFun (congrArg (fun y : D.compatC => (y : ∀ n, D.C n)) h1) n

end Tower

section Invariants

/-- **Bounded exponent of the invariants, without finite generation**: if `ι : N → N'` is
equivariant, `N'^G = 0`, and `ker ι` is killed by `2^e`, then every `G`-fixed element of `N` is
killed by `2^e`. -/
theorem fixed_two_pow_of_rational {G N N' : Type*} [AddCommGroup N] [AddCommGroup N']
    (σ : G → N →+ N) (σ' : G → N' →+ N') (ι : N →+ N') (hι : ∀ g m, ι (σ g m) = σ' g (ι m))
    (hN' : ∀ v, (∀ g, σ' g v = v) → v = 0) (e : ℕ)
    (hker : ∀ m, ι m = 0 → (2 ^ e : ℕ) • m = 0) (m : N) (hm : ∀ g, σ g m = m) :
    (2 ^ e : ℕ) • m = 0 :=
  hker m (hN' _ (fun g => by rw [← hι, hm]))

/-- The `G`-fixed subgroup. -/
def fixedAddSubgroup {G N : Type*} [AddCommGroup N] (σ : G → N →+ N) : AddSubgroup N where
  carrier := {m | ∀ g, σ g m = m}
  zero_mem' := fun g => map_zero _
  add_mem' := fun {x y} hx hy g => by
    change σ g (x + y) = x + y
    rw [map_add, hx g, hy g]
  neg_mem' := fun {x} hx g => by
    change σ g (-x) = -x
    rw [map_neg, hx g]

end Invariants

section Uniformizer

/-- **A uniformizer from `O`**: if every element of the DVR `R` is a unit times the image of an
element of `O`, some `a ∈ O` maps to a uniformizer. -/
theorem exists_uniformizer_image {O R : Type*} [CommRing O] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra O R]
    (hsurj : ∀ r : R, ∃ (o : O) (w : Rˣ), r = (w : R) * algebraMap O R o) :
    ∃ a : O, Irreducible (algebraMap O R a) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨o, w, hw⟩ := hsurj ϖ
  refine ⟨o, ?_⟩
  have : algebraMap O R o = ((w⁻¹ : Rˣ) : R) * ϖ := by
    rw [hw, ← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact (irreducible_isUnit_mul (Units.isUnit _)).2 hϖ

end Uniformizer

end ZInQ.Contrib.MjTorsionFree
