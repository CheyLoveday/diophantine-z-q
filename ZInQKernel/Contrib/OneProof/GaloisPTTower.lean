import ZInQKernel.Contrib.OneProof.GaloisLimitLayer
import ZInQKernel.Contrib.OneProof.GaloisCentralCore

/-! # From finite levels to the limit-level input

`FinSys` is an inverse system `X n` of finite groups of `2`-power exponent, with its
`ℤ_[2]`-module structures (`twoPowModule`) and the `ℤ_[2]`-module `L` = `lim X`. A morphism of
systems (`FinSys.Hom`) induces a `ℤ_[2]`-linear map of limits; levelwise exactness, injectivity
and surjectivity pass to the limit (Mittag-Leffler for finite groups).

`PTLevels` is the finite-level form of the Poitou–Tate and cone data along a tower
`M_n = E[2ⁿ]`: at level `n`
* `σ_n : Sel_n^∨ ↠ Ш¹_n^∨`, `θ_n : Ш¹_n^∨ ↪ H²(G_S, M_n)` with image `Ш²(M_n)` (Poitou–Tate
  duality), the localizations `resL_n`, `resR_n` to the finite places and to `ℝ`, and
  `γ_n = γL_n + γR_n` with `Im (resL, resR) = Ker γ` (Milne ADT I 4.10(b)) and `γL_n` onto;
* the long exact sequence of the positive cone `C⁺ = fib(RΓ(G_S, M_n) → RΓ(ℝ, M_n))`:
  `H⁰(G_S) → H⁰(ℝ) → H¹(C⁺) → H¹(G_S) → H¹(ℝ) → H²(C⁺) → H²(G_S) → H²(ℝ)`;
together with limit-level finiteness facts. **`PTLevels.toLimit`** produces `PTLimitData`.
-/

open Submodule ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-- An inverse system of finite groups of `2`-power exponent. -/
structure FinSys where
  X : ℕ → Type
  [ag : ∀ n, AddCommGroup (X n)]
  t : ∀ n, X (n + 1) →+ X n
  k : ℕ → ℕ
  hk : ∀ n (x : X n), (2 ^ k n : ℕ) • x = 0
  fin : ∀ n, Finite (X n)

namespace FinSys

attribute [instance] ag

variable (S T U : FinSys)

/-- The `ℤ_[2]`-module structure on a level. -/
@[instance_reducible]
def md (n : ℕ) : Module ℤ_[2] (S.X n) := twoPowModule (S.X n) (S.k n) (S.hk n)

attribute [local instance] md

lemma t_smul (n : ℕ) (r : ℤ_[2]) (x : S.X (n + 1)) : S.t n (r • x) = r • S.t n x :=
  map_smul_of_two_pow (S.t n) (S.hk (n + 1) x) r

/-- The limit. -/
abbrev L : Type := ↥(invLim S.X S.t)

/-- The `ℤ_[2]`-module structure on the limit. -/
instance lmod : Module ℤ_[2] S.L := invLimModule S.t_smul

/-- A morphism of systems. -/
structure Hom where
  f : ∀ n, S.X n →+ T.X n
  comm : ∀ n x, T.t n (f (n + 1) x) = f n (S.t n x)

variable {S T U}

/-- The induced map of limits. -/
def Hom.lim (φ : Hom S T) : S.L →ₗ[ℤ_[2]] T.L :=
  invLimLinearMap S.t_smul T.t_smul φ.f φ.comm (fun n r x => map_smul_of_two_pow _ (S.hk n x) r)

lemma Hom.lim_apply (φ : Hom S T) (x : S.L) (n : ℕ) :
    ((φ.lim x : T.L) : ∀ n, T.X n) n = φ.f n ((x : ∀ n, S.X n) n) := rfl

lemma Hom.lim_toAddMonoidHom (φ : Hom S T) (x : S.L) : φ.lim x = invLimMap φ.f φ.comm x := rfl

/-- Levelwise exactness passes to the limit. -/
theorem Hom.exact (φ : Hom S T) (ψ : Hom T U) (h : ∀ n, (ψ.f n).ker = (φ.f n).range) :
    LinearMap.ker ψ.lim = LinearMap.range φ.lim := by
  have := invLimMap_exact φ.f ψ.f φ.comm ψ.comm h S.fin
  ext y
  have h1 := congrArg (fun K : AddSubgroup T.L => y ∈ K) this
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range] at h1
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  exact Iff.of_eq h1

/-- Levelwise injectivity passes to the limit. -/
theorem Hom.injective (φ : Hom S T) (h : ∀ n, Function.Injective (φ.f n)) :
    Function.Injective φ.lim :=
  invLimMap_injective φ.f φ.comm h

/-- Levelwise surjectivity passes to the limit. -/
theorem Hom.surjective (φ : Hom S T) (h : ∀ n, Function.Surjective (φ.f n)) :
    Function.Surjective φ.lim :=
  invLimMap_surjective_of_finite_ker φ.f φ.comm h (fun n => by
    have := S.fin n
    exact Subtype.finite)

/-- A compatible family of elements lifting levelwise lifts to the limit. -/
theorem Hom.exists_preimage (φ : Hom S T) (y : T.L)
    (hy : ∀ n, (y : ∀ n, T.X n) n ∈ (φ.f n).range) : ∃ x, φ.lim x = y :=
  invLim_exists_preimage φ.f φ.comm (fun n => by
    have := S.fin n
    exact Subtype.finite) y hy

/-- The product system. -/
def prod (S T : FinSys) : FinSys where
  X n := S.X n × T.X n
  t n := (S.t n).prodMap (T.t n)
  k n := max (S.k n) (T.k n)
  hk n x := by
    have h1 : (2 ^ max (S.k n) (T.k n) : ℕ) • x.1 = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left (S.k n) (T.k n))
      rw [hd, pow_add, mul_comm, mul_nsmul, S.hk n]
    have h2 : (2 ^ max (S.k n) (T.k n) : ℕ) • x.2 = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right (S.k n) (T.k n))
      rw [hd, pow_add, mul_comm, mul_nsmul, T.hk n]
    exact Prod.ext h1 h2
  fin n := by
    have := S.fin n
    have := T.fin n
    infer_instance

end FinSys

open FinSys

/-- The finite-level Poitou–Tate and cone data (see the module docstring). -/
structure PTLevels where
  Sd : FinSys
  Shd : FinSys
  H2 : FinSys
  Lc : FinSys
  R2 : FinSys
  Z : FinSys
  σ : FinSys.Hom Sd Shd
  θ : FinSys.Hom Shd H2
  resL : FinSys.Hom H2 Lc
  resR : FinSys.Hom H2 R2
  γL : FinSys.Hom Lc Z
  γR : FinSys.Hom R2 Z
  σ_surj : ∀ n, Function.Surjective (σ.f n)
  θ_inj : ∀ n, Function.Injective (θ.f n)
  θ_range : ∀ n (y : H2.X n), (resL.f n y = 0 ∧ resR.f n y = 0) ↔ y ∈ (θ.f n).range
  γ_exact : ∀ n (a : Lc.X n) (b : R2.X n),
    γL.f n a + γR.f n b = 0 ↔ ∃ y, resL.f n y = a ∧ resR.f n y = b
  γL_surj : ∀ n, Function.Surjective (γL.f n)
  H0 : FinSys
  T0 : FinSys
  Pc : FinSys
  H1 : FinSys
  HR : FinSys
  H1Q : FinSys
  a0 : FinSys.Hom H0 T0
  aP : FinSys.Hom T0 Pc
  πP : FinSys.Hom Pc H1
  ρ : FinSys.Hom H1 HR
  δ : FinSys.Hom HR H1Q
  jQ : FinSys.Hom H1Q H2
  ex_T0 : ∀ n, (aP.f n).ker = (a0.f n).range
  ex_Pc : ∀ n, (πP.f n).ker = (aP.f n).range
  ex_H1 : ∀ n, (ρ.f n).ker = (πP.f n).range
  ex_HR : ∀ n, (δ.f n).ker = (ρ.f n).range
  ex_H1Q : ∀ n, (jQ.f n).ker = (δ.f n).range
  ex_H2 : ∀ n, (resR.f n).ker = (jQ.f n).range
  /-- `lim_n H⁰(G_S, M_n) = 0` (transitions eventually kill the finite global torsion) -/
  H0_trivial : ∀ x : H0.L, x = 0
  fin₂ : Finite Sd.L
  finLoc : Finite Lc.L
  finR : Finite R2.L
  fin₅ : Finite Z.L
  finHR : Finite HR.L
  finTors : Finite (torsion ℤ_[2] H1.L)
  gEq : flen Z.L = flen (torsion ℤ_[2] H1.L)
  torsFree : torsion ℤ_[2] T0.L = ⊥

namespace PTLevels

variable (D : PTLevels)

/-- `res = (resL, resR)` on the limit. -/
def res : D.H2.L →ₗ[ℤ_[2]] D.Lc.L × D.R2.L := LinearMap.prod D.resL.lim D.resR.lim

/-- `γ` on the limit. -/
def γ : D.Lc.L × D.R2.L →ₗ[ℤ_[2]] D.Z.L :=
  D.γL.lim ∘ₗ LinearMap.fst ℤ_[2] _ _ + D.γR.lim ∘ₗ LinearMap.snd ℤ_[2] _ _

/-- `ψ = θ ∘ σ`. -/
def ψ : D.Sd.L →ₗ[ℤ_[2]] D.H2.L := D.θ.lim ∘ₗ D.σ.lim

lemma res_apply (y : D.H2.L) : D.res y = (D.resL.lim y, D.resR.lim y) := rfl

lemma γ_apply (a : D.Lc.L) (b : D.R2.L) : D.γ (a, b) = D.γL.lim a + D.γR.lim b := rfl

lemma eval_eq_zero {S : FinSys} {z : S.L} (h : z = 0) (n : ℕ) : (z : ∀ n, S.X n) n = 0 := by
  rw [h]
  rfl

theorem ψ_range : LinearMap.range D.ψ = LinearMap.ker D.res := by
  have hσ := D.σ.surjective D.σ_surj
  rw [ψ, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hσ)]
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker, res_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨x, rfl⟩
    constructor
    · apply Subtype.ext
      funext n
      exact ((D.θ_range n _).mpr ⟨_, rfl⟩).1
    · apply Subtype.ext
      funext n
      exact ((D.θ_range n _).mpr ⟨_, rfl⟩).2
  · rintro ⟨h1, h2⟩
    exact D.θ.exists_preimage y fun n =>
      (D.θ_range n _).mp ⟨eval_eq_zero h1 n, eval_eq_zero h2 n⟩

/-- The level map `H² → Lc × R2`. -/
def resPair : FinSys.Hom D.H2 (D.Lc.prod D.R2) where
  f n := (D.resL.f n).prod (D.resR.f n)
  comm n x := Prod.ext (D.resL.comm n x) (D.resR.comm n x)

theorem res_range : LinearMap.range D.res = LinearMap.ker D.γ := by
  ext ⟨a, b⟩
  rw [LinearMap.mem_range, LinearMap.mem_ker, γ_apply]
  constructor
  · rintro ⟨y, hy⟩
    rw [res_apply, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    apply Subtype.ext
    funext n
    exact (D.γ_exact n _ _).mpr ⟨_, rfl, rfl⟩
  · intro h
    have hn : ∀ n, D.γL.f n ((a : ∀ n, D.Lc.X n) n) + D.γR.f n ((b : ∀ n, D.R2.X n) n) = 0 :=
      fun n => eval_eq_zero h n
    let ab : (D.Lc.prod D.R2).L := ⟨fun n => ((a : ∀ n, D.Lc.X n) n, (b : ∀ n, D.R2.X n) n),
      fun n => Prod.ext (invLim_compat a n) (invLim_compat b n)⟩
    obtain ⟨y, hy⟩ := D.resPair.exists_preimage ab fun n => by
      obtain ⟨y, h1, h2⟩ := (D.γ_exact n _ _).mp (hn n)
      exact ⟨y, Prod.ext h1 h2⟩
    refine ⟨y, ?_⟩
    rw [res_apply, Prod.mk.injEq]
    constructor
    · apply Subtype.ext
      funext n
      exact congrArg (fun z : (D.Lc.prod D.R2).L => (z.1 n).1) hy
    · apply Subtype.ext
      funext n
      exact congrArg (fun z : (D.Lc.prod D.R2).L => (z.1 n).2) hy

theorem γloc_surj : Function.Surjective (D.γ ∘ₗ LinearMap.inl ℤ_[2] D.Lc.L D.R2.L) := by
  intro z
  obtain ⟨x, hx⟩ := D.γL.surjective D.γL_surj z
  exact ⟨x, by simp [γ, hx]⟩

/-- `π : P → ker ρ`. -/
def πK : D.Pc.L →ₗ[ℤ_[2]] LinearMap.ker D.ρ.lim :=
  D.πP.lim.codRestrict _ fun x => by
    rw [LinearMap.mem_ker, ← LinearMap.mem_ker, FinSys.Hom.exact D.πP D.ρ D.ex_H1]
    exact ⟨x, rfl⟩

/-- `j₁ : HR1 ⧸ ρ → H2p`. -/
def j₁ : (D.HR.L ⧸ LinearMap.range D.ρ.lim) →ₗ[ℤ_[2]] D.H1Q.L :=
  (LinearMap.range D.ρ.lim).liftQ D.δ.lim (by rw [← FinSys.Hom.exact D.ρ D.δ D.ex_HR])

/-- **The limit-level input.** -/
def toLimit : PTLimitData where
  X₂ := D.Sd.L
  X₃ := D.H2.L
  Xloc := D.Lc.L
  XR := D.R2.L
  X₅ := D.Z.L
  ψ := D.ψ
  res := D.res
  γ := D.γ
  ψ_range := D.ψ_range
  res_range := D.res_range
  γloc_surj := D.γloc_surj
  fin₂ := D.fin₂
  finLoc := D.finLoc
  finR := D.finR
  fin₅ := D.fin₅
  M := D.H1.L
  HR1 := D.HR.L
  ρ := D.ρ.lim
  finHR1 := D.finHR
  finTors := D.finTors
  gEq := D.gEq
  Tp := D.T0.L
  P := D.Pc.L
  a := D.aP.lim
  π := D.πK
  exa := by
    rw [← LinearMap.ker_eq_bot, FinSys.Hom.exact D.a0 D.aP D.ex_T0, LinearMap.range_eq_bot]
    ext x
    rw [D.H0_trivial x, map_zero]
    rfl
  exaπ := by
    rw [πK, LinearMap.ker_codRestrict, FinSys.Hom.exact D.aP D.πP D.ex_Pc]
  exπ := by
    rintro ⟨y, hy⟩
    rw [FinSys.Hom.exact D.πP D.ρ D.ex_H1] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  torsFree := D.torsFree
  H2p := D.H1Q.L
  j₁ := D.j₁
  j₂ := D.jQ.lim
  exj₁ := by
    rw [← LinearMap.ker_eq_bot, j₁, Submodule.ker_liftQ_eq_bot']
    exact (FinSys.Hom.exact D.ρ D.δ D.ex_HR).symm
  exj₁₂ := by
    rw [j₁, Submodule.range_liftQ, FinSys.Hom.exact D.δ D.jQ D.ex_H1Q]
  exj₂₃ := by
    have h : LinearMap.snd ℤ_[2] D.Lc.L D.R2.L ∘ₗ D.res = D.resR.lim := by
      ext x : 1
      rfl
    change LinearMap.range D.jQ.lim = LinearMap.ker (LinearMap.snd ℤ_[2] D.Lc.L D.R2.L ∘ₗ D.res)
    rw [h, FinSys.Hom.exact D.jQ D.resR D.ex_H2]

end PTLevels

end ZInQ.Contrib.GaloisPT
