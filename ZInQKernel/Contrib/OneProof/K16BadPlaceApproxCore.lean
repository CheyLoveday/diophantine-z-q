import ZInQKernel.Contrib.OneProof.IwasawaLimitConeLimits

/-!
# K16 bad places: approximate identifications of inverse systems (generic algebra)

At an old bad prime the level modules `W ⧸ 2ⁿW` are compared with the free coordinate model
`W̄ ⧸ 2ⁿW̄` (`W̄ = W ⧸ W_tors`) only *up to bounded `2`-power torsion*: the comparison maps are
surjective and their kernels are killed by `2 ^ torsExp W`, uniformly in `n`. This file packages
such comparisons and the snake-lemma consequences for kernels and cokernels of compatible
endomorphisms.

Over a commutative ring `O`, for inverse systems `A, B : ℕ → Type` with transitions `vA`, `vB`:

* **`ApproxLevelIso vA vB a b`**: maps `f n : A n →ₗ B n` commuting with the transitions
  (`natural`), whose kernels are killed by `2 ^ a` (`ker_two_pow`) and whose cokernels are killed
  by `2 ^ b` (`coker_two_pow`: every `2 ^ b • y` is in the image). `ApproxLevelIso.mono` weakens
  the exponents, `ApproxLevelIso.ofSurjective` is the case of surjective maps (`b = 0`).
* **`ApproxConeIso vA vB ψ φ c a b`**: an `ApproxLevelIso` intertwining endomorphisms `ψ n` and
  `φ n` up to a unit: `f n (ψ n x) = c • φ n (f n x)` (`cone`; `c = -1` is the case
  `Φ - 1 ↦ -cycConeN`).
* Snake lemma, uniformly in `n`:
  - **`ApproxConeIso.kerMap`**, **`ApproxConeIso.kerApprox`**: the induced maps
    `ker ψ n → ker φ n` form an `ApproxLevelIso (kerTrans vA ψ hψ) (kerTrans vB φ hφ) a (a + b)`;
  - **`ApproxConeIso.cokMap`**, **`ApproxConeIso.cokApprox`**: the induced maps
    `coker ψ n → coker φ n` form an `ApproxLevelIso (cokTrans vA ψ hψ) (cokTrans vB φ hφ)
    (a + b) b`.
  The transition maps are exactly L3's `kerTrans` / `cokTrans`.
-/

universe u v w

noncomputable section

open ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone

section Approx

variable {O : Type u} [CommRing O] {A : ℕ → Type v} {B : ℕ → Type w}
  [∀ n, AddCommGroup (A n)] [∀ n, Module O (A n)] [∀ n, AddCommGroup (B n)]
  [∀ n, Module O (B n)]

/-- **An approximate identification of inverse systems**: level maps commuting with the
transitions, with kernels killed by `2 ^ a` and cokernels killed by `2 ^ b`, uniformly in `n`. -/
structure ApproxLevelIso (vA : ∀ n, A (n + 1) →ₗ[O] A n) (vB : ∀ n, B (n + 1) →ₗ[O] B n)
    (a b : ℕ) where
  /-- the level maps -/
  f : ∀ n, A n →ₗ[O] B n
  /-- compatibility with the transitions -/
  natural : IsSeqHom vA vB f
  /-- the kernels are killed by `2 ^ a` -/
  ker_two_pow : ∀ n (x : A n), f n x = 0 → 2 ^ a • x = 0
  /-- the cokernels are killed by `2 ^ b` -/
  coker_two_pow : ∀ n (y : B n), ∃ x : A n, f n x = 2 ^ b • y

namespace ApproxLevelIso

variable {vA : ∀ n, A (n + 1) →ₗ[O] A n} {vB : ∀ n, B (n + 1) →ₗ[O] B n}

theorem two_pow_nsmul_of_le {X : Type*} [AddCommGroup X] {k k' : ℕ} (hk : k ≤ k') {x : X}
    (hx : 2 ^ k • x = 0) : 2 ^ k' • x = 0 := by
  rw [← Nat.sub_add_cancel hk, pow_add, mul_smul, hx, smul_zero]

/-- Weakening the exponents. -/
def mono {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (e : ApproxLevelIso vA vB a b) :
    ApproxLevelIso vA vB a' b' where
  f := e.f
  natural := e.natural
  ker_two_pow n x hx := two_pow_nsmul_of_le ha (e.ker_two_pow n x hx)
  coker_two_pow n y := by
    obtain ⟨x, hx⟩ := e.coker_two_pow n y
    refine ⟨2 ^ (b' - b) • x, ?_⟩
    rw [map_nsmul, hx, ← mul_smul, ← pow_add, Nat.sub_add_cancel hb]

theorem mono_f {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (e : ApproxLevelIso vA vB a b)
    (n : ℕ) : (e.mono ha hb).f n = e.f n := rfl

/-- Surjective level maps have cokernels killed by `2 ^ 0`. -/
def ofSurjective {a : ℕ} (f : ∀ n, A n →ₗ[O] B n) (hf : IsSeqHom vA vB f)
    (hker : ∀ n (x : A n), f n x = 0 → 2 ^ a • x = 0) (hsurj : ∀ n, Function.Surjective (f n)) :
    ApproxLevelIso vA vB a 0 where
  f := f
  natural := hf
  ker_two_pow := hker
  coker_two_pow n y := by
    obtain ⟨x, hx⟩ := hsurj n y
    exact ⟨x, by rw [hx, pow_zero, one_smul]⟩

theorem ofSurjective_f {a : ℕ} (f : ∀ n, A n →ₗ[O] B n) (hf : IsSeqHom vA vB f)
    (hker : ∀ n (x : A n), f n x = 0 → 2 ^ a • x = 0) (hsurj : ∀ n, Function.Surjective (f n))
    (n : ℕ) : (ofSurjective f hf hker hsurj).f n = f n := rfl

end ApproxLevelIso

/-- **An approximate identification of cones**: an `ApproxLevelIso` intertwining `ψ` and `φ`
up to the unit `c`. -/
structure ApproxConeIso (vA : ∀ n, A (n + 1) →ₗ[O] A n) (vB : ∀ n, B (n + 1) →ₗ[O] B n)
    (ψ : ∀ n, A n →ₗ[O] A n) (φ : ∀ n, B n →ₗ[O] B n) (c : Oˣ) (a b : ℕ)
    extends ApproxLevelIso vA vB a b where
  /-- the level maps intertwine `ψ` with `c • φ` -/
  cone : ∀ n (x : A n), f n (ψ n x) = (c : O) • φ n (f n x)

namespace ApproxConeIso

variable {vA : ∀ n, A (n + 1) →ₗ[O] A n} {vB : ∀ n, B (n + 1) →ₗ[O] B n}
  {ψ : ∀ n, A n →ₗ[O] A n} {φ : ∀ n, B n →ₗ[O] B n} {c : Oˣ} {a b : ℕ}
  (e : ApproxConeIso vA vB ψ φ c a b)

theorem inv_smul_smul' {X : Type*} [AddCommGroup X] [Module O X] (y : X) :
    ((c⁻¹ : Oˣ) : O) • (c : O) • y = y := by
  rw [smul_smul, Units.inv_mul, one_smul]

theorem smul_inv_smul' {X : Type*} [AddCommGroup X] [Module O X] (y : X) :
    (c : O) • ((c⁻¹ : Oˣ) : O) • y = y := by
  rw [smul_smul, Units.mul_inv, one_smul]

theorem f_mem_ker {n : ℕ} {x : A n} (hx : x ∈ LinearMap.ker (ψ n)) :
    e.f n x ∈ LinearMap.ker (φ n) := by
  rw [LinearMap.mem_ker] at hx ⊢
  have h : (c : O) • φ n (e.f n x) = 0 := by rw [← e.cone, hx, map_zero]
  rw [← inv_smul_smul' (c := c) (φ n (e.f n x)), h, smul_zero]

/-- The induced map on kernels. -/
def kerMap (n : ℕ) : LinearMap.ker (ψ n) →ₗ[O] LinearMap.ker (φ n) :=
  (e.f n).restrict fun _ hx => e.f_mem_ker hx

theorem kerMap_coe (n : ℕ) (x : LinearMap.ker (ψ n)) :
    ((e.kerMap n x : LinearMap.ker (φ n)) : B n) = e.f n x := rfl

theorem range_le_comap (n : ℕ) :
    LinearMap.range (ψ n) ≤ (LinearMap.range (φ n)).comap (e.f n) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(c : O) • e.f n x, by rw [map_smul, e.cone]⟩

/-- The induced map on cokernels. -/
def cokMap (n : ℕ) : cokFam ψ n →ₗ[O] cokFam φ n :=
  Submodule.mapQ _ _ (e.f n) (e.range_le_comap n)

theorem cokMap_mk (n : ℕ) (x : A n) :
    e.cokMap n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e.f n x) := rfl

variable (hψ : IsSeqHom vA vA ψ) (hφ : IsSeqHom vB vB φ)

include hψ hφ in
theorem kerMap_natural : IsSeqHom (kerTrans vA ψ hψ) (kerTrans vB φ hφ) e.kerMap :=
  fun n x => Subtype.ext (e.natural n x)

include hψ hφ in
theorem cokMap_natural : IsSeqHom (cokTrans vA ψ hψ) (cokTrans vB φ hφ) e.cokMap := by
  intro n z
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  change Submodule.Quotient.mk (e.f n (vA n x)) = Submodule.Quotient.mk (vB n (e.f (n + 1) x))
  rw [e.natural]

theorem kerMap_ker_two_pow (n : ℕ) (x : LinearMap.ker (ψ n)) (hx : e.kerMap n x = 0) :
    2 ^ a • x = 0 :=
  Subtype.ext (by
    rw [Submodule.coe_smul_of_tower, Submodule.coe_zero]
    exact e.ker_two_pow n x (congrArg Subtype.val hx))

theorem kerMap_coker_two_pow (n : ℕ) (y : LinearMap.ker (φ n)) :
    ∃ x : LinearMap.ker (ψ n), e.kerMap n x = 2 ^ (a + b) • y := by
  obtain ⟨x, hx⟩ := e.coker_two_pow n (y : B n)
  have hy : φ n (y : B n) = 0 := LinearMap.mem_ker.mp y.2
  have h1 : e.f n (ψ n x) = 0 := by rw [e.cone, hx, map_nsmul, hy, smul_zero, smul_zero]
  have h2 : ψ n (2 ^ a • x) = 0 := by rw [map_nsmul]; exact e.ker_two_pow n _ h1
  refine ⟨⟨2 ^ a • x, LinearMap.mem_ker.mpr h2⟩, Subtype.ext ?_⟩
  rw [kerMap_coe, Submodule.coe_smul_of_tower]
  change e.f n (2 ^ a • x) = _
  rw [map_nsmul, hx, ← mul_smul, ← pow_add]

theorem cokMap_ker_two_pow (n : ℕ) (z : cokFam ψ n) (hz : e.cokMap n z = 0) :
    2 ^ (a + b) • z = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [Submodule.mkQ_apply, cokMap_mk, Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨y, hy⟩ := hz
  obtain ⟨x', hx'⟩ := e.coker_two_pow n y
  set x'' : A n := ((c⁻¹ : Oˣ) : O) • x' with hx''
  have h1 : e.f n (ψ n x'') = 2 ^ b • e.f n x := by
    rw [e.cone, hx'', map_smul, map_smul, smul_inv_smul', hx', map_nsmul, hy]
  have h2 : e.f n (2 ^ b • x - ψ n x'') = 0 := by rw [map_sub, map_nsmul, h1, sub_self]
  have h3 := e.ker_two_pow n _ h2
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add, ← map_nsmul] at h3
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, h3]
  exact ⟨_, rfl⟩

theorem cokMap_coker_two_pow (n : ℕ) (w : cokFam φ n) :
    ∃ z : cokFam ψ n, e.cokMap n z = 2 ^ b • w := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ w
  obtain ⟨x, hx⟩ := e.coker_two_pow n y
  refine ⟨Submodule.Quotient.mk x, ?_⟩
  rw [cokMap_mk, hx, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]

/-- **Snake lemma, kernels**: the induced maps on `ker ψ n → ker φ n` form an approximate
identification with exponents `a` and `a + b`, compatible with `kerTrans`. -/
def kerApprox :
    ApproxLevelIso (A := fun n => LinearMap.ker (ψ n)) (B := fun n => LinearMap.ker (φ n))
      (kerTrans vA ψ hψ) (kerTrans vB φ hφ) a (a + b) where
  f := e.kerMap
  natural := e.kerMap_natural hψ hφ
  ker_two_pow := e.kerMap_ker_two_pow
  coker_two_pow := e.kerMap_coker_two_pow

/-- **Snake lemma, cokernels**: the induced maps on `coker ψ n → coker φ n` form an approximate
identification with exponents `a + b` and `b`, compatible with `cokTrans`. -/
def cokApprox :
    ApproxLevelIso (A := cokFam ψ) (B := cokFam φ) (cokTrans vA ψ hψ) (cokTrans vB φ hφ) (a + b) b where
  f := e.cokMap
  natural := e.cokMap_natural hψ hφ
  ker_two_pow := e.cokMap_ker_two_pow
  coker_two_pow := e.cokMap_coker_two_pow

theorem kerApprox_f (n : ℕ) : (e.kerApprox hψ hφ).f n = e.kerMap n := rfl

theorem cokApprox_f (n : ℕ) : (e.cokApprox hψ hφ).f n = e.cokMap n := rfl

end ApproxConeIso

end Approx

end ZInQ.Contrib.K16LocalCone
