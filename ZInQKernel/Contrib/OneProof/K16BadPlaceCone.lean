import ZInQKernel.Contrib.OneProof.IwasawaLimitCycKappa
import ZInQKernel.Contrib.OneProof.K16ActivePlaceErrorShape
import ZInQKernel.Contrib.OneProof.K16BadPlaceStructure
import ZInQKernel.Contrib.OneProof.K16ActivePlaceInputsK

/-!
# K16 bad places, B4: per-place cone data and the bounded-torsion summands

For a bad place with `W = coker (F_I - 1 | T^N)` (a finitely generated `ℤ₂`-module) and
arithmetic Frobenius `Fr : W →ₗ W`:

* The torsion summands use `ActiveErrorSystemK Λ k` (an inverse system of `Λ`-modules killed by
  `2 ^ k`, file `K16ActivePlaceInputsK`, with `toK`, `toActive`, `mono`, `pi`, `piSup`, `prod`);
  `seqLim_two_pow_nsmul` and `tensor_eq_zero_of_two_pow_nsmul` (`R ⊗ L = 0` when `2 ^ k` kills
  `L` and `2` is a unit of `R`) are the two facts used to drop such summands.
* The free part for `ofEtaleCyc`: `badFreeIdx W`, `badFreeBasis W`, `badFreeFr W Fr`.
* The torsion part, in cone form over `Λ = cycIwasawaRing`:
  `torsLam W = Λ ⊗[ℤ₂] W_tors`, `torsCone W Fr σ = cycCone (badTorsFr W Fr) σ`, the levels
  `torsLevel W n = ℤ/2ⁿ[Γ_n] ⊗[Λ] torsLam W` with transitions `torsLevelTrans` and level cones
  `torsConeN W Fr σ n = (torsCone W Fr σ).lTensor _` (`torsConeN_isSeqHom`); every level is
  killed by `2 ^ torsExp W` (`torsLevel_two_pow_nsmul`), uniformly in `n`.
* **`torsKerSystem W Fr σ`, `torsCokSystem W Fr σ : ActiveErrorSystemK Λ (torsExp W)`**: the
  kernels and cokernels of the torsion level cones, with the transitions `kerTrans` / `cokTrans`.
* **`badPlaceData W Fr σ : BadPlaceData`**: the per-place package (free part `κ, Wb, b, Fr`, the
  twist `σ`, the exponent `k = torsExp W`, and the two torsion summands).
-/

universe u v

noncomputable section

open TensorProduct ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone


section Drop

variable {O : Type} [CommRing O]

/-- The limit of a system killed by `2 ^ k` is killed by `2 ^ k`. -/
theorem seqLim_two_pow_nsmul {k : ℕ} {E : ℕ → Type} [∀ n, AddCommGroup (E n)]
    [∀ n, Module O (E n)] (pE : ∀ n, E (n + 1) →ₗ[O] E n) (hE : ∀ n (z : E n), 2 ^ k • z = 0)
    (z : seqLim pE) : 2 ^ k • z = 0 := by
  apply Subtype.ext
  funext n
  exact hE n ((z : ∀ n, E n) n)

/-- `R ⊗ L = 0` when `2 ^ k` kills `L` and `2` is a unit of `R`. -/
theorem tensor_eq_zero_of_two_pow_nsmul (R : Type) [CommRing R] [Algebra O R]
    (h2 : IsUnit (2 : R)) {k : ℕ} {L : Type} [AddCommGroup L] [Module O L]
    (hL : ∀ z : L, 2 ^ k • z = 0) (x : R ⊗[O] L) : x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    obtain ⟨c, hc⟩ := h2.pow k
    have hr : r = 2 ^ k • ((↑c⁻¹ : R) * r) := by
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← hc, Units.mul_inv, one_mul]
    rw [hr]
    have e1 : (2 ^ k • ((↑c⁻¹ : R) * r)) ⊗ₜ[O] m = 2 ^ k • (((↑c⁻¹ : R) * r) ⊗ₜ[O] m) :=
      map_nsmul ((TensorProduct.mk O R L).flip m) _ _
    have e2 : ((↑c⁻¹ : R) * r) ⊗ₜ[O] (2 ^ k • m) = 2 ^ k • (((↑c⁻¹ : R) * r) ⊗ₜ[O] m) :=
      map_nsmul (TensorProduct.mk O R L ((↑c⁻¹ : R) * r)) _ _
    rw [e1, ← e2, hL, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

end Drop

section Tors

variable (W : Type) [AddCommGroup W] [Module ℤ_[2] W] (Fr : W →ₗ[ℤ_[2]] W)
  (σ : cycIwasawaRingˣ)

/-- `Λ ⊗[ℤ₂] W_tors`. -/
abbrev torsLam : Type := TensorProduct ℤ_[2] cycIwasawaRing (badTors W)

/-- The torsion cone `1 - σ⁻¹ • Fr` on `Λ ⊗ W_tors`. -/
def torsCone : Module.End cycIwasawaRing (torsLam W) := cycCone (badTorsFr W Fr) σ

/-- The torsion levels `ℤ/2ⁿ[Γ_n] ⊗[Λ] (Λ ⊗ W_tors)`. -/
abbrev torsLevel (n : ℕ) : Type := cycLevel n ⊗[cycIwasawaRing] torsLam W

/-- The transitions of the torsion levels. -/
def torsLevelTrans (n : ℕ) : torsLevel W (n + 1) →ₗ[cycIwasawaRing] torsLevel W n :=
  (cycTransLin n).rTensor _

/-- The torsion level cones. -/
def torsConeN (n : ℕ) : torsLevel W n →ₗ[cycIwasawaRing] torsLevel W n :=
  (torsCone W Fr σ).lTensor (cycLevel n)

theorem torsConeN_isSeqHom :
    IsSeqHom (torsLevelTrans W) (torsLevelTrans W) (torsConeN W Fr σ) := by
  intro n x
  change ((torsCone W Fr σ).lTensor (cycLevel n) ∘ₗ (cycTransLin n).rTensor _) x =
    ((cycTransLin n).rTensor _ ∘ₗ (torsCone W Fr σ).lTensor (cycLevel (n + 1))) x
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

variable [Module.Finite ℤ_[2] W]

theorem torsLam_two_pow_nsmul (y : torsLam W) : 2 ^ torsExp W • y = 0 := by
  induction y using TensorProduct.inductionOn with
  | tmul l t =>
    have ht : 2 ^ torsExp W • t = 0 :=
      Subtype.ext (by rw [Submodule.coe_smul_of_tower]; exact two_pow_torsExp_nsmul W t.2)
    have e : l ⊗ₜ[ℤ_[2]] (2 ^ torsExp W • t) = 2 ^ torsExp W • (l ⊗ₜ[ℤ_[2]] t) :=
      map_nsmul (TensorProduct.mk ℤ_[2] cycIwasawaRing (badTors W) l) _ _
    rw [← e, ht, tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

/-- **Uniform bound**: every torsion level is killed by `2 ^ torsExp W`. -/
theorem torsLevel_two_pow_nsmul (n : ℕ) (z : torsLevel W n) : 2 ^ torsExp W • z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    have e : c ⊗ₜ[cycIwasawaRing] (2 ^ torsExp W • y) =
        2 ^ torsExp W • (c ⊗ₜ[cycIwasawaRing] y) :=
      map_nsmul (TensorProduct.mk cycIwasawaRing (cycLevel n) (torsLam W) c) _ _
    rw [← e, torsLam_two_pow_nsmul, tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

/-- **The torsion kernel system** `n ↦ ker (torsConeN n)`. -/
def torsKerSystem : ActiveErrorSystemK cycIwasawaRing (torsExp W) where
  E n := LinearMap.ker (torsConeN W Fr σ n)
  p := kerTrans (torsLevelTrans W) (torsConeN W Fr σ) (torsConeN_isSeqHom W Fr σ)
  two_pow_nsmul n z :=
    Subtype.ext (by rw [Submodule.coe_smul_of_tower]; exact torsLevel_two_pow_nsmul W n z)

/-- **The torsion cokernel system** `n ↦ coker (torsConeN n)`. -/
def torsCokSystem : ActiveErrorSystemK cycIwasawaRing (torsExp W) where
  E n := cokFam (torsConeN W Fr σ) n
  p := cokTrans (torsLevelTrans W) (torsConeN W Fr σ) (torsConeN_isSeqHom W Fr σ)
  two_pow_nsmul n z := by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [← map_nsmul, torsLevel_two_pow_nsmul, map_zero]

theorem torsKerSystem_E (n : ℕ) :
    (torsKerSystem W Fr σ).E n = LinearMap.ker (torsConeN W Fr σ n) := rfl

theorem torsCokSystem_E (n : ℕ) :
    (torsCokSystem W Fr σ).E n = cokFam (torsConeN W Fr σ) n := rfl

end Tors

/-- **The per-bad-place package**: the free part in `ofEtaleCyc`'s per-place shape and the two
torsion summands, killed by `2 ^ k`. -/
structure BadPlaceData where
  /-- the basis index of the free part -/
  κ : Type
  [instFintype : Fintype κ]
  [instDecEq : DecidableEq κ]
  /-- the free part -/
  Wb : Type
  [instAddCommGroup : AddCommGroup Wb]
  [instModule : Module ℤ_[2] Wb]
  [instFree : Module.Free ℤ_[2] Wb]
  [instFinite : Module.Finite ℤ_[2] Wb]
  /-- its basis -/
  b : Module.Basis κ ℤ_[2] Wb
  /-- its Frobenius -/
  Fr : Wb →ₗ[ℤ_[2]] Wb
  /-- the twist -/
  σ : cycIwasawaRingˣ
  /-- the torsion exponent -/
  k : ℕ
  /-- the torsion summand of `H¹` of the local cone -/
  E1 : ActiveErrorSystemK cycIwasawaRing k
  /-- the torsion summand of `H²` of the local cone -/
  E2 : ActiveErrorSystemK cycIwasawaRing k

attribute [instance] BadPlaceData.instFintype BadPlaceData.instDecEq
  BadPlaceData.instAddCommGroup BadPlaceData.instModule BadPlaceData.instFree
  BadPlaceData.instFinite

/-- **The package of a bad place** from `W = coker (F_I - 1 | T^N)`, its Frobenius and `σ`. -/
def badPlaceData (W : Type) [AddCommGroup W] [Module ℤ_[2] W] [Module.Finite ℤ_[2] W]
    (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ) : BadPlaceData where
  κ := badFreeIdx W
  instDecEq := Classical.decEq _
  Wb := badFree W
  b := badFreeBasis W
  Fr := badFreeFr W Fr
  σ := σ
  k := torsExp W
  E1 := torsKerSystem W Fr σ
  E2 := torsCokSystem W Fr σ

end ZInQ.Contrib.K16LocalCone
