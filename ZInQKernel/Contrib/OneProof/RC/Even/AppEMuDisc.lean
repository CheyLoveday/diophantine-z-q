import ZInQKernel.Contrib.OneProof.LocalTwoCoeff
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient

/-!
# Appendix E, local duality at `2`: the roots of unity `μ` as a discrete `G₂`-module

Write `Ω` for the algebraic closure `katoLCOmega2` of `ℚ₂` and `G₂ = Gal(Ω/ℚ₂)` (Krull topology).
The roots of unity `μ = μ_∞(Ω)`, written additively, with the Galois action `σ · ζ = σ(ζ)`, form a
discrete `G₂`-module: every root of unity lies in a finite extension of `ℚ₂`, so its stabilizer is
open. This module is already constructed in the world as `LocalTwoDescent.muDisc` (over the same
group, spelled through reducible abbreviations); this file re-exports it under the local-duality
namespace with the API the cone packages consume.

PROVED:
* `muDisc` — `μ` as an object of `DiscMod (Gal(Ω/ℚ₂))` (the world's construction, reused);
* `muVal`, `muVal_injective`, `muVal_add`, `muVal_zero`, `muVal_nsmul`, `muVal_zsmul`,
  `muVal_isOfFinOrder` — the value of an element in `Ω` (sums in `μ` become products in `Ω`);
* `muDisc_smul` — the action is `σ(ζ)`;
* `muDisc_torsion_two_pow_iso` (with `_apply`, `_symm_apply`) — the `2^k`-torsion of `μ` is the group of
  `2^k`-th roots of unity of `Ω`.
-/

namespace ZInQ.Manuscript.RC.Even.LocDual

open ZInQ.Contrib.HochschildSerre ZInQ.Manuscript.RC.KatoSupport

/-- **`μ = μ_∞(Ω)` as a discrete `Gal(Ω/ℚ₂)`-module** (the world's `LocalTwoDescent.muDisc`). -/
noncomputable abbrev muDisc : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  ZInQ.Contrib.LocalTwoDescent.muDisc

/-- The value in `Ω` of an element of `μ` (PROVED: definition). -/
def muVal (z : muDisc.obj.V) : katoLCOmega2 :=
  (((Additive.toMul (z : Additive (CommGroup.torsion katoLCOmega2ˣ)) :
    CommGroup.torsion katoLCOmega2ˣ) : katoLCOmega2ˣ) : katoLCOmega2)

/-- The value map is injective (PROVED). -/
theorem muVal_injective : Function.Injective muVal := by
  intro z w h
  exact Additive.toMul.injective (Subtype.ext (Units.ext h))

/-- Addition in `μ` is multiplication in `Ω` (PROVED). -/
theorem muVal_add (z w : muDisc.obj.V) : muVal (z + w) = muVal z * muVal w := rfl

/-- The zero of `μ` is `1` (PROVED). -/
theorem muVal_zero : muVal (0 : muDisc.obj.V) = 1 := rfl

/-- `n • z` in `μ` is the `n`-th power in `Ω` (PROVED). -/
theorem muVal_nsmul (n : ℕ) (z : muDisc.obj.V) : muVal (n • z) = muVal z ^ n := rfl

/-- `n • z` in `μ` is the `n`-th power in `Ω`, for `n : ℤ` (PROVED). -/
theorem muVal_zsmul (n : ℤ) (z : muDisc.obj.V) :
    muVal (n • z) = ((((Additive.toMul (z : Additive (CommGroup.torsion katoLCOmega2ˣ)) :
      CommGroup.torsion katoLCOmega2ˣ) : katoLCOmega2ˣ) ^ n : katoLCOmega2ˣ) : katoLCOmega2) := rfl

/-- Every element of `μ` has finite order in `Ωˣ` (PROVED). -/
theorem muVal_isOfFinOrder (z : muDisc.obj.V) :
    IsOfFinOrder (((Additive.toMul (z : Additive (CommGroup.torsion katoLCOmega2ˣ)) :
      CommGroup.torsion katoLCOmega2ˣ) : katoLCOmega2ˣ)) :=
  (CommGroup.mem_torsion _).mp (Additive.toMul (z : Additive (CommGroup.torsion katoLCOmega2ˣ))).2

/-- **The action on `μ` is the Galois action** `σ · ζ = σ(ζ)` (PROVED). -/
theorem muDisc_smul (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (z : muDisc.obj.V) :
    muVal ((AddCommGrpCat.Hom.hom (muDisc.obj.ρ σ).asHom) z) = σ (muVal z) := rfl

/-- Membership in the `2^k`-torsion of `μ`, as a power condition in `Ω` (PROVED). -/
theorem mem_torsionBy_two_pow_iff (k : ℕ) (z : muDisc.obj.V) :
    z ∈ Submodule.torsionBy ℤ (muDisc.obj.V) ((2 ^ k : ℕ) : ℤ) ↔ muVal z ^ (2 ^ k) = 1 := by
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul, ← muVal_injective.eq_iff, muVal_nsmul, muVal_zero]

/-- The unit underlying an element of `μ` (PROVED: definition). -/
def muUnit (z : muDisc.obj.V) : katoLCOmega2ˣ :=
  ((Additive.toMul (z : Additive (CommGroup.torsion katoLCOmega2ˣ)) :
    CommGroup.torsion katoLCOmega2ˣ) : katoLCOmega2ˣ)

theorem muUnit_val (z : muDisc.obj.V) : (muUnit z : katoLCOmega2) = muVal z := rfl

theorem muUnit_pow_eq_one_iff (k : ℕ) (z : muDisc.obj.V) :
    muUnit z ^ (2 ^ k) = 1 ↔ muVal z ^ (2 ^ k) = 1 := by
  rw [← muUnit_val, ← Units.val_pow_eq_pow_val, Units.val_eq_one]

/-- An element of `μ` from a `2^k`-th root of unity (PROVED: definition). -/
def muOfRoot (k : ℕ) (ζ : rootsOfUnity (2 ^ k) katoLCOmega2) : muDisc.obj.V :=
  Additive.ofMul (⟨(ζ : katoLCOmega2ˣ), (CommGroup.mem_torsion _).mpr
    ((isOfFinOrder_iff_pow_eq_one).mpr ⟨2 ^ k, Nat.pos_of_ne_zero (pow_ne_zero k two_ne_zero),
      (mem_rootsOfUnity _ _).mp ζ.2⟩)⟩ : CommGroup.torsion katoLCOmega2ˣ)

theorem muVal_muOfRoot (k : ℕ) (ζ : rootsOfUnity (2 ^ k) katoLCOmega2) :
    muVal (muOfRoot k ζ) = ((ζ : katoLCOmega2ˣ) : katoLCOmega2) := rfl

/-- **The `2^k`-torsion of `μ` is the group of `2^k`-th roots of unity of `Ω`** (PROVED). -/
noncomputable def muDisc_torsion_two_pow_iso (k : ℕ) :
    ↥(Submodule.torsionBy ℤ (muDisc.obj.V) ((2 ^ k : ℕ) : ℤ)) ≃+
      Additive (rootsOfUnity (2 ^ k) katoLCOmega2) where
  toFun z := Additive.ofMul ⟨muUnit z.1, (mem_rootsOfUnity _ _).mpr
    ((muUnit_pow_eq_one_iff k z.1).mpr ((mem_torsionBy_two_pow_iff k z.1).mp z.2))⟩
  invFun ζ := ⟨muOfRoot k (Additive.toMul ζ), (mem_torsionBy_two_pow_iff k _).mpr (by
    rw [muVal_muOfRoot, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp (Additive.toMul ζ).2,
      Units.val_one])⟩
  left_inv z := Subtype.ext (muVal_injective rfl)
  right_inv ζ := Additive.toMul.injective (Subtype.ext rfl)
  map_add' z w := rfl

/-- The value of the torsion isomorphism (PROVED). -/
theorem muDisc_torsion_two_pow_iso_apply (k : ℕ)
    (z : ↥(Submodule.torsionBy ℤ (muDisc.obj.V) ((2 ^ k : ℕ) : ℤ))) :
    (((Additive.toMul (muDisc_torsion_two_pow_iso k z) : rootsOfUnity (2 ^ k) katoLCOmega2) :
      katoLCOmega2ˣ) : katoLCOmega2) = muVal z.1 := rfl

/-- The value of the inverse of the torsion isomorphism (PROVED). -/
theorem muDisc_torsion_two_pow_iso_symm_apply (k : ℕ)
    (ζ : Additive (rootsOfUnity (2 ^ k) katoLCOmega2)) :
    muVal ((muDisc_torsion_two_pow_iso k).symm ζ).1 =
      (((Additive.toMul ζ : rootsOfUnity (2 ^ k) katoLCOmega2) : katoLCOmega2ˣ) : katoLCOmega2) := rfl

end ZInQ.Manuscript.RC.Even.LocDual
