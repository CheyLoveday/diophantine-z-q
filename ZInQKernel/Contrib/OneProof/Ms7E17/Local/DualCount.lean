import Mathlib

/-!
# Counting `Hom(A, ℚ/ℤ)` for an elementary abelian `2`-group

For an abelian group `A` killed by `2`, `Hom(A, ℚ/ℤ)` is finite only if `A` is, and then
`#Hom(A, ℚ/ℤ) = #A` (`natCard_pdual_of_two_torsion`): such homomorphisms take values in
`{0, 1/2} = (ℚ/ℤ)[2] ≅ 𝔽₂`, so `Hom(A, ℚ/ℤ)` is the `𝔽₂`-dual of `A`.

All declarations are definitions or proved statements.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

/-- `ℚ/ℤ`. -/
abbrev QmodZ : Type := AddCircle (1 : ℚ)

/-- The Pontryagin dual of a discrete torsion group, `A^* = Hom(A, ℚ/ℤ)`. -/
abbrev PDual (A : Type) [AddCommGroup A] : Type := A →+ QmodZ

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

/-- The class of `1/2` in `ℚ/ℤ`. -/
def halfQZ : QmodZ := ((1 / 2 : ℚ) : QmodZ)

theorem halfQZ_ne_zero : halfQZ ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp h
  have hn' : (n : ℚ) = 1 / 2 := by simpa using hn
  have h2 : (2 : ℚ) * n = 1 := by rw [hn']; norm_num
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

theorem halfQZ_add_halfQZ : halfQZ + halfQZ = 0 := by
  unfold halfQZ
  rw [← AddCircle.coe_add]
  norm_num

/-- `(ℚ/ℤ)[2] = {0, 1/2}`. -/
theorem eq_zero_or_eq_half_of_two_nsmul {x : QmodZ} (hx : 2 • x = 0) : x = 0 ∨ x = halfQZ := by
  obtain ⟨m, hm, rfl⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) (by norm_num)).mp hx
  interval_cases m
  · left
    simp
  · right
    unfold halfQZ
    norm_num

/-- `ZMod 2 → ℚ/ℤ`, `1 ↦ 1/2`. -/
def zmodTwoToQZ (k : ZMod 2) : QmodZ := if k = 0 then 0 else halfQZ

theorem zmod_two_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

theorem zmod_two_one_add_one : (1 + 1 : ZMod 2) = 0 := by decide

theorem zmod_two_cases : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide

/-- `ℚ/ℤ[2] → ZMod 2`, `1/2 ↦ 1`. -/
def qzToZModTwo (x : QmodZ) : ZMod 2 := if x = 0 then 0 else 1

section TwoTorsion

variable (A : Type) [AddCommGroup A]

/-- Homomorphisms `A → ℚ/ℤ` and `A → 𝔽₂` agree for `A` killed by `2`. -/
def pdualEquivZModTwo (h2 : ∀ a : A, 2 • a = 0) : PDual A ≃ (A →+ ZMod 2) where
  toFun φ :=
    { toFun := fun a => qzToZModTwo (φ a)
      map_zero' := by simp [qzToZModTwo]
      map_add' := fun a b => by
        have ha := eq_zero_or_eq_half_of_two_nsmul (x := φ a) (by rw [← map_nsmul, h2, map_zero])
        have hb := eq_zero_or_eq_half_of_two_nsmul (x := φ b) (by rw [← map_nsmul, h2, map_zero])
        rw [map_add]
        rcases ha with ha | ha <;> rcases hb with hb | hb <;>
          simp [ha, hb, qzToZModTwo, halfQZ_ne_zero, halfQZ_add_halfQZ, zmod_two_one_add_one] }
  invFun ψ :=
    { toFun := fun a => zmodTwoToQZ (ψ a)
      map_zero' := by simp [zmodTwoToQZ]
      map_add' := fun a b => by
        rw [map_add]
        rcases zmod_two_cases (ψ a) with hu | hu <;> rcases zmod_two_cases (ψ b) with hv | hv <;>
          simp [hu, hv, zmodTwoToQZ, halfQZ_add_halfQZ, zmod_two_one_add_one] }
  left_inv φ := by
    ext a
    have ha := eq_zero_or_eq_half_of_two_nsmul (x := φ a) (by rw [← map_nsmul, h2, map_zero])
    rcases ha with ha | ha <;> simp [ha, qzToZModTwo, zmodTwoToQZ, halfQZ_ne_zero]
  right_inv ψ := by
    ext a
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rcases zmod_two_cases (ψ a) with hu | hu <;>
      simp [hu, qzToZModTwo, zmodTwoToQZ, halfQZ_ne_zero]

/-- **`#Hom(A, ℚ/ℤ) = #A`** for `A` killed by `2` with `Hom(A, ℚ/ℤ)` finite; and `A` is then
finite. -/
theorem finite_and_natCard_pdual_of_two_torsion (h2 : ∀ a : A, 2 • a = 0) [Finite (PDual A)] :
    Finite A ∧ Nat.card (PDual A) = Nat.card A := by
  let _ : Module (ZMod 2) A := AddCommGroup.zmodModule (n := 2) h2
  have e : PDual A ≃ Module.Dual (ZMod 2) A :=
    (pdualEquivZModTwo A h2).trans (AddMonoidHom.toZModLinearMapEquiv 2).toEquiv
  have hfinD : Finite (Module.Dual (ZMod 2) A) := Finite.of_equiv _ e
  have hmodD : Module.Finite (ZMod 2) (Module.Dual (ZMod 2) A) := Module.Finite.of_finite
  have hmod : Module.Finite (ZMod 2) A := (Module.finite_dual_iff (ZMod 2)).mp hmodD
  have hfinA : Finite A := Module.finite_of_finite (ZMod 2)
  refine ⟨hfinA, ?_⟩
  have : Fintype A := Fintype.ofFinite A
  have : Fintype (Module.Dual (ZMod 2) A) := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) A),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := A), Subspace.dual_finrank_eq]

end TwoTorsion

/-- `Hom(0, ℚ/ℤ) = 0`. -/
theorem subsingleton_pdual_of_subsingleton (A : Type) [AddCommGroup A] [Subsingleton A] :
    Subsingleton (PDual A) :=
  ⟨fun φ ψ => AddMonoidHom.ext fun a => by rw [Subsingleton.elim a 0, map_zero, map_zero]⟩

end ZInQ.Contrib.OneProof.Ms7E17
