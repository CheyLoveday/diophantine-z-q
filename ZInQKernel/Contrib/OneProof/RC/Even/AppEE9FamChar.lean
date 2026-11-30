import ZInQKernel.Contrib.OneProof.RC.Even.FamilyCharFac
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9KatoLevel

/-! # The family characters: conductors and the standard `Ψ`

For a binary family `fam` (odd squarefree `h_x`, `h_x h_0` a square in `ℚ₂`):
* `quadCharVia_famDyOf`: the dyadic part of `χ_h` is explicit, `famDyOf h` (`1` for `h ≡ 1 mod 4`, `χ₋₄`
  otherwise), from the Gauss-sum factorizations `QuadCharVia.prime` / `.neg_one`;
* `famDyOf_eq`: it does not depend on `x` (`local_sq` at `2` gives `h_x h_0 ≡ 1 mod 4`);
* for any `ψ : Gal →* (ℤ/2)^b` with `familyChar x = familyChar 0 · (−1)^{x·ψ}` (lane (c)'s `familyChar_eq`
  with `ψ = ellPsi ∘ resKS`): **`famPsi_factor`** (`ψ` factors through `κ_D`, `D = famRad fam`; its conductor
  is odd) and **`familyChar_famFac`**: `familyChar x σ = (ψo · ε_x ∘ ψG)(κ_D σ) · χ_{ψ₂}(σ)` with
  `ψo`, `ψG`, `ψ₂` independent of `x` — the standard `Ψ` of the family Kato class.
-/

noncomputable section

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even.FamilyCharFac

namespace ZInQ.Manuscript.RC.Even.AppE

section Explicit

/-- `p* = χ₋₄(p) · p`. -/
def famPStar (p : ℕ) : ℤ := if p % 4 = 1 then (p : ℤ) else -(p : ℤ)

theorem famPStar_eq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ((quadraticChar (ZMod p)) (-1) * (p : ℤ) : ℤ) = famPStar p := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [quadraticChar_neg_one hc, ZMod.card, ZMod.χ₄_nat_eq_if_mod_four, famPStar]
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.eq_two_or_odd'.resolve_left hp2)
  have h0 : ¬ p % 2 = 0 := by omega
  simp only [h0, ↓reduceIte]
  split_ifs <;> simp

theorem famPStar_mod_four (p : ℕ) (hp : p % 2 = 1) : famPStar p % 4 = 1 := by
  unfold famPStar
  split_ifs with h <;> omega

theorem famPStar_natAbs (p : ℕ) : (famPStar p).natAbs = p := by
  unfold famPStar
  split_ifs <;> simp

variable {Qbar : Type*} [Field Qbar] [CharZero Qbar] [IsAlgClosed Qbar] {d : ℕ} [NeZero d]
  (κd : Gal(Qbar/ℚ) →* (ZMod d)ˣ) (κ8 : Gal(Qbar/ℚ) →* (ZMod 8)ˣ)
  (hκd : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ d = 1 → σ ζ = ζ ^ ((κd σ : ZMod d)).val)

include hκd in
theorem quadCharVia_prod_pstar (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ∣ d) :
    ∃ ψ : (ZMod d)ˣ →* ℤˣ, QuadCharVia κd κ8 (((∏ p ∈ S, famPStar p : ℤ)) : ℚ) ψ 1 ∧
      (∏ p ∈ S, famPStar p) % 4 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simpa using QuadCharVia.one κd κ8, by simp⟩
  | insert a S ha ih =>
    obtain ⟨ψ, hψ, hmod⟩ := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
    obtain ⟨hap, ha2, had⟩ := hS a (Finset.mem_insert_self a S)
    have : Fact a.Prime := ⟨hap⟩
    have hA := QuadCharVia.prime κd κ8 hκd a ha2 had
    rw [famPStar_eq a ha2] at hA
    have hne : ((famPStar a : ℤ) : ℚ) ≠ 0 := by
      have : famPStar a ≠ 0 := fun h => by
        have := congrArg Int.natAbs h
        rw [famPStar_natAbs] at this
        exact hap.ne_zero this
      exact_mod_cast this
    refine ⟨(quadraticChar (ZMod a)).toUnitHom.comp (ZMod.unitsMap had) * ψ, ?_, ?_⟩
    · have hm := QuadCharVia.mul κd κ8 hne hA hψ
      rw [Finset.prod_insert ha, Int.cast_mul]
      simpa using hm
    · rw [Finset.prod_insert ha, Int.mul_emod, hmod,
        famPStar_mod_four a (Nat.odd_iff.mp (hap.eq_two_or_odd'.resolve_left ha2))]
      rfl

/-- The dyadic character of an odd integer: trivial for `h ≡ 1 mod 4`, `χ₋₄` otherwise. -/
def famDyOf (h : ℤ) : (ZMod 8)ˣ →* ℤˣ := if h % 4 = 1 then 1 else chi4Unit

include hκd in
/-- **The dyadic part of `χ_h` is explicit**: for odd squarefree `h` with `|h| ∣ d`... (here `d = |h|`). -/
theorem quadCharVia_famDyOf (h : ℤ) (hsq : Squarefree h) (hodd : Odd h) (hd : h.natAbs = d)
    (hκ8 : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ 8 = 1 → σ ζ = ζ ^ ((κ8 σ : ZMod 8)).val) :
    ∃ ψ : (ZMod d)ˣ →* ℤˣ, QuadCharVia κd κ8 (h : ℚ) ψ (famDyOf h) := by
  classical
  have hS : ∀ p ∈ h.natAbs.primeFactors, p.Prime ∧ p ≠ 2 ∧ p ∣ d := fun p hp => by
    refine ⟨Nat.prime_of_mem_primeFactors hp, fun h2 => ?_, hd ▸ Nat.dvd_of_mem_primeFactors hp⟩
    have h2d : 2 ∣ h.natAbs := h2 ▸ Nat.dvd_of_mem_primeFactors hp
    exact (Int.natAbs_odd.mpr hodd).not_two_dvd_nat h2d
  obtain ⟨ψ, hψ, hmod⟩ := quadCharVia_prod_pstar κd κ8 hκd _ hS
  have habs : (∏ p ∈ h.natAbs.primeFactors, famPStar p).natAbs = h.natAbs := by
    rw [show (∏ p ∈ h.natAbs.primeFactors, famPStar p).natAbs =
        ∏ p ∈ h.natAbs.primeFactors, (famPStar p).natAbs from map_prod Int.natAbsHom _ _]
    simp only [famPStar_natAbs]
    exact Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr hsq)
  rcases Int.natAbs_eq_natAbs_iff.mp habs with hP | hP
  · refine ⟨ψ, ?_⟩
    have h1 : h % 4 = 1 := by rw [← hP]; exact hmod
    simp only [famDyOf, h1, ↓reduceIte]
    rw [← hP]
    exact hψ
  · refine ⟨1 * ψ, ?_⟩
    have h3 : ¬ h % 4 = 1 := by
      have : h = -(∏ p ∈ h.natAbs.primeFactors, famPStar p) := by rw [hP]; ring
      rw [this]; omega
    simp only [famDyOf, h3, ↓reduceIte]
    have hm := QuadCharVia.mul κd κ8 (by norm_num : ((-1 : ℤ) : ℚ) ≠ 0)
      (by simpa using QuadCharVia.neg_one κd κ8 hκ8) hψ
    have e : h = -1 * ∏ p ∈ h.natAbs.primeFactors, famPStar p := by rw [hP]; ring
    rw [e, Int.cast_mul]
    simpa using hm


end Explicit

section Square

/-- An odd integer which is a square in `ℚ₂` is `≡ 1 mod 4`. -/
theorem famOdd_sq_padic_two_mod_four (n : ℤ) (hn : Odd n) (hsq : IsSquare (n : ℚ_[2])) : n % 4 = 1 := by
  obtain ⟨y, hy⟩ := hsq
  have hn1 : ‖(n : ℚ_[2])‖ = 1 := by
    refine le_antisymm (Padic.norm_int_le_one n) (not_lt.mp fun hlt => ?_)
    have h2 := (Padic.norm_intCast_lt_one_iff (p := 2) (k := n)).mp hlt
    exact (Int.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (by exact_mod_cast h2))
  have hy1 : ‖y‖ ≤ 1 := by
    have h : ‖y‖ * ‖y‖ = 1 := by rw [← norm_mul, ← hy, hn1]
    nlinarith [norm_nonneg y]
  set y' : ℤ_[2] := ⟨y, hy1⟩
  have hint : ((n : ℤ_[2])) = y' * y' := by
    apply Subtype.ext
    rw [PadicInt.coe_intCast, PadicInt.coe_mul, hy]
  have hz := congrArg (PadicInt.toZModPow 2) hint
  rw [map_intCast, map_mul] at hz
  have key : ∀ a : ZMod (2 ^ 2), a * a = 0 ∨ a * a = 1 := by decide
  have h4 : ((n : ZMod (2 ^ 2))) = 1 := by
    rcases key (PadicInt.toZModPow 2 y') with h | h
    · rw [h] at hz
      exfalso
      have : ((4 : ℕ) : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n (2 ^ 2)).mp hz
      obtain ⟨k, hk⟩ := hn
      omega
    · rw [hz, h]
  have := (ZMod.intCast_eq_intCast_iff' n 1 (2 ^ 2)).mp (by rw [h4, Int.cast_one])
  simpa using this

end Square

section Fam

variable {N : ℕ} (fam : BinaryFamily N)

theorem famH_natAbs_ne_zero (x : Fin fam.b → ZMod 2) : (fam.h x).natAbs ≠ 0 :=
  Int.natAbs_ne_zero.mpr (fam.sqfree x).ne_zero

/-- `|h_x|` divides the family level `famRad fam`. -/
theorem famH_natAbs_dvd_famRad (x : Fin fam.b → ZMod 2) : (fam.h x).natAbs ∣ (famRad fam : ℕ) := by
  have hsq : Squarefree (fam.h x).natAbs := Int.squarefree_natAbs.mpr (fam.sqfree x)
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  change ∏ p ∈ (fam.h x).natAbs.primeFactors, p ∣ ∏ q ∈ fam.support, q
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  simp only [BinaryFamily.support, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨x, hp⟩

/-- **The constituent character with its explicit dyadic part.** -/
theorem familyChar_famDyOf (x : Fin fam.b → ZMod 2) :
    haveI : NeZero (fam.h x).natAbs := ⟨famH_natAbs_ne_zero fam x⟩
    ∃ ψ : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ, ∀ σ, familyChar katoGTOmega fam x σ =
      ψ (katoCycD (fam.h x).natAbs σ) * famDyOf (fam.h x) (katoCycD 8 σ) := by
  have : NeZero (fam.h x).natAbs := ⟨famH_natAbs_ne_zero fam x⟩
  obtain ⟨ψ, hψ⟩ := quadCharVia_famDyOf (katoCycD (fam.h x).natAbs) (katoCycD 8)
    (fun σ _ hζ => katoCycD_spec _ σ hζ) (fam.h x) (fam.sqfree x) (fam.odd x) rfl
    (fun σ _ hζ => katoCycD_spec 8 σ hζ)
  exact ⟨ψ, fun σ => hψ (familySqrt katoGTOmega fam x) (familySqrt_sq katoGTOmega fam x)
    (familySqrt_ne_zero katoGTOmega fam x) σ⟩

/-- **The dyadic part does not depend on the constituent** (`local_sq` at `2`). -/
theorem famDyOf_eq (x : Fin fam.b → ZMod 2) : famDyOf (fam.h x) = famDyOf (fam.h 0) := by
  have h2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ) ∣ 2 * N := dvd_mul_right 2 N
  have hsq := fam.local_sq x ⟨2, Nat.prime_two⟩ h2
  have hodd : Odd (fam.h x * fam.h 0) := (fam.odd x).mul (fam.odd 0)
  have h4 := famOdd_sq_padic_two_mod_four _ hodd hsq
  have hx : fam.h x % 4 = 1 ∨ fam.h x % 4 = 3 := by obtain ⟨k, hk⟩ := fam.odd x; omega
  have h0 : fam.h 0 % 4 = 1 ∨ fam.h 0 % 4 = 3 := by obtain ⟨k, hk⟩ := fam.odd 0; omega
  have e : fam.h x % 4 = fam.h 0 % 4 := by
    rw [Int.mul_emod] at h4
    rcases hx with hx | hx <;> rcases h0 with h0 | h0 <;> rw [hx, h0] at h4 <;> norm_num at h4 <;> omega
  unfold famDyOf
  rw [e]

/-- `ε_x : (ℤ/2)^b → ℤˣ`, `y ↦ (−1)^{x·y}`. -/
def famEpsX (x : Fin fam.b → ZMod 2) : Multiplicative (Fin fam.b → ZMod 2) →* ℤˣ where
  toFun y := (-1 : ℤˣ) ^ (x ⬝ᵥ Multiplicative.toAdd y).val
  map_one' := by simp
  map_mul' a b := by
    have key : ∀ u v : ZMod 2, (-1 : ℤˣ) ^ (u + v).val = (-1 : ℤˣ) ^ u.val * (-1 : ℤˣ) ^ v.val := by
      decide
    rw [toAdd_mul, dotProduct_add, key]

variable (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin fam.b → ZMod 2))
  (hψ : ∀ x σ, familyChar katoGTOmega fam x σ =
    familyChar katoGTOmega fam 0 σ * (-1 : ℤˣ) ^ (x ⬝ᵥ Multiplicative.toAdd (ψ σ)).val)

include hψ in
/-- **The family characters have odd conductor dividing `famRad fam`**: `ψ` is trivial on the kernel of
`κ_D`. -/
theorem famPsi_ker_le : (katoCycD (famRad fam : ℕ)).ker ≤ ψ.ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  have hval : ∀ x, familyChar katoGTOmega fam x σ = famDyOf (fam.h 0) (katoCycD 8 σ) := fun x => by
    have : NeZero (fam.h x).natAbs := ⟨famH_natAbs_ne_zero fam x⟩
    obtain ⟨ψx, hψx⟩ := familyChar_famDyOf fam x
    rw [hψx σ, katoCycD_compat (famH_natAbs_dvd_famRad fam x) σ, hσ, map_one, map_one, one_mul,
      famDyOf_eq]
  have hbit : ∀ i, (Multiplicative.toAdd (ψ σ)) i = 0 := fun i => by
    have h := hψ (Pi.single i 1) σ
    rw [hval, hval, single_dotProduct, one_mul] at h
    have h1 : (-1 : ℤˣ) ^ ((Multiplicative.toAdd (ψ σ)) i).val = 1 :=
      mul_left_cancel (a := famDyOf (fam.h 0) (katoCycD 8 σ)) (by rw [mul_one]; exact h.symm)
    generalize (Multiplicative.toAdd (ψ σ)) i = u at h1 ⊢
    revert u
    decide
  exact toAdd_eq_zero.mp (funext hbit)

/-- **`ψG`**: the family characters as characters of `(ℤ/D)ˣ`, `D = famRad fam`. -/
def famPsiG : (ZMod (famRad fam : ℕ))ˣ →* Multiplicative (Fin fam.b → ZMod 2) :=
  MonoidHom.liftOfRightInverse (katoCycD (famRad fam : ℕ))
    (Function.surjInv (katoCycD_surjective (famRad fam : ℕ)))
    (Function.rightInverse_surjInv (katoCycD_surjective (famRad fam : ℕ))) ⟨ψ, famPsi_ker_le fam ψ hψ⟩

theorem famPsiG_spec (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ψ σ = famPsiG fam ψ hψ (katoCycD (famRad fam : ℕ) σ) :=
  (MonoidHom.liftOfRightInverse_comp_apply (katoCycD (famRad fam : ℕ)) _ _
    ⟨ψ, famPsi_ker_le fam ψ hψ⟩ σ).symm

/-- **`ψo`**: the odd part of `χ₀ = familyChar 0` at the level `famRad fam`. -/
def famPsiO : (ZMod (famRad fam : ℕ))ˣ →* ℤˣ :=
  haveI : NeZero (fam.h 0).natAbs := ⟨famH_natAbs_ne_zero fam 0⟩
  (Classical.choose (familyChar_famDyOf fam 0)).comp (ZMod.unitsMap (famH_natAbs_dvd_famRad fam 0))

/-- **`ψ₂`**: the dyadic part of the family (independent of `x`). -/
def famPsi2 : FullGroup 1 →* ℤˣ := famDyOf (fam.h 0)

theorem familyChar_zero_fac (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    familyChar katoGTOmega fam 0 σ =
      famPsiO fam (katoCycD (famRad fam : ℕ) σ) * katoDyChar (famPsi2 fam) σ := by
  have : NeZero (fam.h 0).natAbs := ⟨famH_natAbs_ne_zero fam 0⟩
  rw [Classical.choose_spec (familyChar_famDyOf fam 0) σ, famPsiO, MonoidHom.comp_apply,
    ← katoCycD_compat (famH_natAbs_dvd_famRad fam 0) σ]
  rfl

include hψ in
/-- **The standard `Ψ` of the family**: for every constituent `x`,
`familyChar x σ = (ψo · ε_x ∘ ψG)(κ_D σ) · χ_{ψ₂}(σ)`, `D = famRad fam`. -/
theorem familyChar_famFac (x : Fin fam.b → ZMod 2) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    familyChar katoGTOmega fam x σ =
      (famPsiO fam * (famEpsX fam x).comp (famPsiG fam ψ hψ)) (katoCycD (famRad fam : ℕ) σ) *
        katoDyChar (famPsi2 fam) σ := by
  rw [hψ x σ, familyChar_zero_fac, MonoidHom.mul_apply, MonoidHom.comp_apply, ← famPsiG_spec]
  exact mul_right_comm _ _ _

end Fam

end ZInQ.Manuscript.RC.Even.AppE
