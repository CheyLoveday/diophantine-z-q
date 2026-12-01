import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.Data.ZMod.QuotientRing

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

open NumberField

/-!
# Inertia acts trivially on unramified subextensions

If `τ ∈ Gal(Qbar/ℚ)` acts trivially modulo a prime `𝔓` of the integral closure of `ℤ` above `q`,
then its restriction to a finite Galois subextension `L` lies in the inertia group of the prime
`𝔓 ∩ 𝓞 L`. The order of that inertia group is the ramification index, which is `1` when `L` is
unramified at `q`; hence `τ` fixes `L` pointwise.
-/

/-- An element of `Gal(Qbar/ℚ)` that acts trivially modulo a prime `𝔓` of the integral closure of
`ℤ` above `q` fixes every finite normal subextension unramified at `q`. -/
theorem fix_of_inertia_of_unramified {Qbar : Type} [Field Qbar] [CharZero Qbar] [IsAlgClosed Qbar]
    (τ : Qbar ≃ₐ[ℚ] Qbar) (q : ℕ) (hq : q.Prime)
    (𝔓 : Ideal (integralClosure ℤ Qbar)) (h𝔓 : 𝔓.IsPrime)
    (hq𝔓 : ((q : ℤ) : integralClosure ℤ Qbar) ∈ 𝔓)
    (hτ : ∀ x : integralClosure ℤ Qbar, ∃ y : integralClosure ℤ Qbar,
      (y : Qbar) = τ (x : Qbar) ∧ y - x ∈ 𝔓)
    (L : IntermediateField ℚ Qbar) [FiniteDimensional ℚ L] [Normal ℚ L]
    (hL : ∀ P : Ideal (NumberField.RingOfIntegers L), P.IsPrime →
      P.LiesOver (Ideal.span {(q : ℤ)}) → Ideal.ramificationIdx P ℤ = 1) :
    ∀ z ∈ L, τ z = z := by
  have : NumberField L := {}
  have : IsGalois ℚ L := {}
  -- the inclusion of the ring of integers of `L` into the integral closure of `ℤ` in `Qbar`
  let f : 𝓞 L →+* integralClosure ℤ Qbar :=
    ((L.val.toRingHom).comp (algebraMap (𝓞 L) L)).codRestrict
      (integralClosure ℤ Qbar) (fun x => x.2.map (L.val.restrictScalars ℤ))
  have hf : ∀ x : 𝓞 L, ((f x : integralClosure ℤ Qbar) : Qbar) = ((x : L) : Qbar) :=
    fun _ => rfl
  let P : Ideal (𝓞 L) := 𝔓.comap f
  have : P.IsPrime := Ideal.comap_isPrime f 𝔓
  have hqP : algebraMap ℤ (𝓞 L) (q : ℤ) ∈ P := by
    show f (algebraMap ℤ (𝓞 L) (q : ℤ)) ∈ 𝔓
    simpa using hq𝔓
  have hqprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have : P.LiesOver (Ideal.span {(q : ℤ)}) :=
    (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' hqprime).mpr hqP
  -- the restriction of `τ` to `L` lies in the inertia group of `P`
  let G := Gal(L/ℚ)
  let τL : G := AlgEquiv.restrictNormal τ L
  have hτL : τL ∈ P.inertia G := by
    rw [Ideal.mem_inertia]
    intro x
    obtain ⟨y, hy, hyx⟩ := hτ (f x)
    have hfx : f (τL • x) = y := by
      apply Subtype.ext
      rw [hy, hf, hf]
      exact AlgEquiv.restrictNormal_commutes τ L (x : L)
    show f (τL • x - x) ∈ 𝔓
    rwa [map_sub, hfx]
  -- residue fields above `q` are finite, hence perfect
  have hspan : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hqprime.ne_zero).mpr hqprime
  have hfin : Finite (Ideal.span {(q : ℤ)}).ResidueField := by
    have : Fact q.Prime := ⟨hq⟩
    have : (Ideal.span {(q : ℤ)}).IsMaximal :=
      hspan.isMaximal (by simpa using hqprime.ne_zero)
    have : Finite (ℤ ⧸ Ideal.span {(q : ℤ)}) :=
      Finite.of_equiv _ (Int.quotientSpanNatEquivZMod q).symm.toEquiv
    exact Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField _).surjective
  -- the inertia group has order equal to the ramification index, which is `1`
  have hcard : Nat.card (P.inertia G) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(q : ℤ)}) P,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(q : ℤ)}) P G]
    exact hL P inferInstance inferInstance
  have h1 : τL = 1 := by
    rw [Subgroup.card_eq_one] at hcard
    simpa [hcard] using hτL
  intro z hz
  have := AlgEquiv.restrictNormal_commutes τ L ⟨z, hz⟩
  have h1' : AlgEquiv.restrictNormal τ L = 1 := h1
  rw [h1'] at this
  simpa using this.symm

end ZInQ.Contrib.K16CoeffSheaf
