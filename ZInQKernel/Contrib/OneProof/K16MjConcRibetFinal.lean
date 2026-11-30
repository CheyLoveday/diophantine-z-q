import ZInQKernel.Contrib.OneProof.K16MjConcFinal

/-! # Torsion-freeness of `Mj` from Ribet's vanishing at Ribet's own group

Ribet's theorem is stated for `K = k(all roots of unity)`, with `k = ℚ(√h)`, i.e. for the group
`ribetH s = Gal(Qb/ℚ(s, μ_∞))`: the stabilizer of `s` and of every root of unity. The coefficient
construction uses the larger group `concH χ = ker χ ∩ ⋂ₙ ker κₙ ⊇ ribetH s`.

* `ribetH s`: the subgroup fixing `s` and all roots of unity.
* `ribetH_le_concH`: `ribetH s ≤ concH (quadChar s)`. It fixes `s`, so `χ = 1`, and it fixes the
  `2`-power roots of unity, so `κₙ = 1` (`cycCharLevel_eq_one_of_fix`).
* **`katoK16ConeDataConcGen_noZeroSMulDivisors_Mj_ribet`**: the headline of `K16MjConcFinal` with
  hypothesis `RibetVanishing σV (ribetH s)`, Ribet's statement for `V₂(E)` over `K`. It follows from
  `katoK16ConeDataConcGen_noZeroSMulDivisors_Mj` via `RibetVanishing.mono`.

The definitions `ribetH`, `ribetH_le_concH` and the derivation follow an independent replay of the
previous edition.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.MjTorsionFree ZInQ.Manuscript.RC.KatoSupport

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

/-- **Ribet's group** `Gal(Qb/ℚ(s, μ_∞))`: elements fixing `s` and every root of unity. -/
def ribetH (s : Qb) : Subgroup Gal(Qb/ℚ) :=
  MulAction.stabilizer Gal(Qb/ℚ) s ⊓
    ⨅ z : {z : Qb // ∃ n : ℕ, 0 < n ∧ z ^ n = 1}, MulAction.stabilizer Gal(Qb/ℚ) (z : Qb)

/-- **`ribetH s ≤ concH (quadChar s)`.** -/
theorem ribetH_le_concH {h : ℚ} (s : Qb) (hs : s ^ 2 = (h : Qb)) (hs0 : s ≠ 0) :
    ribetH s ≤ concH (quadChar s hs hs0) := by
  intro g hg
  have hgs : g s = s := hg.1
  refine ⟨?_, ?_⟩
  · change quadChar s hs hs0 g = 1
    simp [quadChar, hgs]
  · change g ∈ ⨅ n, (cycCharLevel Qb n).ker
    rw [Subgroup.mem_iInf]
    intro n
    have : NeZero ((2 ^ (n + 2) : ℕ) : Qb) := ⟨by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact pow_ne_zero _ two_ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qb (2 ^ (n + 2))
    have hfix : g ζ = ζ :=
      (Subgroup.mem_iInf.mp hg.2) ⟨ζ, 2 ^ (n + 2), by positivity, hζ.pow_eq_one⟩
    exact cycCharLevel_eq_one_of_fix n g hζ hfix

section Final

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {M : ℕ} [NeZero M]
  {Ω : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  {Ω' : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v)) (FractionRing (katoOddPlaceStrict ℚ v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]

/-- **`Mj` of the concrete K16 cone is torsion-free**, from Ribet's vanishing for `V₂(E)` over
`ℚ(√h, μ_∞)`. -/
theorem katoK16ConeDataConcGen_noZeroSMulDivisors_Mj_ribet (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (h : ℤ) (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ) (h2S : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (hMilne : MilneEC2Prop81C E S)
    (hSM : ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * M → p ∉ S ∧ ¬ (p : ℤ) ∣ h)
    (hEta : EtaPushEpiOfUnram M)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))
    (a : cycIwasawaRing) (ha2 : ¬ ∃ b, a = 2 * b)
    (ha : Irreducible (algebraMap cycIwasawaRing R a))
    (hRibet : RibetVanishing (fun g => (concσV E g).toAddMonoidHom) (ribetH s)) :
    NoZeroSMulDivisors R (katoK16ConeDataConcGen Ω Ω' E (quadChar s hs hs0)
      (isOpen_ker_quadChar s hs hs0) R hR h2).Mj :=
  katoK16ConeDataConcGen_noZeroSMulDivisors_Mj E h s hs hs0 W hW S h2S hΔ hMilne hSM hEta R hR
    h2 a ha2 ha (hRibet.mono (ribetH_le_concH s hs hs0))

end Final

end ZInQ.Contrib.K16CoeffSheaf
