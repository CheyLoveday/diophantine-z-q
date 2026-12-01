import ZInQKernel.Contrib.OneProof.K16MjConcCoker
import ZInQKernel.Contrib.OneProof.K16MjConcRibet
import ZInQKernel.Contrib.OneProof.K16ConcDet
import ZInQKernel.Contrib.OneProof.MjTorsionFreeGlue

/-! # Torsion-freeness of `Mj` for the concrete K16 cone

For `E/ℚ` elliptic, `χ = quadChar s` (`s² = h`), and `C = katoK16ConeDataConcGen Ω Ω' E χ hχ R hR h2`,
the cone built from `T₂E(χ) ⊗ ℤ/2ⁿ[Γ_n]`:

**`katoK16ConeDataConcGen_noZeroSMulDivisors_Mj`**: `NoZeroSMulDivisors R C.Mj`.

Hypotheses:
* `R` is a discrete valuation ring and flat over `Λ`, with `2` a unit in `R`;
* `a ∈ Λ` with `2 ∤ a`, mapping to a uniformizer of `R`;
* the constrained form of Milne's Proposition 8.1 for an integral model `W` of `E`, with every prime
  `p ∤ 2M` outside `S` and prime to `h` (`hSM`);
* `EtaPushEpiOfUnram M`: `η_*` is exact on modules unramified on `U`;
* `RibetVanishing` for `V₂(E)` and `H = ker χ ∩ ker κ`.

The proof combines the following inputs to the Mj wiring:
* `hK` is `conc_hK`;
* `hCfin` is `conc_hCfin`;
* `hC` (with `e = 0`) is `conc_hC_of_ribet`, using `concφ`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.MjTorsionFree ZInQ.Manuscript.RC.KatoSupport

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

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

/-- **`Mj` of the concrete K16 cone is torsion-free.** -/
theorem katoK16ConeDataConcGen_noZeroSMulDivisors_Mj (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : ℤ) (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ) (h2S : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (hMilne : MilneEC2Prop81C E S)
    (hSM : ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * M → p ∉ S ∧ ¬ (p : ℤ) ∣ h)
    (hEta : EtaPushEpiOfUnram M)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))
    (a : cycIwasawaRing) (ha2 : ¬ ∃ b, a = 2 * b)
    (ha : Irreducible (algebraMap cycIwasawaRing R a))
    (hV : RibetVanishing (fun g => (concσV E g).toAddMonoidHom) (concH (quadChar s hs hs0))) :
    NoZeroSMulDivisors R (katoK16ConeDataConcGen Ω Ω' E (quadChar s hs hs0)
      (isOpen_ker_quadChar s hs hs0) R hR h2).Mj := by
  have ha0 : a ≠ 0 := fun h0 => ha2 ⟨0, by rw [h0, mul_zero]⟩
  have : NoZeroSMulDivisors R (katoK16ConeDataConcGen Ω Ω' E (quadChar s hs hs0)
      (isOpen_ker_quadChar s hs hs0) R hR h2).Mfull :=
    lamTower_noZeroSMulDivisors_limHf1 ℚ M R (conc_hc (M := M) E _ (isOpen_ker_quadChar s hs hs0))
      a ha h2 (conc_hK E _ (isOpen_ker_quadChar s hs hs0) ha0)
      (conc_hCfin E h s hs hs0 W hW S h2S hΔ hMilne hSM a hEta) 0
      (fun c hc n => by
        rw [pow_zero, one_smul]
        exact conc_hC_of_ribet E _ (isOpen_ker_quadChar s hs hs0) a ha2 _ hV
          (concφ E h s hs hs0 W hW S h2S hΔ hMilne hSM a hEta)
          (concφ_injective E h s hs hs0 W hW S h2S hΔ hMilne hSM a hEta)
          (concφ_fix E h s hs hs0 W hW S h2S hΔ hMilne hSM a hEta) c hc n)
  exact K16ConeData.noZeroSMulDivisors_Mj _

end Final

end ZInQ.Contrib.K16CoeffSheaf
