import ZInQKernel.Contrib.OneProof.KatoEtaleEllCone

/-! # The cone module `Mj` of `E_ℓ` is free of rank one at height-one primes

Kato, Astérisque 295 (2004), Theorem 12.4 (2), p. 221 (PRINTED): "𝐇¹(T) is a torsion free
Λ-module, and 𝐇¹(T) ⊗ ℚ = 𝐇¹(V_{F_λ}(f)) is a free Λ ⊗ ℚ-module of rank 1", for "any
Gal(ℚ̄/ℚ)-stable O_λ-lattice T of V_{F_λ}" (12.3: `f` a newform, `Λ = O_λ[[G_∞]]`), any `p`
(including `p = 2`). It is stated here as `Kato1242` / `KatoNAProp1242`, in the same reading as
the (12.2.1), (12.2.2) leaves `KatoNAProp1221`, `KatoNAProp1222` (Kato's `𝐇^q(T)` is `katoNATH`,
`Λ` is `KatoLam`, `Λ ⊗ ℚ = Λ[1/2]` is `Localization.Away 2`).

**Scope.** 12.4 is printed for lattices in `V_{F_λ}(f)` of a newform `f` (over Kato's `Λ`); the
12.2 leaves are printed for general `T` (Kato 12.1–12.2). `KatoNAProp1242` keeps the general-`T`
form of the 12.2 leaves; it is used only at `T = T₂(E_ℓ)(χ_x)`. That lattice lies in
`V_{ℚ₂}(g)(1)` for the newform `g` of the twist `E_ℓ^{χ_x}` (`KatoNewformRep.ofDS`:
`V(g) ≅ V₂E_ℓ^{χ_x}(−1)`), i.e. in a Tate twist of the printed scope. The statements below take
the leaf at `T(χ_x)` itself. **Consumers use the forms `ellConeMj_equiv_of_twInv`,
`ellConeMj_free_of_twInv`, `ellConeMj_finite_of_twInv`, `ellConeMj_finrank_of_twInv`
(`K16KatoTwistUse`), which take the leaf at `T′ = (T₂E_ℓ, κ⁻¹ · ρ(χ_x))`, inside Kato's printed scope,
and derive this file's hypothesis by the proved twist step (`katoNAProp1242_of_twInv`); no twist
reading remains.** (Those forms import this file, so they live downstream of it.)

PROVED:
* `tensor_equiv_self_of_away`: if `Λ[1/2] ⊗_Λ H ≅ Λ[1/2]` and `2` is a unit in a `Λ`-algebra `A`,
  then `A ⊗_Λ H ≅ A`;
* **`ellConeMj_equiv`**: `(katoK16EllConeData ℓ hℓ fam x 𝔭).Mj ≃ₗ[A_𝔭] A_𝔭`, from Milne's
  Proposition 8.1 (constrained form, for Kato's hypotheses on `T(χ_x)`) and `KatoNAProp1242`;
* `ellConeMj_free`, `ellConeMj_finite`, `ellConeMj_finrank`: the input of lane (c)'s
  `toELLIOT_localCmp` (`Mj` free, finite, of rank one), for every prime `𝔭` of `lamHalf`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open scoped TensorProduct Pointwise
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.K16Shapiro

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

/-- **Kato, Theorem 12.4 (2), p. 221**, for a family `H q = 𝐇^q(T)` of `Λ`-modules:
`𝐇¹(T)` is torsion free, and `𝐇¹(T) ⊗ ℚ` is free of rank one over `Λ ⊗ ℚ = Λ[1/2]`. -/
structure Kato1242 (H : ℕ → Type) [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)] : Prop where
  /-- "𝐇¹(T) is a torsion free Λ-module" -/
  torsionFree : Module.IsTorsionFree KatoLam (H 1)
  /-- "𝐇¹(T) ⊗ ℚ … is a free Λ ⊗ ℚ-module of rank 1" -/
  rationalFree : Nonempty (LocalizedModule (Submonoid.powers (2 : KatoLam)) (H 1) ≃ₗ[
    Localization.Away (2 : KatoLam)] Localization.Away (2 : KatoLam))

/-- **Kato (12.4.2), built from `T`**, in the reading of `KatoNAProp1221`: Kato's hypotheses on `T`
give `Kato1242` for `𝐇^q(T) = katoNATH M T ρ _ q`. (Printed scope: lattices in `V_{F_λ}(f)`; see the
module docstring.) -/
def KatoNAProp1242 (M : ℕ) [NeZero M] (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T) : Prop :=
  ∀ hT : KatoGlobalTHyp katoGTOmega T ρ, Kato1242 (katoNATH M T ρ hT.cont)

/-- If `Λ[1/2] ⊗_Λ H ≅ Λ[1/2]` and `2` is a unit in `A`, then `A ⊗_Λ H ≅ A`. -/
theorem tensor_equiv_self_of_away {Λ A H : Type} [CommRing Λ] [CommRing A] [Algebra Λ A]
    [AddCommGroup H] [Module Λ H] (h2 : IsUnit (algebraMap Λ A 2))
    (e : TensorProduct Λ (Localization.Away (2 : Λ)) H ≃ₗ[Localization.Away (2 : Λ)]
      Localization.Away (2 : Λ)) :
    Nonempty (TensorProduct Λ A H ≃ₗ[A] A) := by
  let g : Localization.Away (2 : Λ) →+* A := IsLocalization.Away.lift (2 : Λ) h2
  let iRA : Algebra (Localization.Away (2 : Λ)) A := g.toAlgebra
  have hcomp : ∀ r : Λ, g (algebraMap Λ (Localization.Away (2 : Λ)) r) = algebraMap Λ A r :=
    fun r => IsLocalization.lift_eq _ r
  have : IsScalarTower Λ (Localization.Away (2 : Λ)) A :=
    IsScalarTower.of_algebraMap_eq fun r => (hcomp r).symm
  exact ⟨(TensorProduct.AlgebraTensorModule.cancelBaseChange Λ (Localization.Away (2 : Λ)) A A
    H).symm ≪≫ₗ LinearEquiv.baseChange (Localization.Away (2 : Λ)) A _ _ e ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid (Localization.Away (2 : Λ)) A A⟩

/-- `Kato1242`'s rational freeness as a base change: `Λ[1/2] ⊗_Λ H ≅ Λ[1/2]`, transported along a
`Λ`-linear isomorphism `H ≅ H'`. -/
theorem away_tensor_equiv {H H' : Type} [AddCommGroup H] [Module KatoLam H] [AddCommGroup H']
    [Module KatoLam H'] (ψ : H ≃ₗ[KatoLam] H')
    (h : Nonempty (LocalizedModule (Submonoid.powers (2 : KatoLam)) H ≃ₗ[
      Localization.Away (2 : KatoLam)] Localization.Away (2 : KatoLam))) :
    Nonempty (TensorProduct KatoLam (Localization.Away (2 : KatoLam)) H' ≃ₗ[
      Localization.Away (2 : KatoLam)] Localization.Away (2 : KatoLam)) := by
  obtain ⟨e⟩ := h
  have hb := IsLocalizedModule.isBaseChange (Submonoid.powers (2 : KatoLam))
    (Localization.Away (2 : KatoLam)) (LocalizedModule.mkLinearMap (Submonoid.powers (2 : KatoLam)) H)
  exact ⟨(LinearEquiv.baseChange KatoLam (Localization.Away (2 : KatoLam)) _ _ ψ).symm ≪≫ₗ
    hb.equiv ≪≫ₗ e⟩

section Ell

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {N₀ : ℕ}

/-- **`Mj ≅ A_𝔭`**: the cone module of `E_ℓ` and `χ_x` at a prime `𝔭` of `lamHalf` is free of rank
one, from Milne's Proposition 8.1 (constrained) and Kato (12.4.2) at `T₂(E_ℓ)(χ_x)`. -/
theorem ellConeMj_equiv (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :
    Nonempty ((katoK16EllConeData ℓ hℓ fam x 𝔭).Mj ≃ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭) := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  have _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  have hT : KatoGlobalTHyp katoGTOmega (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) := by
    rw [katoTW_rep_eq, katoELFamilyChar_eq_quadChar fam x]
    exact katoGlobalTHyp_ellTateTwist (Ecurve ℓ) (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
      (two_mem_ellBadSet ℓ) (ecurve_Δ_unit_outside hℓ) hM (fam.h x)
      (katoELFamily_h_ne_zero fam x) (familySqrt Qb fam x) (familySqrt_sq Qb fam x)
      (familySqrt_ne_zero Qb fam x)
  have hK := (h24 hT).rationalFree
  have hψ := katoNATLamEquiv (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
    (isOpen_ker_familyChar Qb fam x) (ellTate (Ecurve ℓ) Qb)
    (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) (katoRTLevelEquiv (Ecurve ℓ)
      (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
    (fun m σ t => katoRTLevelEquiv_equivariant (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) m σ t)
    (fun m t => katoRT_concτA_proj (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) m t) hT.cont 1
  obtain ⟨e⟩ := away_tensor_equiv hψ hK
  have h2 : IsUnit (algebraMap KatoLam (Localization.AtPrime 𝔭) 2) := by
    rw [map_ofNat]
    exact katoELAtPrime_isUnit_two 𝔭
  obtain ⟨f⟩ := tensor_equiv_self_of_away h2 e
  exact ⟨katoELConeMj ℓ hℓ fam x 𝔭 ≪≫ₗ f⟩

theorem ellConeMj_free (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :
    Module.Free (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj := by
  obtain ⟨e⟩ := ellConeMj_equiv ℓ hℓ fam x 𝔭 hM h24
  exact Module.Free.of_equiv e.symm

theorem ellConeMj_finite (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :
    Module.Finite (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj := by
  obtain ⟨e⟩ := ellConeMj_equiv ℓ hℓ fam x 𝔭 hM h24
  exact Module.Finite.equiv e.symm

theorem ellConeMj_finrank (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :
    Module.finrank (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj = 1 := by
  obtain ⟨e⟩ := ellConeMj_equiv ℓ hℓ fam x 𝔭 hM h24
  rw [e.finrank_eq, Module.finrank_self]

end Ell

end ZInQ.Manuscript.RC.KatoSupport
