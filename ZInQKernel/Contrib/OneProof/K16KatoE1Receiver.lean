import ZInQKernel.Contrib.OneProof.K16KatoE1Cone
import ZInQKernel.Contrib.OneProof.K16KatoFrobCyc
import ZInQKernel.Contrib.OneProof.RC.Even.K16ConeData

/-! # The receiver's `hE1` from (E.1)

For a (K16) cone `C : K16ConeData R`, an `R`-linear identification
`e : C.Mj ≃ₗ[R] R ⊗_{KatoLam} katoNAH M E' χ hχ 1` (C2's `katoNAConeMj`), Kato's zeta node `Z` with
`KatoProp812 Z`, levels `d ∣ F` and `χ = ψ ∘ κ_d`:

* `katoE1_y`: `y_{2^∞} = katoYMj Z e d ψ hψ`; `katoE1_z`: `z = C.f₁((aⁿ · F_bad) · (Z_F)_x)`;
* **`katoE1_hE1`**: given the place matching `∏_{inactiveGood} E q = ∏_{ℓ ∈ prime(F) \ prime(2dN)}
  katoEulerFactor (a_ℓ) (ψ ℓ) ℓ` (in `R`), the receiver's
  `z = C.f₁((aⁿ · ∏_{oldBad} det φ_q · ∏_{inactiveGood} E q) • y)` (`E4aRestInputs.hE1`).
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaSystem W M)
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
  {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (C : K16ConeData R)
  (e : C.Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)

/-- **`z = C.f₁((aⁿ · F_bad) · (Z_F)_x)`** (tex 7253–7256). -/
def katoE1_z {d F : ℕ+} (h : (d : ℕ) ∣ F) (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD d σ)) (type : C.ι → OddPrimeType) (a : R) (n : ℕ) : C.Mfull :=
  C.f₁ ((a ^ n * ∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad), LinearMap.det (C.φ q)) •
    katoYMj Z e F (ψ.comp (ZMod.unitsMap h))
      (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]))

/-- **The receiver's `hE1`** from (E.1) and the place matching. -/
theorem katoE1_hE1 (hP : KatoProp812 Z) {d F : ℕ+} (h : (d : ℕ) ∣ F) (hodd : Odd (F : ℕ))
    (hsq : Squarefree (F : ℕ)) (hcop : Nat.Coprime F (Z.c * Z.ds)) (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD d σ)) (type : C.ι → OddPrimeType) (E : C.ι → R) (a : R) (n : ℕ)
    (hmatch : ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q =
      algebraMap cycIwasawaRing R
        (∏ ℓ ∈ katoNewPrimes W d F, katoEulerFactorD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ)) :
    katoE1_z Z C e h ψ hψ type a n =
      C.f₁ ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
        LinearMap.det (C.φ q)) *
        ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) •
          katoYMj Z e d ψ hψ) := by
  rw [katoE1_z, katoE1_Mj Z e hP h hodd hsq hcop ψ hψ, smul_smul, hmatch, Finset.prod_map_toList]

end ZInQ.Manuscript.RC.KatoSupport
