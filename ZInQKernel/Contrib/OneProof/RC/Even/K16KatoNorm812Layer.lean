import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Link

/-! # Layer lemmas for the world's operators, and the C4 interface

* `katoZSHComp x n k` : the `(n, k)` layer of `x : katoZSHgen T ρ hc M D`.
* `katoShapProjLayer` / `katoShapProjH_layer` : the layers of `katoShapProjH` (PROVED, `rfl`).
* `katoFrobInvOpLayer` / `katoFrobInvOp_layer` : the layers of `katoFrobInvOp` (PROVED).
* `KatoFrobCompat T ρ hc M D hodd conj` : **the C4 statement**, for a family `conj` of
  conjugation operators on `Ext¹_{Gal(Ω/ℚ(μ_m))}(ℤ, T/2^k)` (to be instantiated with Kato's
  conjugation `katoFieldConj`).
-/

open CategoryTheory
open ZInQ.Contrib.EtaleFieldGalois

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T)
  (hc : KatoContinuous T ρ) (M : ℕ) [NeZero M]

/-- The coefficient family of `katoZSHgen T ρ hc M D`. -/
abbrev katoZSHCoef (D : ℕ+) : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
  katoNATA (katoShapT T D) (katoShapRho T ρ D) (katoShapCont (D : ℕ) hc)

/-- The `(n, k)` layer of an element of `katoZSHgen T ρ hc M D`. -/
def katoZSHComp {D : ℕ+} (x : katoZSHgen T ρ hc M D) (n k : ℕ) :
    katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k)) :=
  x.1 n k

/-- The `(n, k)` layer of `katoShapProjH` (the coefficient projection `ℤ₂[(ℤ/D')ˣ] → ℤ₂[(ℤ/D)ˣ]`). -/
def katoShapProjLayer {D D' : ℕ+} (h : (D : ℕ) ∣ D') (n k : ℕ) :
    katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D' k)) →+
      katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k)) :=
  (katoKOKatoMap M 1 n ((katoKOSheaf M).map
    (katoNATAHom _ _ (katoShapProj_equivariant T ρ h) k))).hom

theorem katoShapProjH_layer {D D' : ℕ+} (h : (D : ℕ) ∣ D') (x : katoZSHgen T ρ hc M D') (n k : ℕ) :
    katoZSHComp T ρ hc M (katoShapProjH T ρ hc M h x) n k =
      katoShapProjLayer T ρ hc M h n k (katoZSHComp T ρ hc M x n k) :=
  rfl

/-- The `(n, k)` layer of `katoFrobInvOp ℓ` (`ℓ` odd): the Λ-action of `(fullFrobUnit ℓ)⁻¹` after
the coefficient multiplication by `(ℓ mod D)⁻¹`. -/
def katoFrobInvOpLayer (D : ℕ+) (ℓ : ℕ) (hℓ : Odd ℓ) (n k : ℕ) :
    katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k)) →+
      katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k)) :=
  (katoNAKatoPsi M 1 (katoNATA_tors _ _ _) n k (((fullFrobUnit ℓ hℓ)⁻¹ :
      ZInQ.Manuscript.RC.Even.fullIwasawaRingˣ) : ZInQ.Manuscript.RC.Even.fullIwasawaRing)).comp
    (katoKOKatoMap M 1 n ((katoKOSheaf M).map
      (katoNATAHom _ _ (katoShapMul_equivariant T ρ D (katoUnitMod D ℓ)⁻¹) k))).hom

theorem katoFrobInvOp_layer (D : ℕ+) (ℓ : ℕ) (hℓ : Odd ℓ) (x : katoZSHgen T ρ hc M D) (n k : ℕ) :
    katoZSHComp T ρ hc M (katoFrobInvOp T ρ hc M D ℓ x) n k =
      katoFrobInvOpLayer T ρ hc M D ℓ hℓ n k (katoZSHComp T ρ hc M x n k) := by
  simp only [katoFrobInvOp, hℓ, ↓reduceDIte]
  rfl

/-- **The C4 statement** (`R2`): through the comparison `Ψ = katoWorldToKato`, the world's
Frobenius operator `katoFrobInvOp ℓ` is conjugation by `σ_ℓ⁻¹` on Kato's side, for every lift
`g ∈ Gal(Ω/ℚ)` of `σ_ℓ ∈ Gal(ℚ(μ_m)/ℚ)` (`κ_m(g) = ℓ`, `m = 2^{n+2} D`). The family `conj` is to be
instantiated with Kato's conjugation `katoFieldConj`. -/
def KatoFrobCompat (D : ℕ+) (hodd : Odd (D : ℕ))
    (conj : (m : ℕ) → (katoGTOmega ≃ₐ[ℚ] katoGTOmega) → (k : ℕ) →
      Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega)) (katoKCoef (katoCycF m) T ρ hc k) 1 →+
        Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega)) (katoKCoef (katoCycF m) T ρ hc k) 1) :
    Prop :=
  ∀ (n k ℓ : ℕ) (hℓ : Odd ℓ), ℓ.Prime → ℓ.Coprime (D : ℕ) →
    ∀ g : katoGTOmega ≃ₐ[ℚ] katoGTOmega,
      haveI : NeZero (2 ^ (n + 2) * (D : ℕ)) := ⟨katoMm_ne_zero (D : ℕ) n⟩
      katoCycD (2 ^ (n + 2) * (D : ℕ)) g = katoUnitMod (2 ^ (n + 2) * (D : ℕ)) ℓ →
      ∀ y, katoWorldToKato T ρ hc M D hodd n k (katoFrobInvOpLayer T ρ hc M D ℓ hℓ n k y) =
        conj (2 ^ (n + 2) * (D : ℕ)) g⁻¹ k (katoWorldToKato T ρ hc M D hodd n k y)

end ZInQ.Manuscript.RC.KatoSupport
