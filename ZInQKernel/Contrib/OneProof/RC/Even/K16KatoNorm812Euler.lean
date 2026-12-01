import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Proj
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Layer

/-! # Euler factors: the world's layers and Kato's side

* `katoNAKatoPsi_algebraMap` : a scalar `c ∈ ℤ₂ ⊆ Λ` acts on the `(n, m)` layer as `c mod 2^m`.
* `katoEulerOpLayer` / `katoEulerProdLayer` and the layer lemmas `katoEulerOp_layer`,
  `katoEulerProd_layer` (PROVED).
* `katoFrobLift m ℓ` (a lift of `σ_ℓ`), `katoEulerF` / `katoEulerFProd` (Kato's Euler factors, for a
  conjugation family `conj`), and `katoWorldToKato_euler`: `Ψ` intertwines the two (from C4).
-/

open CategoryTheory
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

theorem katoKOTheta_algebraMap (n m : ℕ) (c : ℤ_[2]) :
    katoKOTheta n m (algebraMap ℤ_[2] ZInQ.Manuscript.RC.Even.fullIwasawaRing c) =
      MonoidAlgebra.single 1 (PadicInt.toZModPow m c) := by
  rw [katoKOTheta_eq n m (max n m) (le_max_left n m) (le_max_right n m)]
  have h1 : ZInQ.Manuscript.RC.IwasawaLimit.seqRingLimProj ZInQ.Manuscript.RC.Even.fullTransition
      (max n m) (algebraMap ℤ_[2] ZInQ.Manuscript.RC.Even.fullIwasawaRing c) =
      MonoidAlgebra.single 1 (PadicInt.toZModPow (max n m) c) :=
    ZInQ.Manuscript.RC.Even.algebraMap_fullIwasawaRing_apply_coe c (max n m)
  rw [h1, katoKORed_single, map_one, ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ (le_max_right n m)]

theorem katoNAKatoPsi_algebraMap (M : ℕ) [NeZero M] (q : ℕ)
    {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (hA : ∀ (m : ℕ) (x : (A m).obj.V), 2 ^ m • x = 0)
    (n m : ℕ) (c : ℤ_[2]) (y : katoKOLevel M q A n m) :
    katoNAKatoPsi M q hA n m (algebraMap ℤ_[2] ZInQ.Manuscript.RC.Even.fullIwasawaRing c) y =
      (PadicInt.toZModPow m c).val • y := by
  unfold katoNAKatoPsi katoKOPsi
  rw [RingHom.comp_apply, katoKOTheta_algebraMap]
  unfold katoKOLevelAct
  rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one, katoKOScalar_apply]

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T)
  (hc : KatoContinuous T ρ) (M : ℕ) [NeZero M]

section Layers

variable {T ρ hc M} {D : ℕ+}

theorem katoZSHComp_add (x y : katoZSHgen T ρ hc M D) (n k : ℕ) :
    katoZSHComp T ρ hc M (x + y) n k = katoZSHComp T ρ hc M x n k + katoZSHComp T ρ hc M y n k :=
  rfl

theorem katoZSHComp_sub (x y : katoZSHgen T ρ hc M D) (n k : ℕ) :
    katoZSHComp T ρ hc M (x - y) n k = katoZSHComp T ρ hc M x n k - katoZSHComp T ρ hc M y n k :=
  rfl

theorem katoZSHComp_smul (l : ZInQ.Manuscript.RC.Even.fullIwasawaRing) (x : katoZSHgen T ρ hc M D)
    (n k : ℕ) :
    katoZSHComp T ρ hc M (l • x) n k =
      katoNAKatoPsi M 1 (katoNATA_tors _ _ _) n k l (katoZSHComp T ρ hc M x n k) :=
  rfl

theorem katoZSHComp_algebraMap_smul (c : ℤ_[2]) (x : katoZSHgen T ρ hc M D) (n k : ℕ) :
    katoZSHComp T ρ hc M (algebraMap ℤ_[2] ZInQ.Manuscript.RC.Even.fullIwasawaRing c • x) n k =
      (PadicInt.toZModPow k c).val • katoZSHComp T ρ hc M x n k := by
  rw [katoZSHComp_smul, katoNAKatoPsi_algebraMap]

end Layers

/-- The `(n, k)` layer of the Euler factor `katoEulerOp a ℓ`. -/
def katoEulerOpLayer (D : ℕ+) (a : ℤ) (ℓ n k : ℕ) :
    katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k)) →+
      katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k)) :=
  if hℓ : Odd ℓ then
    AddMonoidHom.id _ -
      (PadicInt.toZModPow k ((a : ℤ_[2]) * ZInQ.Contrib.K16LocalCone.qinvZ2 ℓ hℓ)).val •
        katoFrobInvOpLayer T ρ hc M D ℓ hℓ n k +
      (PadicInt.toZModPow k (ZInQ.Contrib.K16LocalCone.qinvZ2 ℓ hℓ)).val •
        (katoFrobInvOpLayer T ρ hc M D ℓ hℓ n k).comp (katoFrobInvOpLayer T ρ hc M D ℓ hℓ n k)
  else AddMonoidHom.id _

theorem katoEulerOp_layer (D : ℕ+) (a : ℤ) (ℓ : ℕ) (x : katoZSHgen T ρ hc M D) (n k : ℕ) :
    katoZSHComp T ρ hc M (katoEulerOp T ρ hc M D a ℓ x) n k =
      katoEulerOpLayer T ρ hc M D a ℓ n k (katoZSHComp T ρ hc M x n k) := by
  unfold katoEulerOp katoEulerOpLayer
  by_cases hℓ : Odd ℓ
  · simp only [hℓ, ↓reduceDIte, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, pow_two, Module.End.mul_apply, AddMonoidHom.add_apply,
      AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      AddMonoidHom.coe_comp, Function.comp_apply]
    rw [katoZSHComp_add, katoZSHComp_sub, katoZSHComp_algebraMap_smul, katoZSHComp_algebraMap_smul,
      katoFrobInvOp_layer T ρ hc M D ℓ hℓ, katoFrobInvOp_layer T ρ hc M D ℓ hℓ,
      katoFrobInvOp_layer T ρ hc M D ℓ hℓ]
  · simp only [hℓ, ↓reduceDIte, Module.End.one_apply, AddMonoidHom.id_apply]

/-- The `(n, k)` layer of `katoEulerProd a S`. -/
def katoEulerProdLayer (D : ℕ+) (a : ℕ → ℤ) (S : Finset ℕ) (n k : ℕ) :
    katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k)) →+
      katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k)) :=
  S.toList.foldr (fun ℓ f => (katoEulerOpLayer T ρ hc M D (a ℓ) ℓ n k).comp f) (AddMonoidHom.id _)

theorem katoEulerList_layer (D : ℕ+) (a : ℕ → ℤ) (L : List ℕ) (x : katoZSHgen T ρ hc M D) (n k : ℕ) :
    katoZSHComp T ρ hc M ((L.map fun ℓ => katoEulerOp T ρ hc M D (a ℓ) ℓ).prod x) n k =
      L.foldr (fun ℓ f => (katoEulerOpLayer T ρ hc M D (a ℓ) ℓ n k).comp f) (AddMonoidHom.id _)
        (katoZSHComp T ρ hc M x n k) := by
  induction L generalizing x with
  | nil => rfl
  | cons ℓ L ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, katoEulerOp_layer, ih, List.foldr_cons,
      AddMonoidHom.comp_apply]

theorem katoEulerProd_layer (D : ℕ+) (a : ℕ → ℤ) (S : Finset ℕ) (x : katoZSHgen T ρ hc M D)
    (n k : ℕ) :
    katoZSHComp T ρ hc M (katoEulerProd T ρ hc M D a S x) n k =
      katoEulerProdLayer T ρ hc M D a S n k (katoZSHComp T ρ hc M x n k) :=
  katoEulerList_layer T ρ hc M D a S.toList x n k

/-- A lift `g ∈ Gal(Ω/ℚ)` of `σ_ℓ ∈ Gal(ℚ(μ_m)/ℚ)`: `κ_m(g) = ℓ mod m`. -/
def katoFrobLift (m : ℕ) [NeZero m] (ℓ : ℕ) : katoGTOmega ≃ₐ[ℚ] katoGTOmega :=
  Classical.choose (katoCycD_surjective m (katoUnitMod m ℓ))

theorem katoFrobLift_spec (m : ℕ) [NeZero m] (ℓ : ℕ) :
    katoCycD m (katoFrobLift m ℓ) = katoUnitMod m ℓ :=
  Classical.choose_spec (katoCycD_surjective m (katoUnitMod m ℓ))

/-- The type of a conjugation family on Kato's side (`katoFieldConj` has this type). -/
abbrev KatoConjFamily : Type :=
  (m : ℕ) → (katoGTOmega ≃ₐ[ℚ] katoGTOmega) → (k : ℕ) →
    Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega)) (katoKCoef (katoCycF m) T ρ hc k) 1 →+
      Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega)) (katoKCoef (katoCycF m) T ρ hc k) 1

/-- **Kato's Euler factor** `1 − a_ℓ ℓ⁻¹ σ_ℓ⁻¹ + ℓ⁻¹ σ_ℓ⁻²` on `Ext¹_{Gal(Ω/ℚ(μ_m))}(ℤ, T/2^k)`,
`m = 2^{n+2} D` (Kato, Prop. 8.12 with weight 2, `r = 1`, trivial nebentypus), for a conjugation
family `conj`; `ℓ⁻¹` is the 2-adic inverse `qinvZ2`, read mod `2^k`. -/
def katoEulerF (conj : KatoConjFamily T ρ hc) (D : ℕ+) (n k : ℕ) (a : ℤ) (ℓ : ℕ) :
    Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF (2 ^ (n + 2) * (D : ℕ))] katoGTOmega))
        (katoKCoef (katoCycF (2 ^ (n + 2) * (D : ℕ))) T ρ hc k) 1 →+
      Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF (2 ^ (n + 2) * (D : ℕ))] katoGTOmega))
        (katoKCoef (katoCycF (2 ^ (n + 2) * (D : ℕ))) T ρ hc k) 1 :=
  haveI : NeZero (2 ^ (n + 2) * (D : ℕ)) := ⟨katoMm_ne_zero (D : ℕ) n⟩
  if hℓ : Odd ℓ then
    AddMonoidHom.id _ -
      (PadicInt.toZModPow k ((a : ℤ_[2]) * ZInQ.Contrib.K16LocalCone.qinvZ2 ℓ hℓ)).val •
        conj (2 ^ (n + 2) * (D : ℕ)) (katoFrobLift (2 ^ (n + 2) * (D : ℕ)) ℓ)⁻¹ k +
      (PadicInt.toZModPow k (ZInQ.Contrib.K16LocalCone.qinvZ2 ℓ hℓ)).val •
        (conj (2 ^ (n + 2) * (D : ℕ)) (katoFrobLift (2 ^ (n + 2) * (D : ℕ)) ℓ)⁻¹ k).comp
          (conj (2 ^ (n + 2) * (D : ℕ)) (katoFrobLift (2 ^ (n + 2) * (D : ℕ)) ℓ)⁻¹ k)
  else AddMonoidHom.id _

/-- The product of Kato's Euler factors over `S`. -/
def katoEulerFProd (conj : KatoConjFamily T ρ hc) (D : ℕ+) (n k : ℕ) (a : ℕ → ℤ) (S : Finset ℕ) :
    Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF (2 ^ (n + 2) * (D : ℕ))] katoGTOmega))
        (katoKCoef (katoCycF (2 ^ (n + 2) * (D : ℕ))) T ρ hc k) 1 →+
      Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF (2 ^ (n + 2) * (D : ℕ))] katoGTOmega))
        (katoKCoef (katoCycF (2 ^ (n + 2) * (D : ℕ))) T ρ hc k) 1 :=
  S.toList.foldr (fun ℓ f => (katoEulerF T ρ hc conj D n k (a ℓ) ℓ).comp f) (AddMonoidHom.id _)

/-- **`Ψ` intertwines the Euler factors** (from the C4 statement `KatoFrobCompat`). -/
theorem katoWorldToKato_eulerOp (conj : KatoConjFamily T ρ hc) (D : ℕ+) (hodd : Odd (D : ℕ))
    (hC4 : KatoFrobCompat T ρ hc M D hodd conj) (n k : ℕ) (a : ℤ) (ℓ : ℕ)
    (hℓ : Odd ℓ → ℓ.Prime ∧ ℓ.Coprime (D : ℕ))
    (y : katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k))) :
    katoWorldToKato T ρ hc M D hodd n k (katoEulerOpLayer T ρ hc M D a ℓ n k y) =
      katoEulerF T ρ hc conj D n k a ℓ (katoWorldToKato T ρ hc M D hodd n k y) := by
  unfold katoEulerOpLayer katoEulerF
  by_cases h : Odd ℓ
  · obtain ⟨hp, hcop⟩ := hℓ h
    have : NeZero (2 ^ (n + 2) * (D : ℕ)) := ⟨katoMm_ne_zero (D : ℕ) n⟩
    have hF : ∀ z, katoWorldToKato T ρ hc M D hodd n k (katoFrobInvOpLayer T ρ hc M D ℓ h n k z) =
        conj (2 ^ (n + 2) * (D : ℕ)) (katoFrobLift (2 ^ (n + 2) * (D : ℕ)) ℓ)⁻¹ k
          (katoWorldToKato T ρ hc M D hodd n k z) :=
      fun z => hC4 n k ℓ h hp hcop _ (katoFrobLift_spec _ ℓ) z
    simp only [h, ↓reduceDIte, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.smul_apply, AddMonoidHom.id_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      map_add, map_sub, map_nsmul, hF]
  · simp only [h, ↓reduceDIte, AddMonoidHom.id_apply]

theorem katoWorldToKato_eulerList (conj : KatoConjFamily T ρ hc) (D : ℕ+) (hodd : Odd (D : ℕ))
    (hC4 : KatoFrobCompat T ρ hc M D hodd conj) (n k : ℕ) (a : ℕ → ℤ) (L : List ℕ)
    (hL : ∀ ℓ ∈ L, Odd ℓ → ℓ.Prime ∧ ℓ.Coprime (D : ℕ))
    (y : katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k))) :
    katoWorldToKato T ρ hc M D hodd n k
        (L.foldr (fun ℓ f => (katoEulerOpLayer T ρ hc M D (a ℓ) ℓ n k).comp f) (AddMonoidHom.id _) y) =
      L.foldr (fun ℓ f => (katoEulerF T ρ hc conj D n k (a ℓ) ℓ).comp f) (AddMonoidHom.id _)
        (katoWorldToKato T ρ hc M D hodd n k y) := by
  induction L generalizing y with
  | nil =>
    rw [List.foldr_nil, AddMonoidHom.id_apply, List.foldr_nil, AddMonoidHom.id_apply]
  | cons ℓ L ih =>
    rw [List.foldr_cons, AddMonoidHom.comp_apply, List.foldr_cons, AddMonoidHom.comp_apply,
      katoWorldToKato_eulerOp T ρ hc M conj D hodd hC4 n k (a ℓ) ℓ (hL ℓ List.mem_cons_self),
      ih fun ℓ' hℓ' => hL ℓ' (List.mem_cons_of_mem ℓ hℓ')]

theorem katoWorldToKato_eulerProd (conj : KatoConjFamily T ρ hc) (D : ℕ+) (hodd : Odd (D : ℕ))
    (hC4 : KatoFrobCompat T ρ hc M D hodd conj) (n k : ℕ) (a : ℕ → ℤ) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, Odd ℓ → ℓ.Prime ∧ ℓ.Coprime (D : ℕ))
    (y : katoKOKatoObj M 1 n ((katoKOSheaf M).obj (katoZSHCoef T ρ hc D k))) :
    katoWorldToKato T ρ hc M D hodd n k (katoEulerProdLayer T ρ hc M D a S n k y) =
      katoEulerFProd T ρ hc conj D n k a S (katoWorldToKato T ρ hc M D hodd n k y) := by
  unfold katoEulerProdLayer katoEulerFProd
  exact katoWorldToKato_eulerList T ρ hc M conj D hodd hC4 n k a S.toList
    (fun ℓ hℓ => hS ℓ (Finset.mem_toList.mp hℓ)) y

end ZInQ.Manuscript.RC.KatoSupport
