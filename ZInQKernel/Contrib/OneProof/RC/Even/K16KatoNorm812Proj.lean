import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Nat
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Shap

/-! # `Ψ` intertwines the world's coefficient projection with field corestriction

For odd `D ∣ D'` and `m = 2^{n+2} D`, `m' = 2^{n+2} D'`, the comparison `Ψ = katoWorldToKato`
sends the world's projection `ℤ₂[(ℤ/D')ˣ] → ℤ₂[(ℤ/D)ˣ]` (`katoShapProjLayer`) to corestriction
from `ℚ(μ_{m'})` to `ℚ(μ_m)` (`katoFieldCor`): `katoWorldToKato_proj` (PROVED), from C3
(`katoLCCoef_cor`), the naturality of `katoWorldRes` and the coefficient square
`katoCoindFwdQ_proj` (projection = fibre sum under `katoCoindIsoQ`).
-/

open CategoryTheory
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]

omit [Module ℤ_[2] T] in
theorem katoCoeff_mapDomain_units {D D' : ℕ} [NeZero D'] (h : D ∣ D') (y : katoShapGR D') (x : (ZMod D)ˣ) :
    (MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap h) y).coeff x =
      ∑ x' ∈ Finset.univ.filter (fun x' => ZMod.unitsMap h x' = x), y.coeff x' := by
  classical
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
    rw [Finset.sum_add_distrib]
  | single x' c =>
    rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_filter]

variable (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T) (hc : KatoContinuous T ρ)

/-- **The coefficient square**: under `katoCoindFwdQ`, the world's projection
`ℤ₂[(ℤ/D')ˣ] → ℤ₂[(ℤ/D)ˣ]` is the fibre sum along `(ℤ/D')ˣ → (ℤ/D)ˣ`. -/
theorem katoCoindFwdQ_proj {D D' : ℕ} [NeZero D] [NeZero D'] (h : D ∣ D') (k : ℕ)
    (v : (katoNATA (katoShapT T D') (katoShapRho T ρ D') (katoShapCont D' hc) k).obj.V)
    (x : (ZMod D)ˣ) :
    katoCoindFwdQ T D k ((katoNATAHom (katoShapCont D' hc) (katoShapCont D hc)
      (katoShapProj_equivariant T ρ h) k).hom.hom v) x =
      ∑ x' ∈ Finset.univ.filter (fun x' => ZMod.unitsMap h x' = x), katoCoindFwdQ T D' k v x' := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (katoNATPow (katoShapT T D') k) v
  change katoCoindFwdQ T D k ((katoNATPow (katoShapT T D) k).mkQ (katoShapProj T h w)) x = _
  induction w using TensorProduct.inductionOn with
  | tmul t y =>
    rw [katoShapProj, TensorProduct.map_tmul, katoCoindFwdQ_mk]
    simp only [LinearMap.id_coe, id_eq, AlgHom.toLinearMap_apply]
    rw [katoCoeff_mapDomain_units, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [katoCoindFwdQ_mk]
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, ha, hb, Finset.sum_add_distrib]

section ProjQ

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ₂ Γ₁ : Type} [CommGroup Γ₂] [CommGroup Γ₁] [Fintype Γ₂] [DecidableEq Γ₁]
  [TopologicalSpace Γ₂] [DiscreteTopology Γ₂] [TopologicalSpace Γ₁] [DiscreteTopology Γ₁] [Finite Γ₁]
  (q₂ : G →* Γ₂) (π : Γ₂ →* Γ₁) (q₁ : G →* Γ₁) (hπ : ∀ σ, π (q₂ σ) = q₁ σ)
  (hq₂ : Continuous q₂) (hq₁ : Continuous q₁)

/-- The fibre-sum projection `galCoindTensor q₂ M ⟶ galCoindTensor q₁ M` for `q₁ = π ∘ q₂`
(pointwise), `(P f)(y) = Σ_{π x = y} f(x)`. -/
def katoCoindProjQ (M : DiscreteGMod G) :
    (galCoindTensor q₂ hq₂).obj M ⟶ (galCoindTensor q₁ hq₁).obj M :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (katoCoindProjFun π M.obj)
      comm := fun σ => by
        ext f
        funext y
        have h := katoCoindProj_comm_aux π (M.obj.ρ σ).asHom.hom f y (q₂ σ)
        rw [hπ σ] at h
        exact h }

end ProjQ

section C3Q

variable (L L₁ L₂ Ω : Type) [Field L] [Field L₁] [Field L₂] [Field Ω]
  [Algebra L L₁] [Algebra L₁ L₂] [Algebra L L₂] [Algebra L Ω] [Algebra L₁ Ω] [Algebra L₂ Ω]
  [IsScalarTower L L₁ Ω] [IsScalarTower L₁ L₂ Ω] [IsScalarTower L L₂ Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L₁ Ω] [Algebra.IsSeparable L₂ Ω]
  [FiniteDimensional L L₁] [FiniteDimensional L₁ L₂] [FiniteDimensional L L₂]
  [Algebra.IsSeparable L L₁] [Algebra.IsSeparable L₁ L₂] [Algebra.IsSeparable L L₂]
  [(katoLCPhi L L₁ Ω).range.FiniteIndex] [(katoLCPhi L₁ L₂ Ω).range.FiniteIndex]
  [(katoLCPhi L L₂ Ω).range.FiniteIndex]
  {Γ₂ Γ₁ : Type} [CommGroup Γ₂] [CommGroup Γ₁] [Fintype Γ₂] [DecidableEq Γ₁]
  [TopologicalSpace Γ₂] [DiscreteTopology Γ₂] [TopologicalSpace Γ₁] [DiscreteTopology Γ₁] [Finite Γ₁]
  (q₂ : (Ω ≃ₐ[L] Ω) →* Γ₂) (π : Γ₂ →* Γ₁) (q₁ : (Ω ≃ₐ[L] Ω) →* Γ₁) (hπ : ∀ σ, π (q₂ σ) = q₁ σ)
  (hq₂c : Continuous q₂) (hq₁c : Continuous q₁)
  (hq₂s : Function.Surjective q₂) (hq₁s : Function.Surjective q₁)
  (hker₂ : q₂.ker = (katoLCPhi L L₂ Ω).range) (hker₁ : q₁.ker = (katoLCPhi L L₁ Ω).range)

/-- **C3 with `q₁ = π ∘ q₂` pointwise** (`katoLCCoef_cor`). -/
theorem katoLCCoef_corQ (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (n : ℕ)
    (x : Abelian.Ext (trivialZ (Ω ≃ₐ[L₂] Ω)) ((katoLCRes L L₂ Ω).obj M) n) :
    katoLCGaloisCoefficient L L₁ Ω q₁ hq₁c hq₁s hker₁ M n
        (katoLCCor L₁ L₂ Ω ((katoLCRes L L₁ Ω).obj M) n x) =
      (katoLCGaloisCoefficient L L₂ Ω q₂ hq₂c hq₂s hker₂ M n x).comp
        (Abelian.Ext.mk₀ (katoCoindProjQ q₂ π q₁ hπ hq₂c hq₁c M)) (add_zero n) := by
  obtain rfl : q₁ = π.comp q₂ := (MonoidHom.ext hπ).symm
  exact katoLCCoef_cor L L₁ L₂ Ω q₂ π hq₂c hq₁c hq₂s hq₁s hker₂ hker₁ M n x

/-- `Res_{L₁}^{L₂} ∘ Res_L^{L₁} = Res_L^{L₂}` (identity on the carrier). -/
def katoLCResComp (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) :
    (katoLCRes L₁ L₂ Ω).obj ((katoLCRes L L₁ Ω).obj M) ≅ (katoLCRes L L₂ Ω).obj M :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => rfl))

/-- **C3, with the restriction composite made explicit** (no definitional unfolding needed at
concrete fields). -/
theorem katoLCCoef_corR (M : DiscreteGMod (Ω ≃ₐ[L] Ω)) (n : ℕ)
    (x : Abelian.Ext (trivialZ (Ω ≃ₐ[L₂] Ω)) ((katoLCRes L L₂ Ω).obj M) n) :
    katoLCGaloisCoefficient L L₁ Ω q₁ hq₁c hq₁s hker₁ M n
        (katoLCCor L₁ L₂ Ω ((katoLCRes L L₁ Ω).obj M) n
          (x.comp (Abelian.Ext.mk₀ (katoLCResComp L L₁ L₂ Ω M).inv) (add_zero n))) =
      (katoLCGaloisCoefficient L L₂ Ω q₂ hq₂c hq₂s hker₂ M n x).comp
        (Abelian.Ext.mk₀ (katoCoindProjQ q₂ π q₁ hπ hq₂c hq₁c M)) (add_zero n) := by
  have hi : (katoLCResComp L L₁ L₂ Ω M).inv = 𝟙 _ := rfl
  erw [hi, Abelian.Ext.comp_mk₀_id]
  exact katoLCCoef_corQ L L₁ L₂ Ω q₂ π q₁ hπ hq₂c hq₁c hq₂s hq₁s hker₂ hker₁ M n x

end C3Q

section CorNat

theorem katoExt_mk₀_square {C : Type*} [Category C] [Abelian C] [HasExt C] {X A B A' B' : C} {n : ℕ}
    (y : Abelian.Ext X A n) (a : A ⟶ B) (b : B ⟶ B') (c : A ⟶ A') (d : A' ⟶ B')
    (h : a ≫ b = c ≫ d) :
    (y.comp (Abelian.Ext.mk₀ a) (add_zero n)).comp (Abelian.Ext.mk₀ b) (add_zero n) =
      (y.comp (Abelian.Ext.mk₀ c) (add_zero n)).comp (Abelian.Ext.mk₀ d) (add_zero n) := by
  rw [Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), Abelian.Ext.mk₀_comp_mk₀, h,
    ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega)]

variable (L L' Ω : Type) [Field L] [Field L'] [Field Ω] [Algebra L L'] [Algebra L Ω] [Algebra L' Ω]
  [IsScalarTower L L' Ω] [IsSepClosed Ω] [Algebra.IsSeparable L Ω] [Algebra.IsSeparable L' Ω]
  [FiniteDimensional L L'] [Algebra.IsSeparable L L'] [(katoLCPhi L L' Ω).range.FiniteIndex]

/-- **Corestriction is natural in the coefficient.** -/
theorem katoLCCor_comp_mk₀ {N N' : DiscreteGMod (Ω ≃ₐ[L] Ω)} (f : N ⟶ N') (n : ℕ)
    (y : Abelian.Ext (trivialZ (Ω ≃ₐ[L'] Ω)) ((katoLCRes L L' Ω).obj N) n) :
    katoLCCor L L' Ω N' n (y.comp (Abelian.Ext.mk₀ ((katoLCRes L L' Ω).map f)) (add_zero n)) =
      (katoLCCor L L' Ω N n y).comp (Abelian.Ext.mk₀ f) (add_zero n) := by
  unfold katoLCCor
  rw [katoLCGaloisShapiro_comp_mk₀]
  exact katoExt_mk₀_square _ _ _ _ _ ((galCoindTrace (katoLCPhi L L' Ω) (katoLCPhi_continuous L L' Ω)
    (katoLCPhi_isOpenMap L L' Ω)).naturality f)

end CorNat

section PsiApply

variable (M : ℕ) [NeZero M] (D : ℕ) [NeZero D] (hodd : Odd D) (n k : ℕ)

/-- The coefficient map `Res A_D ⟶ galCoindTensor κ_D (Res (T/2^k))` inside `Ψ`. -/
abbrev katoPsiCoef :
    (katoLCRes ℚ (Kn n) katoGTOmega).obj
        (katoNATA (katoShapT T D) (katoShapRho T ρ D) (katoShapCont D hc) k) ⟶
      (galCoindTensor (katoPsiQ n D) (katoPsiQ_continuous n D)).obj
        ((katoLCRes ℚ (Kn n) katoGTOmega).obj (katoNATA T ρ hc k)) :=
  (katoLCRes ℚ (Kn n) katoGTOmega).map (katoCoindIsoQ T D k ρ hc).hom ≫
    (katoResCoindIso D n (katoNATA T ρ hc k)).hom

/-- The instance context of `Ψ` at level `D`. -/
theorem katoWorldToKato_apply
    (y : katoKOKatoObj M 1 n ((katoKOSheaf M).obj
      (katoNATA (katoShapT T D) (katoShapRho T ρ D) (katoShapCont D hc) k))) :
    letI := katoKnMAlg D n
    haveI := katoKnCyc_isScalarTower n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
    haveI := katoKnCyc_isScalarTowerQ n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
    haveI : Normal (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
      Normal.tower_top_of_normal ℚ (Kn n) (katoCycF (2 ^ (n + 2) * D))
    haveI : FiniteDimensional (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
      Module.Finite.of_restrictScalars_finite ℚ (Kn n) (katoCycF (2 ^ (n + 2) * D))
    haveI : Algebra.IsSeparable (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    haveI := katoLCFiniteIndex (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega
    katoWorldToKato T ρ hc M D hodd n k y =
      ((katoLCGaloisCoefficient (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega (katoPsiQ n D)
        (katoPsiQ_continuous n D) (katoPsiQ_surjective n D hodd) (katoPsiQ_ker n D hodd)
        ((katoLCRes ℚ (Kn n) katoGTOmega).obj (katoNATA T ρ hc k)) 1).symm
          ((katoWorldRes M n _ y).comp (Abelian.Ext.mk₀ (katoPsiCoef T ρ hc D n k)) (add_zero 1))).comp
        (Abelian.Ext.mk₀ (katoResResIso T ρ hc D n k).hom) (add_zero 1) := by
  simp only [katoWorldToKato, katoExtPostMk₀, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
    AddEquiv.coe_toAddMonoidHom]

end PsiApply

section PsiProj

variable (n k : ℕ) {D D' : ℕ} [NeZero D] [NeZero D'] (h : D ∣ D')

theorem katoPsiQ_unitsMap (σ : katoGTOmega ≃ₐ[Kn n] katoGTOmega) :
    ZMod.unitsMap h (katoPsiQ n D' σ) = katoPsiQ n D σ :=
  katoCycD_unitsMap h _

/-- **The coefficient square at `Gal(Ω/K_n)`**: projection then `Ψ`-coefficient map equals
`Ψ`-coefficient map then fibre sum. -/
theorem katoPsiCoef_proj :
    (katoLCRes ℚ (Kn n) katoGTOmega).map (katoNATAHom (katoShapCont D' hc) (katoShapCont D hc)
        (katoShapProj_equivariant T ρ h) k) ≫ katoPsiCoef T ρ hc D n k =
      katoPsiCoef T ρ hc D' n k ≫ katoCoindProjQ (katoPsiQ n D') (ZMod.unitsMap h) (katoPsiQ n D)
        (katoPsiQ_unitsMap n h) (katoPsiQ_continuous n D') (katoPsiQ_continuous n D)
        ((katoLCRes ℚ (Kn n) katoGTOmega).obj (katoNATA T ρ hc k)) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext v
  funext x
  exact katoCoindFwdQ_proj T ρ hc h k v x

end PsiProj

section FieldCorEq

variable (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L katoGTOmega] [Algebra L' katoGTOmega] [Algebra L L'] [IsScalarTower L L' katoGTOmega]
  [Algebra.IsSeparable L katoGTOmega] [Algebra.IsSeparable L' katoGTOmega]
  [IsScalarTower ℚ L katoGTOmega] [IsScalarTower ℚ L' katoGTOmega] [Normal L L']

/-- `Res_L^{L'} (T/2^k) = T/2^k` over `L'` (identity on the carrier). -/
def katoKCoefResIso (k : ℕ) :
    (katoLCRes L L' katoGTOmega).obj (katoKCoef L T ρ hc k) ≅ katoKCoef L' T ρ hc k :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => rfl))

/-- `katoFieldCor` as `katoLCCor`, with the restriction made explicit. -/
theorem katoFieldCor_eq (k : ℕ)
    (v : Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[L'] katoGTOmega)) (katoKCoef L' T ρ hc k) 1) :
    haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
    haveI : Algebra.IsSeparable L L' := Algebra.IsAlgebraic.isSeparable_of_perfectField
    haveI := katoLCFiniteIndex L L' katoGTOmega
    katoFieldCor L L' T ρ hc k v = katoLCCor L L' katoGTOmega (katoKCoef L T ρ hc k) 1
      (v.comp (Abelian.Ext.mk₀ (katoKCoefResIso T ρ hc L L' k).inv) (add_zero 1)) := by
  have hi : (katoKCoefResIso T ρ hc L L' k).inv = 𝟙 _ := rfl
  erw [hi, Abelian.Ext.comp_mk₀_id]
  rfl

end FieldCorEq

section HmorG

variable (L L₁ L₂ : Type) [Field L] [Field L₁] [Field L₂] [NumberField L] [NumberField L₁]
  [NumberField L₂] [Algebra L katoGTOmega] [Algebra L₁ katoGTOmega] [Algebra L₂ katoGTOmega]
  [Algebra L L₁] [Algebra L₁ L₂] [Algebra L L₂]
  [IsScalarTower L L₁ katoGTOmega] [IsScalarTower L₁ L₂ katoGTOmega] [IsScalarTower L L₂ katoGTOmega]
  [IsScalarTower ℚ L katoGTOmega] [IsScalarTower ℚ L₁ katoGTOmega] [IsScalarTower ℚ L₂ katoGTOmega]
  [Algebra.IsSeparable L katoGTOmega] [Algebra.IsSeparable L₁ katoGTOmega]
  [Algebra.IsSeparable L₂ katoGTOmega]
  [FiniteDimensional L L₁] [FiniteDimensional L₁ L₂] [FiniteDimensional L L₂]
  [Algebra.IsSeparable L L₁] [Algebra.IsSeparable L₁ L₂] [Algebra.IsSeparable L L₂]
  [(katoLCPhi L L₁ katoGTOmega).range.FiniteIndex] [(katoLCPhi L₁ L₂ katoGTOmega).range.FiniteIndex]
  [(katoLCPhi L L₂ katoGTOmega).range.FiniteIndex] [Normal L₁ L₂]

/-- `Res_L^{L₁} ∘ Res_ℚ^L = Res_ℚ^{L₁}` on `T/2^k` (identity on the carrier). -/
def katoResResIsoG (k : ℕ) :
    (katoLCRes L L₁ katoGTOmega).obj ((katoLCRes ℚ L katoGTOmega).obj (katoNATA T ρ hc k)) ≅
      katoKCoef L₁ T ρ hc k :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => rfl))

omit [FiniteDimensional L L₁] [FiniteDimensional L₁ L₂] [FiniteDimensional L L₂]
  [Algebra.IsSeparable L L₁] [Algebra.IsSeparable L₁ L₂] [Algebra.IsSeparable L L₂]
  [(katoLCPhi L L₁ katoGTOmega).range.FiniteIndex] [(katoLCPhi L₁ L₂ katoGTOmega).range.FiniteIndex]
  [(katoLCPhi L L₂ katoGTOmega).range.FiniteIndex] [Normal L₁ L₂] in
/-- The identity-on-carrier square used in `katoWorldToKato_proj` (generic fields). -/
theorem katoHmorG (k : ℕ) :
    (katoLCResComp L L₁ L₂ katoGTOmega
        ((katoLCRes ℚ L katoGTOmega).obj (katoNATA T ρ hc k))).inv ≫
      (katoLCRes L₁ L₂ katoGTOmega).map (katoResResIsoG T ρ hc L L₁ k).hom =
      (katoResResIsoG T ρ hc L L₂ k).hom ≫ (katoKCoefResIso T ρ hc L₁ L₂ k).inv := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  rfl

end HmorG

section PsiProjMain

theorem katoCycF_le_of_dvd (n : ℕ) {D D' : ℕ} [NeZero D'] (h : D ∣ D') :
    katoCycF (2 ^ (n + 2) * D) ≤ katoCycF (2 ^ (n + 2) * D') :=
  katoCycF_mono (katoMm_ne_zero D' n) (mul_dvd_mul_left _ h)

/-- The inclusion `ℚ(μ_m) ⊆ ℚ(μ_{m'})` as an algebra. -/
abbrev katoCycAlg (n : ℕ) {D D' : ℕ} [NeZero D'] (h : D ∣ D') :
    Algebra (katoCycF (2 ^ (n + 2) * D)) (katoCycF (2 ^ (n + 2) * D')) :=
  (IntermediateField.inclusion (katoCycF_le_of_dvd n h)).toAlgebra

theorem katoCycAlg_tower (n : ℕ) {D D' : ℕ} [NeZero D'] (h : D ∣ D') :
    letI := katoCycAlg n h
    IsScalarTower (katoCycF (2 ^ (n + 2) * D)) (katoCycF (2 ^ (n + 2) * D')) katoGTOmega :=
  letI := katoCycAlg n h
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [RingHom.algebraMap_toAlgebra, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply]
    exact (IntermediateField.coe_inclusion _ x).symm

-- measured 222,011 heartbeats (instance context of three cyclotomic fields); 300k leaves margin.
set_option maxHeartbeats 300000 in
/-- **`Ψ` turns the world's coefficient projection into field corestriction** from
`ℚ(μ_{2^{n+2} D'})` to `ℚ(μ_{2^{n+2} D})`. -/
theorem katoWorldToKato_proj (M : ℕ) [NeZero M] (n k : ℕ) {D D' : ℕ} [NeZero D] [NeZero D']
    (hodd : Odd D) (hodd' : Odd D') (h : D ∣ D')
    (y : katoKOKatoObj M 1 n ((katoKOSheaf M).obj
      (katoNATA (katoShapT T D') (katoShapRho T ρ D') (katoShapCont D' hc) k))) :
    letI := katoCycAlg n h
    haveI := katoCycAlg_tower n h
    haveI : Normal (katoCycF (2 ^ (n + 2) * D)) (katoCycF (2 ^ (n + 2) * D')) :=
      Normal.tower_top_of_normal ℚ _ _
    katoWorldToKato T ρ hc M D hodd n k
        ((katoKOKatoMap M 1 n ((katoKOSheaf M).map (katoNATAHom (katoShapCont D' hc)
          (katoShapCont D hc) (katoShapProj_equivariant T ρ h) k))).hom y) =
      katoFieldCor (katoCycF (2 ^ (n + 2) * D)) (katoCycF (2 ^ (n + 2) * D')) T ρ hc k
        (katoWorldToKato T ρ hc M D' hodd' n k y) := by
  let := katoCycAlg n h
  have := katoCycAlg_tower n h
  let := katoKnMAlg D n
  let := katoKnMAlg D' n
  have := katoKnCyc_isScalarTower n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
  have := katoKnCyc_isScalarTower n (2 ^ (n + 2) * D') (dvd_mul_right _ _) (katoMm_ne_zero D' n)
  have := katoKnCyc_isScalarTowerQ n (2 ^ (n + 2) * D) (dvd_mul_right _ _) (katoMm_ne_zero D n)
  have := katoKnCyc_isScalarTowerQ n (2 ^ (n + 2) * D') (dvd_mul_right _ _) (katoMm_ne_zero D' n)
  have : Normal (Kn n) (katoCycF (2 ^ (n + 2) * D)) := Normal.tower_top_of_normal ℚ _ _
  have : Normal (Kn n) (katoCycF (2 ^ (n + 2) * D')) := Normal.tower_top_of_normal ℚ _ _
  have : Normal (katoCycF (2 ^ (n + 2) * D)) (katoCycF (2 ^ (n + 2) * D')) :=
    Normal.tower_top_of_normal ℚ _ _
  have : FiniteDimensional (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
    Module.Finite.of_restrictScalars_finite ℚ _ _
  have : FiniteDimensional (Kn n) (katoCycF (2 ^ (n + 2) * D')) :=
    Module.Finite.of_restrictScalars_finite ℚ _ _
  have : FiniteDimensional (katoCycF (2 ^ (n + 2) * D)) (katoCycF (2 ^ (n + 2) * D')) :=
    Module.Finite.of_restrictScalars_finite ℚ _ _
  have : Algebra.IsSeparable (Kn n) (katoCycF (2 ^ (n + 2) * D)) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.IsSeparable (Kn n) (katoCycF (2 ^ (n + 2) * D')) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.IsSeparable (katoCycF (2 ^ (n + 2) * D)) (katoCycF (2 ^ (n + 2) * D')) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := katoLCFiniteIndex (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega
  have := katoLCFiniteIndex (Kn n) (katoCycF (2 ^ (n + 2) * D')) katoGTOmega
  have := katoLCFiniteIndex (katoCycF (2 ^ (n + 2) * D)) (katoCycF (2 ^ (n + 2) * D')) katoGTOmega
  -- the comparison data
  let N := (katoLCRes ℚ (Kn n) katoGTOmega).obj (katoNATA T ρ hc k)
  let X' := (katoWorldRes M n _ y).comp (Abelian.Ext.mk₀ (katoPsiCoef T ρ hc D' n k)) (add_zero 1)
  let P := katoCoindProjQ (katoPsiQ n D') (ZMod.unitsMap h) (katoPsiQ n D)
    (katoPsiQ_unitsMap n h) (katoPsiQ_continuous n D') (katoPsiQ_continuous n D) N
  have h1 : (katoWorldRes M n _ ((katoKOKatoMap M 1 n ((katoKOSheaf M).map (katoNATAHom
      (katoShapCont D' hc) (katoShapCont D hc) (katoShapProj_equivariant T ρ h) k))).hom y)).comp
        (Abelian.Ext.mk₀ (katoPsiCoef T ρ hc D n k)) (add_zero 1) =
      X'.comp (Abelian.Ext.mk₀ P) (add_zero 1) := by
    rw [katoWorldRes_natural, Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (add_zero 0) (by omega),
      Abelian.Ext.mk₀_comp_mk₀, katoPsiCoef_proj, Abelian.Ext.comp_assoc _ _ _ (add_zero 1)
      (add_zero 0) (by omega), Abelian.Ext.mk₀_comp_mk₀]
  let C := (katoLCGaloisCoefficient (Kn n) (katoCycF (2 ^ (n + 2) * D')) katoGTOmega (katoPsiQ n D')
    (katoPsiQ_continuous n D') (katoPsiQ_surjective n D' hodd') (katoPsiQ_ker n D' hodd') N 1).symm X'
  have h3 := katoLCCoef_corR (Kn n) (katoCycF (2 ^ (n + 2) * D)) (katoCycF (2 ^ (n + 2) * D'))
    katoGTOmega (katoPsiQ n D') (ZMod.unitsMap h) (katoPsiQ n D) (katoPsiQ_unitsMap n h)
    (katoPsiQ_continuous n D') (katoPsiQ_continuous n D) (katoPsiQ_surjective n D' hodd')
    (katoPsiQ_surjective n D hodd) (katoPsiQ_ker n D' hodd') (katoPsiQ_ker n D hodd) N 1 C
  rw [AddEquiv.apply_symm_apply] at h3
  have hmor := katoHmorG T ρ hc (Kn n) (katoCycF (2 ^ (n + 2) * D)) (katoCycF (2 ^ (n + 2) * D')) k
  have eD : katoResResIso T ρ hc D n k = katoResResIsoG T ρ hc (Kn n) (katoCycF (2 ^ (n + 2) * D)) k :=
    rfl
  have eD' : katoResResIso T ρ hc D' n k =
      katoResResIsoG T ρ hc (Kn n) (katoCycF (2 ^ (n + 2) * D')) k := rfl
  rw [katoWorldToKato_apply, katoWorldToKato_apply, h1, ← h3, AddEquiv.symm_apply_apply,
    katoFieldCor_eq, ← katoLCCor_comp_mk₀, eD, eD']
  exact congrArg _ (katoExt_mk₀_square _ _ _ _ _ hmor)

end PsiProjMain

end ZInQ.Manuscript.RC.KatoSupport
