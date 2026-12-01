import ZInQKernel.Contrib.OneProof.K16KatoLocTwist
import ZInQKernel.Contrib.OneProof.K16KatoDyadic

/-!
# (α): the localization of the dyadic class, through the twist

Notation as in `K16KatoLocTwist`, `K16KatoPsiH` and `K16KatoDyadic`.

* **`katoPsiTwH_lvl`** (the twist on Kato's levels, PROVED): for `n ≥ 1`, the level-`n` Shapiro form
  of `katoPsiTwH x` at layer `m` is `H^q(Y, j_* katoPsiPhi_{n,m})` of that of `x`:
  `katoKOPsiIso n ((katoPsiTwH x)_{n,m}) = Θ_{n,m}(katoKOPsiIso n (x_{n,m}))`. From the diagonal
  (`katoTwE`, `katoPsiThetaD`), by corestriction (`katoPsiTheta_tn`) and coefficient reduction
  (`katoPsiTheta_tm`). The re-normalisation `katoKOC n` is the same on both sides (`katoKOHIso` is
  levelwise `katoKOPsiIso`), so no separate factor appears.
* `katoGlobDescG_psiTwH`: descent along `φ` of the twisted class is descent along
  `katoPsiPhi_{n,m} ≫ φ` of the class.
* For `Z : KatoZetaData W M` (odd `D`): `katoZlocLvl Z D n m`, the **un-augmented level-`n` local
  class of `Z.z D`** (layer `m` of `H¹(ℚ(ζ_{D·2^{n+2}}) ⊗ ℚ₂, L(1))` in Shapiro form; for odd `D`,
  `n = 0, 1` give Kato's levels `4D`, `8D`), with `katoZlocLvl_eq`: it is `loc₂` of the level-`n`
  global class.
* **`katoZDDyNat_loc`** (the main statement of (α), PROVED): the level-`0` augmented localization of
  the dyadic class `katoZDDyNat … D ψ hψ` at layer `m` is `H¹(Res_ι e_m)` (the tower isomorphism of
  `katoTwTowerIso`) of the level-`1` local descent of `Z.z D` along
  `Φ_ψ ⊗ ℤ[G_1] ≫ katoPsiPhi_{1,m} ≫ (augmentation)` (the `χ₀`-weighted descent).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoTwist

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

section Psi

variable (M : ℕ) [NeZero M] (q : ℕ) (ψb : FullGroup 1 →* ℤˣ)
  (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
  (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ₀ ρ₁ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hρ : ∀ σ, ρ₁ σ = (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • ρ₀ σ)
  (hc₀ : KatoContinuous T ρ₀) (hc₁ : KatoContinuous T ρ₁)

/-- The statement "the twist is `Θ_{n,m}` at `(n, m)` on our levels". -/
def KatoPsiAt (x : katoNATH M T ρ₀ hc₀ q) (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) : Prop :=
  (katoKOPsiIso M q n (katoNATA T ρ₁ hc₁ m)).hom
      (((katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x : katoNATH M T ρ₁ hc₁ q) :
        katoKOH M q (katoNATA T ρ₁ hc₁) (katoNATτ T ρ₁ hc₁)).1 n m) =
    (katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn).hom
      ((katoKOPsiIso M q n (katoNATA T ρ₀ hc₀ m)).hom
        ((x : katoKOH M q (katoNATA T ρ₀ hc₀) (katoNATτ T ρ₀ hc₀)).1 n m))

theorem katoPsiAt_diag (x : katoNATH M T ρ₀ hc₀ q) (k : ℕ) :
    KatoPsiAt M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x k k (katoPsi_diag_hn k) := by
  have h := congrArg (fun z : katoTwDiag M q T ρ₁ hc₁ => z.1 k)
    (katoTwE_inv M q T ρ₁ hc₁
      (katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (katoTwE M q T ρ₀ hc₀ x)))
  exact h

/-- Coefficient reduction from `(n, m+1)` to `(n, m)`. -/
theorem katoPsiAt_tm (x : katoNATH M T ρ₀ hc₀ q) (n m : ℕ) (hn : 1 ≤ n)
    (h : KatoPsiAt M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x n (m + 1) (Or.inl hn)) :
    KatoPsiAt M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x n m (Or.inl hn) := by
  have e₁ := ((((katoKOHIso M q (katoNATτ T ρ₁ hc₁) (katoNATA_tors T ρ₁ hc₁)).hom.hom
    (katoTwToKO M q T ρ₁ hc₁ (katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x))) :
      katoKOOursMod M q (katoNATτ T ρ₁ hc₁) (katoNATA_tors T ρ₁ hc₁)) :
        katoKOOurs M q (katoNATA T ρ₁ hc₁) (katoNATτ T ρ₁ hc₁)).2 n m |>.2
  have e₀ := ((((katoKOHIso M q (katoNATτ T ρ₀ hc₀) (katoNATA_tors T ρ₀ hc₀)).hom.hom
    (katoTwToKO M q T ρ₀ hc₀ x)) :
      katoKOOursMod M q (katoNATτ T ρ₀ hc₀) (katoNATA_tors T ρ₀ hc₀)) :
        katoKOOurs M q (katoNATA T ρ₀ hc₀) (katoNATτ T ρ₀ hc₀)).2 n m |>.2
  unfold KatoPsiAt at h ⊢
  refine e₁.symm.trans ?_
  refine Eq.trans ?_ (congrArg _ e₀)
  refine (congrArg _ h).trans ?_
  exact (katoPsiTheta_tm M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn _).symm

/-- Corestriction from `(n+1, m)` to `(n, m)`. -/
theorem katoPsiAt_tn (x : katoNATH M T ρ₀ hc₀ q) (n m : ℕ) (hn : 1 ≤ n ∨ m = 0)
    (h : KatoPsiAt M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x (n + 1) m (Or.inl (by omega))) :
    KatoPsiAt M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x n m hn := by
  have e₁ := ((((katoKOHIso M q (katoNATτ T ρ₁ hc₁) (katoNATA_tors T ρ₁ hc₁)).hom.hom
    (katoTwToKO M q T ρ₁ hc₁ (katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x))) :
      katoKOOursMod M q (katoNATτ T ρ₁ hc₁) (katoNATA_tors T ρ₁ hc₁)) :
        katoKOOurs M q (katoNATA T ρ₁ hc₁) (katoNATτ T ρ₁ hc₁)).2 n m |>.1
  have e₀ := ((((katoKOHIso M q (katoNATτ T ρ₀ hc₀) (katoNATA_tors T ρ₀ hc₀)).hom.hom
    (katoTwToKO M q T ρ₀ hc₀ x)) :
      katoKOOursMod M q (katoNATτ T ρ₀ hc₀) (katoNATA_tors T ρ₀ hc₀)) :
        katoKOOurs M q (katoNATA T ρ₀ hc₀) (katoNATτ T ρ₀ hc₀)).2 n m |>.1
  unfold KatoPsiAt at h ⊢
  refine e₁.symm.trans ?_
  refine Eq.trans ?_ (congrArg _ e₀)
  refine (congrArg _ h).trans ?_
  exact (katoPsiTheta_tn M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn _).symm

theorem katoPsiAt_col (x : katoNATH M T ρ₀ hc₀ q) (k : ℕ) (hk : 1 ≤ k) :
    ∀ j m, m + j = k → KatoPsiAt M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x k m (Or.inl hk) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    subst hm
    exact katoPsiAt_diag M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x m
  | succ j ih =>
    intro m hm
    exact katoPsiAt_tm M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x k m hk (ih (m + 1) (by omega))

theorem katoPsiAt_row (x : katoNATH M T ρ₀ hc₀ q) (m : ℕ) :
    ∀ j n (hn : 1 ≤ n), KatoPsiAt M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x (n + j) m (Or.inl (by omega)) →
      KatoPsiAt M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x n m (Or.inl hn) := by
  intro j
  induction j with
  | zero => intro n hn h; exact h
  | succ j ih =>
    intro n hn h
    exact ih n hn (katoPsiAt_tn M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x (n + j) m (Or.inl (by omega)) h)

/-- **The twist on Kato's levels**: for `n ≥ 1`, at every layer `m`. -/
theorem katoPsiTwH_lvl (x : katoNATH M T ρ₀ hc₀ q) (n m : ℕ) (hn : 1 ≤ n) :
    KatoPsiAt M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x n m (Or.inl hn) :=
  katoPsiAt_row M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x m m n hn
    (katoPsiAt_col M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x (n + m) (by omega) n m (by omega))

/-- **Descent of the twisted class** along `φ` is descent of the class along `Φ ≫ φ`. -/
theorem katoGlobDescG_psiTwH (x : katoNATH M T ρ₀ hc₀ q) (n m : ℕ) (hn : 1 ≤ n)
    {N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (φ : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (katoNATA T ρ₁ hc₁ m) ⟶ N') :
    katoGlobDescG M q n m φ (((katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x :
        katoNATH M T ρ₁ hc₁ q) : katoKOH M q (katoNATA T ρ₁ hc₁) (katoNATτ T ρ₁ hc₁)).1 n m) =
      katoGlobDescG M q n m (katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m (Or.inl hn) ≫ φ)
        ((x : katoKOH M q (katoNATA T ρ₀ hc₀) (katoNATτ T ρ₀ hc₀)).1 n m) := by
  have h := katoPsiTwH_lvl M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x n m hn
  unfold KatoPsiAt katoPsiTheta at h
  simp only [katoGlobDescG, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
    Functor.map_comp]
  rw [h]

end Psi

section Data

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
  (Z : KatoZetaData W M)

/-- **The un-augmented level-`n` local class of `Z.z D`** at layer `m`
(`H¹(Spec ℚ₂, (Res_ι (L(1)/2^m ⊗ ℤ₂[(ℤ/D)ˣ] ⊗ ℤ[G_n]))~)`; for odd `D`, Kato's level `D·2^{n+2}`). -/
def katoZlocLvl (D : ℕ+) (n m : ℕ) :
    (katoKLHq 1).obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj
      (katoR1B (katoZA Z D) m)) :=
  katoLocDescG 1 (katoZA Z D) n m (𝟙 _) ((katoLocTowerZ Z D (Z.z D) :
    katoKLH 1 (katoR1B (katoZA Z D)) (katoR1u (katoZA Z D) _)).1 n m)

/-- **It is `loc₂` of the level-`n` global class** (in coefficient form). -/
theorem katoZlocLvl_eq (D : ℕ+) (n m : ℕ) :
    katoZlocLvl Z D n m = ((katoKLHq 1).map ((katoLCResTensorIsoOf (katoLCQ2 n)
        (katoLCQ2_continuous n) (katoGBQ n) (katoGBQ_continuous n) (katoLCQ2_eq_comp n)).inv.app
          (katoZA Z D m))).hom
      ((katoLocRes2 M 1 _).hom (katoGlobDescG M 1 n m (𝟙 _)
        ((Z.z D : katoKOH M 1 (katoZA Z D) _).1 n m))) := by
  have h := katoLocDescG_level' M 1 n m (A := katoZA Z D) (𝟙 _) ((Z.z D : katoKOH M 1 (katoZA Z D) _).1 n m)
  have e : katoResCoeff n m (A := katoZA Z D) (𝟙 _) ≫ (katoLCResTensorIsoOf (katoLCQ2 n)
      (katoLCQ2_continuous n) (katoGBQ n) (katoGBQ_continuous n) (katoLCQ2_eq_comp n)).inv.app
        (katoZA Z D m) = 𝟙 _ := by
    simp [katoResCoeff]
  have e2 : (katoKLHq 1).map (𝟙 ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj
      (katoR1B (katoZA Z D) m))) = (katoKLHq 1).map (katoResCoeff n m (A := katoZA Z D) (𝟙 _)) ≫
        (katoKLHq 1).map ((katoLCResTensorIsoOf (katoLCQ2 n) (katoLCQ2_continuous n) (katoGBQ n)
          (katoGBQ_continuous n) (katoLCQ2_eq_comp n)).inv.app (katoZA Z D m)) := by
    rw [← Functor.map_comp, e]
  rw [← h]
  change ((katoKLPsiIso 1 n (katoR1B (katoZA Z D) m)).hom ≫ (katoKLHq 1).map (𝟙 _)).hom _ = _
  rw [e2, ← Category.assoc]
  rfl

end Data

section DyLoc

open ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
  (Z : KatoZetaData W M) (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (ψ₂ : FullGroup 1 →* ℤˣ)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψ₂ σ)

/-- The coefficient tower isomorphism `T₂E'(χ)/2^m ≅ A_m` of `katoTwTowerIso`. -/
abbrev katoDyE (m : ℕ) :=
  katoNATowerIso E' χ hχ (ellTate E' Qb) (katoRTTwistRep E' χ) (katoRTLevelEquiv E' χ hχ)
    (katoRTLevelEquiv_equivariant E' χ hχ) (katoRTTwistRep_cont χ hχ) m

/-- **The `χ₀`-weighted level-`1` coefficient map** of the dyadic class:
`Φ_ψ ⊗ ℤ[G_1]`, then the pointwise twist `katoPsiPhi_{1,m}`, then the augmentation. -/
abbrev katoDyPhi (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD D σ)) (m : ℕ) :
    (galCoindTensor (katoGBQ 1) (katoGBQ_continuous 1)).obj (katoZA Z D m) ⟶
      katoNATA (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) m :=
  (galCoindTensor (katoGBQ 1) (katoGBQ_continuous 1)).map
      (katoNATAHom (katoShapCont D (katoL1Cont Z.L)) (katoRTTwistRep_cont χo hχo)
        (katoPhiLat_equivariant Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) ψ χo hψ) m) ≫
    katoPsiPhi ψ₂ (katoDyChar ψ₂) (katoDyChar_spec ψ₂) (ellTate E' katoGTOmega)
      (katoRTTwistRep E' χo) (katoRTTwistRep E' χ) (katoDy_hρ χo ψ₂ χ hfac)
      (katoRTTwistRep_cont χo hχo) (katoRTTwistRep_cont χ hχ) 1 m (Or.inl le_rfl) ≫
    (galCoindSum (katoGBQ 1) (katoGBQ_continuous 1)).app _

/-- **(α), global form**: the level-`0` descended class of the dyadic class is the tower
isomorphism of the `χ₀`-weighted level-`1` descent of `Z.z D`. -/
theorem katoZDDyNat_globDesc (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χo σ = ψ (katoCycD D σ)) (m : ℕ) :
    katoGlobDesc M 1 m (((katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ :
        katoNAHMod M 1 (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ)) :
          katoKOH M 1 (concA E' χ hχ) (concτA E' χ hχ)).1 0 m) =
      ((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map (katoDyE χ hχ m).hom)).hom
        (katoGlobDescG M 1 1 m (katoDyPhi Z χo hχo ψ₂ χ hχ hfac D ψ hψ m)
          ((Z.z D : katoKOH M 1 (katoZA Z D) _).1 1 m)) := by
  have hy := (((katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ :
    katoNAHMod M 1 (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ)) :
      katoKOH M 1 (concA E' χ hχ) (concτA E' χ hχ)).2 0 m).1
  refine (congrArg (katoGlobDesc M 1 m) hy.symm).trans ?_
  refine (katoGlobDesc_tn M 1 m _).trans ?_
  have h1 := katoGlobDescG_map M 1 1 m (katoDyE χ hχ m).hom
    ((galCoindSum (katoGBQ 1) (katoGBQ_continuous 1)).app _)
    ((galCoindSum (katoGBQ 1) (katoGBQ_continuous 1)).app _) (katoDyE χ hχ m).hom
    ((galCoindSum (katoGBQ 1) (katoGBQ_continuous 1)).naturality (katoDyE χ hχ m).hom)
    (((katoDyPsi (M := M) χo hχo ψ₂ χ hχ hfac (katoZDPhiH Z χo hχo D ψ hψ (Z.z D)) :
      katoNATH M (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) 1) :
        katoKOH M 1 _ _).1 1 m)
  refine h1.trans ?_
  congr 1
  rw [katoGlobDescG_psiTwH M 1 ψ₂ (katoDyChar ψ₂) (katoDyChar_spec ψ₂) (ellTate E' katoGTOmega)
    (katoRTTwistRep E' χo) (katoRTTwistRep E' χ) (katoDy_hρ χo ψ₂ χ hfac)
    (katoRTTwistRep_cont χo hχo) (katoRTTwistRep_cont χ hχ) _ 1 m le_rfl]
  have h2 := katoGlobDescG_map M 1 1 m
    (katoNATAHom (katoShapCont D (katoL1Cont Z.L)) (katoRTTwistRep_cont χo hχo)
        (katoPhiLat_equivariant Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) ψ χo hψ) m)
    (katoDyPhi Z χo hχo ψ₂ χ hχ hfac D ψ hψ m) _ (𝟙 _) (Category.comp_id _).symm
    ((Z.z D : katoKOH M 1 (katoZA Z D) _).1 1 m)
  refine h2.trans ?_
  simp only [CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]

/-- **(α), the localization of the dyadic class**: the level-`0` augmented localization of
`katoZDDyNat … D ψ hψ` at layer `m` is `H¹(Res_ι e_m)` of the `χ₀`-weighted level-`1` local descent
of `Z`'s localised tower. -/
theorem katoZDDyNat_loc (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χo σ = ψ (katoCycD D σ)) (m : ℕ) :
    katoLocDesc 1 (concA E' χ hχ) m
        ((katoR1LocGen M 1 (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ)
          (katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ :
            katoNAHMod M 1 (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ)) :
            katoKLH 1 (katoR1B (concA E' χ hχ)) (katoR1u (concA E' χ hχ) (concτA E' χ hχ))).1 0 m) =
      ((katoKLHq 1).map (katoLCResDecomp.map (katoDyE χ hχ m).hom)).hom
        (katoLocDescG 1 (katoZA Z D) 1 m (katoResCoeff 1 m (katoDyPhi Z χo hχo ψ₂ χ hχ hfac D ψ hψ m))
          ((katoLocTowerZ Z D (Z.z D) :
            katoKLH 1 (katoR1B (katoZA Z D)) (katoR1u (katoZA Z D) _)).1 1 m)) := by
  refine (katoLocDesc_locGen M 1 (katoGL_concA_tors E' χ hχ) _ m).trans ?_
  rw [katoZDDyNat_globDesc]
  have hn := congrArg (fun F => F.hom (katoGlobDescG M 1 1 m (katoDyPhi Z χo hχo ψ₂ χ hχ hfac D ψ hψ m)
    ((Z.z D : katoKOH M 1 (katoZA Z D) _).1 1 m))) (katoLocRes2_naturality M 1 (katoDyE χ hχ m).hom)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at hn
  rw [hn]
  congr 1
  exact (katoLocDescG_level' M 1 1 m _ _).symm

end DyLoc

end ZInQ.Manuscript.RC.KatoSupport
