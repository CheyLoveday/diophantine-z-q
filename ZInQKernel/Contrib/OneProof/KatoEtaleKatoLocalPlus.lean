import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalObjects
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoPlus

/-! # Kato's local objects at `2`: the `e₊`-component

For `Γ_n = G_n / {1, δ}` (`deltaCPi n`), `q₂Γ = π₊ ∘ q₂ : Gal(Ω₂/ℚ₂) ↠ Γ_n` (`katoKLQGam`), the maps
`p₊ = deltaCModProj`, `s₊ = deltaCModNorm`, `d = translation by δ` between `B_m ⊗ ℤ[G_n]` and
`B_m ⊗ ℤ[Γ_n]` (for `q₂`) commute with the coefficient projections, the coefficient maps and the
natural `Λ`-actions; they pass to the double limits (`katoKLP`, `katoKLS`, `katoKLD`) with the
relations `d² = 1`, `s₊ p₊ = 2`, `p₊ s₊ = 1 + d` (`katoKL_rel_lim`), and transported along
`katoKLHIso` to Kato's local object (`katoKL_rel_kato`). `d` is the action of `δ = [-1] ∈ Λ`
(`katoKLDKato_eq_smul`).

* `katoKLPlusIso`: for a commutative `Λ`-algebra `R` with `2 ∈ Rˣ`,
  `e₊(R ⊗_Λ 𝐇^q_loc,Kato) ≅ R ⊗_Λ lim_n lim_m H^q(Spec ℚ₂, (B_m ⊗ ℤ[Γ_n])~)` (local analogue of
  `katoKOPlusIso`).
* `katoKLEPlusMap_eq_id`: `e₊ = 𝟙` when `δ ↦ 1`; `katoKLPlusEquiv`: then
  `R ⊗_Λ 𝐇^q_loc,Kato ≃ R ⊗_Λ lim_n lim_m H^q(Spec ℚ₂, (B_m ⊗ ℤ[Γ_n])~)`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoDCTop katoDCDiscrete katoKOBC_additive

/-- Decidable equality on `G_n` (local instance). -/
local instance katoKLPDecEq (n : ℕ) : DecidableEq (katoTowG n) := Classical.decEq _

section Groups

variable (n : ℕ)

/-- `q₂Γ = π₊ ∘ q₂ : Gal(Ω₂/ℚ₂) ↠ Γ_n`. -/
abbrev katoKLQGam : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) →* CycGroup n :=
  (deltaCPi n).comp (katoLCQ2 n)

theorem katoKLQGam_continuous : Continuous (katoKLQGam n) :=
  deltaC_continuous_comp (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)

theorem katoKL_qGam_comp :
    (cycGroupReduction n).comp (katoKLQGam (n + 1)) = katoKLQGam n := by
  refine MonoidHom.ext fun σ => ?_
  change cycGroupReduction n (deltaCPi (n + 1) (katoLCQ2 (n + 1) σ)) = deltaCPi n (katoLCQ2 n σ)
  rw [← katoKO_cyc_res, katoKL_res_q2]

/-- Complex conjugation is an involution. -/
theorem katoKL_conj_inv : (deltaCConj n)⁻¹ = deltaCConj n :=
  inv_eq_of_mul_eq_one_right (deltaC_delta_mul_delta (deltaCSetup_level n))

/-- **The coefficient projection** `N ⊗ ℤ[Γ_{n+1}] ⟶ N ⊗ ℤ[Γ_n]` for `q₂Γ`. -/
def katoKLProjGam :
    galCoindTensor (katoKLQGam (n + 1)) (katoKLQGam_continuous (n + 1)) ⟶
      galCoindTensor (katoKLQGam n) (katoKLQGam_continuous n) where
  app N := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (deltaCFibSumHom (cycGroupReduction n) N.obj)
      comm := fun σ => by
        ext f
        have h := deltaCFibSumHom_shift (katoKLQGam (n + 1)) (cycGroupReduction n) N.obj σ f
        rw [katoKL_qGam_comp] at h
        exact h }
  naturality N N' α := by
    ext f
    funext y
    change (∑ᶠ x, if cycGroupReduction n x = y then α.hom.hom.hom (f x) else 0) =
      α.hom.hom.hom (∑ᶠ x, if cycGroupReduction n x = y then f x else 0)
    rw [α.hom.hom.hom.map_finsum (Set.toFinite _)]
    refine finsum_congr fun x => ?_
    split_ifs
    · rfl
    · rw [map_zero]

/-- `p₊` commutes with the coefficient projections. -/
theorem katoKL_projP (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (katoKLProj n).app N ≫ (deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app N =
      (deltaCModProj (katoLCQ2 (n + 1)) (deltaCPi (n + 1)) (katoLCQ2_continuous (n + 1))).app N ≫
        (katoKLProjGam n).app N := by
  classical
  ext f
  funext y
  change deltaCFibSumHom (deltaCPi n) N.obj (deltaCFibSumHom (katoTowRes n) N.obj f) y =
    deltaCFibSumHom (cycGroupReduction n) N.obj (deltaCFibSumHom (deltaCPi (n + 1)) N.obj f) y
  have key : ∀ g : katoTowG (n + 1) → N.obj.V,
      deltaCFibSumHom (deltaCPi n) N.obj (deltaCFibSumHom (katoTowRes n) N.obj g) y =
        deltaCFibSumHom (cycGroupReduction n) N.obj (deltaCFibSumHom (deltaCPi (n + 1)) N.obj g) y := by
    intro g
    rw [katoKO_fibSum_fibSum, katoKO_fibSum_fibSum]
    refine finsum_congr fun x => ?_
    rw [katoKO_cyc_res]
  exact key f

/-- `s₊` commutes with the coefficient projections. -/
theorem katoKL_projS (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (deltaCModNorm (katoLCQ2 (n + 1)) (deltaCPi (n + 1)) (katoLCQ2_continuous (n + 1))).app N ≫
        (katoKLProj n).app N =
      (katoKLProjGam n).app N ≫
        (deltaCModNorm (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app N := by
  ext g
  funext x
  exact katoKO_fib_pi n g x

/-- `p₊` intertwines translations. -/
theorem katoKL_translateP (σ : katoTowG n) (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) σ).app N ≫
        (deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app N =
      (deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app N ≫
        (galCoindTensorTranslate (katoKLQGam n) (katoKLQGam_continuous n) (deltaCPi n σ)).app N := by
  ext f
  funext y
  exact katoKO_fibSum_translate (X := N.obj) (deltaCPi n) σ f y

/-- `s₊` intertwines translations. -/
theorem katoKL_translateS (σ : katoTowG n) (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (galCoindTensorTranslate (katoKLQGam n) (katoKLQGam_continuous n) (deltaCPi n σ)).app N ≫
        (deltaCModNorm (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app N =
      (deltaCModNorm (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app N ≫
        (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) σ).app N := by
  ext f
  funext y
  change f (deltaCPi n σ * deltaCPi n y) = f (deltaCPi n (σ * y))
  rw [map_mul]

/-- The coefficient projection on `Γ` intertwines translations. -/
theorem katoKL_translateProjGam (a : CycGroup (n + 1))
    (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (galCoindTensorTranslate (katoKLQGam (n + 1)) (katoKLQGam_continuous (n + 1)) a).app N ≫
        (katoKLProjGam n).app N =
      (katoKLProjGam n).app N ≫
        (galCoindTensorTranslate (katoKLQGam n) (katoKLQGam_continuous n)
          (cycGroupReduction n a)).app N := by
  ext f
  funext y
  exact katoKO_fibSum_translate (X := N.obj) (cycGroupReduction n) a f y

/-- Translations on `N ⊗ ℤ[G_n]` commute. -/
theorem katoKL_translate_comm (a b : katoTowG n)
    (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) a).app N ≫
        (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) b).app N =
      (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) b).app N ≫
        (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) a).app N := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← galCoindTensorTranslate_mul,
    ← galCoindTensorTranslate_mul, katoKOB_galois_comm]

end Groups

section Gam

variable (q : ℕ) (B : ℕ → DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
  (u : ∀ m, B (m + 1) ⟶ B m)

/-- The `Γ`-level `(n, m)`: `H^q(Spec ℚ₂, (B_m ⊗ ℤ[Γ_n])~)`. -/
abbrev katoKLGamLevel (n m : ℕ) : AddCommGrpCat.{0} :=
  (katoKLHq q).obj ((galCoindTensor (katoKLQGam n) (katoKLQGam_continuous n)).obj (B m))

/-- The tower transition on `Γ`-levels: the coefficient projection `ℤ[Γ_{n+1}] → ℤ[Γ_n]`. -/
def katoKLGamTn (n m : ℕ) : katoKLGamLevel q B (n + 1) m →+ katoKLGamLevel q B n m :=
  ((katoKLHq q).map ((katoKLProjGam n).app (B m))).hom

/-- The coefficient transition on `Γ`-levels. -/
def katoKLGamTm (n m : ℕ) : katoKLGamLevel q B n (m + 1) →+ katoKLGamLevel q B n m :=
  ((katoKLHq q).map ((galCoindTensor (katoKLQGam n) (katoKLQGam_continuous n)).map (u m))).hom

/-- `G_n` acts on the `Γ`-levels through `π₊`, naturally: `[γ]` is translation by `(π₊ γ)⁻¹`. -/
def katoKLGamG (n m : ℕ) : FullGroup n →* AddMonoid.End (katoKLGamLevel q B n m) :=
  katoKOGroupHom (katoKOFull_comm n) (katoKLHq q)
    (fun γ => (galCoindTensorTranslate (katoKLQGam n) (katoKLQGam_continuous n)
      (cycProjHom n γ)⁻¹).app (B m))
    (by rw [map_one, inv_one, galCoindTensorTranslate_one, NatTrans.id_app])
    (fun x y => by rw [map_mul, mul_inv, galCoindTensorTranslate_mul, NatTrans.comp_app])

variable {B} (hB : ∀ m (x : (B m).obj.V), (2 ^ m : ℕ) • x = 0)

include hB in
/-- The `Γ`-levels are killed by `2^m`. -/
theorem katoKLGam_torsion (n m : ℕ) (y : katoKLGamLevel q B n m) : (2 ^ m : ℕ) • y = 0 := by
  have katoKLHqAdd : (katoKLHq q).Additive := katoKLHq_additive q
  have katoKLHqZero : (katoKLHq q).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  have h0 : (2 ^ m : ℕ) • 𝟙 ((galCoindTensor (katoKLQGam n) (katoKLQGam_continuous n)).obj (B m)) =
      0 := by
    ext f
    funext x
    change ((2 ^ m : ℕ) • f) x = 0
    exact hB m (f x)
  have h1 : (katoKLHq q).map ((2 ^ m : ℕ) •
      𝟙 ((galCoindTensor (katoKLQGam n) (katoKLQGam_continuous n)).obj (B m))) = 0 := by
    rw [h0, Functor.map_zero]
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h1
  have h2 := congrArg (fun f => f.hom y) h1
  simpa using h2

/-- The `Λ`-action on the `Γ`-levels. -/
def katoKLGamPsi : ∀ n m, fullIwasawaRing →+* AddMonoid.End (katoKLGamLevel q B n m) :=
  katoKOPsi (katoKLGam_torsion q hB) (katoKLGamG q B)

theorem katoKLGam_compat :
    KatoKOCompat (katoKLGamTn q B) (katoKLGamTm q B u) (katoKLGamPsi q hB) := by
  refine katoKOPsi_compat _ _ _ _ (fun n m γ x => ?_) (fun n m γ x => ?_)
  · change ((katoKLHq q).map ((katoKLProjGam n).app (B m))).hom
        (((katoKLHq q).map ((galCoindTensorTranslate (katoKLQGam (n + 1))
          (katoKLQGam_continuous (n + 1)) (cycProjHom (n + 1) γ)⁻¹).app (B m))).hom x) =
      ((katoKLHq q).map ((galCoindTensorTranslate (katoKLQGam n)
          (katoKLQGam_continuous n) (cycProjHom n (katoKOGroupRed (Nat.le_succ n) γ))⁻¹).app
            (B m))).hom (((katoKLHq q).map ((katoKLProjGam n).app (B m))).hom x)
    refine katoKL_lvl_comp (katoKLHq q) ?_ x
    rw [katoKL_translateProjGam, map_inv, katoKO_cycProj_red]
  · change ((katoKLHq q).map
        ((galCoindTensor (katoKLQGam n) (katoKLQGam_continuous n)).map (u m))).hom
        (((katoKLHq q).map ((galCoindTensorTranslate (katoKLQGam n)
          (katoKLQGam_continuous n) (cycProjHom n γ)⁻¹).app (B (m + 1)))).hom x) =
      ((katoKLHq q).map ((galCoindTensorTranslate (katoKLQGam n)
          (katoKLQGam_continuous n) (cycProjHom n γ)⁻¹).app (B m))).hom
        (((katoKLHq q).map
          ((galCoindTensor (katoKLQGam n) (katoKLQGam_continuous n)).map (u m))).hom x)
    exact katoKL_lvl_comp (katoKLHq q)
      ((galCoindTensorTranslate (katoKLQGam n) (katoKLQGam_continuous n)
        (cycProjHom n γ)⁻¹).naturality (u m)).symm x

/-- **The transitions of the `Γ`-levels commute.** -/
theorem katoKLGam_comm (n m : ℕ) (x : katoKLGamLevel q B (n + 1) (m + 1)) :
    katoKLGamTn q B n m (katoKLGamTm q B u (n + 1) m x) =
      katoKLGamTm q B u n m (katoKLGamTn q B n (m + 1) x) :=
  katoKL_lvl_comp (katoKLHq q) ((katoKLProjGam n).naturality (u m)) x

/-- **The `Γ`-coefficient form** `lim_n lim_m H^q(Spec ℚ₂, (B_m ⊗ ℤ[Γ_n])~)` as a `Λ`-module. -/
def katoKLGamMod : ModuleCat.{0} fullIwasawaRing := katoKODblMod (katoKLGam_compat q u hB)

/-- `p₊` on the double limits. -/
def katoKLP : katoKLOursMod q u hB ⟶ katoKLGamMod q u hB :=
  katoKODblHom _ _ (fun n m => ((katoKLHq q).map
      ((deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app (B m))).hom)
    { fst := fun n m x => katoKL_lvl_comp (katoKLHq q) (katoKL_projP n (B m)).symm x
      snd := fun n m x => katoKL_lvl_comp (katoKLHq q)
        ((deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).naturality (u m)).symm x
      act := fun n m l x => by
        refine katoKOLevelAct_compat m (katoKLOurs_torsion q hB n m) (katoKLGam_torsion q hB n m)
          (katoKLOursG q B n m) (katoKLGamG q B n m) _ (MonoidHom.id _) dvd_rfl (RingHom.id _)
          (fun γ r => ?_) (fun γ y => ?_) _ x
        · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
          congr 1
          exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
            (Subsingleton.elim (RingHom.id _) _)
        · refine katoKL_lvl_comp (katoKLHq q) ?_ y
          rw [katoKL_translateP, map_inv, katoKO_deltaCPi_chi_symm]
          rfl }

/-- `s₊` on the double limits. -/
def katoKLS : katoKLGamMod q u hB ⟶ katoKLOursMod q u hB :=
  katoKODblHom _ _ (fun n m => ((katoKLHq q).map
      ((deltaCModNorm (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app (B m))).hom)
    { fst := fun n m x => katoKL_lvl_comp (katoKLHq q) (katoKL_projS n (B m)) x
      snd := fun n m x => katoKL_lvl_comp (katoKLHq q)
        ((deltaCModNorm (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).naturality (u m)).symm x
      act := fun n m l x => by
        refine katoKOLevelAct_compat m (katoKLGam_torsion q hB n m) (katoKLOurs_torsion q hB n m)
          (katoKLGamG q B n m) (katoKLOursG q B n m) _ (MonoidHom.id _) dvd_rfl (RingHom.id _)
          (fun γ r => ?_) (fun γ y => ?_) _ x
        · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
          congr 1
          exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
            (Subsingleton.elim (RingHom.id _) _)
        · refine katoKL_lvl_comp (katoKLHq q) ?_ y
          have h := katoKL_translateS n ((deltaCChi n).symm γ)⁻¹ (B m)
          rw [map_inv, katoKO_deltaCPi_chi_symm] at h
          exact h }

/-- `d` (translation by complex conjugation) on the double limits. -/
def katoKLD : katoKLOursMod q u hB ⟶ katoKLOursMod q u hB :=
  katoKODblHom _ _ (fun n m => ((katoKLHq q).map
      ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) (deltaCConj n)).app (B m))).hom)
    { fst := fun n m x => katoKL_lvl_comp (katoKLHq q) (by
        rw [katoKL_translate_proj, katoKO_res_conj]) x
      snd := fun n m x => katoKL_lvl_comp (katoKLHq q)
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) (deltaCConj n)).naturality
          (u m)).symm x
      act := fun n m l x => by
        refine katoKOLevelAct_compat m (katoKLOurs_torsion q hB n m) (katoKLOurs_torsion q hB n m)
          (katoKLOursG q B n m) (katoKLOursG q B n m) _ (MonoidHom.id _) dvd_rfl (RingHom.id _)
          (fun γ r => ?_) (fun γ y => ?_) _ x
        · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
          congr 1
          exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
            (Subsingleton.elim (RingHom.id _) _)
        · exact katoKL_lvl_comp (katoKLHq q) (katoKL_translate_comm n _ _ (B m)) y }

/-- **The relations on the double limits**: `d² = 1`, `s₊ ≫ p₊ = 2`, `p₊ ≫ s₊ = 1 + d`. -/
theorem katoKL_rel_lim : DeltaCRel (katoKLD q u hB) (katoKLP q u hB) (katoKLS q u hB) where
  dd := katoKO_dbl_ext fun x => Subtype.ext (funext fun n => funext fun m => by
    have h := congrArg (fun f => f.hom (x.1 n m))
      ((deltaCRel_coind_app (katoLCQ2 n) (katoLCQ2_continuous n) (deltaCSetup_level n) (B m)).map
        (katoKLHq q)).dd
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
      AddCommGrpCat.hom_id, AddMonoidHom.id_apply] at h
    exact h)
  sp := katoKO_dbl_ext fun x => Subtype.ext (funext fun n => funext fun m => by
    have h := congrArg (fun f => f.hom (x.1 n m))
      ((deltaCRel_coind_app (katoLCQ2 n) (katoLCQ2_continuous n) (deltaCSetup_level n) (B m)).map
        (katoKLHq q)).sp
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
      AddCommGrpCat.hom_nsmul, AddMonoidHom.nsmul_apply, AddCommGrpCat.hom_id,
      AddMonoidHom.id_apply] at h
    exact h)
  ps := katoKO_dbl_ext fun x => Subtype.ext (funext fun n => funext fun m => by
    have h := congrArg (fun f => f.hom (x.1 n m))
      ((deltaCRel_coind_app (katoLCQ2 n) (katoLCQ2_continuous n) (deltaCSetup_level n) (B m)).map
        (katoKLHq q)).ps
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
      AddCommGrpCat.hom_add, AddMonoidHom.add_apply, AddCommGrpCat.hom_id,
      AddMonoidHom.id_apply] at h
    exact h)

/-- `d` on Kato's local object (transported along `katoKLHIso`). -/
def katoKLDKato : katoKLHMod q u hB ⟶ katoKLHMod q u hB :=
  (katoKLHIso q u hB).hom ≫ katoKLD q u hB ≫ (katoKLHIso q u hB).inv

/-- `p₊` on Kato's local object. -/
def katoKLPKato : katoKLHMod q u hB ⟶ katoKLGamMod q u hB :=
  (katoKLHIso q u hB).hom ≫ katoKLP q u hB

/-- `s₊` on Kato's local object. -/
def katoKLSKato : katoKLGamMod q u hB ⟶ katoKLHMod q u hB :=
  katoKLS q u hB ≫ (katoKLHIso q u hB).inv

/-- **The relations on Kato's local object.** -/
theorem katoKL_rel_kato :
    DeltaCRel (katoKLDKato q u hB) (katoKLPKato q u hB) (katoKLSKato q u hB) :=
  katoKO_rel_conj (katoKL_rel_lim q u hB) (katoKLHIso q u hB)

/-- On the coefficient levels, `δ = [-1] ∈ Λ` acts as translation by complex conjugation. -/
theorem katoKLOursPsi_fullSign (n m : ℕ) (y : katoKLOursLevel q B n m) :
    katoKLOursPsi q hB n m fullSign y = ((katoKLHq q).map
      ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) (deltaCConj n)).app
        (B m))).hom y := by
  rw [katoKLOursPsi, katoKOPsi, RingHom.comp_apply, katoKOTheta_fullSign, katoKOLevelAct_of]
  change ((katoKLHq q).map ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n)
    ((deltaCChi n).symm (-1))⁻¹).app (B m))).hom y = _
  rw [← katoKO_conj_eq, katoKL_conj_inv]

/-- **`d` is the action of `δ = [-1] ∈ Λ`** on the coefficient form. -/
theorem katoKLD_eq_smul : katoKLD q u hB = fullSign • 𝟙 _ := by
  refine katoKO_dbl_ext fun x => ?_
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
  exact Subtype.ext (funext fun n => funext fun m => (katoKLOursPsi_fullSign q hB n m _).symm)

/-- **`d` is the action of complex conjugation `δ = [-1] ∈ Λ`** on Kato's local object. -/
theorem katoKLDKato_eq_smul : katoKLDKato q u hB = fullSign • 𝟙 _ := by
  refine katoKO_dbl_ext fun x => ?_
  have hx := congrArg (fun f => f.hom x) (katoKLHIso q u hB).hom_inv_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at hx
  simp only [katoKLDKato, katoKLD_eq_smul, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply, map_smul, hx]

section BaseChange

variable (R : Type) [CommRing R] [Algebra fullIwasawaRing R] (h2 : IsUnit (2 : R))

/-- The data of the component lemma after base change. -/
theorem katoKL_data :
    DeltaCData ((katoKOBC R).map (katoKLDKato q u hB)) ((katoKOBC R).map (katoKLPKato q u hB))
      ((katoKOBC R).map (katoKLSKato q u hB)) (katoKOHalf R h2 • 𝟙 _) (katoKOHalf R h2 • 𝟙 _) :=
  ((katoKL_rel_kato q u hB).map (katoKOBC R)).toData (deltaC_half_of_isUnit h2 _)
    (deltaC_half_of_isUnit h2 _)

/-- `e₊ = (1 + d)/2` on `R ⊗_Λ 𝐇^q_loc,Kato`. -/
abbrev katoKLEPlusMap :
    (katoKOBC R).obj (katoKLHMod q u hB) ⟶ (katoKOBC R).obj (katoKLHMod q u hB) :=
  deltaCEPlus ((katoKOBC R).map (katoKLDKato q u hB)) (katoKOHalf R h2 • 𝟙 _)

/-- **`e₊(R ⊗_Λ 𝐇^q_loc,Kato)`**, the image of `e₊`. -/
abbrev katoKLEPlus : Submodule R ((katoKOBC R).obj (katoKLHMod q u hB)) :=
  LinearMap.range (katoKLEPlusMap q u hB R h2).hom

theorem katoKLEPlusMap_idem :
    katoKLEPlusMap q u hB R h2 ≫ katoKLEPlusMap q u hB R h2 = katoKLEPlusMap q u hB R h2 :=
  (katoKL_data q u hB R h2).ePlus_idem

/-- The inclusion of `e₊(R ⊗ 𝐇^q_loc,Kato)`. -/
def katoKLEPlusI :
    ModuleCat.of R (katoKLEPlus q u hB R h2) ⟶ (katoKOBC R).obj (katoKLHMod q u hB) :=
  ModuleCat.ofHom (Y := (katoKOBC R).obj (katoKLHMod q u hB)) (katoKLEPlus q u hB R h2).subtype

/-- The projection onto `e₊(R ⊗ 𝐇^q_loc,Kato)`. -/
def katoKLEPlusR :
    (katoKOBC R).obj (katoKLHMod q u hB) ⟶ ModuleCat.of R (katoKLEPlus q u hB R h2) :=
  ModuleCat.ofHom (X := (katoKOBC R).obj (katoKLHMod q u hB))
    (katoKLEPlusMap q u hB R h2).hom.rangeRestrict

theorem katoKLEPlus_ir : katoKLEPlusI q u hB R h2 ≫ katoKLEPlusR q u hB R h2 = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext ?_)
  obtain ⟨x, hx⟩ := z.2
  change (katoKLEPlusMap q u hB R h2).hom (z : (katoKOBC R).obj (katoKLHMod q u hB)) = z
  rw [← hx]
  change (katoKLEPlusMap q u hB R h2 ≫ katoKLEPlusMap q u hB R h2).hom x = _
  rw [katoKLEPlusMap_idem]

theorem katoKLEPlus_ri :
    katoKLEPlusR q u hB R h2 ≫ katoKLEPlusI q u hB R h2 = katoKLEPlusMap q u hB R h2 :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- **The local `e₊`-comparison** (local analogue of `katoKOPlusIso`): for a commutative
`Λ`-algebra `R` with `2 ∈ Rˣ`, `p₊` restricts to an isomorphism
`e₊(R ⊗_Λ lim_n lim_m H^q(Spec L'_n, B_m~)) ≅ R ⊗_Λ lim_n lim_m H^q(Spec ℚ₂, (B_m ⊗ ℤ[Γ_n])~)`. -/
def katoKLPlusIso :
    ModuleCat.of R (katoKLEPlus q u hB R h2) ≅ (katoKOBC R).obj (katoKLGamMod q u hB) :=
  (katoKL_data q u hB R h2).plusIso (katoKLEPlusI q u hB R h2) (katoKLEPlusR q u hB R h2)
    (katoKLEPlus_ir q u hB R h2) (katoKLEPlus_ri q u hB R h2)

theorem katoKLPlusIso_hom :
    (katoKLPlusIso q u hB R h2).hom =
      katoKLEPlusI q u hB R h2 ≫ (katoKOBC R).map (katoKLPKato q u hB) :=
  rfl

/-- **`e₊ = (1 + δ)/2`** on `R ⊗_Λ 𝐇^q_loc,Kato`. -/
theorem katoKLEPlusMap_eq_smul :
    katoKLEPlusMap q u hB R h2 =
      (katoKOHalf R h2 * (1 + algebraMap fullIwasawaRing R fullSign)) • 𝟙 _ := by
  rw [katoKLEPlusMap, deltaCEPlus, katoKLDKato_eq_smul, katoCKBC_map_smul]
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_add, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
  rw [mul_smul, add_smul, one_smul, smul_add,
    smul_comm (algebraMap fullIwasawaRing R fullSign) (katoKOHalf R h2) z]

variable (hδ : algebraMap fullIwasawaRing R fullSign = 1)

include hδ in
/-- **`e₊ = 𝟙`** when `δ ↦ 1`. -/
theorem katoKLEPlusMap_eq_id : katoKLEPlusMap q u hB R h2 = 𝟙 _ := by
  rw [katoKLEPlusMap_eq_smul, hδ, one_add_one_eq_two, IsUnit.val_inv_mul, one_smul]

/-- `p₊ s₊ = 2`, elementwise. -/
theorem katoKL_sp_apply (y : katoKLGamMod q u hB) :
    (katoKLPKato q u hB).hom ((katoKLSKato q u hB).hom y) = (2 : ℕ) • y := by
  have h := congrArg (fun f => f.hom y) (katoKL_rel_kato q u hB).sp
  simpa using h

/-- `s₊ p₊ = 1 + δ`, elementwise. -/
theorem katoKL_ps_apply (x : katoKLHMod q u hB) :
    (katoKLSKato q u hB).hom ((katoKLPKato q u hB).hom x) = x + fullSign • x := by
  have h := congrArg (fun f => f.hom x) (katoKL_rel_kato q u hB).ps
  rw [katoKLDKato_eq_smul] at h
  simpa using h

include hδ in
theorem katoKL_tmul_fullSign (r : R) (x : katoKLHMod q u hB) :
    r ⊗ₜ[fullIwasawaRing] (fullSign • x) = r ⊗ₜ[fullIwasawaRing] x := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, hδ, one_mul]

/-- **(L2, `e₊ = 𝟙` form)** `R ⊗_Λ 𝐇^q_loc,Kato ≃ R ⊗_Λ lim_n lim_m H^q(Spec ℚ₂, (B_m ⊗ ℤ[Γ_n])~)`,
`r ⊗ x ↦ r ⊗ p₊ x`, inverse `r ⊗ y ↦ r/2 ⊗ s₊ y`, when `2 ∈ Rˣ` and `δ ↦ 1`. -/
def katoKLPlusEquiv :
    R ⊗[fullIwasawaRing] katoKLHMod q u hB ≃ₗ[R] R ⊗[fullIwasawaRing] katoKLGamMod q u hB :=
  LinearEquiv.ofLinearMap ((katoKLPKato q u hB).hom.baseChange R)
    (katoKOHalf R h2 • (katoKLSKato q u hB).hom.baseChange R)
    (LinearMap.ext fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul r y =>
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
          LinearMap.map_smul, katoKL_sp_apply, LinearMap.id_apply]
        rw [TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_ofNat,
          IsUnit.val_inv_mul, one_smul]
      | add a b ha hb => rw [map_add, ha, hb, map_add])
    (LinearMap.ext fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul r x =>
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
          katoKL_ps_apply, LinearMap.id_apply]
        rw [TensorProduct.tmul_add, katoKL_tmul_fullSign q u hB R hδ, ← two_smul R,
          smul_smul, IsUnit.val_inv_mul, one_smul]
      | add a b ha hb => rw [map_add, ha, hb, map_add])

theorem katoKLPlusEquiv_tmul (r : R) (x : katoKLHMod q u hB) :
    katoKLPlusEquiv q u hB R h2 hδ (r ⊗ₜ x) = r ⊗ₜ (katoKLPKato q u hB).hom x :=
  rfl

end BaseChange

end Gam

end ZInQ.Manuscript.RC.KatoSupport
