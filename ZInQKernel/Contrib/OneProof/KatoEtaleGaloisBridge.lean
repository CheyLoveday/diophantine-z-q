import ZInQKernel.Contrib.OneProof.KatoEtaleGenericTower
import ZInQKernel.Contrib.OneProof.KatoEtaleFieldRestriction
import ZInQKernel.Contrib.OneProof.KatoGaloisCoinduction
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisComparison
import ZInQKernel.Contrib.OneProof.KatoGaloisOpenSubgroup
import ZInQKernel.Contrib.OneProof.KatoEtaleCycGalois

/-! # Galois-module sheaves along the cyclotomic tower

For `U = Spec ℤ[1/(2M)]`, `U_n = Spec 𝓞_{K_n}[1/(2M)]`, `K_n = ℚ(ζ_{2^{n+2}})`, the generic points
`η : Spec ℚ ⟶ U`, `η_n : Spec K_n ⟶ U_n`, and `Ω` an algebraic closure of `ℚ` containing `K_n`:

* `katoGBPullbackIso`: `π_n^{-1} ∘ galoisSheaf_ℚ ≅ galoisSheaf_{K_n} ∘ Res`, where `Res` restricts
  a discrete `Gal(Ω/ℚ)`-module to `Gal(Ω/K_n)`;
* `katoGBPushforwardIso`: `π_{n*} ∘ galoisSheaf_{K_n} ≅ galoisSheaf_ℚ ∘ CoInd`, coinduction from
  `Gal(Ω/K_n)` to `Gal(Ω/ℚ)` (obtained from uniqueness of right adjoints: restriction of sheaves
  along `Spec K_n ⟶ Spec ℚ` corresponds to restriction of modules);
* `katoGBInducedIso`: `π_{n*} π_n^{-1} (galoisSheaf_ℚ M) ≅ galoisSheaf_ℚ (M ⊗ ℤ[G_n])`, with
  `M ⊗ ℤ[G_n]` realised as functions `G_n → M` (`galCoindTensor`);
* `katoGBInducedIsoS`: the same for `F̃ = sModuleSheaf M` of a discrete module over a quotient `H`
  of `Gal(Ω/ℚ)` through which `G_n` is a quotient;
* `katoGBInducedIsoTower`, `katoGBInducedIsoTowerS`: the same with `Γ = G_n = Gal(K_n/ℚ)` and
  `q` the restriction, all group-theoretic hypotheses discharged. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois

variable (n M : ℕ) [NeZero M]

/-- `K_n / ℚ` is separable (local instance). -/
local instance katoGBSeparable : Algebra.IsSeparable ℚ (Kn n) := inferInstance

/-- `Res : Mod_{Gal(Ω/ℚ)} ⥤ Mod_{Gal(Ω/K_n)}`. -/
abbrev katoGBRes :
    DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) ⥤ DiscreteGMod (katoGTOmega ≃ₐ[Kn n] katoGTOmega) :=
  etaleFRRes ℚ (Kn n) katoGTOmega

/-- **Pullback of Galois-module sheaves.** `π_n^{-1} (η_* Ñ) ≅ η_{n*} (Res N)~`. -/
def katoGBPullbackIso :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ≅
      katoGBRes n ⋙ galoisSheaf (katoGTEtaN n M) katoGTOmega :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (etaleSheafEquiv ℚ katoGTOmega).inverse (katoGTBaseChange n M) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etaleFRResIso ℚ (Kn n) katoGTOmega)
      (etaleDirectImage (katoGTEtaN n M) AddCommGrpCat.{0}) ≪≫
    Functor.associator _ _ _

open ZInQ.Contrib.KatoGaloisCoinduction

/-- `φ : Gal(Ω/K_n) →* Gal(Ω/ℚ)`. -/
abbrev katoGBPhi : (katoGTOmega ≃ₐ[Kn n] katoGTOmega) →* (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
  AlgEquiv.restrictScalarsHom ℚ

theorem katoGBPhi_continuous : Continuous (katoGBPhi n) :=
  etaleFR_continuous_restrictScalarsHom ℚ (Kn n) katoGTOmega

theorem katoGBRes_eq : katoGBRes n = galCoindRes (katoGBPhi n) (katoGBPhi_continuous n) := rfl

section Pushforward

variable (hφo : IsOpenMap (katoGBPhi n)) [(katoGBPhi n).range.FiniteIndex]

/-- `CoInd : Mod_{Gal(Ω/K_n)} ⥤ Mod_{Gal(Ω/ℚ)}`. -/
abbrev katoGBCoind :
    DiscreteGMod (katoGTOmega ≃ₐ[Kn n] katoGTOmega) ⥤ DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
  galCoind (katoGBPhi n) hφo

/-- `(E_ℚ^{-1} ⋙ ε^{-1}) ⊣ (ε_* ⋙ E_ℚ)`, transported to `Res ⋙ E_{K_n}^{-1}`. -/
def katoGBAdjSheaf :
    katoGBRes n ⋙ (etaleSheafEquiv (Kn n) katoGTOmega).inverse ⊣
      etaleDirectImage (katoGTEps n) AddCommGrpCat.{0} ⋙ (etaleSheafEquiv ℚ katoGTOmega).functor :=
  ((etaleSheafEquiv ℚ katoGTOmega).symm.toAdjunction.comp (katoGTAdjunction n)).ofNatIsoLeft
    (etaleFRResIso ℚ (Kn n) katoGTOmega)

/-- `(Res ⋙ E_{K_n}^{-1}) ⊣ (E_{K_n} ⋙ CoInd)`. -/
def katoGBAdjModule :
    katoGBRes n ⋙ (etaleSheafEquiv (Kn n) katoGTOmega).inverse ⊣
      (etaleSheafEquiv (Kn n) katoGTOmega).functor ⋙ katoGBCoind n hφo :=
  (galCoindAdj (katoGBPhi n) (katoGBPhi_continuous n) hφo).comp
    (etaleSheafEquiv (Kn n) katoGTOmega).symm.toAdjunction

/-- `ε_* ⋙ E_ℚ ≅ E_{K_n} ⋙ CoInd`. -/
def katoGBRightAdjIso :
    etaleDirectImage (katoGTEps n) AddCommGrpCat.{0} ⋙ (etaleSheafEquiv ℚ katoGTOmega).functor ≅
      (etaleSheafEquiv (Kn n) katoGTOmega).functor ⋙ katoGBCoind n hφo :=
  (katoGBAdjSheaf n).rightAdjointUniq (katoGBAdjModule n hφo)

/-- **Field level:** `ε_* ∘ E_{K_n}^{-1} ≅ E_ℚ^{-1} ∘ CoInd`. -/
def katoGBCoindIso :
    (etaleSheafEquiv (Kn n) katoGTOmega).inverse ⋙ etaleDirectImage (katoGTEps n) AddCommGrpCat.{0} ≅
      katoGBCoind n hφo ⋙ (etaleSheafEquiv ℚ katoGTOmega).inverse :=
  Functor.isoWhiskerLeft _ (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (etaleSheafEquiv ℚ katoGTOmega).unitIso) ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (katoGBRightAdjIso n hφo) _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etaleSheafEquiv (Kn n) katoGTOmega).counitIso _ ≪≫
    Functor.leftUnitor _

/-- **Push-forward of Galois-module sheaves is coinduction.**
`π_{n*} (η_{n*} Ñ) ≅ η_* (CoInd N)~`. -/
def katoGBPushforwardIso :
    galoisSheaf (katoGTEtaN n M) katoGTOmega ⋙ etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      katoGBCoind n hφo ⋙ galoisSheaf (katoGTEtaQ M) katoGTOmega :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (etaleSheafEquiv (Kn n) katoGTOmega).inverse (katoGTCompIso n M) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (katoGBCoindIso n hφo)
      (etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0}) ≪≫
    Functor.associator _ _ _

/-- `π_{n*} π_n^{-1} ∘ galoisSheaf_ℚ ≅ galoisSheaf_ℚ ∘ CoInd ∘ Res`. -/
def katoGBInducedCoindIso :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      (katoGBRes n ⋙ katoGBCoind n hφo) ⋙ galoisSheaf (katoGTEtaQ M) katoGTOmega :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (katoGBPullbackIso n M) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (katoGBPushforwardIso n M hφo) ≪≫
    (Functor.associator _ _ _).symm

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
  (q : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Γ) (hq : Continuous q)
  (hqs : Function.Surjective q) (hker : q.ker = (katoGBPhi n).range)

/-- **The induced sheaf.** For a finite quotient `q : Gal(Ω/ℚ) ↠ Γ` with kernel `Gal(Ω/K_n)`
(`Γ = G_n`), `π_{n*} π_n^{-1} (galoisSheaf_ℚ M) ≅ galoisSheaf_ℚ (M ⊗ ℤ[Γ])`, natural in `M`. -/
def katoGBInducedIso :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      galCoindTensor q hq ⋙ galoisSheaf (katoGTEtaQ M) katoGTOmega :=
  katoGBInducedCoindIso n M hφo ≪≫
    Functor.isoWhiskerRight (galCoindResIso (katoGBPhi n) q hqs hker hq
      (katoGBPhi_continuous n) hφo) _

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* H) (hψ : Continuous ψ) (p : H →* Γ) (hp : Continuous p)
  (hqs' : Function.Surjective (p.comp ψ)) (hker' : (p.comp ψ).ker = (katoGBPhi n).range)

/-- **The induced sheaf of an `S`-module.** For `F̃ = sModuleSheaf M` (a discrete `H`-module
inflated along `ψ : Gal(Ω/ℚ) →* H`) and `p : H ↠ Γ` with `p ∘ ψ` of kernel `Gal(Ω/K_n)`:
`π_{n*} π_n^{-1} F̃ ≅ sModuleSheaf (M ⊗ ℤ[Γ])`. -/
def katoGBInducedIsoS :
    sModuleSheaf (katoGTEtaQ M) katoGTOmega ψ hψ ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      galCoindTensorS p hp ⋙ sModuleSheaf (katoGTEtaQ M) katoGTOmega ψ hψ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (inflation ψ hψ)
      (katoGBInducedIso n M hφo (p.comp ψ) (hp.comp hψ) hqs' hker') ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (galCoindTensorInflationIso ψ hψ p hp) _ ≪≫
    Functor.associator _ _ _

end Pushforward

section Tower

open ZInQ.Contrib.KatoGaloisOpenSubgroup

/-- `K_n / ℚ` is normal (local instance). -/
local instance katoGBNormal : Normal ℚ (Kn n) := inferInstance

theorem katoGBPhi_isOpenMap : IsOpenMap (katoGBPhi n) :=
  galOpen_isOpenMap ℚ (Kn n) katoGTOmega

/-- `q : Gal(Ω/ℚ) →* G_n`, restriction to `K_n`. -/
abbrev katoGBQ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* katoTowG n :=
  AlgEquiv.restrictNormalHom (Kn n)

theorem katoGBQ_continuous : Continuous (katoGBQ n) := galOpen_q_continuous ℚ (Kn n) katoGTOmega

theorem katoGBQ_surjective : Function.Surjective (katoGBQ n) :=
  galOpen_q_surjective ℚ (Kn n) katoGTOmega

theorem katoGBQ_ker : (katoGBQ n).ker = (katoGBPhi n).range := galOpen_ker_eq ℚ (Kn n) katoGTOmega

/-- `Gal(Ω/K_n)` has finite index in `Gal(Ω/ℚ)` (local instance). -/
local instance katoGBFiniteIndex : (katoGBPhi n).range.FiniteIndex :=
  galCoind_range_finiteIndex (katoGBPhi n) (katoGBQ n) (katoGBQ_ker n)

/-- **The induced sheaf on the tower**: `π_{n*} π_n^{-1} (galoisSheaf_ℚ M) ≅
galoisSheaf_ℚ (M ⊗ ℤ[G_n])`, natural in `M`, unconditionally. -/
def katoGBInducedIsoTower :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙
        galoisSheaf (katoGTEtaQ M) katoGTOmega :=
  katoGBInducedIso n M (katoGBPhi_isOpenMap n) (katoGBQ n) (katoGBQ_continuous n)
    (katoGBQ_surjective n) (katoGBQ_ker n)

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* H) (hψ : Continuous ψ) (p : H →* katoTowG n)
  (hp : Continuous p) (hpq : p.comp ψ = katoGBQ n)

include hpq in
/-- **The induced sheaf of an `S`-module on the tower**: for `ψ : Gal(Ω/ℚ) →* H` (e.g. onto
`G_{ℚ,S}`) through which `q` factors as `p ∘ ψ`, `π_{n*} π_n^{-1} F̃ ≅ sModuleSheaf (M ⊗ ℤ[G_n])`
for `F̃ = sModuleSheaf M`. -/
def katoGBInducedIsoTowerS :
    sModuleSheaf (katoGTEtaQ M) katoGTOmega ψ hψ ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      galCoindTensorS p hp ⋙ sModuleSheaf (katoGTEtaQ M) katoGTOmega ψ hψ :=
  katoGBInducedIsoS n M (katoGBPhi_isOpenMap n) ψ hψ p hp
    (by rw [hpq]; exact katoGBQ_surjective n) (by rw [hpq]; exact katoGBQ_ker n)

end Tower

end ZInQ.Manuscript.RC.KatoSupport
