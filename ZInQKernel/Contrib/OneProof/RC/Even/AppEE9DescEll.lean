import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescWrap
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosEllTower

/-!
# E9 descents at `E_ℓ`: the link hypotheses discharged on lane (c)'s tower

For the coefficient tower `ellTowerData ℓ fam hℓ hM W hW hgood` of `E_ℓ` (`S = k16S (ellFamilyM ℓ fam)`):
* `e9EllP n : G_S →* Gal(K_n/ℚ)`, `p_n = (deltaCChi n)⁻¹ ∘ ellCycAt (n + 2)` (the action on the `2^{n+2}`-th
  roots of unity in `K_S`), continuous, with `p_n ∘ resKS = katoGBQ n` (`e9EllP_resKS`);
* `e9Ell_hκ`: `κ_k ∘ resKS = cycCharLevel (k + 1)` (inverse-deck form);
* `e9EllFamLink : E9FamLink (ellTowerData …) (Ecurve ℓ) (χ₀ ∘ resKS) (ψ ∘ resKS)`, with `φT = ellTatePhi`;
* `e9EllXLink x : E9XLink (ellTowerData …) (Ecurve ℓ) (familyChar Qbar fam x) x`, with `φ = ksTorsEquiv`;
* `e9Ell_compat`: the two links are compatible (`φ_k ∘ φT_k = ellTateProj (k + 1)`);
* `e9Ell_hc`, `e9Ell_hχo`: the continuity inputs; and the descents `e9EllDescX`, `e9EllDescFam`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.KatoGaloisCoinduction

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0) [(Ecurve ℓ).IsElliptic]
  (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam))) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)

/-! ### `p_n` -/

/-- **`p_n : G_S → Gal(K_n/ℚ)`**: the action on the `2^{n+2}`-th roots of unity in `K_S`. -/
def e9EllP (n : ℕ) : GS (k16S (ellFamilyM ℓ fam)) →* katoTowG n :=
  (deltaCChi n).symm.toMonoidHom.comp (ellCycAt (AppE.two_mem_ellS ℓ fam hℓ) (n + 2))

omit [(Ecurve ℓ).IsElliptic] in
theorem e9EllP_resKS (n : ℕ) (σ : Gal(Qbar/ℚ)) :
    e9EllP ℓ fam hℓ n (resKS (k16S (ellFamilyM ℓ fam)) σ) = katoGBQ n σ := by
  apply (deltaCChi n).injective
  change deltaCChi n ((deltaCChi n).symm
    (ellCycAt (AppE.two_mem_ellS ℓ fam hℓ) (n + 2) (resKS (k16S (ellFamilyM ℓ fam)) σ))) =
      deltaCChi n (katoGBQ n σ)
  rw [MulEquiv.apply_symm_apply, ellCycAt_resKS]
  apply Units.ext
  rw [Units.coe_map]
  exact (ZInQ.Contrib.K16KatoTwist.katoTw_chi_kappa n σ).symm

omit [(Ecurve ℓ).IsElliptic] in
theorem e9EllP_continuous (n : ℕ) : Continuous (e9EllP ℓ fam hℓ n) := by
  have := GS_t2Space (k16S (ellFamilyM ℓ fam))
  have hq : Topology.IsQuotientMap (resKS (k16S (ellFamilyM ℓ fam))) :=
    (continuous_resKS _).isClosedMap.isQuotientMap (continuous_resKS _) (surjective_resKS _)
  rw [hq.continuous_iff]
  have hc : ⇑(e9EllP ℓ fam hℓ n) ∘ ⇑(resKS (k16S (ellFamilyM ℓ fam))) = ⇑(katoGBQ n) :=
    funext fun σ => e9EllP_resKS ℓ fam hℓ n σ
  rw [hc]
  exact katoGBQ_continuous n

/-! ### `κ` in the inverse-deck form -/

include hM W hW hgood in
theorem e9Ell_hκ (k : ℕ) (σ : Gal(Qb/ℚ)) :
    (ellTowerData ℓ fam hℓ hM W hW hgood).κ k (resKS (k16S (ellFamilyM ℓ fam)) σ) =
      cycCharLevel Qb (k + 1) σ :=
  (ellKappa_deltaCChi (AppE.two_mem_ellS ℓ fam hℓ) k σ).trans
    ((deltaCPi_apply (k + 1) (katoGBQ (k + 1) σ)).symm.trans
      (DFunLike.congr_fun (katoGL_q_eq (k + 1)) σ))

/-! ### The family link -/

/-- **The family link at `E_ℓ`**, with `φT = ellTatePhi` and the family taken at `χ₀ ∘ resKS`, `ψ ∘ resKS`. -/
def e9EllFamLink :
    E9FamLink (ellTowerData ℓ fam hℓ hM W hW hgood) (Ecurve ℓ)
      ((ellTowerData ℓ fam hℓ hM W hW hgood).χ₀.comp (resKS (k16S (ellFamilyM ℓ fam))))
      ((ellTowerData ℓ fam hℓ hM W hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam)))) where
  φT k := ellTatePhi (k16S (ellFamilyM ℓ fam)) ℓ hM W hW (AppE.two_mem_ellS ℓ fam hℓ) hgood k
  φT_surj k := ellTatePhi_surjective (k16S (ellFamilyM ℓ fam)) ℓ hM W hW (AppE.two_mem_ellS ℓ fam hℓ) hgood k
  φT_ker k t := ellTatePhi_ker (k16S (ellFamilyM ℓ fam)) ℓ hM W hW (AppE.two_mem_ellS ℓ fam hℓ) hgood k t
  φT_equiv k σ t :=
    ellTatePhi_equivariant (k16S (ellFamilyM ℓ fam)) ℓ hM W hW (AppE.two_mem_ellS ℓ fam hℓ) hgood k σ t
  φT_compat k t :=
    ellTau_ellTatePhi (k16S (ellFamilyM ℓ fam)) ℓ hM W hW (AppE.two_mem_ellS ℓ fam hℓ) hgood k t
  hχ₀ _ := rfl
  hψ _ := rfl
  hκ := e9Ell_hκ ℓ fam hℓ hM W hW hgood
  p := e9EllP ℓ fam hℓ
  p_cont := e9EllP_continuous ℓ fam hℓ
  hp := e9EllP_resKS ℓ fam hℓ

/-! ### The link at a character -/

/-- **The link at a character `χ`** with `χ = χ₀ · sgnChar x ∘ ψ` through `resKS`, with
`φ_k = ksTorsEquiv (k + 1)`. -/
def e9EllXLinkAt (x : Fin fam.b → ZMod 2) (χ : Gal(Qb/ℚ) →* ℤˣ)
    (hχ : ∀ σ, χ σ = (ellTowerData ℓ fam hℓ hM W hW hgood).χ₀ (resKS (k16S (ellFamilyM ℓ fam)) σ) *
      sgnChar x ((ellTowerData ℓ fam hℓ hM W hW hgood).ψ (resKS (k16S (ellFamilyM ℓ fam)) σ))) :
    E9XLink (ellTowerData ℓ fam hℓ hM W hW hgood) (Ecurve ℓ) χ x where
  φ k := ksTorsEquiv (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) hM W hW (AppE.two_mem_ellS ℓ fam hℓ) hgood (k + 1)
  φ_equiv k σ t := congrArg Subtype.val (ksTorsMap_resKS_gsmul (k16S (ellFamilyM ℓ fam)) ℓ (k + 1) σ t)
  φ_τ _ t := ksPtMap_smul (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) 2 (ellT.pt t)
  hχ := hχ
  hκ := e9Ell_hκ ℓ fam hℓ hM W hW hgood

/-- **The link at `χ_x = familyChar Qbar fam x`.** -/
def e9EllXLink (x : Fin fam.b → ZMod 2) :
    E9XLink (ellTowerData ℓ fam hℓ hM W hW hgood) (Ecurve ℓ) (familyChar Qbar fam x) x :=
  e9EllXLinkAt ℓ fam hℓ hM W hW hgood x (familyChar Qbar fam x)
    (familyChar_eq fam (ker_resKS_le_familyChar_k16S fam hℓ) x)

/-- The family's character at `x`, `χ₀ · sgnChar x ∘ ψ` (with `χ₀ = D.χ₀ ∘ resKS`, `ψ = D.ψ ∘ resKS`). -/
abbrev e9EllChiF (x : Fin fam.b → ZMod 2) : Gal(Qb/ℚ) →* ℤˣ :=
  (ellTowerData ℓ fam hℓ hM W hW hgood).χ₀.comp (resKS (k16S (ellFamilyM ℓ fam))) *
    (sgnChar x).comp ((ellTowerData ℓ fam hℓ hM W hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam))))

/-- **The link at the family's character** `χ₀ · sgnChar x ∘ ψ` (the form of lane (a)'s specialization). -/
def e9EllXLinkF (x : Fin fam.b → ZMod 2) :
    E9XLink (ellTowerData ℓ fam hℓ hM W hW hgood) (Ecurve ℓ) (e9EllChiF ℓ fam hℓ hM W hW hgood x) x :=
  e9EllXLinkAt ℓ fam hℓ hM W hW hgood x _ (fun _ => rfl)

/-- The two forms of the character agree. -/
theorem e9EllChiF_eq (x : Fin fam.b → ZMod 2) :
    e9EllChiF ℓ fam hℓ hM W hW hgood x = familyChar Qbar fam x :=
  MonoidHom.ext fun σ => (familyChar_eq fam (ker_resKS_le_familyChar_k16S fam hℓ) x σ).symm

/-- **The two links are compatible**: `φ_k (φT_k t) = ellTateProj (k + 1) t`. -/
theorem e9Ell_compat (x : Fin fam.b → ZMod 2) (k : ℕ) (t : ellTate (Ecurve ℓ) katoGTOmega) :
    (((e9EllXLink ℓ fam hℓ hM W hW hgood x).φ k ((e9EllFamLink ℓ fam hℓ hM W hW hgood).φT k t) :
        ellTorsion (Ecurve ℓ) Qb (k + 1)) : ellPoints (Ecurve ℓ) Qb) =
      (ellTateProj (Ecurve ℓ) Qb (k + 1) t : ellPoints (Ecurve ℓ) Qb) :=
  congrArg Subtype.val
    (ksTorsMap_ellTatePhi (k16S (ellFamilyM ℓ fam)) ℓ hM W hW (AppE.two_mem_ellS ℓ fam hℓ) hgood k t)

theorem e9Ell_hχoF (x : Fin fam.b → ZMod 2) :
    IsOpen ((e9EllChiF ℓ fam hℓ hM W hW hgood x).ker : Set Gal(Qb/ℚ)) := by
  rw [e9EllChiF_eq]
  exact isOpen_ker_familyChar Qbar fam x

/-- **Lane (a)'s compatibility `hLF`** at `E_ℓ`: the point attached to `φT_k t` is the world's level-`(k + 1)`
reduction of `t`. -/
theorem e9Ell_hLF (x : Fin fam.b → ZMod 2) (k : ℕ) (t : ellTate (Ecurve ℓ) katoGTOmega) :
    e9XPt (e9EllXLinkF ℓ fam hℓ hM W hW hgood x) k ((e9EllFamLink ℓ fam hℓ hM W hW hgood).φT k t) =
      katoRTLevelEquiv (Ecurve ℓ) (e9EllChiF ℓ fam hℓ hM W hW hgood x) (e9Ell_hχoF ℓ fam hℓ hM W hW hgood x)
        (k + 1) (Submodule.Quotient.mk t) := by
  change ellTorsionTwist.mk (ksTorsMap (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) (k + 1)
    (ellTatePhi (k16S (ellFamilyM ℓ fam)) ℓ hM W hW (AppE.two_mem_ellS ℓ fam hℓ) hgood k t)) = _
  rw [ksTorsMap_ellTatePhi]
  rfl

/-! ### Continuity inputs and the descents at `E_ℓ` -/

include hM W hW hgood in
theorem e9Ell_hc :
    KatoContinuous (famTate fam.b (Ecurve ℓ))
      (famRep ((ellTowerData ℓ fam hℓ hM W hW hgood).χ₀.comp (resKS (k16S (ellFamilyM ℓ fam))))
        ((ellTowerData ℓ fam hℓ hM W hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam))))) :=
  famRep_cont _ (e9F_isOpen_ker_units _
      ((ellTowerData ℓ fam hℓ hM W hW hgood).χ₀_cont.comp (continuous_resKS _))) _
    (e9F_isOpen_ker_of_discrete _ ((ellTowerData ℓ fam hℓ hM W hW hgood).ψ_cont.comp (continuous_resKS _)))

theorem e9Ell_hχo (x : Fin fam.b → ZMod 2) : IsOpen ((familyChar Qbar fam x).ker : Set Gal(Qb/ℚ)) :=
  isOpen_ker_familyChar Qbar fam x

/-- **X3's descent at `E_ℓ`** (`e9DescX` at the link `e9EllXLink x`). -/
def e9EllDescX (x : Fin fam.b → ZMod 2) (k : ℕ) :
    E9Desc (ellFamilyM ℓ fam) ((concS (Ecurve ℓ) (familyChar Qbar fam x) (e9Ell_hχo fam x)).mod (k + 1)) :=
  e9DescX (e9EllXLink ℓ fam hℓ hM W hW hgood x) (e9Ell_hχo fam x) k

/-- **X3's descent at `E_ℓ` in the family's form of the character** (`e9DescX` at `e9EllXLinkF x`). -/
def e9EllDescXF (x : Fin fam.b → ZMod 2) (k : ℕ) :
    E9Desc (ellFamilyM ℓ fam)
      ((concS (Ecurve ℓ) (e9EllChiF ℓ fam hℓ hM W hW hgood x) (e9Ell_hχoF ℓ fam hℓ hM W hW hgood x)).mod
        (k + 1)) :=
  e9DescX (e9EllXLinkF ℓ fam hℓ hM W hW hgood x) (e9Ell_hχoF ℓ fam hℓ hM W hW hgood x) k

/-- **The family-level descent at `E_ℓ`** (`e9DescFam` at the link `e9EllFamLink`). -/
def e9EllDescFam (n k : ℕ) :
    E9Desc (ellFamilyM ℓ fam) ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj
      (katoNATA (famTate fam.b (Ecurve ℓ))
        (famRep ((ellTowerData ℓ fam hℓ hM W hW hgood).χ₀.comp (resKS (k16S (ellFamilyM ℓ fam))))
          ((ellTowerData ℓ fam hℓ hM W hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam)))))
        (e9Ell_hc ℓ fam hℓ hM W hW hgood) (k + 1))) :=
  e9DescFam (e9EllFamLink ℓ fam hℓ hM W hW hgood) (e9Ell_hc ℓ fam hℓ hM W hW hgood) n k

end ZInQ.Manuscript.RC.Even.AppE
