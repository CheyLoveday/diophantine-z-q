import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescFam
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalCoeff

/-!
# E9: the descents `e9DescX` (X3 at a character) and `e9DescFam` (the family level)

The two coefficient descents of the E9 chain, packaged as values of the shared interface `E9Desc`:
* `e9DescX L hχ k : E9Desc M ((concS E χ hχ).mod (k + 1))`, with `N = towMxDisc D x k`;
* `e9DescFam F hc n k : E9Desc M ((galCoindTensor (katoGBQ n) _).obj (A (k + 1)))`, with
  `N = famCoindDisc F n k` and `A (k + 1) = katoNATA (famTate nb E) (famRep χ₀ ψ) hc (k + 1)`;
and their transition and action squares as morphisms of descents (`E9DescHom`):
* `e9DescX_transHom` (over `(concS E χ hχ).trans (k + 1)`), `e9DescX_actHom` (over the `cycLevel`-action);
* `e9DescFam_projHom` (over `katoKOBProj n`), `e9DescFam_transHom` (over `galCoindTensor`'s image of
  `katoNATτ`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory TensorProduct ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.GaloisPT
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.MilneII29Printed
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.K16KatoModular
  ZInQ.Contrib.EtaleFieldGalois

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx
  ZInQ.Manuscript.RC.Even.AppE.famS.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.famS.instAction
  ZInQ.Manuscript.RC.Even.AppE.e9FamDecEq

variable {M nb : ℕ}

/-- A discrete `G_S`-module whose carrier is finite and killed by `2^m` has `2`-power order. -/
theorem e9W_isFiniteTwoPower {N : DiscreteModCat (GS (k16S M))} (hfin : Finite N.obj.V) (m : ℕ)
    (hm : ∀ v : N.obj.V, (2 ^ m : ℕ) • v = 0) : IsFiniteTwoPower N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (Multiplicative N.obj.V) := fun g =>
    ⟨m, Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one]; exact hm _)⟩
  have : Finite (Multiplicative N.obj.V) := inferInstanceAs (Finite N.obj.V)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hp
  exact ⟨hfin, n, hn⟩

/-! ### X3 at a character -/

section X

variable {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {χ : Gal(Qb/ℚ) →* ℤˣ} {x : Fin nb → ZMod 2}

theorem towMxDisc_fin (k : ℕ) : IsFiniteTwoPower (towMxDisc D x k) :=
  e9W_isFiniteTwoPower (inferInstanceAs (Finite (towMx D x k))) (k + 1)
    (RealX2.towMx_two_pow_smul D x k)

variable (L : E9XLink D E χ x) (hχo : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- **The descent at a character** (L1): `N = towMx D x k`, `e = e9XIso`. -/
def e9DescX (k : ℕ) : E9Desc M ((concS E χ hχo).mod (k + 1)) :=
  ⟨towMxDisc D x k, towMxDisc_fin k, e9XIso L hχo k⟩

theorem e9DescX_N (k : ℕ) : (e9DescX L hχo k).N = towMxDisc D x k := rfl

theorem e9DescX_e (k : ℕ) : (e9DescX (M := M) L hχo k).e = e9XIso L hχo k := rfl

/-- The transition square of L1 as a morphism of descents. -/
def e9DescX_transHom (k : ℕ) :
    E9DescHom (e9DescX L hχo (k + 1)) (e9DescX L hχo k) ((concS E χ hχo).trans (k + 1)) :=
  ⟨towMxMuDisc D x k, e9XIso_trans L hχo k⟩

/-- The `cycLevel`-action square of L1 as a morphism of descents. -/
def e9DescX_actHom (k : ℕ) (r : cycLevel (k + 1)) :
    E9DescHom (e9DescX L hχo k) (e9DescX L hχo k) ((concS E χ hχo).act (k + 1) r).asHom :=
  ⟨towMxActDisc D x k r, e9XIso_act L hχo k r⟩

/-- The `cycLevel (k + 1)`-action on `towMxDisc D x k` (multiplication), as a ring map to its
endomorphisms. -/
def e9DescX_actRing (k : ℕ) : cycLevel (k + 1) →+* End (e9DescX L hχo k).N where
  toFun r := End.of (towMxActDisc D x k r)
  map_one' := by
    apply End.ext
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    ext v
    change (1 : cycLevel (k + 1)) • @id (towMx D x k) v = @id (towMx D x k) v
    exact one_smul _ _
  map_mul' r s := by
    apply End.ext
    rw [End.mul_asHom]
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    ext v
    change (r * s) • @id (towMx D x k) v = r • (s • @id (towMx D x k) v)
    exact mul_smul r s _
  map_zero' := by
    apply End.ext
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    ext v
    change (0 : cycLevel (k + 1)) • @id (towMx D x k) v = (0 : towMx D x k)
    exact zero_smul _ _
  map_add' r s := by
    apply End.ext
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    ext v
    change (r + s) • @id (towMx D x k) v = r • @id (towMx D x k) v + s • @id (towMx D x k) v
    exact add_smul r s _

theorem e9DescX_actHom_fN (k : ℕ) (r : cycLevel (k + 1)) :
    (e9DescX_actHom L hχo k r).fN = (e9DescX_actRing L hχo k r).asHom := rfl

/-- The action commutes with the transition through `cycTransition`. -/
theorem e9DescX_act_trans (k : ℕ) (r : cycLevel (k + 1 + 1)) :
    (e9DescX_actRing L hχo (k + 1) r).asHom ≫ (e9DescX_transHom L hχo k).fN =
      (e9DescX_transHom L hχo k).fN ≫ (e9DescX_actRing L hχo k (cycTransition (k + 1) r)).asHom := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext v
  exact RealX2.towMxMu_smul D x k r v

end X

/-! ### The family level -/

section Fam

variable {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2)}
  (F : E9FamLink D E χ₀ ψ) (hc : KatoContinuous (famTate nb E) (famRep χ₀ ψ))

include hc in
theorem famCoindDisc_fin (n k : ℕ) : IsFiniteTwoPower (famCoindDisc F n k) := by
  have := famS_finite F k
  exact e9W_isFiniteTwoPower (inferInstanceAs (Finite (katoTowG n → famS F k))) (k + 1)
    (fun f => funext fun y => famS_two_pow_smul F hc k (f y))

/-- **The family-level descent** (L2): `N = famCoindDisc F n k`, `e = famCoindIso`. -/
def e9DescFam (n k : ℕ) :
    E9Desc M ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj
      (katoNATA (famTate nb E) (famRep χ₀ ψ) hc (k + 1))) :=
  ⟨famCoindDisc F n k, famCoindDisc_fin F hc n k, famCoindIso F hc n k⟩

theorem e9DescFam_N (n k : ℕ) : (e9DescFam (M := M) F hc n k).N = famCoindDisc F n k := rfl

theorem e9DescFam_e (n k : ℕ) : (e9DescFam (M := M) F hc n k).e = famCoindIso F hc n k := rfl

/-- The projection square in `n` as a morphism of descents. -/
def e9DescFam_projHom (n k : ℕ) :
    E9DescHom (e9DescFam F hc (n + 1) k) (e9DescFam F hc n k)
      ((katoKOBProj n).app (katoNATA (famTate nb E) (famRep χ₀ ψ) hc (k + 1))) :=
  ⟨famCoindProj F n k, famCoindIso_proj F hc n k⟩

/-- The reduction square in `k` as a morphism of descents. -/
def e9DescFam_transHom (n k : ℕ) :
    E9DescHom (e9DescFam F hc n (k + 1)) (e9DescFam F hc n k)
      ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map
        (katoNATτ (famTate nb E) (famRep χ₀ ψ) hc (k + 1))) :=
  ⟨famCoindTrans F n k, famCoindIso_trans F hc n k⟩

end Fam

end ZInQ.Manuscript.RC.Even.AppE
