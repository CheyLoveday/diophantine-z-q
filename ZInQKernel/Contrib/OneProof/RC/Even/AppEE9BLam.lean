import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowSigmaSq
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowTransCoh
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowLim
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9PosLift

/-! # KC4b: the class `bΛ` over `Λ[G]` (generic in the Galois family)

For a tower model `Mo : TowerModel D` (lane (c)), the level identifications
`towLevelH1 Mo k : ker (Mo.Dk k) ≃+ H¹(C⁺(ofDiscreteModule ℤ G_S (towM D k)))` (`twoTrH1Equiv`, the quasi-iso `Mo.g k`, the
`ℤ`-restriction `homologyPosComplexIntAddEquiv`) intertwine reduction along `towRho` with the coefficient transition along
`towMu` (`towLevelH1_trans`, from lane (c)'s K2). Hence (`exists_towKerFamily_lift`): for every compatible family `v k` of
`H¹_cts(G_S, ofDiscreteModule ℤ G_S (towM D k))` (transitions `ContinuousCohomology.map` along `towMu`), with `#H_ℝ = 2` and finite
level homology, there is a compatible family of kernel vectors `w ∈ Mo.kerFamilies` with
`posToCohomology (towLevelH1 Mo k (w k)) = 2 • v k`. Lane (c)'s K1 (`TowerModel.kerLimEquiv`) turns `w` into
`b₀ ∈ ker Mo.DA`, and

  **`bLam Mo F w := F • class(b₀) ∈ (twoTermDbar (twoTermComplex Mo.DA)).ker`**, `F = F_E^Λ ∈ Λ[G]`.

**Sign convention (N1).** Lifts are along lane (c)'s `posToCohomology` (`= H(fiberProj)`), never a coordinate projection; π
reads `bΛ` without a sign.

**Reading note (R1).** The Γ-direction of (K1) is carried by the tower: the family class enters `v` through lane (d)'s KC4a
transport (Kato's double limit and Shapiro, `katoKOE`, the `ℤ/2^m[G_n]` factor on the diagonal), not through a Γ-coordinate of
`katoFamClass`; `bLam` is the full (K1) class over `Λ[G]` once `v` is that transport.
-/

noncomputable section

open CategoryTheory ZInQ.Contrib.GaloisPT ZInQ.Contrib.TopDegreeDescent

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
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
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM

variable {S : Finset ℕ} {nb : ℕ} {D : PosTowerData S nb} (Mo : TowerModel D)

theorem towG_bijective (k : ℕ) : Function.Bijective (HomologicalComplex.homologyMap (Mo.g k) 1).hom := by
  have := Mo.quasiIso k
  exact ConcreteCategory.bijective_of_isIso _

/-- The level map `ker (Mo.Dk k) → H¹(C⁺(towM D k))` over `ℤ`. -/
def towLevelH1Hom (k : ℕ) :
    LinearMap.ker (Mo.Dk k).mulVecLin →+
      (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)) (HrealS S)).homology 1 :=
  (homologyPosComplexIntAddEquiv (towM D k) (HrealS S) 1).toAddMonoidHom.comp
    ((HomologicalComplex.homologyMap (Mo.g k) 1).hom.toAddMonoidHom.comp
      (twoTrH1Equiv (Mo.Dk k)).toLinearMap.toAddMonoidHom)

theorem towLevelH1Hom_bijective (k : ℕ) : Function.Bijective (towLevelH1Hom Mo k) :=
  (homologyPosComplexIntAddEquiv (towM D k) (HrealS S) 1).bijective.comp
    ((towG_bijective Mo k).comp (twoTrH1Equiv (Mo.Dk k)).bijective)

/-- **The level identification** `ker (Mo.Dk k) ≃+ H¹(C⁺(towM D k))` over `ℤ`. -/
def towLevelH1 (k : ℕ) :
    LinearMap.ker (Mo.Dk k).mulVecLin ≃+
      (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)) (HrealS S)).homology 1 :=
  AddEquiv.ofBijective (towLevelH1Hom Mo k) (towLevelH1Hom_bijective Mo k)

/-- The coefficient transition of `H¹(C⁺)` over `ℤ` along `towMu`. -/
def towPosTr (k : ℕ) :
    (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towM D (k + 1))) (HrealS S)).homology ((1 : ℕ) : ℤ) →+
      (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)) (HrealS S)).homology ((1 : ℕ) : ℤ) :=
  (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
    (posTrCoeffZ (towMu D k) (towMu_gsmul D k))) 1).hom.toAddMonoidHom

/-- Reduction of kernel vectors along `towRho`. -/
def towKerRed (k : ℕ) : LinearMap.ker (Mo.Dk (k + 1)).mulVecLin →+ LinearMap.ker (Mo.Dk k).mulVecLin where
  toFun w := ⟨fun j => towRho nb k (w.1 j), by
    have hw := w.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Mo.hmap k]
    funext i
    have h := RingHom.map_mulVec (towRho nb k) (Mo.Dk (k + 1)) w.1 i
    rw [hw, Pi.zero_apply, map_zero] at h
    exact h.symm⟩
  map_zero' := Subtype.ext (funext fun j => map_zero _)
  map_add' a b := Subtype.ext (funext fun j => map_add _ _ _)

/-- **The level identifications intertwine reduction and the coefficient transition** (from lane (c)'s K2). -/
theorem towLevelH1_trans (k : ℕ) (w : LinearMap.ker (Mo.Dk (k + 1)).mulVecLin) :
    towPosTr k (towLevelH1 Mo (k + 1) w) = towLevelH1 Mo k (towKerRed Mo k w) := by
  have h := towK2 D Mo k 1 (twoTrH1Equiv (Mo.Dk (k + 1)) w)
  rw [twoTrRedH_one, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    matHom_one_twoTrH1Equiv] at h
  exact h

/-- The coefficient transition on `H¹_cts(G_S, ·)` over `ℤ` along `towMu`. -/
def towCohTr (k : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ (GS S) (towM D (k + 1)))) →+
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k))) :=
  ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map
    (ContinuousMonoidHom.id (GS S)) (posTrCoeffZ (towMu D k) (towMu_gsmul D k)) 1)).hom.toAddMonoidHom

/-- **The `posToCohomology` square** along `towMu` (lane (c)'s `posTr_posToCohomology_coeffZ`). -/
theorem towPosTr_square (k : ℕ)
    (a : (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towM D (k + 1))) (HrealS S)).homology ((1 : ℕ) : ℤ)) :
    (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)) (HrealS S) 1).hom (towPosTr k a) =
      towCohTr k ((posToCohomology (TauCeti.ofDiscreteModule ℤ (GS S) (towM D (k + 1))) (HrealS S) 1).hom a) :=
  posTr_posToCohomology_coeffZ (towMu D k) (towMu_gsmul D k) (HrealS S) 1 a

/-- **Compatible kernel families lifting `2·v`** (KC4b's lifting step on the model side). -/
theorem exists_towKerFamily_lift [Fintype (HrealS S)] (hH : Fintype.card (HrealS S) = 2)
    (hfin : ∀ k, Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)) (HrealS S)).homology
      ((1 : ℕ) : ℤ)))
    (v : ∀ k, (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k))))
    (hv : ∀ k, towCohTr k (v (k + 1)) = v k) :
    ∃ w : Mo.kerFamilies, ∀ k, (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)) (HrealS S) 1).hom
      (towLevelH1 Mo k ⟨w.1 k, w.2.1 k⟩) = (2 : ℤ) • v k := by
  obtain ⟨p, hp, hp2⟩ := exists_compatible_posLifts_two
    (fun k => TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)) (HrealS S) hH (towPosTr (D := D))
    (towCohTr (D := D)) towPosTr_square hfin v hv
  set w : ∀ k, LinearMap.ker (Mo.Dk k).mulVecLin := fun k => (towLevelH1 Mo k).symm (p k) with hw
  have hred : ∀ k, towKerRed Mo k (w (k + 1)) = w k := fun k => by
    apply (towLevelH1 Mo k).injective
    rw [← towLevelH1_trans, hw]
    simp only [AddEquiv.apply_symm_apply]
    exact hp k
  refine ⟨⟨fun k => (w k).1, fun k => (w k).2, fun k i => ?_⟩, fun k => ?_⟩
  · have := congrArg (fun u : LinearMap.ker (Mo.Dk k).mulVecLin => u.1 i) (hred k)
    exact this
  · change (posToCohomology _ (HrealS S) 1).hom (towLevelH1 Mo k (w k)) = _
    rw [hw]
    simp only [AddEquiv.apply_symm_apply]
    exact hp2 k

/-- **`bΛ`**: `F • class(b₀)` with `b₀ = kerLimEquiv⁻¹ w ∈ ker Mo.DA` (`F = F_E^Λ`). -/
def bLam (F : Outer.LamGroupRing nb) (w : Mo.kerFamilies) : (twoTermDbar (twoTermComplex Mo.DA)).ker :=
  F • twoTermHomologyOneEquiv (twoTermComplex Mo.DA) (twoTrH1Equiv Mo.DA (Mo.kerLimEquiv.symm w))

end ZInQ.Manuscript.RC.Even.AppE
