import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalFamChain

/-! # KC4b: the class `bΛ` from KC4a's family transport

For a positive tower `D` over `k16S M`, a family link `F` (lane (d)), a tower model `Mo : TowerModel D`, a family class
`y` (at the model: the dyadic-twisted Kato family class `katoFamClassDy`) and `FΛ ∈ Λ[G]` (at `E_ℓ`: `F_E^Λ = F₂·F_bad`):

* `e9BLamFam … y hH hfin : Mo.kerFamilies`: a compatible family of kernel vectors whose level classes lift `2·v_k`,
  where `v_k := e9KC4aZ … y k` is lane (d)'s KC4a transport in the `ℤ`-form (`exists_towKerFamily_lift` with
  `hv := e9KC4aZ_compat`);
* **`e9BLam Mo FΛ … y hH hfin := bLam Mo FΛ (e9BLamFam …)`**, and its defining property `e9BLamFam_spec`.

**Sign convention (N1).** Lifts are along `posToCohomology`, never a coordinate projection.

**Reading note (R1).** The Γ-direction of (K1) enters through KC4a's transport (Kato's double limit and Shapiro, the
`ℤ/2^m[G_n]` factor on the diagonal), not through a Γ-coordinate of the family class; with `y` the family class, `e9BLam` is
the full (K1) class over `Λ[G]`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instTopologicalSpace
  PosTowerData.instDiscreteTopology PosTowerData.instDistribMulAction PosTowerData.instSMulCommClass
  PosTowerData.instContinuousSMul PosTowerData.instFinite TwTensor.instAddCommGroup TwTensor.instModule
  TwTensor.instModuleRight TwTensor.instTopologicalSpace TwTensor.instDiscreteTopology
  TwTensor.instContinuousSMulRight TwTensor.instFinite TwTensor.instDistribMulAction TwTensor.instSMulCommClass
  fact_one_lt_two_pow towRTop discreteTopology_towR finite_cycLevel finite_towR isLocalRing_towR
  continuousSMul_towM

variable {M nb : ℕ} [NeZero M] {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {χ₀ : Gal(katoGTOmega/ℚ) →* ℤˣ} (hχ₀ : IsOpen (χ₀.ker : Set Gal(katoGTOmega/ℚ)))
  {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)} (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
  (F : E9FamLink D E χ₀ ψ)
  (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
  (Mo : TowerModel D)

/-- **The compatible kernel family of KC4b** (a choice): its level classes lift `2·v_k`, `v_k` the KC4a transport. -/
def e9BLamFam [Fintype (HrealS (k16S M))] (hH : Fintype.card (HrealS (k16S M)) = 2)
    (hfin : ∀ k, Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towM D k))
      (HrealS (k16S M))).homology ((1 : ℕ) : ℤ)))
    (y : katoNATH M (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) 1) : Mo.kerFamilies :=
  Classical.choose (exists_towKerFamily_lift Mo hH hfin (e9KC4aZ hχ₀ hψ F hB y)
    (e9KC4aZ_compat hχ₀ hψ F hB y))

-- Elaborating this statement's kernel-membership coercion is deep: measured, 650 fails and 700 passes.
set_option maxRecDepth 700 in
/-- **The defining property** (lifts along `posToCohomology`, N1). -/
theorem e9BLamFam_spec [Fintype (HrealS (k16S M))] (hH : Fintype.card (HrealS (k16S M)) = 2)
    (hfin : ∀ k, Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towM D k))
      (HrealS (k16S M))).homology ((1 : ℕ) : ℤ)))
    (y : katoNATH M (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) 1) (k : ℕ) :
    (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towM D k)) (HrealS (k16S M)) 1).hom
        (towLevelH1 Mo k ⟨(e9BLamFam hχ₀ hψ F hB Mo hH hfin y).1 k, (e9BLamFam hχ₀ hψ F hB Mo hH hfin y).2.1 k⟩) =
      (2 : ℤ) • e9KC4aZ hχ₀ hψ F hB y k :=
  Classical.choose_spec (exists_towKerFamily_lift Mo hH hfin (e9KC4aZ hχ₀ hψ F hB y)
    (e9KC4aZ_compat hχ₀ hψ F hB y)) k

/-- **`bΛ`** `:= FΛ • class(kerLimEquiv⁻¹ (e9BLamFam …))` (KC4b; N1, R1 as in the module docstring). -/
def e9BLam [Fintype (HrealS (k16S M))] (hH : Fintype.card (HrealS (k16S M)) = 2)
    (hfin : ∀ k, Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towM D k))
      (HrealS (k16S M))).homology ((1 : ℕ) : ℤ)))
    (y : katoNATH M (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) 1) (FΛ : Outer.LamGroupRing nb) :
    (twoTermDbar (twoTermComplex Mo.DA)).ker :=
  bLam Mo FΛ (e9BLamFam hχ₀ hψ F hB Mo hH hfin y)

end ZInQ.Manuscript.RC.Even.AppE
