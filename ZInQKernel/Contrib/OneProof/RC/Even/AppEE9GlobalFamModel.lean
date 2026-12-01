import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalFamAssembly
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescWrap
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescCoeff

/-!
# ELLIOT E9, file 4: the family class in the model's tower (`e9KC4a_model`)

The family-level transport `e9FamTransport` (file 4 assembly) instantiated at the model's data:

* the descents `D k := e9DescFam F hc (k+1) k` of the diagonal coefficient `famDiagA k` (lane (e)'s L2), with the
  transition `e9ModelDescHom k := e9DescFam_transHom (k+2) k ≫ e9DescFam_projHom (k+1) k` (reduction first, then
  projection), whose coefficient morphism is literally `famDiagTA k`;
* the model's tower `B k := towMDisc D k` with `μ_k := towMuDisc D k`, and lane (a)'s `Δ`-augmentation coefficient
  maps `c k := e9CoeffMap F k`; the compatibility `e9ModelDescHom_coeff` comes from lane (a)'s `e9CoeffMap_towMu`
  and the commutation `famCoindTrans_proj` of reduction and projection (PROVED).

**`e9KC4a_model`** (PROVED): the image of lane (b)'s dyadic-twisted family class `katoFamClassDy` in
`lim_k H¹_cts(G_S, M_k)` is, at level `k`, `e9ExtCont` of `e9Cmp` at `e9DescFam F hc (k+1) k` applied to `f₁` of
KC4a's route at `(k+1, k+1)`, composed with `Ext.mk₀ (e9CoeffMap F k)`; AND (reading note R1, a proved conjunct,
lane (a)'s `e9CoeffMap_shapiro_gamma`) the coefficient map `e9CoeffMap F k` sends the Shapiro coefficient
concentrated at `g ∈ Gal(K_{k+1}/ℚ)` with value `[t ⊗ y]` to `φT_k t ⊗ [π_{k+1} g] · red y`: the Shapiro factor
`ℤ[Gal(K_{k+1}/ℚ)]` lands on the cyclotomic coordinate of `R_k`, so the image is (K1)'s class over `Λ[G]`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.KatoDeltaComponent
open scoped TensorProduct

attribute [local instance] TwTensor.instAddCommGroup TwTensor.instModule TwTensor.instModuleRight
  PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instDistribMulAction
  PosTowerData.instSMulCommClass TwTensor.instDistribMulAction TwTensor.instSMulCommClass
  TwTensor.instTopologicalSpace TwTensor.instDiscreteTopology continuousSMul_towM famS.instAddCommGroup
  famS.instAction e9FamDecEq

section Model

variable {M nb : ℕ} {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2)}
  (F : E9FamLink D E χ₀ ψ)

/-- **Reduction and projection commute** on the coinduced family coefficients (PROVED). -/
theorem famCoindTrans_proj (n k : ℕ) :
    famCoindTrans F (n + 1) k ≫ famCoindProj F n k = famCoindProj F n (k + 1) ≫ famCoindTrans F n k := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext f
  funext γ
  change (∑ᶠ x, if katoTowRes n x = γ then (famTrans F k).hom.hom.hom (f x) else 0) =
    (famTrans F k).hom.hom.hom (∑ᶠ x, if katoTowRes n x = γ then f x else 0)
  rw [AddMonoidHom.map_finsum _ (Set.toFinite _)]
  refine finsum_congr fun x => ?_
  split_ifs
  · rfl
  · exact (map_zero _).symm

variable (hχ₀ : IsOpen (χ₀.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hψ : IsOpen (ψ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **The model's descents on the diagonal** (an abbreviation): lane (e)'s `e9DescFam F hc (k+1) k`. -/
abbrev e9ModelDesc [NeZero M] (k : ℕ) : E9Desc M (famDiagA (E' := E) χ₀ hχ₀ ψ hψ k) :=
  e9DescFam F (famRep_cont χ₀ hχ₀ ψ hψ) (k + 1) k

/-- **The diagonal transition of descents** (a definition): reduction at `n = k+2`, then projection at
`n = k+1`; its coefficient morphism is literally `famDiagTA k`. -/
def e9ModelDescHom [NeZero M] (k : ℕ) :
    E9DescHom (e9ModelDesc F hχ₀ hψ (k + 1)) (e9ModelDesc F hχ₀ hψ k) (famDiagTA (E' := E) χ₀ hχ₀ ψ hψ k) :=
  (e9DescFam_transHom F (famRep_cont χ₀ hχ₀ ψ hψ) (k + 1 + 1) k).comp
    (e9DescFam_projHom F (famRep_cont χ₀ hχ₀ ψ hψ) (k + 1) k)

/-- **The coefficient maps commute with the transitions** (PROVED). -/
theorem e9ModelDescHom_coeff [NeZero M] (k : ℕ) :
    (e9ModelDescHom F hχ₀ hψ k).fN ≫ e9CoeffMap F k = e9CoeffMap F (k + 1) ≫ towMuDisc D k := by
  rw [e9CoeffMap_towMu]
  change (famCoindTrans F (k + 1 + 1) k ≫ famCoindProj F (k + 1) k) ≫ e9CoeffMap F k = _
  rw [famCoindTrans_proj, Category.assoc]

end Model

section KC4aModel

variable {nb : ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic] {W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E}
  {M : ℕ} [NeZero M] {D : PosTowerData (k16S M) nb}
  (Z : KatoZetaData W M) (Dlev : ℕ+) (ψo : (ZMod Dlev)ˣ →* ℤˣ)
  (ψG : (ZMod Dlev)ˣ →* Multiplicative (Fin nb → ZMod 2))
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
  (hψ : IsOpen (ψ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hfo : ∀ σ, χo σ = ψo (katoCycD Dlev σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD Dlev σ))
  (ψ₂ : FullGroup 1 →* ℤˣ)
  (hχ : IsOpen ((χo * katoDyChar ψ₂).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
  (F : E9FamLink D E (χo * katoDyChar ψ₂) ψ)

/-- **KC4a in the model** (PROVED): the family class's image in `lim_k H¹_cts(G_S, M_k)` levelwise, AND the
reading-note-R1 conjunct: `e9CoeffMap F k` sends the Shapiro factor `ℤ[Gal(K_{k+1}/ℚ)]` onto the cyclotomic
coordinate `[π_{k+1} g]` of `R_k` (lane (a)'s `e9CoeffMap_shapiro_gamma`). -/
theorem e9KC4a_model (k : ℕ) :
    (e9FamTransport (χo * katoDyChar ψ₂) hχ ψ hψ M hB (e9ModelDesc F hχ hψ) (e9ModelDescHom F hχ hψ)
        (B := towMDisc D) (towMuDisc D) (e9CoeffMap F) (e9ModelDescHom_coeff F hχ hψ)
        (katoFamClassDy Z Dlev ψo ψG χo hχo ψ hψ hfo hfG ψ₂ hχ)).1 k =
      e9ExtCont (towMDisc D k) ((e9Cmp hB (e9ModelDesc F hχ hψ k)
        (e9F₁ (famDiagA (E' := E) (χo * katoDyChar ψ₂) hχ ψ hψ k)
          ((famRouteDiag M (χo * katoDyChar ψ₂) hχ ψ hψ
            (katoFamClassDy Z Dlev ψo ψG χo hχo ψ hψ hfo hfG ψ₂ hχ)).1 k))).comp
        (Ext.mk₀ (e9CoeffMap F k)) (add_zero 1)) ∧
    ∀ (g : katoTowG (k + 1)) (t : ellTate E katoGTOmega) (y : famGR nb),
      (e9CoeffMap F k).hom.hom.hom
          ((Pi.single g (katoNATMk (famTate nb E) (famRep (χo * katoDyChar ψ₂) ψ) (k + 1) (t ⊗ₜ y) :
            famS F k) : katoTowG (k + 1) → famS F k)) =
        TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (F.φT k t)
          (algebraMap (cycLevel (k + 1)) (towR nb k)
            (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (CycGroup (k + 1)) (deltaCPi (k + 1) g)) *
              e9FamRed nb k y) :=
  ⟨e9KC4a Z Dlev ψo ψG χo hχo ψ hψ hfo hfG ψ₂ hχ hB (e9ModelDesc F hχ hψ) (e9ModelDescHom F hχ hψ)
      (B := towMDisc D) (towMuDisc D) (e9CoeffMap F) (e9ModelDescHom_coeff F hχ hψ) k,
    fun g t y => e9CoeffMap_shapiro_gamma F k g t y⟩

end KC4aModel

end ZInQ.Manuscript.RC.Even.AppE
