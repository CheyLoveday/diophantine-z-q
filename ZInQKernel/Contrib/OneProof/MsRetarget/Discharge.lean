import ZInQKernel.Contrib.OneProof.MsRetarget.ClearingStagewise

/-!
# Discharging the stagewise clearing data from the inner-limit clearing data `ActualAtR`

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5208–5645).

`ActualAtR` already pins the clearing model to the inner limit of the stage
family models, defines the class and functional as the limit ones and reads the Frobenius blocks in
the limit (`FrobDatumL`). Its identification `M : Identification3Q2` still carries the family
clause. `ClearingModelS.ofActualAtR` reads off everything the stagewise data need from it **except**
the family clause, which is dropped:

* the core `M.toFullCore`, the one-stage comparisons (`FinComparisons.ofIdentification3`), the new
  places (`below`, `lies`, `two`, `hqq`), the stage family models and the pin `hC`, the Frobenius
  fields of `FrobDatumL`, `v_q`, `u_rel` and `ũ = η u_rel` are copied;
* `hspec` is PROVED from `ActualAtR.hrel` and `hrel_of_spec`;
* still asked: the graph-place pin `hS'`, the genuine `v_q` (`hvq`), the central comparison with
  `C_K` (`Sk`, `hFull`, `central`) and Lemma 8.10's `ũ_x = ε_x u_{prim,x}` (`hcc`).

Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsRetarget

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces)
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer
  ZInQ.Contrib.OneProof.GenuineSelmerB ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The stagewise clearing data from `ActualAtR` over the package's `C`, `Ψ`, `U`**,
the family clause dropped (see the module docstring). Kind: definition. -/
def ClearingModelS.ofActualAtR {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
    (X : ActualAtR W.toRCData pkg.C dK hK cE tK F (pkg.fam Co Ce F hF).Ψ
      (pkg.fam Co Ce F hF).U)
    (hS' : X.S' = X.S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ)
    (Sk : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (hFull : ∀ n : ℕ, FullTorsion pkg.C.K Sk (curveOver ℓ pkg.C.K) (2 ^ n))
    (central : Nonempty (ZInQ.Contrib.OneProof.MsLemma88.CentralRealization
      (oldFibre X.M.toFullCore) (kummerK0 hE pkg.C.K Sk hFull)))
    (hvq : X.vq = vqG ℓ F)
    (hcc : ∀ x : Addr F.b, ∃ ε : PowerSeries ℚ_[2], LamUnit ε ∧
      W.toRCData.uTilde F x = ε * W.toRCData.uPrim F x) :
    ClearingModelS pkg hF dK hK cE tK where
  S := X.S
  S' := X.S'
  hS := X.hS
  core := X.M.toFullCore
  hS' := hS'
  below := X.M.below
  lies := X.M.lies
  two := X.M.two
  fin := FinComparisons.ofIdentification3 pkg.C.K X.hS X.M.toIdentification3
  hqq := X.M.hqq
  Mst := X.Mst
  hU := X.hU
  hC := X.hC
  pos := X.fr.pos
  hpos := X.fr.hpos
  φ := X.fr.φ
  hφ := X.fr.hφ
  full := X.fr.full
  eι := X.fr.eι
  hmodel := X.fr.hmodel
  hdq := X.fr.hdq
  hv := X.fr.hv
  hconj := X.fr.hconj
  Sk := Sk
  hFull := hFull
  central := central
  vq := X.vq
  hvq := hvq
  hcc := hcc
  urel := X.urel
  hη := X.hη
  hspec := fun x hΔ => (X.hrel x hΔ).trans (hrel_of_spec X.Mst _ X.hU x X.M.C X.hC)

end ZInQ.Contrib.OneProof.MsRetarget
