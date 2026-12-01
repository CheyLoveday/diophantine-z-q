import ZInQKernel.Contrib.OneProof.MsRetarget.Discharge
import ZInQKernel.Contrib.OneProof.GenuineSelmer.Leaves

/-!
# The stagewise clearing leaf over a pinned package from its smaller leaves

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5208–5645), Lemma 9.1
(tex 4391–4451) and Lemma 8.10 (tex 4142–4328, (4.7) at tex 4224–4231).

The field `clearing : ClearingLeafS pkg cE` of the final endpoints asks, at every final family,
for the stagewise clearing data `ClearingModelS pkg hF dK hK cE tK`. This file produces it for a
general pinned package `pkg : GenuineSelmerPackageK W` from smaller leaves:

* `pkg2Lemma810 W` (definition): Lemma 8.10's `ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λˣ` at every
  final family (the field `hcc`); it is `CommonCoordinateTarget W.toRCData` by definition, and
  **`pkg2Lemma810_of_pkg`** (PROVED) gives it from the package's common-coordinate data
  (`commonCoordinateTarget_of_genuineSR`, `GenuineSelmerPackage.toGenuineSR`).
* `Pkg2StageFam pkg hF dK hK cE tK` (definition, data): the fields of `ClearingModelS` with the
  scalars `v_q` the genuine ones by definition (no field `vq`, `hvq`) and without `hcc`.
* `Pkg2StageFam.toModel` (definition): the stagewise clearing data, `hvq` by `rfl`.
* `Pkg2ActualFam pkg hF dK hK cE tK` (definition, data): the inputs of
  `ClearingModelS.ofActualAtR` except `hcc`; `Pkg2ActualFam.toStage` (definition) reads the
  stagewise fields off it (`hspec` from `hrel_of_spec`, the scalars by the pin `hvq`).
* `Pkg2ClearingInputs pkg cE`, `Pkg2ActualInputs pkg cE` (definitions): the constants `d_K, h_K,
  t_K` and, at every final family, the respective data.
* **`pkg2_clearing`** (PROVED): `Pkg2ClearingInputs pkg cE → ClearingLeafS pkg cE`.
* **`pkg2_clearing_ofActual`** (PROVED): the same from `Pkg2ActualInputs pkg cE`, via
  `ClearingModelS.ofActualAtR`; **`pkg2_clearing_ofActual'`** (PROVED): via `Pkg2ActualFam.toStage`.

Interface note: `ActualAtR` carries `M : Identification3Q2`, whose family clause the stagewise
restatement drops (see the docstring of `ClearingStagewise`); the route through
`Pkg2ClearingInputs` does not ask for it.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.SelmerComplex (Gloc locMap NewPlaces)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer
  ZInQ.Contrib.OneProof.GenuineSelmerB ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFamilySelmer ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **Lemma 8.10, (4.7)** (tex 4224–4231): at every final family and every address,
`ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λˣ` (the field `hcc` of `ClearingModelS`).
Kind: definition (statement). -/
def pkg2Lemma810 (W : WData ℓ) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, W.toRCData.FinalFamilyAt Co Ce F →
    ∀ x : Addr F.b, ∃ ε : PowerSeries ℚ_[2], LamUnit ε ∧
      W.toRCData.uTilde F x = ε * W.toRCData.uPrim F x

/-- **Lemma 8.10 from the package** (tex 4142–4328): the common-coordinate data of the package
give `CommonCoordinateTarget`, which is `pkg2Lemma810` by definition. Kind: PROVED. -/
theorem pkg2Lemma810_of_pkg (pkg : GenuineSelmerPackageK W) : pkg2Lemma810 W :=
  ZInQ.Contrib.OneProof.CommonCoordinateLeaf.commonCoordinateTarget_of_genuineSR
    pkg.toGenuineSelmerPackage.toGenuineSR

/-- **The stagewise clearing data with the genuine `v_q` built in** (tex 5208–5645): the fields
of `ClearingModelS` (same names, same statements), except `vq`, `hvq` (the scalars are
`vqG ℓ F` by definition) and `hcc` (from the package, `pkg2Lemma810_of_pkg`).
Kind: definition (data). -/
structure Pkg2StageFam (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  S' : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  hS : S ⊆ S'
  [fN : Fintype (NewPlaces pkg.C.K S S')]
  [dN : DecidableEq (NewPlaces pkg.C.K S S')]
  /-- the cancellation core -/
  core : FullCore (NewPlaces pkg.C.K S S') F.b dK hK cE tK
  /-- the enlarged support is the old support with the graph places -/
  hS' : S' = S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ
  /-- the prime of the family below a new place -/
  below : NewPlaces pkg.C.K S S' → F.Q
  /-- the new place lies over that prime -/
  lies : ∀ v : NewPlaces pkg.C.K S S', (((below v : ℕ) : ℤ) : 𝓞 pkg.C.K) ∈ v.1.asIdeal
  /-- two new places over each prime of the family -/
  two : ∀ q : F.Q, Fintype.card {v : NewPlaces pkg.C.K S S' // below v = q} = 2
  /-- the comparisons at one finite coefficient ring -/
  fin : FinComparisons pkg.C.K hS core
  /-- the residue cardinality at a new place is the prime below it -/
  hqq : ∀ v, fin.qq v = (below v : ℕ)
  /-- the stage family models over `A_i[G]` -/
  Mst : FamModels F.b
  /-- the family's ultrafilter is nonprincipal -/
  hU : ((pkg.fam Co Ce F hF).U : Filter ℕ) ≤ cofinite
  /-- the core's model is the inner limit of the stage family models -/
  hC : core.C = Mst.limit (ulimGA (pkg.fam Co Ce F hF).U hU)
  /-- orientation (`true`) or conjugate (`false`) -/
  pos : NewPlaces pkg.C.K S S' → Bool
  /-- each new place is the orientation or its conjugate above its prime -/
  hpos : ∀ v : NewPlaces pkg.C.K S S',
    v.1 = if pos v then (pkg.fam Co Ce F hF).Ψ.C.𝔭 ((pkg.fam Co Ce F hF).Ψ.o (below v))
      else (pkg.fam Co Ce F hF).Ψ.C.𝔭bar ((pkg.fam Co Ce F hF).Ψ.o (below v))
  /-- an arithmetic Frobenius lift at each new place -/
  φ : ∀ v : NewPlaces pkg.C.K S S', Gloc pkg.C.K v.1
  /-- it is a Frobenius lift -/
  hφ : ∀ v : NewPlaces pkg.C.K S S',
    TauCeti.IsArithFrobeniusLift (v.1.adicCompletion pkg.C.K) (φ v)
  /-- `E[2^∞]` is rational over the stage supports -/
  full : ∀ i, HasFullTwoTorsion pkg.C.K ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i))
    ((Ecurve ℓ).baseChange pkg.C.K)
  /-- the block index is the rank-two index -/
  eι : core.ιn ≃ Fin 2
  /-- the local block of the model is the ultralimit of the stage blocks -/
  hmodel : ∀ v : NewPlaces pkg.C.K S S', (core.A v).submatrix eι.symm eι.symm =
    ulimMat (pkg.fam Co Ce F hF).U (fun i =>
      ((uLam ^ (if pos v then (1 : ℤ) else -1) : Lamˣ) : Lam) •
      ((1 : Matrix (Fin 2) (Fin 2) Lam) +
      (2 : Lam) • @stageErr pkg.C.K _ _ ((Ecurve ℓ).baseChange pkg.C.K) _ _ (full i)
        (locMap pkg.C.K ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) v.1 (φ v))
        (@fix2_ecurve ℓ _ pkg.C.K _ _ _ (full i) _)) -
      ((fin.qq v : ℕ) : Lam) • 1)
  /-- the model's local exponent -/
  hdq : ∀ v : NewPlaces pkg.C.K S S', core.dq v = 2
  /-- the model's local unit -/
  hv : ∀ v : NewPlaces pkg.C.K S S', core.v v = uLam ^ ((if pos v then (1 : ℤ) else -1) - 1)
  /-- the two new places above one prime are `w` and `w̄` -/
  hconj : ∀ v w : NewPlaces pkg.C.K S S', below v = below w → v ≠ w → pos w = !pos v
  /-- the support of the compact Kummer complex `C_K` -/
  Sk : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_{S_K}` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K Sk (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- (5.7a)–(5.7c) at `t = 0`: the central fibre of the augmented old complex is realized by
  the genuine `C_K ⊗ ℚ₂` -/
  central : Nonempty (ZInQ.Contrib.OneProof.MsLemma88.CentralRealization (oldFibre core)
    (kummerK0 hE pkg.C.K Sk hFull))
  /-- the relative coordinate `u_rel` -/
  urel : Addr F.b → FractionRing OO
  /-- `ũ = η u_rel` with the universal correction `η` of the genuine `v_q` -/
  hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep W.toRCData F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F (vqG ℓ F)) * urel x
  /-- `u_{rel,x}` is the coordinate of the inner limit of the `x`-specialised stage family
  models where `Δ_x ≠ 0` -/
  hspec : ∀ x : Addr F.b, evK (sgnChar x) core.toIdentification.B.Δ ≠ 0 →
    urel x = specCoord Mst (pkg.fam Co Ce F hF).U hU x

attribute [instance] Pkg2StageFam.fN Pkg2StageFam.dN

/-- **The stagewise clearing data from `Pkg2StageFam` and Lemma 8.10**: `vq := vqG ℓ F`,
`hvq := rfl`, the other fields copied. Kind: definition. -/
def Pkg2StageFam.toModel {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
    (A : Pkg2StageFam pkg hF dK hK cE tK)
    (hcc : ∀ x : Addr F.b, ∃ ε : PowerSeries ℚ_[2], LamUnit ε ∧
      W.toRCData.uTilde F x = ε * W.toRCData.uPrim F x) :
    ClearingModelS pkg hF dK hK cE tK where
  S := A.S
  S' := A.S'
  hS := A.hS
  core := A.core
  hS' := A.hS'
  below := A.below
  lies := A.lies
  two := A.two
  fin := A.fin
  hqq := A.hqq
  Mst := A.Mst
  hU := A.hU
  hC := A.hC
  pos := A.pos
  hpos := A.hpos
  φ := A.φ
  hφ := A.hφ
  full := A.full
  eι := A.eι
  hmodel := A.hmodel
  hdq := A.hdq
  hv := A.hv
  hconj := A.hconj
  Sk := A.Sk
  hFull := A.hFull
  central := A.central
  vq := vqG ℓ F
  hvq := rfl
  hcc := hcc
  urel := A.urel
  hη := A.hη
  hspec := A.hspec

/-- **The smaller leaves of the stagewise clearing leaf** (tex 5208–5645): constants
`d_K, h_K, t_K` and, at every final family, a `Pkg2StageFam`. Kind: definition. -/
def Pkg2ClearingInputs (pkg : GenuineSelmerPackageK W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (Pkg2StageFam pkg hF dK hK cE tK)

/-- **The stagewise clearing leaf from its smaller leaves**, Lemma 8.10 from the package
(`pkg2Lemma810_of_pkg`). Kind: PROVED. -/
theorem pkg2_clearing {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : Pkg2ClearingInputs pkg cE) : ClearingLeafS pkg cE := by
  obtain ⟨dK, hK, tK, h⟩ := h
  exact ⟨dK, hK, tK, fun Co Ce F hF =>
    (h Co Ce F hF).map fun A => A.toModel (pkg2Lemma810_of_pkg pkg Co Ce F hF)⟩

/-! ### The route through `ActualAtR` -/

/-- **The inputs of `ClearingModelS.ofActualAtR` except `hcc`** (tex 5208–5645): the clearing
data with the inner-limit model `X`, the graph-place pin `hS'`, the central comparison with
`C_K` (`Sk`, `hFull`, `central`) and the genuine `v_q` (`hvq`). Kind: definition (data). -/
structure Pkg2ActualFam (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  /-- the clearing data with the inner-limit model -/
  X : ActualAtR W.toRCData pkg.C dK hK cE tK F (pkg.fam Co Ce F hF).Ψ (pkg.fam Co Ce F hF).U
  /-- the enlarged support is the old support with the graph places -/
  hS' : X.S' = X.S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ
  /-- the support of the compact Kummer complex `C_K` -/
  Sk : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_{S_K}` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K Sk (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- the central fibre of the augmented old complex is realized by the genuine `C_K ⊗ ℚ₂` -/
  central : Nonempty (ZInQ.Contrib.OneProof.MsLemma88.CentralRealization
    (oldFibre X.M.toFullCore) (kummerK0 hE pkg.C.K Sk hFull))
  /-- the scalars are the genuine `v_q` -/
  hvq : X.vq = vqG ℓ F

/-- **The stagewise data read off `Pkg2ActualFam`** (as `ClearingModelS.ofActualAtR`): `hspec`
from `ActualAtR.hrel` and `hrel_of_spec`, `hη` with the genuine `v_q` by the pin `hvq`.
Kind: definition. -/
def Pkg2ActualFam.toStage {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
    (A : Pkg2ActualFam pkg hF dK hK cE tK) : Pkg2StageFam pkg hF dK hK cE tK where
  S := A.X.S
  S' := A.X.S'
  hS := A.X.hS
  core := A.X.M.toFullCore
  hS' := A.hS'
  below := A.X.M.below
  lies := A.X.M.lies
  two := A.X.M.two
  fin := FinComparisons.ofIdentification3 pkg.C.K A.X.hS A.X.M.toIdentification3
  hqq := A.X.M.hqq
  Mst := A.X.Mst
  hU := A.X.hU
  hC := A.X.hC
  pos := A.X.fr.pos
  hpos := A.X.fr.hpos
  φ := A.X.fr.φ
  hφ := A.X.fr.hφ
  full := A.X.fr.full
  eι := A.X.fr.eι
  hmodel := A.X.fr.hmodel
  hdq := A.X.fr.hdq
  hv := A.X.fr.hv
  hconj := A.X.fr.hconj
  Sk := A.Sk
  hFull := A.hFull
  central := A.central
  urel := A.X.urel
  hη := fun e g hrep x => by
    rw [← A.hvq]
    exact A.X.hη e g hrep x
  hspec := fun x hΔ =>
    (A.X.hrel x hΔ).trans (hrel_of_spec A.X.Mst _ A.X.hU x A.X.M.C A.X.hC)

/-- **The `ActualAtR` inputs** (tex 5208–5645): constants `d_K, h_K, t_K` and, at every final
family, a `Pkg2ActualFam`. Kind: definition. -/
def Pkg2ActualInputs (pkg : GenuineSelmerPackageK W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (Pkg2ActualFam pkg hF dK hK cE tK)

/-- **The `ActualAtR` inputs give the smaller leaves.** Kind: PROVED. -/
theorem pkg2ClearingInputs_of_actual {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : Pkg2ActualInputs pkg cE) : Pkg2ClearingInputs pkg cE := by
  obtain ⟨dK, hK, tK, h⟩ := h
  exact ⟨dK, hK, tK, fun Co Ce F hF => (h Co Ce F hF).map Pkg2ActualFam.toStage⟩

/-- **The stagewise clearing leaf from the `ActualAtR` inputs, by
`ClearingModelS.ofActualAtR`**, Lemma 8.10 from the package. Kind: PROVED. -/
theorem pkg2_clearing_ofActual {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : Pkg2ActualInputs pkg cE) : ClearingLeafS pkg cE := by
  obtain ⟨dK, hK, tK, h⟩ := h
  exact ⟨dK, hK, tK, fun Co Ce F hF => (h Co Ce F hF).map fun A =>
    ClearingModelS.ofActualAtR A.X A.hS' A.Sk A.hFull A.central A.hvq
      (pkg2Lemma810_of_pkg pkg Co Ce F hF)⟩

/-- **The same through `Pkg2ClearingInputs`.** Kind: PROVED. -/
theorem pkg2_clearing_ofActual' {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : Pkg2ActualInputs pkg cE) : ClearingLeafS pkg cE :=
  pkg2_clearing (pkg2ClearingInputs_of_actual h)

end ZInQ.Contrib.OneProof.Ms2Final
