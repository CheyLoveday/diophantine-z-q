import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Consumers
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Stagewise

/-!
# The exact residual of the central-fibre identification (G2′)

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986, "write `R₀ = C_U(M)₀`", tex 3951) with
Lemma 9.1 (tex 4391–4442).

`Stagewise.lean` shows that at every retained stage the fibre `t = 0` of the package's own Selmer
cone of `C_∅` is a Selmer complex retracting onto the block model of the `t = 0` stage matrices
(`stageFibreSelRetract`), and that the central fibre `centralFibreOf Q` is, matrix by matrix, the
ultralimit of those stage matrices. The residual is the same statement at the rational centre,
for the step-0 matrices of the limit chain themselves, together with Lemma 8.8's change of local
conditions from the Kummer conditions. With the model fixed to the standard block complex of the
central matrices, it has no free component:

* `FourModel.ofShape`, `FourModel.ofBlock` (definitions): the standard four-term free model of a
  matrix complex of shape `cD1`/`cD2`, resp. of a block complex (the identities hold by `rfl`);
* `CentralSelmerStd C D` (definition, data): rational local conditions `U_R → L` for `R₀`, the
  change of conditions `U_K → U_R` with acyclic quotient, and a retract of
  `R₀ = selCx (G, U_R, L)` onto the standard block model of `C`; `CentralSelmerStd.toCentralSelmer`;
* **`CentralFibreResidual Q hE K S hFull`** (definition, the residual G2′ for base zero):
  `Nonempty (CentralSelmerStd (centralFibreOf Q) (kummerSelQ S (curveOver ℓ K) hFull))`;
* **`centralRealization_of_residual`** (PROVED): the residual gives an inhabitant of
  `CentralRealization (centralFibreOf Q) (kummerK0 hE K S hFull)`, with `i` the change of local
  conditions after G1 and `fₙ` induced by the retract;
* `CentralSelmerBlock` (definition): the same for a central fibre given by a block complex;
* **`ClearingCentralResidual`** (definition, the residual G2′ for (5.7c) at `t = 0`) and
  **`clearingCentral_of_residual`** (PROVED): the field `central` of `ClearingModelS`.

`Repair.lean` gives the realization on the route of the text, through a finite free model of
`C_K` and retained stagewise comparisons, without this retract.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2CentralFibre

open CategoryTheory Matrix NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Manuscript.RC.Wiring (FourFree cD1 cD2 shapeBlock)
open ZInQ.Manuscript.RC.Limits (GRetract)
open ZInQ.Contrib.OneProof.MsLemma88 (CondChange CentralRealization selDataOf)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)

/-! ### Standard four-term free models -/

section Std

variable {K : Type} [Field K]

/-- **The standard model of a matrix complex of shape `(Fin m₀, cD1, cD2, Fin m₂)`**: the block
complex of its matrices, with the identity basis. Definition. -/
def FourModel.ofShape {m0 m1 m2 : ℕ} (C : FourCx K (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2)) :
    FourModel C where
  Y := (shapeBlock m0 m1 m2 0 C.d0 C.d1 C.d2 C.d10 C.d21).toGCx
  b := FourFree.ofBlock _
  hd0 _ := rfl
  hd1 _ := rfl
  hd2 _ := rfl

/-- **The standard model of a block complex.** Definition. -/
def FourModel.ofBlock (Bk : BlockComplex K) : FourModel Bk.toFour where
  Y := Bk.toGCx
  b := FourFree.ofBlock _
  hd0 _ := rfl
  hd1 _ := rfl
  hd2 _ := rfl

end Std

/-! ### The residual with the standard model -/

section Residual

variable {K : Type} [Field K]

/-- **The central fibre as a rational Selmer complex retracting onto the standard block model**
(tex 3951–3962, 4391–4442): conditions `U_R → L` sharing `G`, `L`, `res` with `D`; the change of
conditions `U_K → U_R` with acyclic quotient (Lemma 8.8's local vanishing); a retract of
`R₀ = selCx (G, U_R, L)` onto the block complex of the matrices of `C`. Definition (data). -/
structure CentralSelmerStd {m0 m1 m2 : ℕ}
    (C : FourCx K (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2)) (D : SelData K) where
  /-- the local conditions of `R₀` -/
  UR : GCx K
  /-- their map to the local complexes -/
  ιR : GHom UR D.L
  /-- the change of conditions `U_K → U_R`, injective with acyclic quotient -/
  change : CondChange D.ι ιR
  /-- `R₀` retracts onto the block model of `C` -/
  ret : GRetract (selCx (selDataOf D.G D.L D.res UR ιR))
    (shapeBlock m0 m1 m2 0 C.d0 C.d1 C.d2 C.d10 C.d21).toGCx

/-- The general form, with the standard model. Definition. -/
def CentralSelmerStd.toCentralSelmer {m0 m1 m2 : ℕ}
    {C : FourCx K (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2)} {D : SelData K}
    (Z : CentralSelmerStd C D) : CentralSelmer C D where
  UR := Z.UR
  ιR := Z.ιR
  change := Z.change
  model := FourModel.ofShape C
  ret := Z.ret

/-- **The same for a central fibre given by a block complex.** Definition (data). -/
structure CentralSelmerBlock (Bk : BlockComplex K) (D : SelData K) where
  /-- the local conditions of `R₀` -/
  UR : GCx K
  /-- their map to the local complexes -/
  ιR : GHom UR D.L
  /-- the change of conditions `U_K → U_R`, injective with acyclic quotient -/
  change : CondChange D.ι ιR
  /-- `R₀` retracts onto the block complex -/
  ret : GRetract (selCx (selDataOf D.G D.L D.res UR ιR)) Bk.toGCx

/-- The general form, with the standard model. Definition. -/
def CentralSelmerBlock.toCentralSelmer {Bk : BlockComplex K} {D : SelData K}
    (Z : CentralSelmerBlock Bk D) : CentralSelmer Bk.toFour D where
  UR := Z.UR
  ιR := Z.ιR
  change := Z.change
  model := FourModel.ofBlock Bk
  ret := Z.ret

end Residual

/-! ### Base zero: the residual G2′ and the inhabitant of `CentralRealization` -/

section BaseZero

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Contrib.OneProof.GenuineSelmerB (centralFibreOf kummerK0)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} {G : Set ℕ}
  {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **G2′, the exact residual of the central-fibre identification at base zero**
(tex 3951–3962, 4391–4442): the central fibre of the step-0 model of the limit chain is realized
by a rational Selmer complex `R₀` — conditions `U_R` over the rational Kummer data
(`kummerSelQ`, G1), enlarged from the Kummer conditions with acyclic quotient — retracting onto
the block model of the central matrices. At every finite stage the corresponding integral
statement for the `t = 0` fibre holds (`stageFibreSelRetract`). Kind: definition (Prop). -/
def CentralFibreResidual (Q : GenuineStageSTURS P h28 hI hInj U hU G HC)
    (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n)) :
    Prop :=
  haveI := isElliptic_curveOver hE K
  Nonempty (CentralSelmerStd (centralFibreOf Q) (kummerSelQ S (curveOver ℓ K) hFull))

/-- **The residual G2′ gives an inhabitant of `CentralRealization (centralFibreOf Q) K₀`**
(tex 3951–3962): `i = (K₀ ≅ selCx (kummerSelQ …)) ≫ selChange` (G1, Lemma 8.8) and
`fₙ : Hⁿ(R₀) ≃ Hⁿ(block model) ≃ matHⁿ` induced by the retract. PROVED. -/
theorem centralRealization_of_residual (Q : GenuineStageSTURS P h28 hI hInj U hU G HC)
    (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n))
    (h : CentralFibreResidual Q hE K S hFull) :
    Nonempty (CentralRealization (centralFibreOf Q) (kummerK0 hE K S hFull)) := by
  have := isElliptic_curveOver hE K
  obtain ⟨Z⟩ := h
  exact ⟨KummerCentralK0.toRealization (C := centralFibreOf Q) (hE := hE) Z.toCentralSelmer⟩

end BaseZero

/-! ### Clearing: (5.7c) at `t = 0` -/

section Clearing

open ZInQ.Contrib.OneProof.MsRetarget (oldFibre)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (FullCore)
open ZInQ.Contrib.OneProof.GenuineSelmerB (kummerK0)

/-- **The residual G2′ for the clearing comparison (5.7c) at `t = 0`** (tex 5251–5353): the
central fibre of the augmented old complex realized by a rational Selmer complex over the Kummer
data, retracting onto its block model. Kind: definition (Prop). -/
def ClearingCentralResidual {ℓ : ℕ} (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic)
    {Qn : Type} [Fintype Qn] [DecidableEq Qn] {b dK hK cE tK : ℕ}
    (core : FullCore Qn b dK hK cE tK) (K : Type) [Field K] [NumberField K]
    (Sk : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K Sk (curveOver ℓ K) (2 ^ n)) :
    Prop :=
  haveI := isElliptic_curveOver hE K
  Nonempty (CentralSelmerStd (oldFibre core) (kummerSelQ Sk (curveOver ℓ K) hFull))

/-- **The residual gives the field `central` of the stagewise clearing data.** PROVED. -/
theorem clearingCentral_of_residual {ℓ : ℕ} (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic)
    {Qn : Type} [Fintype Qn] [DecidableEq Qn] {b dK hK cE tK : ℕ}
    (core : FullCore Qn b dK hK cE tK) (K : Type) [Field K] [NumberField K]
    (Sk : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K Sk (curveOver ℓ K) (2 ^ n))
    (h : ClearingCentralResidual hE core K Sk hFull) :
    Nonempty (CentralRealization (oldFibre core) (kummerK0 hE K Sk hFull)) := by
  have := isElliptic_curveOver hE K
  obtain ⟨Z⟩ := h
  exact clearingCentral_of_sel hE core K Sk hFull Z.toCentralSelmer

end Clearing

end ZInQ.Contrib.OneProof.Ms2CentralFibre
