import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Limit
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Residual
import ZInQKernel.Contrib.RC53Assist.CalibrationModel.IntegralReplacement

/-!
# The repaired route: the central fibre through one finite free model of `C_K`

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986), (5.7c) (tex 5315–5353: "This
comparison is retained before the inner limit. The field `K` and `C_K` are fixed, while the two
moving Frobenius matrices and the comparison maps may vary with `i` … Pass to their limit at every
coefficient precision using the same retained finite diagram") and Lemma 9.1 (tex 4391–4451).

The route: one finite free model `M_K` of the integral compact Kummer complex `C_K` over `ℤ₂`
(a quasi-isomorphism `j : M_K → C_K`); stagewise comparisons between `M_K` and the `t = 0` stage
models, finite matrices over `ℤ₂` whose identities hold modulo `2^s`, with the homotopy inverse
allowed up to a scalar `λₛ` (at `t = 0` the stage complex differs from `C_K` by the singular disks at
the moving prime, tex 5315–5333, so an exact inverse is not available integrally); then the
ultralimit (`Limit.lean`) and `λ⁻¹` over `ℚ₂` (`λ = lim λₛ ≠ 0`).

* `block_flat` (PROVED): the terms of a block complex over `ℤ₂` are flat;
* `KummerRepair C U T₀ T₁ T₂ S W hFull` (definition, data): `M_K`, `j`, the quasi-isomorphism
  property of `j`, the stagewise comparisons `cmp s` with their identities modulo `2^s` at `U`-many
  stages, and `lim λₛ ≠ 0`;
* **`KummerRepair.toRealization`** (definition): for a central fibre `C` whose differentials are
  the images over `ℚ₂` of the ultralimits of `T₀, T₁, T₂`, the realization
  `CentralRealization C K₀` with `R₀ = K₀`, `i = 𝟙` and
  `fₙ : Hⁿ(K₀) ≃ Hⁿ(M_K ⊗ ℚ₂) ≃ matHⁿ(M_K ⊗ ℚ₂) ≃ matHⁿ(C)`: the inverse of `H(j ⊗ ℚ₂)`
  (extension of scalars of a quasi-isomorphism of flat complexes over `ℤ₂`), the base change of the
  block model, and the isomorphisms induced by the limit comparison. No component is a free choice:
  each is induced by `j` or by the limit of the retained comparison matrices;
* **`centralRealization_of_repair`** (PROVED): the base-zero instance, `C = centralFibreOf Q` with
  `Tᵢ` the `t = 0` stage matrices of the package (`centralD0_eq`, `centralD1_eq`, `centralD2_eq`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2CentralFibre

open CategoryTheory Matrix Filter NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)
open ZInQ.Manuscript.RC.Limits (ulim ulimMat)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC53Assist.CentralSelmer (scalarChangedComplex)
open ZInQ.Manuscript.RC53Assist.CentralKummer (rationalKummerComplex tateKummerSelData
  compactKummerComplex)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcBlock blockEquiv blockEquiv_comm)
open ZInQ.Contrib.OneProof.MsLemma88 (CentralRealization homologyEquiv quasiIso_id')
open ZInQ.Contrib.RC53Assist.CalibrationModel (scalarChanged_quasiIso compactKummerComplex_flat)

/-- **The terms of a block complex over `ℤ₂` are flat.** PROVED. -/
theorem block_flat (D : BlockComplex ℤ_[2]) (n : ℤ) : Module.Flat ℤ_[2] (D.toGCx.toCC.X n) := by
  match n with
  | 0 => exact (inferInstance : Module.Flat ℤ_[2] (Fin D.m0 → ℤ_[2]))
  | 1 => exact (inferInstance : Module.Flat ℤ_[2] (Fin D.m0 ⊕ Unit ⊕ Fin D.m1 → ℤ_[2]))
  | 2 => exact (inferInstance : Module.Flat ℤ_[2] (Fin D.m1 ⊕ Unit ⊕ Fin D.m2 → ℤ_[2]))
  | 3 => exact (inferInstance : Module.Flat ℤ_[2] (Fin D.m2 → ℤ_[2]))
  | Int.ofNat (n + 4) => exact (inferInstance : Module.Flat ℤ_[2] (Empty → ℤ_[2]))
  | Int.negSucc n => exact (inferInstance : Module.Flat ℤ_[2] (Empty → ℤ_[2]))

/-- **The base change of a block complex is the block complex of the mapped matrices**, as
complexes (`blockEquiv`, `blockEquiv_comm`). Definition. -/
def blockBcIso {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (D : BlockComplex A) :
    (bcBlock (algebraMap A B) D).toGCx.toCC ≅ (bcCx B D.toGCx).toCC :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (blockEquiv B D n).toModuleIso) (by
    intro i j hij
    have h : i + 1 = j := hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((bcCx B D.toGCx).toCC.d i j).hom (blockEquiv B D i x) =
      blockEquiv B D j (((bcBlock (algebraMap A B) D).toGCx.toCC.d i j).hom x)
    exact (fun (z : (bcBlock (algebraMap A B) D).toGCx.X i) =>
      show ((bcCx B D.toGCx).toCC.d i j).hom (blockEquiv B D i z) =
          blockEquiv B D j (((bcBlock (algebraMap A B) D).toGCx.toCC.d i j).hom z) by
        rw [GCx.toCC_d_hom _ _ _ h, GCx.toCC_d_hom _ _ _ h, blockEquiv_comm (B := B) D i j h z]) x)

variable {β0 β1 β2 β3 : Type} [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3]
  {F : Type} [Field F] [NumberField F]

/-- **The repaired central-fibre data** (tex 3951–3968, 5315–5353, 4391–4451) for a central
fibre whose differentials are the ultralimits of the stage matrices `T₀, T₁, T₂`: a finite free
model `M` of the integral compact Kummer complex with a quasi-isomorphism `j : M → C_K`, and the
retained stagewise comparisons `cmp s : M ⇄ Tₛ` holding modulo `2^s` at `U`-many stages, with
`lim λₛ ≠ 0`. Definition (data). -/
structure KummerRepair (C : FourCx ℚ_[2] β0 β1 β2 β3) (U : Ultrafilter ℕ)
    (T0 : ℕ → Matrix β1 β0 ℤ_[2]) (T1 : ℕ → Matrix β2 β1 ℤ_[2]) (T2 : ℕ → Matrix β3 β2 ℤ_[2])
    (S : Set (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F) [W.IsElliptic]
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion F S W (2 ^ n)) where
  /-- the finite free model of `C_K` over `ℤ₂` -/
  M : BlockComplex ℤ_[2]
  /-- the comparison `M → C_K` -/
  j : GHom M.toGCx (selCx (tateKummerSelData S W hFull))
  /-- it is a quasi-isomorphism -/
  qis : QuasiIso (GHom.toCC j)
  /-- the retained stagewise comparisons `M ⇄ Tₛ` -/
  cmp : ℕ → CmpMats (Fin M.m0) (Fin M.m0 ⊕ Unit ⊕ Fin M.m1) (Fin M.m1 ⊕ Unit ⊕ Fin M.m2)
    (Fin M.m2) β0 β1 β2 β3
  /-- their identities modulo `2^s`, at `U`-many stages -/
  holds : ∀ᶠ s in (U : Filter ℕ),
    (cmp s).Holds M.d0 M.d1 M.d2 (T0 s) (T1 s) (T2 s) (twoAdicStage s)
  /-- the limit scalar is nonzero -/
  lam_ne : ulim U (fun s => (cmp s).lam) ≠ 0

namespace KummerRepair

variable {C : FourCx ℚ_[2] β0 β1 β2 β3} {U : Ultrafilter ℕ} {T0 : ℕ → Matrix β1 β0 ℤ_[2]}
  {T1 : ℕ → Matrix β2 β1 ℤ_[2]} {T2 : ℕ → Matrix β3 β2 ℤ_[2]}
  {S : Set (HeightOneSpectrum (𝓞 F))} {W : WeierstrassCurve F} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion F S W (2 ^ n)}
  (Z : KummerRepair C U T0 T1 T2 S W hFull)

/-- `j ⊗ ℚ₂ : M ⊗ ℚ₂ → K₀`. Definition. -/
abbrev jQ : scalarChangedComplex ρQ Z.M.toGCx.toCC ⟶ rationalKummerComplex S W hFull :=
  ((ModuleCat.extendScalars ρQ).mapHomologicalComplex (ComplexShape.up ℤ)).map (GHom.toCC Z.j)

/-- `j ⊗ ℚ₂` is a quasi-isomorphism (extension of scalars along `ℤ₂ → ℚ₂` of a
quasi-isomorphism of flat complexes). PROVED. -/
instance quasiIso_jQ : QuasiIso Z.jQ :=
  scalarChanged_quasiIso ρQ (GHom.toCC Z.j) (block_flat Z.M)
    (compactKummerComplex_flat S W hFull) Z.qis

/-- `M ⊗ ℚ₂ ≅` the block complex of the mapped matrices. Definition. -/
def modelIso : scalarChangedComplex ρQ Z.M.toGCx.toCC ≅ (bcBlock ρQ Z.M).toGCx.toCC :=
  scalarChangedBcIso ρQ Z.M.toGCx ≪≫ (blockBcIso (B := ℚ_[2]) Z.M).symm

/-- `Hⁿ(K₀) ≃ Hⁿ(block model of M ⊗ ℚ₂)`, induced by `j` and the base change. Definition. -/
def hK (n : ℤ) :
    (rationalKummerComplex S W hFull).homology n ≃ₗ[ℚ_[2]]
      (bcBlock ρQ Z.M).toGCx.toCC.homology n :=
  (homologyEquiv Z.jQ n).symm.trans
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ_[2]) (ComplexShape.up ℤ) n).mapIso
      Z.modelIso).toLinearEquiv

variable (hU : (U : Filter ℕ) ≤ cofinite) (hC0 : C.d0 = (ulimMat U T0).map ρQ)
  (hC1 : C.d1 = (ulimMat U T1).map ρQ) (hC2 : C.d2 = (ulimMat U T2).map ρQ)

/-- **The limit homotopy inverse over `ℚ₂`** between the block model of `M ⊗ ℚ₂` and `C`.
Definition. -/
def limInverse :=
  (CmpMats.lim_exact hU Z.cmp Z.M.d0 Z.M.d1 Z.M.d2 T0 T1 T2 Z.holds).toInverse Z.lam_ne
    (bcBlock ρQ Z.M).toFour C rfl rfl rfl hC0 hC1 hC2

/-- **The realization of the central fibre on the repaired route** (tex 3951–3968):
`R₀ = K₀`, `i = 𝟙`, and `fₙ` the composite of the inverse of `H(j ⊗ ℚ₂)`, the base change of the
block model, its matrix cohomology, and the isomorphism induced by the limit comparison.
Definition. -/
def toRealization : CentralRealization C (rationalKummerComplex S W hFull) where
  R₀ := rationalKummerComplex S W hFull
  i := 𝟙 _
  qi := quasiIso_id' _
  f0 := (Z.hK 0).trans (((FourModel.ofBlock (bcBlock ρQ Z.M)).h0).trans
    (FourHomotopyInverseEquiv.e0Equiv (Z.limInverse hU hC0 hC1 hC2)))
  f1 := (Z.hK 1).trans (((FourModel.ofBlock (bcBlock ρQ Z.M)).h1).trans
    (FourHomotopyInverseEquiv.e1Equiv (Z.limInverse hU hC0 hC1 hC2)))
  f2 := (Z.hK 2).trans (((FourModel.ofBlock (bcBlock ρQ Z.M)).h2).trans
    (FourHomotopyInverseEquiv.e2Equiv (Z.limInverse hU hC0 hC1 hC2)))
  f3 := (Z.hK 3).trans (((FourModel.ofBlock (bcBlock ρQ Z.M)).h3).trans
    (FourHomotopyInverseEquiv.e3Equiv (Z.limInverse hU hC0 hC1 hC2)))

end KummerRepair

/-! ### Base zero -/

section BaseZero

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Contrib.OneProof.GenuineSelmerB (centralFibreOf kummerK0)
open ZInQ.Contrib.OneProof.MsHeegnerStages (stageD0 centralD0_eq)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {G : Set ℕ}
  {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **The repaired data at base zero** (tex 3951–3968, 4391–4451): a finite free model of `C_K`
and the retained comparisons with the `t = 0` stage matrices of the package's address-0 chain.
Kind: definition. -/
abbrev BaseZeroRepair (Q : GenuineStageSTURS P h28 hI hInj U hU G HC)
    (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n)) :=
  haveI := isElliptic_curveOver hE K
  KummerRepair (centralFibreOf Q) U (stageD0 Q.pre.mats)
    (fun s => (Q.pre.mats s).d1.map PowerSeries.constantCoeff)
    (fun s => (Q.pre.mats s).d2.map PowerSeries.constantCoeff) S (curveOver ℓ K) hFull

/-- **The realization of the central fibre at base zero on the repaired route.** Definition. -/
def baseZeroRealization (Q : GenuineStageSTURS P h28 hI hInj U hU G HC)
    (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n))
    (Z : BaseZeroRepair Q hE K S hFull) :
    CentralRealization (centralFibreOf Q) (kummerK0 hE K S hFull) :=
  haveI := isElliptic_curveOver hE K
  KummerRepair.toRealization Z hU (centralD0_eq _ hU _ _ _) (centralD1_eq _ hU _ _ _)
    (centralD2_eq _ hU _ _ _)

/-- **The repaired data inhabit `CentralRealization (centralFibreOf Q) K₀`** (tex 3951–3968).
PROVED. -/
theorem centralRealization_of_repair (Q : GenuineStageSTURS P h28 hI hInj U hU G HC)
    (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n))
    (Z : BaseZeroRepair Q hE K S hFull) :
    Nonempty (CentralRealization (centralFibreOf Q) (kummerK0 hE K S hFull)) :=
  ⟨baseZeroRealization Q hE K S hFull Z⟩

end BaseZero

end ZInQ.Contrib.OneProof.Ms2CentralFibre
