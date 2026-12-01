import ZInQKernel.Contrib.OneProof.MsHeegnerStages.PackageStages
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.BaseZero

/-!
# Base zero on the package's own stages: (4.5) up to central boundaries

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with the retained
boundary (4.5) of Lemma `ex:arith-central-specialization` (tex 3895–3968) on the stage models of
the address `x = 0` (Lemma `ex:limits-inner-limit`, tex 4391–4451).

The text uses (4.5) once at the base (tex 4345–4348): "its rational Kummer class vanishes, and
the retained boundary (4.5) makes the specialization of the actual cycle `z` zero", and then
"That tensor is zero because `[z]₀ = 0`" (tex 4367–4368): a statement about the central class
`[z]₀`, not about the central cycle vector. The DVR core `fourTerm_baseZero_core` uses exactly this:
its functional `φ` kills the central boundaries `ρ(d⁰) w`. This file restates the base-zero core
with the boundary data on the package's own stage models (`PackageStages45`), and the Kummer
comparison at the class level:

* `BaseZeroCoreStaged` (data): the chain fields of `BaseZeroCoreChain` (the address-0 stage
  matrices `c`, the ultrafilter, `hprim`), the Kummer complex `K₀ = C_K ⊗ ℚ₂` and the central
  comparison `central` (Lemma 8.8, tex 3952–3974), the degree-one comparison
  `ι : H¹(K₀) → ℚ₂^{cD1}` with values in central cycles (`hcyc`) and injective into the central
  cohomology (`hiota`: `ι x` a central boundary only for `x = 0`), the stages `stages` of (4.5)
  on the stage models, and `hkappa`: the limit Kummer coordinates of the specified point represent
  `ι(c_K(P))` up to a central boundary (tex 3961–3968, "`c(iP) = q c_K(P)`");
* **`BaseZeroCoreStaged.central_eq`** (PROVED): `ρ(zP0) = L m ι(c_K(P)) + ρ(d⁰) w`
  ("The boundary (4.5) gives `z₀ = i(LmP)`", tex 3968, in the central cohomology);
* **`BaseZeroCoreStaged.exists_regular`** and **`uPrim_zero_of_torsion`** (PROVED, tex 4353–4369):
  `u_{prim,0}` is the `t`-expansion of some `a ∈ Λ_(t)` with `ρ(a) = L μ(P)` for an additive
  `μ` factoring through the rational Kummer class; at a torsion point `ρ(a) = 0`;
* `BaseZeroCoreStaged.nonempty_text`, `baseZeroLeafInputsText_of_staged` (PROVED): the bridge to
  the current leaf `BaseZeroLeafInputsText`;
* `coreStagedOfGenuineSR` (definition), `BaseZeroModelGS`, `BaseZeroLeafGS` and
  **`BaseZeroLeafGS.toText`** (PROVED): the same over the pinned package, at the package's own
  address-0 witness.

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Manuscript.RC.Limits (stageIdeal MilneADT_I_2_8 ulimVec ulimMat)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)

/-! ### The restated core -/

/-- **The base-zero core on the address-0 stage models, with (4.5) up to central boundaries**
(tex 4330–4376, 3895–3968, 4391–4451), at the actual point `P ∈ E(K)`. Fields: as
`BaseZeroCoreChain` for the chain, the Kummer complex and the central comparison; then

* `iota`, `hcyc`, `hiota`: the degree-one central comparison `ι : H¹(K₀) → ℚ₂^{cD1}` with values
  in central cycles, injective into the central cohomology (tex 3952–3966);
* `stages`: the retained boundaries (4.5) on the stage models `c` (`PackageStages45`);
* `hkappa`: the limit Kummer coordinates of `P` represent `ι(c_K(P))` up to a central boundary
  (tex 3961–3968). -/
structure BaseZeroCoreStaged {ℓ : ℕ} (D : RCData ℓ) (Fam : Family)
    (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (P : (curveOver ℓ K).toAffine.Point) : Type 1 where
  /-- the degree-zero rank of the model of `C_∅` -/
  m0 : ℕ
  /-- the degree-one rank besides the class -/
  m1 : ℕ
  /-- the degree-three rank -/
  m2 : ℕ
  /-- the matrix chain of the address `x = 0` at the coefficient stages -/
  c : ℕ → ChainMat LamI m0 m1 m2
  /-- the fixed ultrafilter -/
  U : Ultrafilter ℕ
  /-- it is nonprincipal -/
  hU : (U : Filter ℕ) ≤ cofinite
  /-- the Frobenius data of the chain -/
  f : FrobSeq LamI
  /-- the length of the chain -/
  n : ℕ
  /-- the identities at `U`-many stages -/
  hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n
  /-- `u_{prim,0}` is the `t`-expansion of the limit coordinate at step `0` -/
  hprim : IsTExpansion ((fracChain c U).chainV (fracChain_holds c hU f n hs) 0) (D.uPrim Fam 0)
  /-- the support of the Kummer complex -/
  S : Set (HeightOneSpectrum (𝓞 K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ K)
  /-- the central comparison with `K₀ = C_K ⊗ ℚ₂` (Lemma 8.8 and full Selmer corank one) -/
  central : CentralKummerDims (fourMap rhoT (baseCx c hU f n hs)) (kummerK0 hE K S hFull)
  /-- the degree-one central comparison `ι : H¹(K₀) → ℚ₂^{cD1}` -/
  iota : kummerH1Q hE K S hFull →ₗ[ℚ_[2]] (cD1 m0 m1 0 → ℚ_[2])
  /-- its values are central cycles -/
  hcyc : ∀ x, (fourMap rhoT (baseCx c hU f n hs)).d1 *ᵥ iota x = 0
  /-- it is injective into the central cohomology -/
  hiota : ∀ x, (∃ w, iota x = (fourMap rhoT (baseCx c hU f n hs)).d0 *ᵥ w) → x = 0
  /-- the retained boundaries (4.5) on the stage models -/
  stages : PackageStages45 c U P
  /-- the limit Kummer coordinates of `P` represent `ι(c_K(P))` up to a central boundary -/
  hkappa : ∃ w : Fin m0 → ℚ_[2], toQ (ulimVec U stages.jay) =
    iota (ratKummer hE K S hFull hdiv P) + (fourMap rhoT (baseCx c hU f n hs)).d0 *ᵥ w

namespace BaseZeroCoreStaged

variable {ℓ : ℕ} {D : RCData ℓ} {Fam : Family} {hE : (Ecurve ℓ).IsElliptic} {K : Type} [Field K]
  [NumberField K] [DecidableEq K] {P : (curveOver ℓ K).toAffine.Point}
  (M : BaseZeroCoreStaged D Fam hE K P)

include M

/-- `ι` is injective (PROVED from `hiota`). In particular the comparison `ι ∘ c_K` vanishes only
on the points with zero rational Kummer class. -/
theorem iota_injective : Function.Injective M.iota := by
  intro x y hxy
  have h := M.hiota (x - y) ⟨0, by rw [map_sub, hxy, sub_self, Matrix.mulVec_zero]⟩
  exact sub_eq_zero.mp h

/-- **"The boundary (4.5) gives `z₀ = i(LmP)`"** (tex 3968), in the central cohomology of the
step-0 model: `ρ(zP0) = L m ι(c_K(P)) + ρ(d⁰) w`. PROVED. -/
theorem central_eq : ∃ w : Fin M.m0 → ℚ_[2],
    (fun a => rhoT (baseZ M.c M.U a)) =
      ((M.stages.L : ℚ_[2]) * (M.stages.mu : ℚ_[2])) • M.iota (ratKummer hE K M.S M.hFull M.hdiv P) +
        (fourMap rhoT (baseCx M.c M.hU M.f M.n M.hs)).d0 *ᵥ w := by
  obtain ⟨w, hw⟩ := M.hkappa
  set Dz := (fourMap rhoT (baseCx M.c M.hU M.f M.n M.hs)).d0
  set lm : ℚ_[2] := (M.stages.L : ℚ_[2]) * (M.stages.mu : ℚ_[2])
  refine ⟨lm • w + toQ (ulimVec M.U M.stages.vv), ?_⟩
  rw [centralCycle_eq, M.stages.limit_identity_rat M.hU,
    ← centralD0_eq M.c M.hU M.f M.n M.hs, hw, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add,
    add_assoc]

/-- **Regularity at `(t)`** (tex 4353–4369): `u_{prim,0}` is the `t`-expansion of some
`a ∈ Λ_(t)`, and `ρ(a) = L · μ(P)` for the nonzero multiplier `L` and an additive
`μ : E(K) → ℚ₂` that factors through the rational Kummer class. PROVED (the DVR core
`fourTerm_baseZero_core`, whose functional kills the central boundaries). -/
theorem exists_regular :
    ∃ a : LambdaT, IsTExpansion (ιF a) (D.uPrim Fam 0) ∧
      ∃ (μ : kummerH1Q hE K M.S M.hFull →ₗ[ℚ_[2]] ℚ_[2]) (L : ℤ), L ≠ 0 ∧
        rhoT a = (L : ℚ_[2]) * μ (ratKummer hE K M.S M.hFull M.hdiv P) := by
  classical
  obtain ⟨a, ha, φ, hφ0, hφ⟩ := fourTerm_baseZero_core (F := FractionRing Lambda) rhoT
    rhoT_maximalIdeal rhoT_surjective (baseCx M.c M.hU M.f M.n M.hs)
    (centralRanks_of_kummer M.central) (baseZ_cycle M.c M.hU M.f M.n M.hs)
    (baseW_closed M.c M.hU M.f M.n M.hs) (ClearingComplex.σBlock M.m0 (M.m1 + 4 * 0) M.m2)
  refine ⟨a, ?_, ?_⟩
  · have h := M.hprim
    rw [chainV_zero_eq M.c M.hU M.f M.n M.hs, ha] at h
    exact h
  · obtain ⟨w, hw⟩ := M.central_eq
    refine ⟨(M.stages.mu : ℚ_[2]) • (φ ∘ₗ M.iota), M.stages.L, M.stages.hL, ?_⟩
    rw [hφ, hw, map_add, hφ0, add_zero, map_smul, smul_eq_mul, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
    ring

/-- **Lemma `ex:arith-base-zero`** (tex 4345–4369): at a torsion point, `u_{prim,0}` is the
`t`-expansion of some `a ∈ Λ_(t)` with `ρ(a) = 0`. PROVED. -/
theorem uPrim_zero_of_torsion (hP : IsOfFinAddOrder P) :
    ∃ a : LambdaT, IsTExpansion (ιF a) (D.uPrim Fam 0) ∧ rhoT a = 0 := by
  obtain ⟨a, ha, μ, L, -, hρ⟩ := M.exists_regular
  refine ⟨a, ha, ?_⟩
  have h0 := ZInQ.Manuscript.RC.Central.kummer_eq_zero_of_isOfFinAddOrder
    ((μ.toAddMonoidHom).comp (ratKummer hE K M.S M.hFull M.hdiv)) hP
  rw [hρ]
  change (L : ℚ_[2]) * ((μ.toAddMonoidHom).comp (ratKummer hE K M.S M.hFull M.hdiv)) P = 0
  rw [h0, mul_zero]

/-- **The current core from the restated one** (PROVED), under the lemma's hypothesis
`SelmerCorankOneOverK ℓ D.kfin`, as for `BaseZeroCoreChain.nonempty_text`: the one-dimensional
model `[A --0--> A]` with retained cycle the regular limit coordinate `a` of `exists_regular`. -/
theorem nonempty_text (hSel : SelmerCorankOneOverK ℓ D.kfin) :
    Nonempty (BaseZeroCoreText D Fam P) := by
  classical
  obtain ⟨a, ha, μ, L, hL, hρ⟩ := M.exists_regular
  let κ1 : (curveOver ℓ K).toAffine.Point →+ (Fin (0 + 1) → ℚ_[2]) :=
    AddMonoidHom.mk' (fun Q _ => μ (ratKummer hE K M.S M.hFull M.hdiv Q)) fun Q Q' => by
      funext i; simp
  have hlim : Nonempty (InnerLimit45Base P (0 + 1) (fun _ => rhoT a)) :=
    nonempty_innerLimit45Base_iff.mpr ⟨κ1, L, hL, by
      funext i
      simp [κ1, hρ]⟩
  exact ⟨{
    m := 0
    Dm := 0
    central := (centralSelmerComparison_of_selmer hSel).some
    z := fun _ => a
    hz := by simp
    CU := BaseZeroLam.exCU
    C' := BaseZeroLam.exCU
    C := BaseZeroLam.exCU
    e1 := BaseZeroLam.exE 1
    e2 := BaseZeroLam.exE 2
    hd := BaseZeroLam.exHd
    pd1 := BaseZeroLam.exPd 1 2
    pd2 := BaseZeroLam.exPd 2 1
    ε := 1
    hL1 := BaseZeroLam.exHL1
    ψ := CategoryTheory.CategoryStruct.id BaseZeroLam.exCU
    cz := (1 : LambdaT)
    hcz := BaseZeroLam.exCz
    uprim := ιF a
    hu := by
      rw [BaseZeroLam.exRow]
      unfold Central.IsClassFunctionalCoord
      ext i k
      obtain rfl : i = k := Subsingleton.elim i k
      simp [vecMulVec_apply, adjugate_fin_one]
    limit := hlim.some
    hprimId := ha }⟩

end BaseZeroCoreStaged

/-! ### The restated leaf -/

/-- **The base-zero leaf model on the address-0 stage models** (tex 4330–4376): the
conductor-one Heegner data in the form `HeegnerDataSqrt` and a restated core at the Heegner
point. -/
structure BaseZeroLeafModelStaged {ℓ : ℕ} (D : RCData ℓ) (Fam : Family) : Type 1 where
  /-- `E_ℓ` is elliptic -/
  hE : (Ecurve ℓ).IsElliptic
  /-- the field `K = ℚ(√k)` -/
  K : Type
  [fieldK : Field K]
  [nfK : NumberField K]
  [decK : DecidableEq K]
  /-- the conductor-one Heegner point -/
  P : (curveOver ℓ K).toAffine.Point
  /-- its Heegner data -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) hE (D.kfin : ℚ) K P
  /-- the restated core at `P` -/
  core : BaseZeroCoreStaged D Fam hE K P

attribute [instance] BaseZeroLeafModelStaged.fieldK BaseZeroLeafModelStaged.nfK
  BaseZeroLeafModelStaged.decK

/-- **The base-zero leaf inputs on the address-0 stage models**, quantified as
`BaseZeroLeafInputsText`. -/
def BaseZeroLeafInputsStaged {ℓ : ℕ} (D : RCData ℓ) : Prop :=
  SelmerCorankOneOverK ℓ D.kfin → AnalyticRank (Etw ℓ D.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → Nonempty (BaseZeroLeafModelStaged D F)

/-- **The restated leaf implies the current leaf** `BaseZeroLeafInputsText` (PROVED). -/
theorem baseZeroLeafInputsText_of_staged {ℓ : ℕ} {D : RCData ℓ}
    (h : BaseZeroLeafInputsStaged D) : BaseZeroLeafInputsText D := fun hSel hk Co Ce F hF => by
  obtain ⟨M⟩ := h hSel hk Co Ce F hF
  obtain ⟨T⟩ := M.core.nonempty_text hSel
  exact ⟨⟨M.hE, M.K, M.P, M.heegner, T⟩⟩

/-! ### Over the pinned package -/

section Package

open ZInQ.Manuscript.RC.Central ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {G : Set ℕ}

/-- **The restated core from a genuine witness at `x = 0`** (tex 4330–4376): the chain fields are
those of the witness (its stage matrices, ultrafilter, Frobenius data, `hprim`); the central
comparison, `ι` and the stage data of (4.5) on the witness's own stage models are the remaining
inputs. Definition. -/
def coreStagedOfGenuineSR {P0 : StagedPresentation C D Fam 0 Ψ}
    [∀ s, DecidableEq (Places C.K (P0.S₀ s))] {HC0 : ∀ s, s ∈ G → StageClassesAtS P0 s}
    (Q : GenuineStageSTURS P0 h28 hI hInj U hU G HC0)
    (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (Pt : (curveOver ℓ K).toAffine.Point) (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n))
    (hdiv : GlobalDivisionTowers S (curveOver ℓ K))
    (central : CentralKummerDims (centralFibreOf Q) (kummerK0 hE K S hFull))
    (iota : kummerH1Q hE K S hFull →ₗ[ℚ_[2]] (cD1 Q.pre.m0 Q.pre.m1 0 → ℚ_[2]))
    (hcyc : ∀ x, (centralFibreOf Q).d1 *ᵥ iota x = 0)
    (hiota : ∀ x, (∃ w, iota x = (centralFibreOf Q).d0 *ᵥ w) → x = 0)
    (stages : PackageStages45 Q.pre.mats U Pt)
    (hkappa : ∃ w : Fin Q.pre.m0 → ℚ_[2], toQ (ulimVec U stages.jay) =
      iota (ratKummer hE K S hFull hdiv Pt) + (centralFibreOf Q).d0 *ᵥ w) :
    BaseZeroCoreStaged D Fam hE K Pt where
  m0 := Q.pre.m0
  m1 := Q.pre.m1
  m2 := Q.pre.m2
  c := Q.pre.mats
  U := U
  hU := hU
  f := leafFrobΛ C Fam 0 P0.ps
  n := P0.ps.length
  hs := Q.pre.mats_hs U Q.hG
  hprim := hprim_of_genuineSR Q
  S := S
  hFull := hFull
  hdiv := hdiv
  central := central
  iota := iota
  hcyc := hcyc
  hiota := hiota
  stages := stages
  hkappa := hkappa

end Package

section Pinned

open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The base-zero model over the pinned package, on the package's own stages** (tex 4330–4376,
3895–3968): at the conductor-one Heegner point over the package's field, the Kummer complex, the
central comparison of the package's step-0 central fibre, `ι`, the stage data of (4.5) on the
package's own address-0 stage models and the class-level Kummer comparison. Kind: definition
(data). -/
structure BaseZeroModelGS (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : Type 1 where
  /-- the conductor-one Heegner point over the package's field -/
  P : (curveOver ℓ pkg.C.K).toAffine.Point
  /-- its Heegner data -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (W.toRCData.kfin : ℚ) pkg.C.K P
  /-- the support of the Kummer complex (tex 4005–4018) -/
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  /-- the central comparison of the package's step-0 central fibre with `K₀` (Lemma 8.8) -/
  central : CentralKummerDims (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)
    (kummerK0 ‹_› pkg.C.K S hFull)
  /-- the degree-one central comparison `ι : H¹(K₀) → ℚ₂^{cD1}` (tex 3952–3966) -/
  iota : kummerH1Q ‹_› pkg.C.K S hFull →ₗ[ℚ_[2]]
    (cD1 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m1 0 → ℚ_[2])
  /-- its values are central cycles -/
  hcyc : ∀ x, (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1 *ᵥ iota x = 0
  /-- it is injective into the central cohomology -/
  hiota : ∀ x, (∃ w, iota x = (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w) →
    x = 0
  /-- the retained boundaries (4.5) on the package's own address-0 stage models -/
  stages : PackageStages45 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.mats (pkg.fam Co Ce F hF).U P
  /-- the limit Kummer coordinates of `P` represent `ι(c_K(P))` up to a central boundary -/
  hkappa : ∃ w : Fin (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0 → ℚ_[2],
    toQ (ulimVec (pkg.fam Co Ce F hF).U stages.jay) =
      iota (ratKummer ‹_› pkg.C.K S hFull hdiv P) +
        (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w

namespace BaseZeroModelGS

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} (M : BaseZeroModelGS pkg hF)

/-- **The restated core fed by the package's address-0 witness** (tex 4330–4376). Definition. -/
def core : BaseZeroCoreStaged W.toRCData F ‹_› pkg.C.K M.P :=
  coreStagedOfGenuineSR (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K M.P M.S M.hFull
    M.hdiv M.central M.iota M.hcyc M.hiota M.stages M.hkappa

/-- The core's chain is the package's stage matrices at `x = 0`. PROVED (`rfl`). -/
theorem core_c : M.core.c = (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.mats := rfl

/-- The core's ultrafilter is the family's. PROVED (`rfl`). -/
theorem core_U : M.core.U = (pkg.fam Co Ce F hF).U := rfl

/-- **Lemma 8.11 at a torsion Heegner point, from the package's own stages** (tex 4345–4369).
PROVED. -/
theorem uPrim_zero_of_torsion (hP : IsOfFinAddOrder M.P) :
    ∃ a : LambdaT, IsTExpansion (ιF a) (W.toRCData.uPrim F 0) ∧ rhoT a = 0 :=
  M.core.uPrim_zero_of_torsion hP

/-- The restated leaf model (definition). -/
def toStaged : BaseZeroLeafModelStaged W.toRCData F where
  hE := ‹_›
  K := pkg.C.K
  P := M.P
  heegner := M.heegner
  core := M.core

end BaseZeroModelGS

/-- **The base-zero leaf over the pinned package, on the package's own stages** (tex 4330–4376).
Kind: definition. -/
def BaseZeroLeafGS (pkg : GenuineSelmerPackageK W) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (BaseZeroModelGS pkg hF)

/-- **The leaf gives the current leaf** `BaseZeroLeafInputsText` (tex 4330–4376). PROVED. -/
theorem BaseZeroLeafGS.toText {pkg : GenuineSelmerPackageK W} (h : BaseZeroLeafGS pkg) :
    BaseZeroLeafInputsText W.toRCData :=
  baseZeroLeafInputsText_of_staged fun hSel hk Co Ce F hF =>
    (h hSel hk Co Ce F hF).map BaseZeroModelGS.toStaged

/-- **What the current model asks at a torsion point** (PROVED): a `BaseZeroModelGW` at a torsion
Heegner point forces the central cycle vector `ρ(zP0)` of the package's step-0 model to vanish
exactly (its field `limit` is an `InnerLimit45Base` for that vector). The text gives only the
vanishing of the central class `[z]₀` (tex 4345–4348, 4367–4368); `BaseZeroModelGS` asks only
for that. -/
theorem centralCycle_eq_zero_of_torsion_GW {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ}
    {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} (M : BaseZeroModelGW pkg hF)
    (hP : IsOfFinAddOrder M.P) :
    centralCycle (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.mats (pkg.fam Co Ce F hF).U = 0 :=
  M.limit.central_eq_zero_of_torsion hP

end Pinned

end ZInQ.Contrib.OneProof.MsHeegnerStages
