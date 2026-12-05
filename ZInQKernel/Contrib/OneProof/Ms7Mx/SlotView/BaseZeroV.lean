import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View
import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.BaseZero

/-!
# Base zero at the no-chain view (Lemma 8.11 at class level)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with the retained
boundary (4.5) (tex 3895–3968), on the limit model of `C_∅` at the address `0` (tex 4391–4451); no
chain when `U_x = ∅` (tex 4150).

The tree's proof (`MsHeegnerStages.BaseZeroCoreStaged.exists_regular`) applies the DVR core
`GenuineSelmerB.fourTerm_baseZero_core` at `Λ_(t)` to the base model with the chain's own
functional `lP0`, and reads `u_{prim,0}` through `hprim` on that functional. At the view the
functional is the class start's representative at `(t)` (`ClassStart.hrep`), and `u_{prim,0}` is
the class start's coordinate (`View.hprim`); the coordinate is independent of the representative
(`ClassStart.uprim_eq_rep`). The central side (the comparison, `ι`, the boundaries (4.5), the
Kummer coordinates) is read from the view's stage matrices, which are those of the tree.

* `ιF_eq_toFracAt` (PROVED): the two maps `Λ_(t) → Frac Λ` agree;
* **`BaseZeroViewModel V`** (data): the fields of `Ms6Final.EmptyChain.BaseZeroSlotModel` on the
  view's stage matrices;
* **`BaseZeroViewModel.exists_regular`**, `uPrim_zero_of_torsion`, `nonempty_text` (PROVED);
* **`BaseZeroLeafV pkg`** (definition, Prop) and **`BaseZeroLeafV.toText`** (PROVED): the reader
  `Ms6Final.EmptyChain.BaseZeroLeafE.toText` on the package with views.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx kmCoord)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (toFracAt)
open ZInQ.Manuscript.RC.Limits (stageIdeal MilneADT_I_2_8 ulimVec ulimMat)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.MsProp96 (fcMap kmCoord_congr')
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun (uprimAt)
open Classical

/-- The prime `(t)` of `Λ`. -/
local notation "tP" => Ideal.span {(PowerSeries.X : Lambda)}

/-- **The two maps `Λ_(t) → Frac Λ` agree** (both extend `Λ → Frac Λ`). PROVED. -/
theorem ιF_eq_toFracAt (y : LambdaT) : ιF y = toFracAt tP y := by
  have h : ιF = toFracAt tP :=
      IsLocalization.ringHom_ext (Ideal.span {(PowerSeries.X : Lambda)}).primeCompl <|
        RingHom.ext fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_lambdaT_lambda]
    exact (AlgHom.commutes (Localization.mapToFractionRing (FractionRing Lambda)
      (Ideal.span {(PowerSeries.X : Lambda)}).primeCompl (Localization.AtPrime tP)
      (Ideal.primeCompl_le_nonZeroDivisors _)) a).symm
  rw [h]

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The base-zero model at the no-chain view of the address `0`** (tex 4330–4376,
3895–3968, 4391–4451): as `Ms6Final.EmptyChain.BaseZeroSlotModel`, on the view's stage matrices.
Definition (data). -/
structure BaseZeroViewModel {D : RCData ℓ} {F : Family} (C : TateCoef (Ecurve ℓ))
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (V : View C D F 0 U hU) : Type 1 where
  /-- the conductor-one Heegner point over the coefficient field -/
  P : (curveOver ℓ C.K).toAffine.Point
  /-- its Heegner data -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (D.kfin : ℚ) C.K P
  /-- the support of the Kummer complex (tex 4005–4018) -/
  S : Set (HeightOneSpectrum (𝓞 C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)
  /-- the central comparison of the central fibre with `K₀` (Lemma 8.8) -/
  central : CentralKummerDims (fourMap rhoT (baseCx V.model hU V.f 0 V.hs))
    (kummerK0 ‹_› C.K S hFull)
  /-- the degree-one central comparison `ι` (tex 3952–3966) -/
  iota : kummerH1Q ‹_› C.K S hFull →ₗ[ℚ_[2]] (cD1 V.m0 V.m1 0 → ℚ_[2])
  /-- its values are central cycles -/
  hcyc : ∀ x, (fourMap rhoT (baseCx V.model hU V.f 0 V.hs)).d1 *ᵥ iota x = 0
  /-- it is injective into the central cohomology -/
  hiota : ∀ x, (∃ w, iota x = (fourMap rhoT (baseCx V.model hU V.f 0 V.hs)).d0 *ᵥ w) → x = 0
  /-- the retained boundaries (4.5) on the view's stage matrices -/
  stages : PackageStages45 V.model U P
  /-- the limit Kummer coordinates of `P` represent `ι(c_K(P))` up to a central boundary -/
  hkappa : ∃ w : Fin V.m0 → ℚ_[2], toQ (ulimVec U stages.jay) =
    iota (ratKummer ‹_› C.K S hFull hdiv P) +
      (fourMap rhoT (baseCx V.model hU V.f 0 V.hs)).d0 *ᵥ w

namespace BaseZeroViewModel

variable {D : RCData ℓ} {F : Family} {C : TateCoef (Ecurve ℓ)} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {V : View C D F 0 U hU} (M : BaseZeroViewModel C V)

/-- **"The boundary (4.5) gives `z₀ = i(LmP)`"** (tex 3968), as
`BaseZeroCoreStaged.central_eq`. PROVED. -/
theorem central_eq : ∃ w : Fin V.m0 → ℚ_[2],
    (fun a => rhoT (baseZ V.model U a)) =
      ((M.stages.L : ℚ_[2]) * (M.stages.mu : ℚ_[2])) •
          M.iota (ratKummer ‹_› C.K M.S M.hFull M.hdiv M.P) +
        (fourMap rhoT (baseCx V.model hU V.f 0 V.hs)).d0 *ᵥ w := by
  obtain ⟨w, hw⟩ := M.hkappa
  set lm : ℚ_[2] := (M.stages.L : ℚ_[2]) * (M.stages.mu : ℚ_[2])
  refine ⟨lm • w + toQ (ulimVec U M.stages.vv), ?_⟩
  rw [centralCycle_eq, M.stages.limit_identity_rat hU,
    ← centralD0_eq V.model hU V.f 0 V.hs, hw, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add,
    add_assoc]

/-- **Regularity at `(t)`** (tex 4353–4369; as `BaseZeroCoreStaged.exists_regular`, with the class
start's representative at `(t)` as the functional): `u_{prim,0}` is the `t`-expansion of some
`a ∈ Λ_(t)` with `ρ(a) = L · μ(P)`. PROVED. -/
theorem exists_regular :
    ∃ a : LambdaT, IsTExpansion (ιF a) (D.uPrim F 0) ∧
      ∃ (μ : kummerH1Q ‹_› C.K M.S M.hFull →ₗ[ℚ_[2]] ℚ_[2]) (L : ℤ), L ≠ 0 ∧
        rhoT a = (L : ℚ_[2]) * μ (ratKummer ‹_› C.K M.S M.hFull M.hdiv M.P) := by
  classical
  obtain ⟨lamT, hr⟩ := V.start.hrep tP height_span_X span_X_ne_span_two
  have hlamT : lamT ᵥ* (baseCx V.model hU V.f 0 V.hs).d1 = 0 := hr.1
  obtain ⟨a, ha, φ, hφ0, hφ⟩ := fourTerm_baseZero_core (F := FractionRing Lambda) rhoT
    rhoT_maximalIdeal rhoT_surjective (baseCx V.model hU V.f 0 V.hs)
    (centralRanks_of_kummer M.central) (baseZ_cycle V.model hU V.f 0 V.hs) hlamT
    (σV V.m0 V.m1 V.m2)
  refine ⟨a, ?_, ?_⟩
  · have h := V.hprim
    rw [← V.start.uprim_eq_rep _ tP hr] at h
    convert h using 1
    rw [← ha]
    unfold uprimAt
    apply kmCoord_congr'
    · apply ZInQ.Manuscript.RC.Wiring.fourCx_eq_of <;>
        · ext i j
          exact algebraMap_lambdaT_lambda _
    · ext i
      simp only [Function.comp_apply, baseZ, V.hz]
      exact algebraMap_lambdaT_lambda _
    · ext i
      exact ιF_eq_toFracAt (lamT i)
  · obtain ⟨w, hw⟩ := M.central_eq
    refine ⟨(M.stages.mu : ℚ_[2]) • (φ ∘ₗ M.iota), M.stages.L, M.stages.hL, ?_⟩
    rw [hφ, hw, map_add, hφ0, add_zero, map_smul, smul_eq_mul, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
    ring

/-- **Lemma `ex:arith-base-zero` at the view** (tex 4345–4369): at a torsion point,
`u_{prim,0}` is the `t`-expansion of some `a ∈ Λ_(t)` with `ρ(a) = 0`. PROVED. -/
theorem uPrim_zero_of_torsion (hP : IsOfFinAddOrder M.P) :
    ∃ a : LambdaT, IsTExpansion (ιF a) (D.uPrim F 0) ∧ rhoT a = 0 := by
  obtain ⟨a, ha, μ, L, -, hρ⟩ := M.exists_regular
  refine ⟨a, ha, ?_⟩
  have h0 := ZInQ.Manuscript.RC.Central.kummer_eq_zero_of_isOfFinAddOrder
    ((μ.toAddMonoidHom).comp (ratKummer ‹_› C.K M.S M.hFull M.hdiv)) hP
  rw [hρ]
  change (L : ℚ_[2]) * ((μ.toAddMonoidHom).comp (ratKummer ‹_› C.K M.S M.hFull M.hdiv)) M.P = 0
  rw [h0, mul_zero]

/-- **The current core from the view's model** (as `BaseZeroCoreStaged.nonempty_text`): the
one-dimensional model `[A --0--> A]` with retained cycle the regular coordinate `a` of
`exists_regular`. PROVED. -/
theorem nonempty_text (hSel : SelmerCorankOneOverK ℓ D.kfin) :
    Nonempty (BaseZeroCoreText D F M.P) := by
  classical
  obtain ⟨a, ha, μ, L, hL, hρ⟩ := M.exists_regular
  let κ1 : (curveOver ℓ C.K).toAffine.Point →+ (Fin (0 + 1) → ℚ_[2]) :=
    AddMonoidHom.mk' (fun Q _ => μ (ratKummer ‹_› C.K M.S M.hFull M.hdiv Q)) fun Q Q' => by
      funext i; simp
  have hlim : Nonempty (InnerLimit45Base M.P (0 + 1) (fun _ => rhoT a)) :=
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

end BaseZeroViewModel

/-! ### The leaf over the package with views -/

section Package

variable {W : WData ℓ}

/-- **The base-zero model of a slot with the view at the address `0`**: the slot model of the tree
on the inner-limit datum at a chain, the view's model at a no-chain address. Definition. -/
def BaseZeroModelAt {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8}
    {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators} :
    AddrSlotV C D F 0 Ψ U hU h28 hI → Prop
  | .chain A hne => Nonempty (Ms6Final.EmptyChain.BaseZeroSlotModel C (AddrSlot.chain A hne).toLimitSTE)
  | .noChain V => Nonempty (BaseZeroViewModel C V)

/-- **The base-zero leaf over the package with views** (tex 4330–4376): under the rank
hypotheses, at every final family, the base-zero model of the slot at the address `0`.
Definition. -/
def BaseZeroLeafV (pkg : GenuineSelmerPackageV W) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      BaseZeroModelAt ((pkg.fam Co Ce F hF).addr 0)

/-- **The leaf gives the current leaf** `BaseZeroLeafInputsText` (tex 4330–4376; the reader
`Ms6Final.EmptyChain.BaseZeroLeafE.toText`): through the tree's restated core at a chain, through
`BaseZeroViewModel.nonempty_text` at the view. PROVED. -/
theorem BaseZeroLeafV.toText {pkg : GenuineSelmerPackageV W} (h : BaseZeroLeafV pkg) :
    BaseZeroLeafInputsText W.toRCData := fun hSel hk Co Ce F hF => by
  have hM := h hSel hk Co Ce F hF
  revert hM
  cases (pkg.fam Co Ce F hF).addr 0 with
  | chain A hne =>
    rintro ⟨M⟩
    obtain ⟨T⟩ := M.toStaged.core.nonempty_text hSel
    exact ⟨⟨M.toStaged.hE, M.toStaged.K, M.toStaged.P, M.toStaged.heegner, T⟩⟩
  | noChain V =>
    rintro ⟨M⟩
    obtain ⟨T⟩ := M.nonempty_text hSel
    exact ⟨⟨‹_›, pkg.C.K, M.P, M.heegner, T⟩⟩

end Package

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
