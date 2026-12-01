import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreKummer
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Leaf

/-!
# `hzcls`: the fibre `t = 0` of the package's class is the Kummer class of the weighted point

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-finite-heegner` (tex 2857–2880: "For
`I = ∅` the class is the Kummer class of the `L`-multiplied unaveraged weighted point"),
tex 3293–3295 ("For `I = ∅`, the class is precisely the Kummer image of the `L`-multiplied
weighted point"), and the retained boundary (4.5) in the fibre `t = 0` (tex 3895–3925).

The primitive class of the stage complex `C_∅` at the stage `s = t + 1` is lane E2's class of the
actual Heegner point of conductor `d₀` (`hz0`, `e2ProviderOnS`): its global component is the push
to `A_s` of a Shapiro-level cochain carried to the twisted transfer `𝒯_θ κ(Q)` of the Kummer
cocycle of a division point `2^s Q = y`, `y = 1 ⊗ P_{d₀}`. **At `t = 0`** (and `h_x = 1`) the
character `θ = χ_{h_x}[Ψ_s]` reduces to `1`, and the twisted transfer of the Kummer cocycle of `Q`
is the Kummer cocycle of the corestricted point `W' = ∑_δ r_δ Q₀` (`actual_ambFib_shapClass`), a
`2^s`-division point of the trace `∑_δ r_δ P_{d₀}` (`actualFibW_nsmul`). The construction carries
**no multiplier**: lane E2's classes are defined with the full `2^s`-torsion rational over
`K_{S₀}` (`FullTorsion`), so the manuscript's fixed multiplier is `L = 1` here.

* `inclK` (definition): `E(K) → E(K_S)`; `exists_div_of_K` (PROVED through the library's division
  fields): `2^s`-division points of `E(K)` exist in `E(K_{S₀})`; **`torsionFromSupport_of_inputs`**
  (PROVED): the `2^s`-torsion of `E(K_S)` is the coefficient torsion;
* **`fibKummer P t I`** (definition): the canonical Kummer map `δ : E(K) → H¹`;
* `piU_reduces`, **`actualPt_theta`** (PROVED): the transfer character reduces to `1` at `t = 0`;
* **`fibPt_g0`** (PROVED): the fibre of the global class `g₀` is `g ↦ g W' − W'`;
* `E2TraceCoherence` (definition of a `Prop`, NOT assumed anywhere): the trace over
  `Gal(H_{d₀}/K)` of the realized Heegner point of the stage is the weighted point `W` of the
  split-norm stage (conductor `d₀ = r_s`, the same anchored datum);
* `fibZ`, `fibZ_fst`, `fibZ_cycle`, `fibZ_components`, **`fibCochain1_fibZ`**,
  **`hzcls_fibre`** (PROVED): `cls(z_G) = δ(1 • W)` for the global component `z_G` of the fibre
  image of the package's class, from the coherence;
* **`fibreStageInputsCanonical`** (definition): `FibreStageInputs Pt 1 Q hs` with the canonical
  `H1`, `cls`, `δ`, `hexact` and `hzcls` PROVED (from the comparison and the coherence).

Kinds: definitions, PROVED, and one isolated `Prop`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction

/-! ### Division points of `E(K)` in `E(K_{S₀})` -/

section Div

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- **`E(K) → E(K_S)`**. Kind: definition. -/
def inclK (S : Set (HeightOneSpectrum (𝓞 K))) : W.toAffine.Point →+ PtS K S W :=
  WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (Algebra.ofId K (KS K S))

/-- **Division points of points of `E(K)` lie in `E(K_{S₀})`** (Silverman, AEC VIII.1.5(b),
printed form, UNREAD; here through the library's division fields over the ring class field of
conductor `1`): if `S₀`
contains the primes above `m` and `E` has good reduction outside `S₀`. Kind: PROVED. -/
theorem exists_div_of_K {S0 : Set (HeightOneSpectrum (𝓞 K))} {m : ℕ} (hm : m ≠ 0)
    (hmS : ∀ v : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∈ v.asIdeal → v ∈ S0)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S0 →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt W v)
    (Pt : W.toAffine.Point) : ∃ Q : PtS K S0 W, (m : ℤ) • Q = inclK W S0 Pt := by
  set F := toAlgClosure (TauCeti.ClassFieldTheory.ringClassField
    (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder K 1))
  set P₀ : (W.baseChange F).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (Algebra.ofId K F) Pt
  have hm' : (m : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.2 hm
  obtain ⟨R, hR⟩ := ((W.baseChange (AlgebraicClosure K)).toAffine.nsmul_surjective hm')
    (ZInQ.Contrib.CloudB3E2.DivisionPointsF.basePt W F P₀)
  have hcond : ∀ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal ∣ (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder K 1).conductor → v ∈ S0 :=
    cond_primes 1 fun v hv => absurd ((Ideal.eq_top_iff_one _).2 (by exact_mod_cast hv))
      v.isPrime.ne_top
  obtain ⟨Q, hQ⟩ := ZInQ.Contrib.CloudB3E2.DivisionPointsF.exists_supportPoint_ringClassField W
    (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder K 1) hcond hm hmS hgood P₀ R hR
  refine ⟨Q, WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine)
    (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside K S0).val ?_⟩
  rw [map_zsmul, natCast_zsmul, hQ]
  change m • R = _
  rw [show m • R = _ from hR]
  change WeierstrassCurve.Affine.Point.map (W' := W.toAffine) F.val
      (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (Algebra.ofId K F) Pt) =
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine)
      (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside K S0).val
      (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (Algebra.ofId K (KS K S0)) Pt)
  have e1 := WeierstrassCurve.Affine.Point.map_map (W' := W.toAffine) (Algebra.ofId K F) F.val Pt
  have e2 := WeierstrassCurve.Affine.Point.map_map (W' := W.toAffine) (Algebra.ofId K (KS K S0))
    (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside K S0).val Pt
  have e3 : F.val.comp (Algebra.ofId K F) =
      (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside K S0).val.comp
        (Algebra.ofId K (KS K S0)) := Subsingleton.elim _ _
  exact e1.trans ((congrArg (fun f => WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f Pt)
    e3).trans e2.symm)

omit [W.IsElliptic] in
theorem torsInclS_apply {S₀ S₁ : Set (HeightOneSpectrum (𝓞 K))} (h01 : S₀ ⊆ S₁) (i : ℕ)
    (t : TorsT S₀ W i) : torsInclS h01 W i t = ptMap h01 W (t : PtS K S₀ W) := rfl

omit [W.IsElliptic] in
/-- `E(K_{S₀}) → E(K_{S₁}) → E(K̄)` is `E(K_{S₀}) → E(K̄)`. Kind: PROVED. -/
theorem map_ptMap {S₀ S₁ : Set (HeightOneSpectrum (𝓞 K))} (h01 : S₀ ⊆ S₁) (Pt : PtS K S₀ W) :
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine)
        (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside K S₁).val (ptMap h01 W Pt) =
      WeierstrassCurve.Affine.Point.map (W' := W.toAffine)
        (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside K S₀).val Pt := by
  rcases Pt with _ | ⟨x, y, hxy⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero, map_zero]
  · obtain ⟨h', e⟩ := ptMap_some h01 W hxy
    rw [e, WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨coe_ksIncl h01 x, coe_ksIncl h01 y⟩

end Div

/-! ### The package -/

section Package

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages

attribute [local instance] acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x G.toFamily)

/-- **The canonical Kummer map of the stage** `δ : E(K) → H¹(G_{K,S}, E[2^s]) ⊆ KumH1`,
`δ(P) = [g ↦ g Q − Q]`, `2^s Q = P` (tex 3912–3916), with the division points of the inputs of
the stage (`htwo`, `hgood`). Kind: definition. -/
def fibKummer (t : ℕ) (I : E2ChainInputsS P t) :
    ((Ecurve ℓ).baseChange C.K).toAffine.Point →+
      KumH1 (GKS C.K (P.S (t + 1))) (PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (2 ^ (t + 1)) :=
  kummerMap (inclK ((Ecurve ℓ).baseChange C.K) (P.S (t + 1))) (fun Pt => by
    obtain ⟨Q, hQ⟩ := exists_div_of_K ((Ecurve ℓ).baseChange C.K) (S0 := P.S₀ (t + 1))
      (m := 2 ^ (t + 1)) (pow_ne_zero _ two_ne_zero)
      (fun v hv => I.htwo v (v.isPrime.mem_of_pow_mem _ (by exact_mod_cast hv))) I.hgood Pt
    refine ⟨ptMap (P.hS (t + 1)) _ Q, ?_⟩
    rw [← map_zsmul, hQ]
    change WeierstrassCurve.Affine.Point.map (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
        (ksIncl (P.hS (t + 1))) (WeierstrassCurve.Affine.Point.map
          (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
          (Algebra.ofId C.K (KS C.K (P.S₀ (t + 1)))) Pt) =
      WeierstrassCurve.Affine.Point.map (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
        (Algebra.ofId C.K (KS C.K (P.S (t + 1)))) Pt
    have e1 := WeierstrassCurve.Affine.Point.map_map (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
      (Algebra.ofId C.K (KS C.K (P.S₀ (t + 1)))) (ksIncl (P.hS (t + 1))) Pt
    have e3 : (ksIncl (P.hS (t + 1))).comp (Algebra.ofId C.K (KS C.K (P.S₀ (t + 1)))) =
        Algebra.ofId C.K (KS C.K (P.S (t + 1))) := Subsingleton.elim _ _
    exact e1.trans (congrArg (fun f => WeierstrassCurve.Affine.Point.map
      (W' := ((Ecurve ℓ).baseChange C.K).toAffine) f Pt) e3))

/-- **The moving character reduces to `1` at `t = 0`**: `c0((1 + t)^{ξ_s}) = 1`.
Kind: PROVED. -/
theorem piU_reduces (s : ℕ) [NeZero s] (g : GKS C.K (P.S₀ s)) :
    c0 s (P.piU s g : Acoef s) = 1 := by
  change c0 s (P.ψf s s (P.ξ s g) : Acoef s) = 1
  rw [P.hψf s]
  change c0 s (((onePlusT s) ^ (Multiplicative.toAdd (P.ξ s g)).val : (Acoef s)ˣ) : Acoef s) = 1
  rw [Units.val_pow_eq_pow_val, map_pow, c0_onePlusT, one_pow]

/-- **The transfer character of lane E2's actual points reduces to `1` at `t = 0`** for
`h_x = 1`: every value of `θ = χ_{h_x}[Ψ_s]` is `[δ₀]` with `c0(δ₀) = 1` (tex 2726, 2781–2783,
3203–3215, 3912–3916). Kind: PROVED. -/
theorem actualPt_theta (hh : Fam.h x = 1) (t : ℕ) (g : GKS C.K (P.S (t + 1))) :
    ∃ δ₀, (alphaInfl (Δ := (Acoef (t + 1))ˣ) (P.hS (t + 1)) (P.sh (t + 1)) (P.hs (t + 1))
      (P.hs0 (t + 1)) (P.piU (t + 1)) g : MonoidAlgebra ℤ (Acoef (t + 1))ˣ) =
      MonoidAlgebra.of ℤ (Acoef (t + 1))ˣ δ₀ ∧
      c0 (t + 1) ((MonoidHom.id (Acoef (t + 1))ˣ) δ₀ : Acoef (t + 1)) = 1 := by
  refine ⟨P.piU (t + 1) (inflMap C.K (P.hS (t + 1)) g), ?_, piU_reduces P (t + 1) _⟩
  have hq : quadChar (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1))
      (inflMap C.K (P.hS (t + 1)) g) = 1 :=
    quadChar_eq_one (P.sh (t + 1)) (by rw [P.hs (t + 1), hh]) (P.hs0 (t + 1)) _
  change ((intUnitsTo (MonoidAlgebra ℤ (Acoef (t + 1))ˣ) (quadChar (P.sh (t + 1)) (P.hs (t + 1))
    (P.hs0 (t + 1)) (inflMap C.K (P.hS (t + 1)) g)) *
    univChar (Acoef (t + 1))ˣ (P.piU (t + 1) (inflMap C.K (P.hS (t + 1)) g)) :
      (MonoidAlgebra ℤ (Acoef (t + 1))ˣ)ˣ) : MonoidAlgebra ℤ (Acoef (t + 1))ˣ) = _
  rw [hq, map_one, one_mul]
  rfl

/-- **The fibre `t = 0` of the global class `g₀` of the stage is the Kummer cocycle of the
weighted division point** (tex 3203–3215, 3293–3295, 3912–3916): for every `g`,
`fib(g₀(g)) = g W' − W'`, `W' = ∑_δ r_δ Q₀`. Kind: PROVED. -/
theorem fibPt_g0 (hh : Fam.h x = 1) (t : ℕ) (I : E2ChainInputsS P t) (g : GKS C.K (P.S (t + 1))) :
    fibPt P (t + 1) (gval (I.g 0) (fun _ => g)) =
      g • actualFibW (MonoidHom.id (Acoef (t + 1))ˣ) (I.actualPt 0) -
        actualFibW (MonoidHom.id (Acoef (t + 1))ˣ) (I.actualPt 0) := by
  have h := actual_fibT_gx (h01 := P.hS (t + 1)) (MonoidHom.id _) (StageRing (t + 1))
    (I.actualPt 0) (actualPt_theta P hh t) (fun _ => g)
  rw [ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply] at h
  unfold E2ChainInputsS.g E2ChainInputsS.gE2
  exact h

end Package

/-! ### The class of the stage and `hzcls` -/

section Stage

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Manuscript.RC.BaseZeroAssembly ZInQ.Manuscript.RC.BaseZeroLimit

attribute [local instance] acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {Gs : Set ℕ}

/-- **The fibre image of the package's retained primitive class**: the cone triple
`(z_G, z_U, z_L)` of `selBcEquiv (z ⊗ 1)` (tex 3912–3916, 4447–4450). Kind: definition. -/
def fibZ {HC : ∀ s, s ∈ Gs → StageClassesAtS P s} (Q : StageChainsS P h28 hI hInj Gs HC) {s : ℕ}
    (hs : s ∈ Gs) : selT (stageFibreData P s) 1 :=
  letI := (fib0 s).toAlgebra
  selBcEquiv (Rz s) (stageSelData P s) 1 (CMState.fibre0 (Q.gs s hs).st0).z

/-- **Its global component is `1 ⊗ g₀`**, `g₀` the provider's first global class (`hz0`).
Kind: PROVED. -/
theorem fibZ_fst {HC : ∀ s, s ∈ Gs → StageClassesAtS P s} (Q : StageChainsS P h28 hI hInj Gs HC)
    {s : ℕ} (hs : s ∈ Gs) :
    letI := (fib0 s).toAlgebra
    (fibZ Q hs).1 = (1 : Rz s) ⊗ₜ[StageRing s] ((HC s hs).gx 0) := by
  letI := (fib0 s).toAlgebra
  unfold fibZ
  rw [CMState.fibre0_z]
  change (selBcEquiv (Rz s) (stageSelData P s) 1
    ((1 : Rz s) ⊗ₜ[StageRing s] (Q.gs s hs).st0.z)).1 = _
  rw [show (Q.gs s hs).st0.z = _ from Q.hz0 s hs]
  erw [selBcEquiv_tmul]
  rfl

/-- **The fibre triple is a cycle of the fibre cone** (from `hz` of the retained state).
Kind: PROVED. -/
theorem fibZ_cycle {HC : ∀ s, s ∈ Gs → StageClassesAtS P s} (Q : StageChainsS P h28 hI hInj Gs HC)
    {s : ℕ} (hs : s ∈ Gs) : (selCx (stageFibreData P s)).d 1 2 rfl (fibZ Q hs) = 0 := by
  letI := (fib0 s).toAlgebra
  unfold fibZ
  have hc := selBcEquiv_comm (Rz s) (stageSelData P s) 1 2 rfl
    (CMState.fibre0 (Q.gs s hs).st0).z
  have h := (CMState.fibre0 (Q.gs s hs).st0).hz
  refine hc.symm.trans ?_
  erw [h]
  exact map_zero _

/-- **The comparison image of `z_G` is the coboundary of the weighted division point**
(tex 3203–3215, 3293–3295, 3912–3916). Kind: PROVED. -/
theorem fibCochain1_fibZ (hh : Fam.h x = 1) (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I)) {t : ℕ} (hs : t + 1 ∈ Gs) :
    fibCochain1 P (t + 1) (fibZ Q hs).1 =
      cobHom (GKS C.K (P.S (t + 1))) (PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (actualFibW (MonoidHom.id (Acoef (t + 1))ˣ) ((I t hs).actualPt 0)) := by
  letI := (fib0 (t + 1)).toAlgebra
  have hz := fibZ_fst Q hs
  rw [hz]
  funext g
  erw [fibCochain1_tmul]
  rw [map_one, val_one_nsmul, cobHom_apply]
  have hg : (e2ProviderOnS P I (t + 1) hs).gx 0 = (I t hs).g 0 := by
    change (if 0 ≤ P.ps.length then (I t hs).g 0 else 0) = _
    simp only [Nat.zero_le, ↓reduceIte]
  rw [hg]
  exact fibPt_g0 P hh t (I t hs) g

/-- **Isolated (coherence of the stage's E2 inputs with the split-norm stage)**: the trace over
`G_{K,S}/G_{H_{d₀}}` of the fibre of lane E2's actual point of conductor `d₀ = (I t h).d` is the
weighted point `W` of the split-norm stage read in `E(K_S)`. True when the stage's inputs use the
conductor `d₀ = r_{t+1}` and the same anchored datum as the split-norm stage (tex 2914–2936):
the fibre of `y = 1 ⊗ P_{d₀}` is `P_{d₀}`, `inflMap` along `S ⊆ S` is the identity, and
`W = Tr_{F_r/K} y_r` with `F_r = H_1 H_r = H_r`. Kind: definition of a `Prop` (NOT assumed
anywhere). -/
def E2TraceCoherence (t : ℕ) (I : E2ChainInputsS P t)
    (Wpt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) : Prop :=
  actualTrace (MonoidHom.id (Acoef (t + 1))ˣ) (I.actualPt 0) =
    inclK ((Ecurve ℓ).baseChange C.K) (P.S (t + 1)) Wpt

/-- **`hzcls` (Proposition `ex:arith-finite-heegner` for `I = ∅`, tex 2867–2868, 3293–3295, in
the fibre `t = 0`)**: the class of the global component of the fibre image of the package's
class is the Kummer class of the weighted point, with the multiplier `L = 1` that lane E2's
construction carries. Kind: PROVED (from the coherence). -/
theorem hzcls_fibre (hh : Fam.h x = 1) (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I)) {t : ℕ} (hs : t + 1 ∈ Gs)
    (Wpt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (hcoh : E2TraceCoherence t (I t hs) Wpt) :
    fibCls P (t + 1) (fibZ Q hs).1 = fibKummer P t (I t hs) ((1 : ℤ) • Wpt) := by
  rw [one_smul]
  change QuotientAddGroup.mk' _ (fibCochain1 P (t + 1) (fibZ Q hs).1) = _
  rw [fibCochain1_fibZ hh I Q hs]
  symm
  exact kummerMap_eq _ _ Wpt _ ((actualFibW_nsmul _ _).trans hcoh)

/-- **The `2^s`-torsion of `E(K_S)` is the coefficient torsion** (`TorsionFromSupport`, PROVED
from the inputs of the stage: the primes above `2` lie in `S₀` and `E` has good reduction outside
`S₀`): a `2^s`-torsion point over `K̄` is a division point of `0`, hence defined over `K_{S₀}`
(Silverman, AEC VIII.1.5(b), printed form, UNREAD; here through the library's division fields).
Kind: PROVED. -/
theorem torsionFromSupport_of_inputs (t : ℕ) (I : E2ChainInputsS P t) :
    TorsionFromSupport P (t + 1) := by
  intro m hm
  have hm' : (2 ^ (t + 1) : ℕ) • m = 0 := by rw [← natCast_zsmul]; exact hm
  have hR : (2 ^ (t + 1) : ℕ) • WeierstrassCurve.Affine.Point.map
      (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
      (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside C.K (P.S (t + 1))).val m =
      ZInQ.Contrib.CloudB3E2.DivisionPointsF.basePt ((Ecurve ℓ).baseChange C.K)
        (toAlgClosure (TauCeti.ClassFieldTheory.ringClassField
          (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder C.K 1))) 0 := by
    rw [← map_nsmul, hm', map_zero]
    exact (map_zero _).symm
  have hcond : ∀ v : HeightOneSpectrum (𝓞 C.K),
      v.asIdeal ∣ (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder C.K 1).conductor →
        v ∈ P.S₀ (t + 1) :=
    cond_primes 1 fun v hv => absurd ((Ideal.eq_top_iff_one _).2 (by exact_mod_cast hv))
      v.isPrime.ne_top
  obtain ⟨Q, hQ⟩ := ZInQ.Contrib.CloudB3E2.DivisionPointsF.exists_supportPoint_ringClassField
    ((Ecurve ℓ).baseChange C.K) (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder C.K 1) hcond
    (pow_ne_zero _ two_ne_zero)
    (fun v hv => I.htwo v (v.isPrime.mem_of_pow_mem _ (by exact_mod_cast hv))) I.hgood 0 _ hR
  have hQt : Q ∈ AddSubgroup.torsionBy
      (((Ecurve ℓ).baseChange C.K).baseChange (KS C.K (P.S₀ (t + 1)))).toAffine.Point
      ((2 ^ (t + 1) : ℕ) : ℤ) := by
    refine AddSubgroup.torsionBy.nsmul_iff.2 (WeierstrassCurve.Affine.Point.map_injective
      (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
      (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside C.K (P.S₀ (t + 1))).val ?_)
    rw [map_nsmul, hQ, map_zero, ← map_nsmul, hm', map_zero]
  refine ⟨⟨Q, hQt⟩, WeierstrassCurve.Affine.Point.map_injective
    (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
    (ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside C.K (P.S (t + 1))).val ?_⟩
  rw [torsInclS_apply, map_ptMap]
  exact hQ

/-- The cone components of the fibre triple (tex 3917–3918). Kind: PROVED. -/
theorem fibZ_components {HC : ∀ s, s ∈ Gs → StageClassesAtS P s}
    (Q : StageChainsS P h28 hI hInj Gs HC) {s : ℕ} (hs : s ∈ Gs) :
    (stageFibreData P s).G.d 1 2 rfl (fibZ Q hs).1 = 0 ∧
      (stageFibreData P s).U.d 1 2 rfl (fibZ Q hs).2.1 = 0 ∧
      (stageFibreData P s).res.f 1 1 rfl (fibZ Q hs).1 -
          (stageFibreData P s).ι.f 1 1 rfl (fibZ Q hs).2.1 =
        (stageFibreData P s).L.d 0 1 rfl (fibZ Q hs).2.2 := by
  have h := fibZ_cycle Q hs
  refine ⟨congrArg Prod.fst h, congrArg (fun z => z.2.1) h, ?_⟩
  have h3 := congrArg (fun z => z.2.2) h
  change (stageFibreData P s).res.f 1 (2 - 1) rfl (fibZ Q hs).1 -
      (stageFibreData P s).ι.f 1 (2 - 1) rfl (fibZ Q hs).2.1 -
      (stageFibreData P s).L.d (1 - 1) (2 - 1) rfl (fibZ Q hs).2.2 = 0 at h3
  exact sub_eq_zero.1 h3

/-- **One retained stage of (4.5) on the fibre `t = 0` with the canonical `H¹`, class map and
Kummer map, and `hzcls` PROVED** (tex 3895–3925, 2857–2880, 3293–3295): from the
comparison (`FibreCochainComparison`), the isolated coherence of the stage's E2 inputs with the
split-norm stage (`E2TraceCoherence`), `h_x = 1` (the base address, `Family.h_zero`), the two
local facts (tex 3917–3918) and the Kummer cycle `j_s(b₁)` with its class and lifted model
coordinates. The class cycle is the fibre image of the package's class (`hzpin` by definition),
`hexact` is `fibCls_exact`, and the multiplier is `L = 1` (lane E2's construction carries none).
Kind: definition (PROVED fields). -/
def fibreStageInputsCanonical (hh : Fam.h x = 1) (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I)) {t : ℕ} (hs : t + 1 ∈ Gs)
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} (S : SplitNormStage Pt)
    (hC : FibreCochainComparison P (t + 1)) (hcoh : E2TraceCoherence t (I t hs) S.W)
    (honto : ∀ c : (stageFibreData P (t + 1)).L.X 0,
      (stageFibreData P (t + 1)).L.d 0 1 rfl c = 0 →
      ∃ w : (stageFibreData P (t + 1)).U.X 0, (stageFibreData P (t + 1)).U.d 0 1 rfl w = 0 ∧
        (stageFibreData P (t + 1)).ι.f 0 0 rfl w = c)
    (hinj : ∀ u : (stageFibreData P (t + 1)).U.X 1,
      (stageFibreData P (t + 1)).U.d 1 2 rfl u = 0 →
      (∃ c : (stageFibreData P (t + 1)).L.X 0,
        (stageFibreData P (t + 1)).ι.f 1 1 rfl u = (stageFibreData P (t + 1)).L.d 0 1 rfl c) →
      ∃ w : (stageFibreData P (t + 1)).U.X 0, (stageFibreData P (t + 1)).U.d 0 1 rfl w = u)
    (jG : (stageFibreData P (t + 1)).G.X 1) (jU : (stageFibreData P (t + 1)).U.X 1)
    (jL : (stageFibreData P (t + 1)).L.X 0)
    (hjG : (stageFibreData P (t + 1)).G.d 1 2 rfl jG = 0)
    (hjU : (stageFibreData P (t + 1)).U.d 1 2 rfl jU = 0)
    (hj : (stageFibreData P (t + 1)).res.f 1 1 rfl jG - (stageFibreData P (t + 1)).ι.f 1 1 rfl jU =
      (stageFibreData P (t + 1)).L.d 0 1 rfl jL)
    (hjcls : fibCls P (t + 1) jG = fibKummer P t (I t hs) Pt)
    (jay : Fin (Fintype.card (cD1 Q.m0 Q.m1 0)) → ℤ_[2])
    (hjay : ∀ k, (CMState.fibre0 (Q.gs (t + 1) hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (stageSelData P (t + 1)) 1).symm)
        ((jG, jU, jL) : selT (stageFibreData P (t + 1)) 1))
        ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm k) =
      Ideal.Quotient.mk (twoAdicStage (t + 1)) (jay k)) :
    FibreStageInputs Pt 1 Q hs where
  S := S
  honto := honto
  hinj := hinj
  H1 := KumH1 (GKS C.K (P.S (t + 1))) (PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (2 ^ (t + 1))
  cls := fibCls P (t + 1)
  hexact := fibCls_exact P hh (t + 1) hC
  δ := fibKummer P t (I t hs)
  zG := (fibZ Q hs).1
  jG := jG
  zU := (fibZ Q hs).2.1
  jU := jU
  zL := (fibZ Q hs).2.2
  jL := jL
  hzG := (fibZ_components Q hs).1
  hjG := hjG
  hzU := (fibZ_components Q hs).2.1
  hjU := hjU
  hz := (fibZ_components Q hs).2.2
  hj := hj
  hzcls := hzcls_fibre hh I Q hs S.W hcoh
  hjcls := hjcls
  hzpin := rfl
  jay := jay
  hjay := hjay

/-- **The canonical fibre stage has the package's class cycle and the canonical maps**
(PROVED, definitional). -/
theorem fibreStageInputsCanonical_spec (hh : Fam.h x = 1)
    (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I)) {t : ℕ} (hs : t + 1 ∈ Gs)
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} (S : SplitNormStage Pt)
    (hC : FibreCochainComparison P (t + 1)) (hcoh : E2TraceCoherence t (I t hs) S.W)
    (honto hinj jG jU jL hjG hjU hj hjcls jay hjay) :
    let F := fibreStageInputsCanonical hh I Q hs S hC hcoh honto hinj jG jU jL hjG hjU hj hjcls
      jay hjay
    F.zG = (fibZ Q hs).1 ∧ F.S = S := ⟨rfl, rfl⟩

end Stage

end ZInQ.Contrib.OneProof.Ms2Heegner
