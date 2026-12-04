import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.FibreTwist
import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.FibreKummerTwist
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreClass

/-!
# G-E, E4.5 (B): the fibre `t = 0` of the package's class at an address with `h_x ≠ 1`

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-finite-heegner` (tex 2857–2880), tex
3289–3295 and the retained boundary (4.5) in the fibre `t = 0` (tex 3895–3925): `m_i =
a_{r_i} − 2χ_h(r_i)`.

Main's `Ms2Heegner.FibreClass` builds the fibre stage for `h_x = 1`. Here the transfer character
`θ = χ_{h_x}[Ψ_s]` reduces at `t = 0` to `χ = χ_{h_x}` (`actualPt_thetaχ`, no hypothesis on
`h_x`), and:

* `intUnitsTo_mul` (PROVED); **`actualPt_thetaχ`** (PROVED);
* **`fibPt_g0χ`** (PROVED): `fib(g₀(g)) = χ(g) g W'^χ − W'^χ`;
* **`fibCochain1_fibZχ`** (PROVED): the comparison image of `z_G` is the twisted coboundary of
  `W'^χ`;
* `E2TraceCoherenceχ` (definition of a `Prop`, NOT assumed anywhere): the `χ`-weighted trace of
  the stage's actual point is a given point of `Gp`;
* **`hzcls_fibreχ`** (PROVED from the coherence): `cls^χ(z_G) = δ^χ(W)`;
* **`fibreStageInputsχ`** (definition): main's `FibreStageInputs P^χ 1 Q hs` at an address with
  `h_x ≠ 1`, with `H1 := KumH1χ`, `cls := fibClsχ`, `hexact := fibCls_exactχ` (PROVED),
  `δ := ε • δ^χ` and `hzcls` PROVED from the coherence with `ε S.W`. The sign `ε` (`= χ_h(σ_r)`
  for the twisted stage) makes the multiplier the same `L = 1` at every stage.

Kinds: definitions, PROVED, and one isolated `Prop`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Contrib.OneProof.Ms2Heegner
open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction

/-- `intUnitsTo(q) · y = q • y` (PROVED). -/
theorem intUnitsTo_mul {M : Type} [CommRing M] (q : ℤˣ) (y : M) :
    ((intUnitsTo M q : Mˣ) : M) * y = (q : ℤ) • y := by
  rcases Int.units_eq_one_or q with h | h <;> subst h <;> simp [intUnitsTo]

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

/-- **The transfer character reduces to `χ_{h_x}` at `t = 0`** for every `h_x`: every value of
`θ = χ_{h_x}[Ψ_s]` is `χ(g) [δ₀]` with `c0(δ₀) = 1` (PROVED; tex 2726, 2781–2783, 3203–3215,
3912–3916). -/
theorem actualPt_thetaχ (t : ℕ) (g : GKS C.K (P.S (t + 1))) :
    ∃ δ₀, (alphaInfl (Δ := (Acoef (t + 1))ˣ) (P.hS (t + 1)) (P.sh (t + 1)) (P.hs (t + 1))
      (P.hs0 (t + 1)) (P.piU (t + 1)) g : MonoidAlgebra ℤ (Acoef (t + 1))ˣ) =
      ((chiG P (t + 1) g : ℤˣ) : ℤ) • MonoidAlgebra.of ℤ (Acoef (t + 1))ˣ δ₀ ∧
      c0 (t + 1) ((MonoidHom.id (Acoef (t + 1))ˣ) δ₀ : Acoef (t + 1)) = 1 := by
  refine ⟨P.piU (t + 1) (inflMap C.K (P.hS (t + 1)) g), ?_, piU_reduces P (t + 1) _⟩
  change ((intUnitsTo (MonoidAlgebra ℤ (Acoef (t + 1))ˣ) (quadChar (P.sh (t + 1)) (P.hs (t + 1))
    (P.hs0 (t + 1)) (inflMap C.K (P.hS (t + 1)) g)) *
    univChar (Acoef (t + 1))ˣ (P.piU (t + 1) (inflMap C.K (P.hS (t + 1)) g)) :
      (MonoidAlgebra ℤ (Acoef (t + 1))ˣ)ˣ) : MonoidAlgebra ℤ (Acoef (t + 1))ˣ) = _
  rw [Units.val_mul, intUnitsTo_mul]
  rfl

/-- **The fibre `t = 0` of the global class `g₀` of the stage is the `χ`-twisted Kummer cocycle
of the weighted division point** (PROVED; tex 3203–3215, 3289–3295, 3912–3916):
`fib(g₀(g)) = χ(g) g W'^χ − W'^χ`. -/
theorem fibPt_g0χ (t : ℕ) (I : E2ChainInputsS P t) (g : GKS C.K (P.S (t + 1))) :
    fibPt P (t + 1) (gval (I.g 0) (fun _ => g)) =
      ((chiG P (t + 1) g : ℤˣ) : ℤ) •
          (g • actualFibWχ (MonoidHom.id (Acoef (t + 1))ˣ) (chiG P (t + 1)) (I.actualPt 0)) -
        actualFibWχ (MonoidHom.id (Acoef (t + 1))ˣ) (chiG P (t + 1)) (I.actualPt 0) := by
  have h := actual_fibT_gxχ (h01 := P.hS (t + 1)) (MonoidHom.id _) (chiG P (t + 1))
    (StageRing (t + 1)) (I.actualPt 0) (actualPt_thetaχ P t) (fun _ => g)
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

/-- **The comparison image of `z_G` is the twisted coboundary of `W'^χ`** (PROVED; tex
3203–3215, 3289–3295, 3912–3916). -/
theorem fibCochain1_fibZχ (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I)) {t : ℕ} (hs : t + 1 ∈ Gs) :
    fibCochain1 P (t + 1) (fibZ Q hs).1 =
      cobHomχ (GKS C.K (P.S (t + 1))) (PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (chiG P (t + 1))
        (actualFibWχ (MonoidHom.id (Acoef (t + 1))ˣ) (chiG P (t + 1)) ((I t hs).actualPt 0)) := by
  let _ := (fib0 (t + 1)).toAlgebra
  have hz := fibZ_fst Q hs
  rw [hz]
  funext g
  erw [fibCochain1_tmul]
  rw [map_one, val_one_nsmul, cobHomχ_apply]
  have hg : (e2ProviderOnS P I (t + 1) hs).gx 0 = (I t hs).g 0 := by
    change (if 0 ≤ P.ps.length then (I t hs).g 0 else 0) = _
    simp only [Nat.zero_le, ↓reduceIte]
  rw [hg]
  exact fibPt_g0χ P t (I t hs) g

/-- **Isolated (`χ`-weighted coherence of the stage's actual point)**: the `χ`-weighted trace
of the fibre of the stage's actual point is the image of a point `Wpt` of `Gp` (for the twisted
stage at `(h, r)`: `ε` times its weighted point, the same anchored datum). Kind: definition of a
`Prop` (NOT assumed anywhere). -/
def E2TraceCoherenceχ (t : ℕ) (I : E2ChainInputsS P t) {Gp : Type} [AddCommGroup Gp]
    (incl : Gp →+ PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K)) (Wpt : Gp) : Prop :=
  actualTraceχ (MonoidHom.id (Acoef (t + 1))ˣ) (chiG P (t + 1)) (I.actualPt 0) = incl Wpt

/-- **`hzcls` at an address with `h_x ≠ 1`** (PROVED from the coherence; tex 2867–2868,
3289–3295): the twisted class of the global component of the fibre image of the package's
class is the twisted Kummer class of the point. -/
theorem hzcls_fibreχ (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I)) {t : ℕ} (hs : t + 1 ∈ Gs)
    {Gp : Type} [AddCommGroup Gp]
    (incl : Gp →+ PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hdiv : ∀ X : Gp, ∃ Y : PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K),
      ((2 ^ (t + 1) : ℕ) : ℤ) • Y = incl X)
    (Wpt : Gp) (hcoh : E2TraceCoherenceχ t (I t hs) incl Wpt) :
    fibClsχ P (t + 1) (fibZ Q hs).1 = kummerMapχ incl hdiv Wpt := by
  change QuotientAddGroup.mk' _ (fibCochain1 P (t + 1) (fibZ Q hs).1) = _
  rw [fibCochain1_fibZχ I Q hs]
  symm
  exact kummerMapχ_eq _ _ Wpt _ ((actualFibWχ_nsmul _ _ _).trans hcoh)

/-- **One retained stage of (4.5) on the fibre `t = 0` at an address with `h_x ≠ 1`**
(definition; PROVED fields except the inputs): main's `FibreStageInputs` with the twisted
`H¹`, class map and Kummer map, `hexact` PROVED (`fibCls_exactχ`) and `hzcls` PROVED from the
coherence `E2TraceCoherenceχ … (ε • S.W)`. The multiplier is `L = 1`; the stage's sign `ε`
sits in `δ = ε • δ^χ`. -/
def fibreStageInputsχ (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I)) {t : ℕ} (hs : t + 1 ∈ Gs)
    {Gp : Type} [AddCommGroup Gp]
    (incl : Gp →+ PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hdiv : ∀ X : Gp, ∃ Y : PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K),
      ((2 ^ (t + 1) : ℕ) : ℤ) • Y = incl X)
    {Pt : Gp} (S : SplitNormStage Pt) (ε : ℤˣ)
    (hC : FibreCochainComparison P (t + 1))
    (hcoh : E2TraceCoherenceχ t (I t hs) incl (((ε : ℤˣ) : ℤ) • S.W))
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
    (hjcls : fibClsχ P (t + 1) jG = (((ε : ℤˣ) : ℤ) • kummerMapχ incl hdiv) Pt)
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
  H1 := KumH1χ (GKS C.K (P.S (t + 1))) (PtS C.K (P.S (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (chiG P (t + 1)) (2 ^ (t + 1))
  cls := fibClsχ P (t + 1)
  hexact := fibCls_exactχ P (t + 1) hC
  δ := ((ε : ℤˣ) : ℤ) • kummerMapχ incl hdiv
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
  hzcls := by
    rw [hzcls_fibreχ I Q hs incl hdiv _ hcoh, one_smul, map_zsmul]
    rfl
  hjcls := hjcls
  hzpin := rfl
  jay := jay
  hjay := hjay

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.GE
