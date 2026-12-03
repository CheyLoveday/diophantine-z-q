import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.TwistDown
import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.NoCM
import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.Transvections
import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.Witness
import ZInQKernel.Contrib.OneProof.OddStagedLeaf.Setup
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinUnconditional
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_StageKummer_Wiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_GenusOdd34

/-!
# The witness and detector data of the odd leaf, before the stages are installed

`ZInQ.Manuscript.RC.StageKummer.SetupNC I L` (tex 2460–2493, 8246–8405) reads the data `W` of its genus instance `I`
through `W.prepared`, `W.hstar` and the stage link `StagesFrom W q`, and the instance through
`I.f`, `I.Lat`, `I.κ`, `I.selG`. `PreSetup` is the same record without the stage link, indexed by
exactly those values; `PreSetup.toSetup` adds the link.

`nonempty_preSetupNB` is the construction of `OddStagedLeaf.nonempty_stagedSetup` over the
narrowed inputs: the witness discriminant from the row `BFHSimpleZeroW2Plus` (`simpleZero_Ecurve`),
the exact witness and its nontorsion from `PrintsNB` (`exists_exactWitnessOn_EcurveNB`,
`genusPoint_index_ne_topNB`), the Artin factorization from the narrowed modularity
(`artinFactorization_of_newform'NB`), and the detector from Appendix E's 2-adic open image at
`E_{ℓD}` (`serreOpenImage2_twist`, `transvections_twist`, `detector_at_exactWitness_sqrtA`), with no CM at the twist from
its `j`-invariant (`qtwist_ecurve_hasNoCM'`). The exclusion set of the
stage sequence contains any given finite set.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.ThetaE

open scoped WeierstrassCurve
open WeierstrassCurve TauCeti IntermediateField
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.Nonvanishing
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Manuscript.RC.OddStagedLeaf

attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic

/-- **The witness and detector data without the stage link**, indexed by the values of the data
and of the genus instance that `ZInQ.Manuscript.RC.StageKummer.SetupNC` reads. -/
structure PreSetup (ℓ : ℕ) (prep : ℤ → Prop) (hstar : ℤ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 (CST.newformLevel (Ecurve ℓ)) :
      Subgroup (GL (Fin 2) ℝ)) 2) (Lat : PeriodPair) (κ : ℂ)
    (selG : (h : ℤ) → Option (HeegnerDatum (Ecurve ℓ) f Lat κ (h * hstar) 1 hstar))
    (L : ℕ) where
  [eE : (Ecurve ℓ).IsElliptic]
  Dw : ℤ
  hDw : prep Dw
  dat : HeegnerDatum (Ecurve ℓ) f Lat κ (Dw * hstar) 1 hstar
  hdat : selG Dw = some dat
  w : ExactWitnessOn (Ecurve ℓ) rfl rfl dat L
  [eA : (qtwist (Ecurve ℓ) Dw).IsElliptic]
  Q : GeomPoint (qtwist (Ecurve ℓ) Dw)
  hQw : Q = WitnessSpec.rationalGeomPoint (qtwist (Ecurve ℓ) Dw) w.rational
  hQ : ∀ g : GalQ, Affine.Point.map (W' := qtwist (Ecurve ℓ) Dw) g.toAlgHom Q = Q
  d : DivisionTower (qtwist (Ecurve ℓ) Dw) Q
  F₀ : IntermediateField ℚ Qbar
  σ : GalQ
  hσ : tateRep (Ecurve ℓ) 2 (σ * σ) = 1
  a : ℕ
  b : TateMod (qtwist (Ecurve ℓ) Dw) 2 →ₗ[ℤ_[2]] ℤ_[2]
  hb : ∀ t, b (tateRep (qtwist (Ecurve ℓ) Dw) 2 σ t) = b t
  hvalue : b (d.cocycle hQ (σ * σ)) = 2 ^ (a + 1)
  B : Finset ℕ
  q : StageSequence (ActualAt (qtwist (Ecurve ℓ) Dw) (Ecurve ℓ) Q F₀ σ Dw hstar) (a + 1) B

/-- **A setup from a pre-setup and the stage link.** -/
def PreSetup.toSetup {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W) {L : ℕ}
    (s : PreSetup ℓ W.prepared W.hstar I.f I.Lat I.κ I.selG L) (hst : StagesFrom W s.q) :
    ZInQ.Manuscript.RC.StageKummer.SetupNC I L where
  eE := s.eE
  Dw := s.Dw
  hDw := s.hDw
  dat := s.dat
  hdat := s.hdat
  w := s.w
  eA := s.eA
  Q := s.Q
  hQw := s.hQw
  hQ := s.hQ
  d := s.d
  F₀ := s.F₀
  σ := s.σ
  hσ := s.hσ
  a := s.a
  b := s.b
  hb := s.hb
  hvalue := s.hvalue
  B := s.B
  q := s.q
  hstages := hst

theorem PreSetup.toSetup_B {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W) {L : ℕ}
    (s : PreSetup ℓ W.prepared W.hstar I.f I.Lat I.κ I.selG L) (hst : StagesFrom W s.q) :
    (s.toSetup I hst).B = s.B := rfl

/-- **The pre-setup exists** (PROVED from the narrowed leaves, the row `BFHSimpleZeroW2Plus` and
Appendix E's 2-adic open image), for genus data `I : GenusOddInstanceNC V` whose prepared filter is
`preparedSeparated Sunit V.S` with `S₀(ℓ) ⊆ Sunit ⊆ V.S`, at the multiplier `L₀ · 4B` of two good
primes; the exclusion set of the stage sequence contains `Bx`. -/
theorem nonempty_preSetupNB (Lv : ZInQ.Manuscript.RC.GenusData.GenusLeavesNB)
    (hrow : PrintsAnalytic.BFHSimpleZeroW2Plus)
    (hSerre : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    {V : WData ℓ} (I : GenusOddInstanceNC V) {Sunit : Finset ℕ}
    (hprepV : V.prepared = preparedSeparated Sunit V.S) (hSp : ∀ p ∈ V.S, p.Prime)
    (hunit : Sunit ⊆ V.S) (hbase : S0 ℓ ⊆ Sunit)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀)
    (Bx : Finset ℕ) :
    Nonempty {s : PreSetup ℓ V.prepared V.hstar I.f I.Lat I.κ I.selG
      (multiplierOf ℓ p q L₀) // Bx ⊆ s.B} := by
  have hℓ : 0 < ℓ := hadm.1
  have hℓodd : Odd ℓ := Nat.odd_iff.mpr (by have := hadm.2.2; omega)
  have eE : (Ecurve ℓ).IsElliptic := curve_nat_isElliptic hℓ
  have hw := rootNumberNode_proofNB Lv.P ℓ hadm hSel
  have h2 : 2 ∈ Sunit := hbase (by simp [S0])
  -- 1. the witness discriminant
  obtain ⟨Dw, hfund, hDwpos, hsplit, hAR⟩ :=
    simpleZero_Ecurve hrow Lv hadm hw V.S hSp (hbase.trans hunit)
  have hDw : V.prepared Dw := by
    rw [hprepV]
    exact preparedSeparated_of_splitsIn hSp hunit h2 hDwpos hfund hsplit
  have hPrep : Prepared (Ecurve ℓ) V.hstar Dw := I.hprep Dw hDw
  -- 2. the selected datum
  have hsome := I.hselG Dw hPrep hAR
  set dat := (I.selG Dw).get hsome with hdat_def
  have hdat : I.selG Dw = some dat := (Option.some_get hsome).symm
  -- 3. the exact witness
  have hDw8 : Dw % 8 = 1 := (hsplit 2 (hunit h2)).two
  have hh4 : V.hstar % 4 = 1 := I.hgp.2.1
  have hodd : Odd (Dw * V.hstar) :=
    (Int.odd_iff.mpr (by omega)).mul (Int.odd_iff.mpr (by omega))
  obtain ⟨w, hwnt⟩ := exists_exactWitnessOn_EcurveNB Lv.P hℓodd hDwpos hodd I.hgp dat hpq hp hq L₀
  -- 4. nontorsion of the witness point
  have hArtin : ArtinFactorization :=
    artinFactorization_of_newform'NB ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
      Lv.modularNewform
  have hgnt :=
    (genusPoint_index_ne_topNB Lv.P hArtin I.hf I.hLat I.hNC I.hκ I.hgp hPrep hAR dat).1
  have hnt : ¬ IsOfFinAddOrder w.rational := hwnt hL₀.ne' hgnt
  -- 5. the detector over `ℚ(√D_w, √h_*)`
  have hD0 : ((Dw : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hDwpos.ne'
  have eA : (qtwist (Ecurve ℓ) Dw).IsElliptic := qtwist_isElliptic eE hD0
  have hS2 : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (qtwist (Ecurve ℓ) Dw) :=
    serreOpenImage2_twist hSerre hadm hDwpos hfund fun r hr => hsplit r (hunit (hbase hr))
  have hA2 := qtwist_ecurve_hasNoCM' Lv.cmJ hℓ hDwpos.ne'
  have hT2 := transvections_twist
    (serreSL2At_of_openImage2' fun ℓ' hadm' =>
      have : NeZero ℓ' := ⟨hadm'.1.ne'⟩
      hSerre ℓ' hadm')
    hadm hDwpos hfund (fun r hr => hsplit r (hunit (hbase hr))) hA2
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((Dw : ℤ) : Qbar) (by norm_num : 0 < 2)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((V.hstar : ℤ) : Qbar) (by norm_num : 0 < 2)
  obtain ⟨a, σ, b, hσ, hb, hvalue, hseq⟩ :=
    detector_at_exactWitness_sqrtA hℓ hDwpos I.hgp.1 w hnt hS2 hT2 hA2 hx hy
  -- 6. an actual detecting sequence excluding the support and `Bx`
  obtain ⟨qs⟩ := hseq (V.S ∪ Bx)
  exact ⟨⟨{ eE := eE
            Dw := Dw
            hDw := hDw
            dat := dat
            hdat := hdat
            w := w
            eA := eA
            Q := WitnessSpec.rationalGeomPoint (qtwist (Ecurve ℓ) Dw) w.rational
            hQw := rfl
            hQ := WitnessSpec.rationalGeomPoint_fixed _ w.rational
            d := divisionTower _
            F₀ := adjoin ℚ ({x, y} : Set Qbar)
            σ := σ
            hσ := hσ
            a := a
            b := b
            hb := hb
            hvalue := hvalue
            B := stageExclusions ℓ Dw V.hstar (V.S ∪ Bx)
            q := qs },
    fun r hr => by
      change r ∈ stageExclusions ℓ Dw V.hstar (V.S ∪ Bx)
      unfold stageExclusions
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr hr)))⟩⟩

end ZInQ.Manuscript.RC.ThetaE
