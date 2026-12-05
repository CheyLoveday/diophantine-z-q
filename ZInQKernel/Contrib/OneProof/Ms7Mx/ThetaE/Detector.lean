import ZInQKernel.Contrib.OneProof.OddStagedLeaf.Detector
import ZInQKernel.Contrib.OneProof.K16Kato134IVV

/-!
# The detector at the exact witness from the 2-adic open image at the twisted curve

The detector construction of the odd leaf (`Stages.DivisionTower.exists_fixed_detector`,
`Stages.exists_detector_stages`, `OddStagedLeaf.detector_at_exactWitness_sqrt`; tex 2468–2493,
8295–8405) reads Serre's theorem only at the curve `A = E_ℓ^{(D_w)}`, and only through two
consequences: a scalar `1 + 2^n` in the image of the 2-adic Tate representation, and the
elementary automorphisms `1 + 2^n E_{ij}` (in the basis `tateBasis A`). This file restates the
construction with these two inputs as hypotheses: the scalar from Appendix E's 2-adic open-image
statement `K16Kato134IVV.SerreOpenImage2 A` (`scalar_of_openImage2`), the elementary
automorphisms as a hypothesis `hT` (supplied by the `SL₂` open image, `Transvections.lean`).

* `isUnit_one_add_two_pow`, `scalar_of_openImage2`;
* `nonzero_translationsA`, `full_translationsA`, `exists_fixed_detectorA`,
  `exists_detector_stagesA`, `detector_at_exactWitness'A`, `detector_at_exactWitness_sqrtA`: the
  proofs of the original statements, with these inputs in place of the printed theorem.

Provenance (c).
-/

noncomputable section

open scoped WeierstrassCurve
open Polynomial IntermediateField
open TauCeti WeierstrassCurve ZInQ.Manuscript ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3RC53.OpenImage
  ZInQ.Contrib.CloudB3RC53.GenusOdd ZInQ.Manuscript.RC.OddStagedLeaf

namespace ZInQ.Manuscript.RC.ThetaE

/-! ## The 2-adic open image at one curve -/

theorem isUnit_one_add_two_pow {n : ℕ} (hn : 1 ≤ n) : IsUnit (1 + (2 : ℤ_[2]) ^ n) := by
  rw [PadicInt.isUnit_iff]
  have h2 : ‖(2 : ℤ_[2]) ^ n‖ < 1 := by
    rw [norm_pow]
    have : ‖(2 : ℤ_[2])‖ < 1 :=
      (PadicInt.norm_lt_one_iff_dvd (p := 2) (2 : ℤ_[2])).mpr (by exact_mod_cast dvd_refl _)
    exact pow_lt_one₀ (norm_nonneg _) this (by omega)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h2.ne')]
  rw [norm_one]
  exact max_eq_left h2.le

/-- **A scalar `1 + 2^n` in the image**, from Appendix E's 2-adic open image at `A`. Its last step
reads Appendix E's Tate module and representation as the printed interface's (they agree
definitionally); no main lemma converts Appendix E's statement into an element outside `SL₂`. -/
theorem scalar_of_openImage2 {A : WeierstrassCurve ℚ} [A.IsElliptic]
    (hO : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 A) (hA : HasNoCM A) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ g : GalQ, ∀ x : TateMod A 2,
      tateRep A 2 g x = (1 + (2 : ℤ_[2]) ^ n) • x := by
  obtain ⟨m, hm⟩ := hO hA
  have hu := isUnit_one_add_two_pow (n := m + 2) (by omega)
  obtain ⟨σ, hσ⟩ := hm (LinearEquiv.smulOfUnit hu.unit) fun x =>
    ⟨(2 : ℤ_[2]) ^ 2 • x, by rw [smul_smul, ← pow_add]; simp [add_smul]⟩
  exact ⟨m + 2, by omega, σ, fun x => DFunLike.congr_fun hσ x⟩

/-! ## The detector construction -/

variable {A : WeierstrassCurve ℚ} {Q : GeomPoint A}

/-- As `Stages.DivisionTower.nonzero_translations`, from `SerreOpenImage2 A`. -/
theorem nonzero_translationsA [A.IsElliptic] (d : DivisionTower A Q) (hQ)
    (P : (A⁄ℚ).toAffine.Point)
    (hP : Affine.Point.baseChange (W' := A) ℚ Qbar P = Q) (hnt : ¬ IsOfFinAddOrder P)
    (hO : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 A) (hA : HasNoCM A) :
    ∃ h : GalQ, additiveRep A h = 1 ∧ d.cocycle hQ h ≠ 0 := by
  by_contra! hzero
  obtain ⟨k, hk, z, hz⟩ := scalar_of_openImage2 hO hA
  let P' := (2 ^ k : ℕ) • P
  have hpos : 0 < (P').canonicalHeight := by
    change 0 < ((2 ^ k : ℕ) • P).canonicalHeight
    rw [Affine.Point.canonicalHeight_nsmul]
    have := (Height.canonicalHeight_pos_iff (A⁄ℚ) P).mpr hnt
    positivity
  have hfin : twoDivIndex ⊤ P' ≠ ⊤ :=
    twoDivIndex_ne_top (fun n x => Affine.Point.canonicalHeight_nsmul n x)
      (fun B => Northcott.finite_le (h := Affine.Point.canonicalHeight) B) hpos
  apply hfin
  apply top_le_iff.mp
  apply ENat.forall_natCast_le_iff_le.mp
  intro n _
  obtain ⟨R, hR, hfix⟩ := d.fixed_divisions_of_zero_translations hQ hzero hz n
  obtain ⟨R₀, hR₀⟩ := fixedPoint_descends R hfix
  let f := Affine.Point.baseChange (W' := A) ℚ Qbar
  have he : (2 ^ n : ℕ) • R₀ = P' := by
    apply Affine.Point.map_injective (Algebra.ofId ℚ Qbar)
    change f ((2 ^ n : ℕ) • R₀) = f ((2 ^ k : ℕ) • P)
    rw [map_nsmul, map_nsmul, hR₀, hP, hR]
  exact (le_twoDivIndex_iff (AddSubgroup.mem_top P') n).mpr
    ⟨R₀, AddSubgroup.mem_top _, by rw [he, sub_self]; simp⟩

/-- As `Stages.DivisionTower.full_translations`, from the elementary automorphisms `hT`. -/
theorem full_translationsA [A.IsElliptic] (d : DivisionTower A Q) (hQ)
    (hT : ∃ n : ℕ, ∀ (i j : Fin 2) (hij : i ≠ j), ∃ g : GalQ,
      tateRep A 2 g = ↑(elementary (tateBasis A) i j hij ((2 : ℤ_[2]) ^ n)))
    {h : GalQ} (hh : additiveRep A h = 1) (hnz : d.cocycle hQ h ≠ 0) :
    ∃ a : ℕ, ∀ x : TateMod A 2, ∃ g : GalQ, additiveRep A g = 1 ∧
      d.cocycle hQ g = (2 ^ a : ℕ) • x := by
  obtain ⟨n, hT⟩ := hT
  let B := tateBasis A
  let H := d.translationModule hQ
  have hstable : ∀ i j : Fin 2, i ≠ j → ∀ x ∈ H,
      x + (2 : ℤ_[2]) ^ n • (B.coord j x • B i) ∈ H := by
    intro i j hij x hx
    change ∃ t : (additiveRep A).ker, d.cocycle hQ t = _ at hx ⊢
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨g, hg⟩ := hT i j hij
    refine ⟨⟨g * t.val * g⁻¹,
      (inferInstance : (additiveRep A).ker.Normal).conj_mem _ t.property g⟩, ?_⟩
    rw [d.conjugate_translation hQ _ _ (MonoidHom.mem_ker.mp t.property)]
    change tateRep A 2 g _ = _
    rw [hg]
    exact elementary_apply ..
  obtain ⟨a, ha⟩ := full_lattice_of_unipotents B H hstable
    (v := d.cocycle hQ h) ⟨⟨h, MonoidHom.mem_ker.mpr hh⟩, rfl⟩ hnz
  refine ⟨a, fun x => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : (additiveRep A).ker, d.cocycle hQ g = (2 : ℤ_[2]) ^ a • x := ha x
  exact ⟨g, MonoidHom.mem_ker.mp g.property, by
    have hcast : (2 : ℤ_[2]) ^ a = ((2 ^ a : ℕ) : ℤ_[2]) := by norm_num
    rw [hg, hcast, Nat.cast_smul_eq_nsmul]⟩

/-- As `Stages.DivisionTower.exists_fixed_detector`, from `SerreOpenImage2 A` and `hT`. -/
theorem exists_fixed_detectorA [A.IsElliptic] (d : DivisionTower A Q) (hQ)
    (P : (A⁄ℚ).toAffine.Point) (hP : Affine.Point.baseChange (W' := A) ℚ Qbar P = Q)
    (hnt : ¬ IsOfFinAddOrder P) (hO : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 A)
    (hT : ∃ n : ℕ, ∀ (i j : Fin 2) (hij : i ≠ j), ∃ g : GalQ,
      tateRep A 2 g = ↑(elementary (tateBasis A) i j hij ((2 : ℤ_[2]) ^ n)))
    (hA : HasNoCM A)
    (F₀ : IntermediateField ℚ Qbar) [IsGalois ℚ F₀] [FiniteDimensional ℚ F₀]
    {τ : GalQ} (hτ : τ * τ = 1) (hneg : tateRep A 2 τ ≠ -1) :
    ∃ (a : ℕ) (h : GalQ) (b : TateMod A 2 →ₗ[ℤ_[2]] ℤ_[2]),
      h ∈ F₀.fixingSubgroup ∧
      additiveRep A (h * τ) = additiveRep A τ ∧
      (∀ x, b (tateRep A 2 τ x) = b x) ∧
      Function.Surjective b ∧
      b (d.cocycle hQ ((h * τ) * (h * τ))) = 2 ^ (a + 1) := by
  have hC : ∀ x, tateRep A 2 τ (tateRep A 2 τ x) = x := by
    intro x
    change (tateRep A 2 τ * tateRep A 2 τ) x = x
    rw [← map_mul, hτ, map_one]; rfl
  obtain ⟨b, t, hb, ht⟩ := primitive_row_of_involution (tateBasis A) _ hC hneg
  obtain ⟨h, hh, hne⟩ := nonzero_translationsA d hQ P hP hnt hO hA
  obtain ⟨a₀, ha₀⟩ := full_translationsA d hQ hT hh hne
  obtain ⟨a, ha⟩ := d.full_translations_auxiliary hQ F₀ a₀ ha₀
  obtain ⟨g, hgF, hg, hv⟩ := ha t
  obtain ⟨hρ, hval⟩ := d.detectingElement hQ hg hτ b.toAddMonoidHom hb t ht a hv
  refine ⟨a, g, b, hgF, hρ, hb, ?_, hval⟩
  intro v
  exact ⟨v • t, by rw [map_smul, ht, smul_eq_mul, mul_one]⟩

/-- As `Stages.exists_detector_stages`, from `SerreOpenImage2` at the twisted curve. -/
theorem exists_detector_stagesA {ℓ : ℕ} (hℓ : 0 < ℓ) {Dw hstar : ℤ}
    (hDw : 0 < Dw) (hstar₀ : hstar < 0)
    [eE : (Ecurve ℓ).IsElliptic] [eA : (qtwist (Ecurve ℓ) Dw).IsElliptic]
    (P : ((qtwist (Ecurve ℓ) Dw)⁄ℚ).toAffine.Point)
    (hnt : ¬ IsOfFinAddOrder P)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (qtwist (Ecurve ℓ) Dw))
    (hT : ∃ n : ℕ, ∀ (i j : Fin 2) (hij : i ≠ j), ∃ g : GalQ,
      tateRep (qtwist (Ecurve ℓ) Dw) 2 g =
        ↑(elementary (tateBasis (qtwist (Ecurve ℓ) Dw)) i j hij ((2 : ℤ_[2]) ^ n)))
    (hA : HasNoCM (qtwist (Ecurve ℓ) Dw))
    (F₀ : IntermediateField ℚ Qbar) [IsGalois ℚ F₀] [FiniteDimensional ℚ F₀]
    {x y : Qbar} (hxmem : x ∈ F₀) (hymem : y ∈ F₀)
    (hx : x ^ 2 = (Dw : Qbar)) (hy : y ^ 2 = (hstar : Qbar)) :
    let A := qtwist (Ecurve ℓ) Dw
    let Q := Affine.Point.baseChange (W' := A) ℚ Qbar P
    let d := divisionTower (A := A) Q
    let hQ : ∀ g : GalQ, Affine.Point.map (W' := A) g.toAlgHom Q = Q :=
      fun g => Affine.Point.map_baseChange (W' := A) g.toAlgHom P
    ∃ (a : ℕ) (σ : GalQ) (b : TateMod A 2 →ₗ[ℤ_[2]] ℤ_[2]),
      tateRep (Ecurve ℓ) 2 σ = tateRep (Ecurve ℓ) 2 complexConj ∧
      (∀ t, b (tateRep A 2 σ t) = b t) ∧ Function.Surjective b ∧
      b (d.cocycle hQ (σ * σ)) = 2 ^ (a + 1) ∧
      ∀ B : Finset ℕ, Nonempty (StageSequence (ActualAt A (Ecurve ℓ) Q F₀ σ Dw hstar) (a + 1)
        (stageExclusions ℓ Dw hstar B)) := by
  intro A Q d hQ
  obtain ⟨a, h, b, hh, hρ, hb, hbonto, hc⟩ :=
    exists_fixed_detectorA d hQ P rfl hnt hS hT hA F₀ complexConj_sq (complexConj_tate_ne_neg A)
  let σ := h * complexConj
  have hρA : tateRep A 2 σ = tateRep A 2 complexConj :=
    LinearMap.ext fun t => DFunLike.congr_fun hρ t
  obtain ⟨hsx, hsy⟩ := detector_sqrt_signs F₀ hh hDw hstar₀ hxmem hymem hx hy
  have hx₀ : x ≠ 0 := by
    intro hz
    have hc : (Dw : Qbar) = 0 := by simpa [hz] using hx.symm
    exact hDw.ne' (by exact_mod_cast hc)
  have hρE : tateRep (Ecurve ℓ) 2 σ = tateRep (Ecurve ℓ) 2 complexConj :=
    geomTwist_tate_action_eq (Ecurve ℓ) rfl rfl Dw x hx₀ (by simpa using hx) σ complexConj
      hsx (complexConj_pos_sqrt hDw hx) hρA
  have hdet : (tateMatrix (Ecurve ℓ) σ).det = -1 := by
    rw [det_tateMatrix, hρE, ← det_tateMatrix, det_complexConj]
  refine ⟨a, σ, b, hρE, fun t => ?_, hbonto, hc, ?_⟩
  · rw [hρA]
    exact hb t
  · intro B
    exact ⟨actualStageSequence A (Ecurve ℓ) Q F₀ σ hdet Dw hstar (a + 1)
      (stageExclusions ℓ Dw hstar B) hxmem hymem hx hy hsx hsy
      (fun p hp hn => stageExclusions_good hℓ.ne' hDw.ne' hstar₀.ne B hp hn)⟩

/-- As `OddStagedLeaf.detector_at_exactWitness'`, from `SerreOpenImage2` at the twisted curve. -/
theorem detector_at_exactWitness'A {ℓ : ℕ} (hℓ : 0 < ℓ) {Dw hstar : ℤ}
    (hDw : 0 < Dw) (hstar₀ : hstar < 0)
    [(Ecurve ℓ).IsElliptic] [(qtwist (Ecurve ℓ) Dw).IsElliptic]
    {f : CuspForm (CongruenceSubgroup.Gamma0 (CST.newformLevel (Ecurve ℓ)) :
      Subgroup (GL (Fin 2) ℝ)) 2} {Lat : PeriodPair} {κ : ℂ}
    {dat : GenusOdd.HeegnerDatum (Ecurve ℓ) f Lat κ (Dw * hstar) 1 hstar} {L : ℕ}
    (w : ExactWitnessOn (Ecurve ℓ) rfl rfl dat L) (hnt : ¬ IsOfFinAddOrder w.rational)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (qtwist (Ecurve ℓ) Dw))
    (hT : ∃ n : ℕ, ∀ (i j : Fin 2) (hij : i ≠ j), ∃ g : GalQ,
      tateRep (qtwist (Ecurve ℓ) Dw) 2 g =
        ↑(elementary (tateBasis (qtwist (Ecurve ℓ) Dw)) i j hij ((2 : ℤ_[2]) ^ n)))
    (hA : HasNoCM (qtwist (Ecurve ℓ) Dw))
    (F₀ : IntermediateField ℚ Qbar) [IsGalois ℚ F₀] [FiniteDimensional ℚ F₀]
    {x y : Qbar} (hxmem : x ∈ F₀) (hymem : y ∈ F₀)
    (hx : x ^ 2 = (Dw : Qbar)) (hy : y ^ 2 = (hstar : Qbar)) :
    let A := qtwist (Ecurve ℓ) Dw
    let Q := WitnessSpec.rationalGeomPoint A w.rational
    let d := divisionTower (A := A) Q
    let hQ : ∀ g : GalQ, Affine.Point.map (W' := A) g.toAlgHom Q = Q :=
      WitnessSpec.rationalGeomPoint_fixed A w.rational
    ∃ (a : ℕ) (σ : GalQ) (b : TateMod A 2 →ₗ[ℤ_[2]] ℤ_[2]),
      tateRep (Ecurve ℓ) 2 (σ * σ) = 1 ∧
      (∀ t, b (tateRep A 2 σ t) = b t) ∧
      b (d.cocycle hQ (σ * σ)) = 2 ^ (a + 1) ∧
      ∀ B : Finset ℕ, Nonempty (StageSequence (ActualAt A (Ecurve ℓ) Q F₀ σ Dw hstar) (a + 1)
        (stageExclusions ℓ Dw hstar B)) := by
  intro A Q d hQ
  have hnt' : ¬ IsOfFinAddOrder (Affine.Point.equivBaseChangeSelf A.toAffine w.rational) :=
    fun h => hnt (by
      simpa using
        (Affine.Point.equivBaseChangeSelf A.toAffine).symm.toAddMonoidHom.isOfFinAddOrder h)
  obtain ⟨a, σ, b, hρ, hb, -, hc, hseq⟩ :=
    exists_detector_stagesA hℓ hDw hstar₀ _ hnt' hS hT hA F₀ hxmem hymem hx hy
  exact ⟨a, σ, b, sq_trivial_of_tateRep_eq_conj _ hρ, hb, hc, hseq⟩

/-- As `OddStagedLeaf.detector_at_exactWitness_sqrt`, from `SerreOpenImage2` at the twisted
curve. -/
theorem detector_at_exactWitness_sqrtA {ℓ : ℕ} (hℓ : 0 < ℓ) {Dw hstar : ℤ}
    (hDw : 0 < Dw) (hstar₀ : hstar < 0)
    [(Ecurve ℓ).IsElliptic] [(qtwist (Ecurve ℓ) Dw).IsElliptic]
    {f : CuspForm (CongruenceSubgroup.Gamma0 (CST.newformLevel (Ecurve ℓ)) :
      Subgroup (GL (Fin 2) ℝ)) 2} {Lat : PeriodPair} {κ : ℂ}
    {dat : GenusOdd.HeegnerDatum (Ecurve ℓ) f Lat κ (Dw * hstar) 1 hstar} {L : ℕ}
    (w : ExactWitnessOn (Ecurve ℓ) rfl rfl dat L) (hnt : ¬ IsOfFinAddOrder w.rational)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (qtwist (Ecurve ℓ) Dw))
    (hT : ∃ n : ℕ, ∀ (i j : Fin 2) (hij : i ≠ j), ∃ g : GalQ,
      tateRep (qtwist (Ecurve ℓ) Dw) 2 g =
        ↑(elementary (tateBasis (qtwist (Ecurve ℓ) Dw)) i j hij ((2 : ℤ_[2]) ^ n)))
    (hA : HasNoCM (qtwist (Ecurve ℓ) Dw))
    {x y : Qbar} (hx : x ^ 2 = (Dw : Qbar)) (hy : y ^ 2 = (hstar : Qbar)) :
    let A := qtwist (Ecurve ℓ) Dw
    let Q := WitnessSpec.rationalGeomPoint A w.rational
    let d := divisionTower (A := A) Q
    let hQ : ∀ g : GalQ, Affine.Point.map (W' := A) g.toAlgHom Q = Q :=
      WitnessSpec.rationalGeomPoint_fixed A w.rational
    ∃ (a : ℕ) (σ : GalQ) (b : TateMod A 2 →ₗ[ℤ_[2]] ℤ_[2]),
      tateRep (Ecurve ℓ) 2 (σ * σ) = 1 ∧
      (∀ t, b (tateRep A 2 σ t) = b t) ∧
      b (d.cocycle hQ (σ * σ)) = 2 ^ (a + 1) ∧
      ∀ B : Finset ℕ, Nonempty (StageSequence
        (ActualAt A (Ecurve ℓ) Q (adjoin ℚ ({x, y} : Set Qbar)) σ Dw hstar) (a + 1)
        (stageExclusions ℓ Dw hstar B)) := by
  have := isGalois_adjoin_sqrt hx hy
  have := finiteDimensional_adjoin_sqrt hx hy
  exact detector_at_exactWitness'A hℓ hDw hstar₀ w hnt hS hT hA _
    (subset_adjoin _ _ (by simp)) (subset_adjoin _ _ (by simp)) hx hy

end ZInQ.Manuscript.RC.ThetaE
