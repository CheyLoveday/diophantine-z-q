import ZInQKernel.Contrib.OneProof.RC.Wiring.StageDataNonVacuity
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier

/-!
# The exact witness and the nontorsion of the genus point over the narrowed prints

The staged setup of the odd leaf (tex 8246–8306) reads the prints `Prints` at two places: the
forward Kolyvagin theorem at the twist `E^{(h_*)}` (rank zero there, in
`Stages.exact_twist_of_genusPoint`) and the Cai–Shu–Tian formula (in
`Visibility.genusPoint_index_ne_top`). This file restates both over `BCNB.PrintsNB`:

* `exact_twist_of_genusPoint'`, `exists_exactWitnessOn'`: the proofs of the originals with the
  torsion of the twist's points as a hypothesis (the one place `Prints` was read);
* `exists_exactWitnessOn_EcurveNB`: at `E_ℓ`, that hypothesis from `PrintsNB.kolyvagin` (the
  Kolyvagin row, by name) at the modular twist (`OddModular.qtwist`);
* `genusPoint_index_ne_topNB`: from `cst_formulaNB` (the Cai–Shu–Tian row of `PrintsNB`).

Held material: `PrintsNB.kolyvagin` and `PrintsNB.cst` are used by name only (applied as in the
originals). Provenance (c).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.ThetaE

open scoped WeierstrassCurve
open WeierstrassCurve NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
  TauCeti.ClassFieldTheory ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
  ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.Visibility

-- The specialization of `exact_twist_of_genus` to the genus datum compares large instance terms;
-- the original `Stages.exact_twist_of_genusPoint` sets the same recursion depth.
set_option maxRecDepth 2048 in
/-- As `Stages.exact_twist_of_genusPoint`, with the torsion of the twist `E^{(h_*)}` given. -/
theorem exact_twist_of_genusPoint' (C : WeierstrassCurve ℤ) [(C⁄ℚ).IsElliptic]
    (h₁ : (C⁄ℚ).a₁ = 0) (h₃ : (C⁄ℚ).a₃ = 0)
    {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (C⁄ℚ)) :
      Subgroup (GL (Fin 2) ℝ)) 2} {Lat : PeriodPair} {κ : ℂ} {D hstar : ℤ}
    (hD : 0 < D) (hodd : Odd (D * hstar)) (hgp : GenusPartner (C⁄ℚ) hstar)
    (htorT : ∀ R : (qtwist (C⁄ℚ) hstar).toAffine.Point, IsOfFinAddOrder R)
    (dat : HeegnerDatum (C⁄ℚ) f Lat κ (D * hstar) 1 hstar)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ C.Δ) (hq : ¬ (q : ℤ) ∣ C.Δ) (L₀ : ℕ) :
    letI := dat.field
    letI := dat.nf
    letI := dat.nz
    let H := ringClassField (conductorOrder dat.K 1)
    letI := Classical.decEq H
    let B := reductionBound (finiteCount C p) * reductionBound (finiteCount C q)
    ∃ (s : H) (hs : s ≠ 0) (hd : s ^ 2 = algebraMap ℚ H (D : ℚ))
      (R : (qtwist (C⁄ℚ) (D : ℚ)).toAffine.Point),
      twistEmb (C⁄ℚ) D s (twistVC_smul (C⁄ℚ) h₁ h₃ hs hd) R =
        (L₀ * (4 * B)) • genusPoint dat ∧
      (L₀ ≠ 0 → ¬ IsOfFinAddOrder (genusPoint dat) → ¬ IsOfFinAddOrder R) := by
  let := dat.field
  let := dat.nf
  let := dat.nz
  let H := ringClassField (conductorOrder dat.K 1)
  let := Classical.decEq H
  obtain ⟨hstarNeg, hstar4, hstarSq, -, -, -⟩ := hgp
  have hprod : hstar * D = discr dat.K * (1 : ℤ) ^ 2 := by rw [dat.disc]; simp [mul_comm]
  obtain ⟨sT, sR, hT, hR, hg⟩ := genusRoots_proof dat.K dat.finrank_two dat.totallyComplex
    (dat.disc.symm ▸ hodd) 1 hstar D hprod hstar4 hstarSq (by simp) (by simp) dat.χ dat.quad
  have hsR : sR ≠ 0 := by
    intro hs
    have hz : (D : H) = 0 := by simpa [hs] using hR.symm
    exact hD.ne' (by exact_mod_cast hz)
  have hsT : sT ≠ 0 := by
    intro hs
    have hz : (hstar : H) = 0 := by simpa [hs] using hT.symm
    exact hstarNeg.ne (by exact_mod_cast hz)
  have hDneg : (D : ℚ) * (hstar : ℚ) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hD) (by exact_mod_cast hstarNeg)
  have hP : genusPoint dat ∈ eigenLattice (C⁄ℚ) dat.χ :=
    heegnerSum_mem_eigenLattice (C⁄ℚ) dat.quad.1 dat.y
  have hR' : sR ^ 2 = algebraMap ℚ H (D : ℚ) := by simpa only [map_intCast] using hR
  have hT' : sT ^ 2 = algebraMap ℚ H (hstar : ℚ) := by simpa only [map_intCast] using hT
  exact ⟨sR, hsR, hR', exact_twist_of_genus C h₁ h₃ dat.finrank_two
    hsR hR' hsT hT' hDneg (fun g => ⟨(hg g).2, (hg g).1⟩) htorT hpq hp hq L₀ hP⟩

/-- As `Wiring.exists_exactWitnessOn`, with the torsion of the twist `E^{(h_*)}` given. -/
theorem exists_exactWitnessOn' {E : WeierstrassCurve ℚ} (C : WeierstrassCurve ℤ) (hE : C⁄ℚ = E)
    [E.IsElliptic] (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0)
    {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel E) : Subgroup (GL (Fin 2) ℝ)) 2}
    {Lat : PeriodPair} {κ : ℂ} {D hstar : ℤ} (hD : 0 < D) (hodd : Odd (D * hstar))
    (hgp : GenusPartner E hstar)
    (htorT : ∀ R : (qtwist E hstar).toAffine.Point, IsOfFinAddOrder R)
    (dat : HeegnerDatum E f Lat κ (D * hstar) 1 hstar)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ C.Δ) (hq : ¬ (q : ℤ) ∣ C.Δ) (L₀ : ℕ) :
    ∃ w : ExactWitnessOn E h₁ h₃ dat
      (L₀ * (4 * (reductionBound (finiteCount C p) * reductionBound (finiteCount C q)))),
      letI := dat.field; letI := dat.nf; letI := dat.nz
      letI := Classical.decEq (ringClassField (conductorOrder dat.K 1))
      L₀ ≠ 0 → ¬ IsOfFinAddOrder (genusPoint dat) → ¬ IsOfFinAddOrder w.rational := by
  subst hE
  obtain ⟨s, hs, hd, R, heq, hnt⟩ :=
    exact_twist_of_genusPoint' C h₁ h₃ hD hodd hgp htorT dat hpq hp hq L₀
  let := dat.field
  let := dat.nf
  let := dat.nz
  exact ⟨⟨IsAlgClosed.lift, s, hs, hd, R, heq⟩, hnt⟩

/-- **The torsion of `E_ℓ^{(h_*)}` from the Kolyvagin row of `PrintsNB`**: the genus partner has
analytic rank `0`, and the twist is modular (`OddModular.qtwist`, `ℓ` and `h_*` odd). -/
theorem torsion_twist_hstarNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) {ℓ : ℕ}
    [(Ecurve ℓ).IsElliptic] (hℓ : Odd ℓ) {hstar : ℤ} (hgp : GenusPartner (Ecurve ℓ) hstar) :
    ∀ R : (qtwist (Ecurve ℓ) hstar).toAffine.Point, IsOfFinAddOrder R := by
  obtain ⟨hstarNeg, hstar4, -, -, -, hRank⟩ := hgp
  have hstar0 : (hstar : ℚ) ≠ 0 := by exact_mod_cast hstarNeg.ne
  have hE := qtwist_isElliptic (Ecurve ℓ) hstar0
  have hodd : Odd hstar := Int.odd_iff.mpr (by omega)
  have hmod := P.oddModular.qtwist hℓ hstarNeg.ne hodd
  exact torsion_of_rank_zero (by
    exact_mod_cast (P.kolyvagin (qtwist (Ecurve ℓ) hstar) hE hmod 0 (by norm_num) hRank).1)

/-- As `Wiring.exists_exactWitnessOn_Ecurve`, over `PrintsNB` (`ℓ` odd). -/
theorem exists_exactWitnessOn_EcurveNB {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hℓ : Odd ℓ)
    {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
      Subgroup (GL (Fin 2) ℝ)) 2}
    {Lat : PeriodPair} {κ : ℂ} {D hstar : ℤ} (hD : 0 < D) (hodd : Odd (D * hstar))
    (hgp : GenusPartner (Ecurve ℓ) hstar)
    (dat : HeegnerDatum (Ecurve ℓ) f Lat κ (D * hstar) 1 hstar)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) :
    ∃ w : ExactWitnessOn (Ecurve ℓ) rfl rfl dat
      (L₀ * (4 * (reductionBound (finiteCount (EcurveZ ℓ) p) *
        reductionBound (finiteCount (EcurveZ ℓ) q)))),
      letI := dat.field; letI := dat.nf; letI := dat.nz
      letI := Classical.decEq (ringClassField (conductorOrder dat.K 1))
      L₀ ≠ 0 → ¬ IsOfFinAddOrder (genusPoint dat) → ¬ IsOfFinAddOrder w.rational :=
  exists_exactWitnessOn' (EcurveZ ℓ) (EcurveZ_baseChange ℓ) rfl rfl hD hodd hgp
    (torsion_twist_hstarNB P hℓ hgp) dat hpq hp hq L₀

/-- As `Visibility.genusPoint_index_ne_top`, from the Cai–Shu–Tian row of `PrintsNB`. -/
theorem genusPoint_index_ne_topNB {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel E) : Subgroup (GL (Fin 2) ℝ)) 2}
    {Lat : PeriodPair} {κ : ℂ} {hstar : ℤ}
    (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : ArtinFactorization)
    (hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (hLat : IsLatticeOf E Lat) (hNC : IsNonCMLattice Lat)
    (hκ : IsParamScale (newformLevel E) f Lat κ) (hgp : GenusPartner E hstar) {Dd : ℤ}
    (hprep : Prepared E hstar Dd) (hz : AnalyticRank (qtwist E Dd) 1)
    (dat : HeegnerDatum E f Lat κ (Dd * hstar) 1 hstar) :
    (letI := dat.field
     letI := dat.nf
     letI := dat.nz
     letI := Classical.decEq (ringClassField (conductorOrder dat.K 1))
     ¬ IsOfFinAddOrder (heegnerSum E dat.χ dat.y)) ∧ dat.index ≠ ⊤ := by
  obtain ⟨C, -, hC⟩ := cst_formulaNB P E f hf Lat hLat hNC κ hκ
  exact (letI := dat.field; letI := dat.nf; letI := dat.nz
    genus_nontorsion hArtin hC hgp hprep hz dat.K rfl dat.finrank_two dat.totallyComplex
      dat.disc dat.χ dat.quad dat.prim dat.A dat.B dat.C dat.form dat.ι dat.y dat.hy)

end ZInQ.Manuscript.RC.ThetaE
