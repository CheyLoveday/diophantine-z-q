import ZInQKernel.Contrib.OneProof.RC.Wiring.CalibrationPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.MG.HcB
import ZInQKernel.Contrib.OneProof.Ms7Mx.MG.Indices

/-!
# Free generators at a ring instance, and the ring-instance inputs from free generators

Manuscript `diophantine_zq.tex`, tex 4020–4021 and Lemma `lem:forward-rank` (tex 1086–1110):
at a ring instance `r` (`ord_{s=1} L(E^{(h)}, s) = 1`, `L(E^{(hk)}, 1) ≠ 0`), BCDT and Kolyvagin
(`Prints`) give `rank E^{(h)}(ℚ) = 1` and `rank E^{(hk)}(ℚ) = 0`; Mordell's theorem for
`E_{hℓ}` (`PoleRC.mordellWeil_curve`) and the structure theorem give a free generator `q` of
`E^{(h)}(ℚ)`; `g_ℬ = (q, 0)`, and the index-two descent gives `g_𝒜` of `E^{(h)}(ℚ(√k))`. This is
the construction of `CalibrationModelP.nonempty_modelR` at a ring instance.

* **`exists_freeGenerators`** (PROVED): free generators `gA`, `gB` from the two analytic ranks;
* **`exists_freeGenerators_ringInstance`** (PROVED): the same at a ring instance;
* **`nonempty_GMN_of_free`** (PROVED): the ring-instance calibration inputs at `r` from the
  fields that do not mention the generators, Milne's identity and the coordinate models at every
  pair of free generators; the fields `gA`, `gB`, `alpha`, `beta`, `hIJ`, `hadj`, `hRegA`, `hcB`
  are proved (`hcB` under `S₀(ℓ) ⊆ W.S`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MG

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.Ms3Calibration ZInQ.Contrib.OneProof.Ms3Eq35
open ZInQ.Contrib.OneProof.Ms7E5.RingInstance
open ZInQ.Manuscript.RC.Height (heightB IsFreeGenerator)
open ZInQ.Contrib.CloudB3RC53.Calibration (cBcanonical)
open ZInQ.Contrib.OneProof.Ms7Mx.CalN (CalRIInputsGMN CoordinateModelsKN)

attribute [local instance] Nat.fact_prime_two

/-- **Free generators from the forward theorems** (tex 4020–4021, 1086–1110). Kind: PROVED. -/
theorem exists_freeGenerators {ℓ : ℕ} (Pr : Prints) (hℓ : 0 < ℓ) {h k : ℤ} (hh : h ≠ 0)
    (hk : k < 0) (h1 : AnalyticRank (Etw ℓ h) 1) (h0 : AnalyticRank (Etw ℓ (h * k)) 0) :
    ∃ (gA : APtsQ ℓ h k) (gB : BPtsQ ℓ h k), IsFreeGenerator gA ∧ IsFreeGenerator gB := by
  have hℓQ : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne
  have := ZInQ.Manuscript.RC.CalibrationLeaf.isQuadraticExtension_quadraticField hk
  have instA : (Etw ℓ h).IsElliptic := ellA_of hℓ hh
  have instB : (qtwist (Ecurve ℓ) ((h : ℚ) * (k : ℚ))).IsElliptic := ellB_of hℓ hh hk0
  have instB' : (Etw ℓ (h * k)).IsElliptic := by
    simp only [Etw, Int.cast_mul]
    exact instB
  -- the forward theorems
  have hr1 : Module.rank ℤ (Etw ℓ h).toAffine.Point = 1 := by
    have := (Pr.kolyvagin _ instA (Pr.bcdt _ instA) 1 le_rfl h1).1
    exact_mod_cast this
  have hr0 : Module.rank ℤ (Etw ℓ (h * k)).toAffine.Point = 0 := by
    have := (Pr.kolyvagin _ instB' (Pr.bcdt _ instB') 0 (by norm_num) h0).1
    exact_mod_cast this
  have hr0' : Module.rank ℤ (qtwist (Ecurve ℓ) ((h : ℚ) * (k : ℚ))).toAffine.Point = 0 :=
    (rank_points_congr (by simp only [Etw, Int.cast_mul])).symm.trans hr0
  -- Mordell's theorem for `E^{(h)} = E_{hℓ}`
  have hFG : AddGroup.FG (Etw ℓ h).toAffine.Point := by
    rw [Etw_eq]
    exact PoleRC.mordellWeil_curve _ (mul_ne_zero (by exact_mod_cast hh) hℓQ)
  obtain ⟨q, hq⟩ := exists_isFreeGenerator_of_rank_eq_one hr1
  have htors : ∀ R : ((qtwist (Ecurve ℓ) ((h : ℚ) * (k : ℚ))).baseChange ℚ).toAffine.Point,
      IsOfFinAddOrder R :=
    fun R => isOfFinAddOrder_of_rank_eq_zero hr0' R
  have hq' : IsFreeGenerator
      (q : ((qtwist (Ecurve ℓ) (h : ℚ)).baseChange ℚ).toAffine.Point) := hq
  obtain ⟨gA, hgA⟩ := exists_isFreeGenerator_baseChange
    (ZInQ.Contrib.OneProof.GenuineSelmerW.canonicalQuad hk) (Ecurve ℓ) (h : ℚ) q hq' htors
  exact ⟨gA, (q, 0), hgA, isFreeGenerator_prod_zero hq' htors⟩

/-- **Free generators at a ring instance** (`r.simpleZero`, and the central nonvanishing of the
rough companion). Kind: PROVED. -/
theorem exists_freeGenerators_ringInstance {ℓ : ℕ} (Pr : Prints) (hℓ : 0 < ℓ) {W : WData ℓ}
    (r : Eq35Leaf.RingInstance W) (hne : r.h ≠ 0) :
    ∃ (gA : APtsQ ℓ r.h r.k) (gB : BPtsQ ℓ r.h r.k), IsFreeGenerator gA ∧ IsFreeGenerator gB :=
  exists_freeGenerators Pr hℓ hne r.rough.1 r.simpleZero r.rough.2.2.2.2.2.2

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]

/-- **The ring-instance calibration inputs from free generators** (tex 3987–4141): from the fields
that do not mention the generators, and Milne's identity (7.3.1) and the coordinate models at
every pair of free generators; `gA`, `gB` from `exists_freeGenerators_ringInstance`, the
isogeny indices and the regulator from `CalRIInputsGMN.ofFreeGenerators`, `hcB` from
`hcB_ringInstance`. Kind: PROVED. -/
theorem nonempty_GMN_of_free (Pr : Prints) {W : WData ℓ} {hℓ : 0 < ℓ} (hS0 : S0 ℓ ⊆ W.S)
    {vL : ℤ} (r : Eq35Leaf.RingInstance W) (hne : r.h ≠ 0)
    {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda}
    (shaA : ℕ) (hSel : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelH1Selmer
      (riKummerData hℓ r.h r.k hne) shaA) (shaA_ne : shaA ≠ 0)
    (aPull bPull : ℤ) (gam kap : ℕ) (hab : aPull * bPull = 4) (hgam : 1 ≤ gam ∧ gam ≤ 4)
    (hkap : 1 ≤ kap ∧ kap ≤ 4)
    (Fm : ∀ (gA : APtsQ ℓ r.h r.k) (gB : BPtsQ ℓ r.h r.k), IsFreeGenerator gA →
      IsFreeGenerator gB →
      ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA (shaBOf ℓ r.h r.k)
        (tAOf hℓ r.h r.k hne) (tAOf hℓ r.h r.k hne) (tB ℓ r.h r.k) (tB ℓ r.h r.k)
        (∏ p ∈ r.k.natAbs.primeFactors, (fun _ => 1) p)
        (∏ p ∈ r.k.natAbs.primeFactors, cBcanonical ℓ (r.h : ℚ) p) gA.canonicalHeight
        (heightB (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (r.h : ℚ) (r.k : ℚ) gB) 1
        ((ZInQ.Manuscript.MsEq35.rhoOf aPull gam kap : ℚ) : ℝ))
    (Fc : ∀ (gA : APtsQ ℓ r.h r.k) (gB : BPtsQ ℓ r.h r.k) (hgA : IsFreeGenerator gA)
      (hgB : IsFreeGenerator gB),
      CoordinateModelsKN W vL r.h r.k u
        (numbersOf hℓ r.h r.k hne shaA (genuineValues ℓ r.h r.k gA gB
          (isoIdx hℓ hne r.rough.1 gA gB hgA hgB).1 (isoIdx hℓ hne r.rough.1 gA gB hgA hgB).2
          aPull bPull gam kap))) :
    Nonempty (CalRIInputsGMN W hℓ vL r.h r.k hne u) := by
  obtain ⟨gA, gB, hgA, hgB⟩ := exists_freeGenerators_ringInstance Pr hℓ r hne
  exact ⟨CalRIInputsGMN.ofFreeGenerators r.rough.1 shaA hSel shaA_ne gA gB hgA hgB
    (hcB_ringInstance hℓ hS0 r hne) aPull bPull gam kap hab hgam hkap (Fm gA gB hgA hgB)
    (Fc gA gB hgA hgB)⟩

end ZInQ.Contrib.OneProof.Ms7Mx.MG
