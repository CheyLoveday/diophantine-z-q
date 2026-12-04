import ZInQKernel.Contrib.RC53Assist.CentralBridge.KummerProducer
import ZInQKernel.Contrib.RC53Assist.CentralBridge.KummerTransport
import ZInQKernel.Contrib.OneProof.RC.Wiring.CalibrationLeafLit
import ZInQKernel.Contrib.OneProof.Ms3StageMaps.KummerModel
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Pin
import ZInQKernel.Contrib.OneProof.BaseZeroLeaf.FaithfulCore

/-!
# Perfectness of the compact Kummer complex of `E_ℓ` over a field isomorphic to `ℚ(√k)`

For a number field `K` with a `ℚ`-isomorphism `e : K ≃ₐ[ℚ] ℚ(√k)`, `k < 0`, a finite set `S` of
places of `K` containing the places above `6ℓ`, and full two-power torsion of `E_ℓ` over `K_S`:

* `finrank_compactKummer_one_of_quadEquiv`: the first cohomology of the compact Kummer complex
  `C_K` has rank one, given the full Selmer corank one over `ℚ(√k)`. The rank is transported along
  `e` to the image support over `ℚ(√k)`, where it is the free rank of the arithmetic compact
  complex, which is one by the Kummer coefficient comparison of this directory.
* `kummerPerfect_of_quadEquiv`: `C_K` has finitely generated cohomology and the calibration shape.
  The shape is the calibration shape from the literature for the trivial twist, whose central
  curve is `E_ℓ` itself.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Manuscript.RC53Assist.CentralKummer (compactKummerComplex)
open ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7Mx.GE (placeEquiv mem_image_placeEquiv_iff natCast_mem_placeEquiv_iff)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex
  compactCentralComplex_eq)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)

section Places

/-- The places above `2` lie in a support containing the places above `6ℓ`. -/
theorem two_mem_of_six {K : Type} [Field K] {ℓ : ℕ} {S : Set (HeightOneSpectrum (𝓞 K))}
    (h6 : ∀ v : HeightOneSpectrum (𝓞 K), ((6 * ℓ : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S := fun v h2 => by
  apply h6 v
  have h : ((6 * ℓ : ℕ) : 𝓞 K) = 2 * ((3 * ℓ : ℕ) : 𝓞 K) := by push_cast; ring
  rw [h]
  exact v.asIdeal.mul_mem_right _ h2

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ}

/-- Outside the transported support, `6ℓ` is a unit at every place. -/
theorem six_not_mem_of_not_mem_image {L : Type} [Field L] [NumberField L] (e : K ≃ₐ[ℚ] L)
    {S : Set (HeightOneSpectrum (𝓞 K))}
    (h6 : ∀ v : HeightOneSpectrum (𝓞 K), ((6 * ℓ : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    ∀ q ∉ placeEquiv e '' S, ((6 * ℓ : ℕ) : 𝓞 L) ∉ q.asIdeal := by
  intro q hq hmem
  apply hq
  rw [mem_image_placeEquiv_iff]
  apply h6
  rw [← natCast_mem_placeEquiv_iff e, Equiv.apply_symm_apply]
  exact hmem

end Places

section Rank

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {k : ℤ} {K : Type} [Field K] [NumberField K]

/-- **The rank of the first compact Kummer cohomology over `K ≅ ℚ(√k)` is one**, from the full
Selmer corank one over `ℚ(√k)` and the two finiteness statements. -/
theorem finrank_compactKummer_one_of_quadEquiv (hk : k < 0) (e : K ≃ₐ[ℚ] QuadraticField k)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (h6 : ∀ v : HeightOneSpectrum (𝓞 K), ((6 * ℓ : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n))
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hSel : ZInQ.Manuscript.RC.SelmerCorankOneOverK ℓ k) :
    haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› K
    Module.finrank ℤ_[2] ((compactKummerComplex S (curveOver ℓ K) hFull).homology 1) = 1 := by
  have hFullL : ∀ n : ℕ, FullTorsion (QuadraticField k) (placeEquiv e '' S)
      ((Ecurve ℓ).baseChange (QuadraticField k)) (2 ^ n) :=
    fun n => fullTorsion_placeEquiv e (Ecurve ℓ) S (hFull n)
  have h6L := six_not_mem_of_not_mem_image e h6
  have hSL : (placeEquiv e '' S).Finite := hS.image _
  have h2L : ∀ v : HeightOneSpectrum (𝓞 (QuadraticField k)),
      (2 : 𝓞 (QuadraticField k)) ∈ v.asIdeal → v ∈ placeEquiv e '' S :=
    two_mem_of_six (ℓ := ℓ) fun v hv => by_contra fun hn => h6L v hn hv
  have I := kummerCoefficientComparisonEll ℓ k (placeEquiv e '' S) hFullL hk hSL h6L
  have F := ZInQ.Contrib.RC53Assist.Finiteness.kummerCohomologyFinite_of_prints ℓ k
    (placeEquiv e '' S) hFullL hloc hglob hSL h2L
  have h1 := arithmeticRank_eq_one ℓ k (placeEquiv e '' S) hFullL
    (ZInQ.Contrib.OneProof.GenuineSelmerW.not_isSquare_of_neg hk) I F hSel
  have hr : arithmeticRank ℓ k (placeEquiv e '' S) hFullL =
      Module.finrank ℤ_[2] ((arithmeticCompactComplex ℓ k (placeEquiv e '' S) hFullL).homology 1) :=
    finrank_quotient_eq_of_le_torsion (le_refl _)
  exact (finrank_compactKummer_homology_placeEquiv e (Ecurve ℓ) S hFull hFullL 1).trans
    (hr.symm.trans h1)

end Rank

section Perfect

open scoped Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {K : Type} [Field K] [NumberField K]

omit [(Ecurve ℓ).IsElliptic] in
/-- The trivial twist of `E_ℓ` over `K` is `E_ℓ` itself: its curve has `a₁ = a₃ = 0`. -/
theorem twistK_one_curveOver : twistK (curveOver ℓ K) ((1 : ℤ) : K) = curveOver ℓ K := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h4 : (4 : K) ≠ 0 := by norm_num
  ext <;> simp [twistK, curveOver, Ecurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  field_simp

/-- **The genuine Kummer data of the trivial twist** of `E_ℓ` over `K` at `S`. -/
def trivialKummerData (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)) :
    GenuineKummerData K (Ecurve ℓ) 1 :=
  haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› K
  ⟨S, hS, curveOver ℓ K, rfl, 1, by simp, one_ne_zero, hFull⟩

/-- The central curve of the trivial twist is `E_ℓ` over `K`. -/
theorem centralCurve_trivialKummerData (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)) :
    centralCurve (trivialKummerData S hS hFull) = curveOver ℓ K :=
  twistK_one_curveOver

/-- The central compact complex of the trivial twist is the compact Kummer complex of `E_ℓ`. -/
theorem compactCentral_trivialKummerData (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)) :
    haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› K
    compactCentralComplex (trivialKummerData S hS hFull) =
      compactKummerComplex S (curveOver ℓ K) hFull := by
  have := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› K
  exact (compactCentralComplex_eq _).trans
    (ZInQ.Contrib.RC53Assist.CalibrationShape.compactKummerComplex_curve_congr S _ _
      (centralCurve_trivialKummerData S hS hFull) _ hFull)

/-- **The compact Kummer complex of `E_ℓ` over `K ≅ ℚ(√k)` is perfect with the calibration
shape**: finitely generated cohomology (the Milne finiteness statements) and the shape from the
literature for the trivial twist, with the rank one of `finrank_compactKummer_one_of_quadEquiv`. -/
theorem kummerPerfect_of_quadEquiv {k : ℤ} (hk : k < 0) (e : K ≃ₐ[ℚ] QuadraticField k)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (h6 : ∀ v : HeightOneSpectrum (𝓞 K), ((6 * ℓ : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n))
    (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps)
    (hSel : ZInQ.Manuscript.RC.SelmerCorankOneOverK ℓ k)
    [hpt : Finite (AddCommGroup.primaryComponent (curveOver ℓ K).toAffine.Point 2)] :
    haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› K
    ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S (curveOver ℓ K) hFull := by
  have := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› K
  have hfin : ∀ n : ℤ, Module.Finite ℤ_[2]
      ((compactKummerComplex S (curveOver ℓ K) hFull).homology n) :=
    ZInQ.Contrib.RC53Assist.Finiteness.moduleFinite_compactKummer_homology S _ hFull
      B.milneLocalFiniteness B.milneGlobalFiniteness hS (two_mem_of_six h6)
  have hrank := finrank_compactKummer_one_of_quadEquiv hk e S hS h6 hFull
    B.milneLocalFiniteness B.milneGlobalFiniteness hSel
  have hC := compactCentral_trivialKummerData S hS hFull
  have hK : IsTotallyComplex K := by
    refine NumberField.isTotallyComplex_of_sq_ratCast_of_neg (x := e.symm
      (ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQF k)) (r := (k : ℚ)) ?_ (by exact_mod_cast hk)
    rw [← map_pow, ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQF_sq]
    simp
  have : Finite (AddCommGroup.primaryComponent
      (centralCurve (trivialKummerData S hS hFull)).toAffine.Point 2) := by
    rw [centralCurve_trivialKummerData S hS hFull]
    exact hpt
  have hshape := ZInQ.Manuscript.RC.Wiring.calibrationShape_of_literature
    (trivialKummerData S hS hFull) (hC ▸ hfin) B hK (two_mem_of_six h6) (hC ▸ hrank)
  exact ⟨hfin, hC ▸ hshape⟩

end Perfect

end ZInQ.Manuscript.RC53Assist.CentralBridge
