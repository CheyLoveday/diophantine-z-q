import ZInQKernel.Contrib.OneProof.RC.Even.CharEvalHeightOneCone
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_CharEvalHeightOne

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.CharEvalHeightOneCone` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.Even

/-- **`EvenFamilyOutputNC`, with the height-one data split** (ELLIOT apart from the cone): as
`EvenFamilyOutputH1NC`. For each constituent and each height-one prime there is a (K16) cone `cone`
and Elliot's remaining data `rest` over it. -/
structure EvenFamilyOutputH2NC (hD : HeightOneDVR) (E : WeierstrassCurve ℚ) (N : ℕ)
    (L : CentralNormalizationNC E) (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ) (fam : BinaryFamily N) where
  u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2]
  cone : ∀ (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (_ : 𝔭.height = 1),
    K16ConeData (Localization.AtPrime 𝔭)
  rest : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
    @E4aRest 𝔭 _ (hD 𝔭 h) (charEval u x) (cone x 𝔭 h)
  outer : ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
    ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • u g)
  const : ∀ x, CorankZero E (fam.h x) → L.Lstar (fam.h x) ≠ 0 →
    ∃ O : ConstituentOutput (activePrimes (fam.h x) N) (unusedPrimes fam.support (fam.h x))
      (2 * N).primeFactors CE Cfix Cg Cr Ce,
      O.len.v2u = (central (charEval u x)).valuation ∧
      O.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O.len.s = shaLen E (fam.h x)
  zero_iff : ∀ x, CorankZero E (fam.h x) → (central (charEval u x) = 0 ↔ L.Lstar (fam.h x) = 0)

/-- The split output gives `EvenFamilyOutputH1NC` (PROVED). -/
def EvenFamilyOutputH2NC.toH1 {hD : HeightOneDVR} {E : WeierstrassCurve ℚ} {N : ℕ}
    {L : CentralNormalizationNC E} {cE : ℕ} {CE Cfix Cg Cr Ce : ℤ} {fam : BinaryFamily N}
    (O : EvenFamilyOutputH2NC hD E N L cE CE Cfix Cg Cr Ce fam) :
    EvenFamilyOutputH1NC hD E N L cE CE Cfix Cg Cr Ce fam where
  u := O.u
  heightOne := fun x 𝔭 _ h => @E4aPrimeData.ofCone 𝔭 _ (hD 𝔭 h) _ (O.cone x 𝔭 h) (O.rest x 𝔭 h)
  outer := O.outer
  const := O.const
  zero_iff := O.zero_iff

/-- **Appendix E with the split height-one data** (ELLIOT apart from the cones). -/
def AppEOutputsH2NC (hD : HeightOneDVR) (E : WeierstrassCurve ℚ) (N : ℕ)
    (L : CentralNormalizationNC E) : Prop :=
  ∃ (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ), 0 ≤ CE ∧ 0 ≤ Cfix ∧ 0 ≤ Cg ∧ 0 ≤ Cr ∧ 0 ≤ Ce ∧
    ∀ fam : BinaryFamily N, Nonempty (EvenFamilyOutputH2NC hD E N L cE CE Cfix Cg Cr Ce fam)

/-- **`AppEOutputsNC` from the split outputs and Krull** (PROVED). -/
theorem appEOutputs_of_H2NC {hD : HeightOneDVR} (hK : KrullIntersection) {E : WeierstrassCurve ℚ}
    {N : ℕ} {L : CentralNormalizationNC E} (h : AppEOutputsH2NC hD E N L) : AppEOutputsNC E N L := by
  obtain ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, h2, h3, h4, h5, hfam⟩ := h
  exact appEOutputs_of_H1NC hK ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, h2, h3, h4, h5,
    fun fam => (hfam fam).map EvenFamilyOutputH2NC.toH1⟩

/-- **(3.2) from the split Appendix E output** (PROVED). -/
theorem evenScalar32_of_H2NC {hD : HeightOneDVR} (hK : KrullIntersection) {E : WeierstrassCurve ℚ}
    {N : ℕ} (hN : N ≠ 0) {L : CentralNormalizationNC E} (h : AppEOutputsH2NC hD E N L) :
    EvenScalar32NC E N L :=
  evenScalar32_of_appENC hN (appEOutputs_of_H2NC hK h)

end ZInQ.Manuscript.RC.Even
