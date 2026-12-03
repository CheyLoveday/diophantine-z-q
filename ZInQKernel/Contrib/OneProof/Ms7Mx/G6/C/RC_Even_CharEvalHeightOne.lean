import ZInQKernel.Contrib.OneProof.RC.Even.CharEvalHeightOne
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_EvenSource

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.CharEvalHeightOne` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.Even

open PowerSeries
attribute [local instance] Nat.fact_prime_two

/-- **`EvenFamilyOutputNC` with `charEval_mem` refined** (ELLIOT; tex 6846–7787): the same
fields, except that the membership of every constituent in `A` is replaced by the height-one
data `heightOne`, one `E4aPrimeData` for each constituent and each height-one prime. -/
structure EvenFamilyOutputH1NC (hD : HeightOneDVR) (E : WeierstrassCurve ℚ) (N : ℕ)
    (L : CentralNormalizationNC E) (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ) (fam : BinaryFamily N) where
  u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2]
  heightOne : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (h : 𝔭.height = 1), @E4aPrimeData 𝔭 _ (hD 𝔭 h) (charEval u x)
  outer : ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
    ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • u g)
  const : ∀ x, CorankZero E (fam.h x) → L.Lstar (fam.h x) ≠ 0 →
    ∃ O : ConstituentOutput (activePrimes (fam.h x) N) (unusedPrimes fam.support (fam.h x))
      (2 * N).primeFactors CE Cfix Cg Cr Ce,
      O.len.v2u = (central (charEval u x)).valuation ∧
      O.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O.len.s = shaLen E (fam.h x)
  zero_iff : ∀ x, CorankZero E (fam.h x) → (central (charEval u x) = 0 ↔ L.Lstar (fam.h x) = 0)

/-- **`charEval_mem` from the height-one data** (PROVED): (E.4a) at every height-one prime,
then Krull's intersection. -/
theorem EvenFamilyOutputH1NC.charEval_mem {hD : HeightOneDVR} {E : WeierstrassCurve ℚ} {N : ℕ}
    {L : CentralNormalizationNC E} {cE : ℕ} {CE Cfix Cg Cr Ce : ℤ} {fam : BinaryFamily N}
    (O : EvenFamilyOutputH1NC hD E N L cE CE Cfix Cg Cr Ce fam) (hK : KrullIntersection) :
    ∀ x, InLamHalf (charEval O.u x) := fun x =>
  hK _ (fun 𝔭 _ h => @E4aPrimeData.mem 𝔭 _ (hD 𝔭 h) _ (O.heightOne x 𝔭 h))

/-- The refined output gives the original one (PROVED). -/
def EvenFamilyOutputH1NC.toEvenFamilyOutput {hD : HeightOneDVR} {E : WeierstrassCurve ℚ}
    {N : ℕ} {L : CentralNormalizationNC E} {cE : ℕ} {CE Cfix Cg Cr Ce : ℤ} {fam : BinaryFamily N}
    (O : EvenFamilyOutputH1NC hD E N L cE CE Cfix Cg Cr Ce fam) (hK : KrullIntersection) :
    EvenFamilyOutputNC E N L cE CE Cfix Cg Cr Ce fam where
  u := O.u
  charEval_mem := O.charEval_mem hK
  outer := O.outer
  const := O.const
  zero_iff := O.zero_iff

/-- **Appendix E with the height-one refinement** (ELLIOT): `AppEOutputsNC` with
`EvenFamilyOutputH1NC` in place of `EvenFamilyOutputNC`. -/
def AppEOutputsH1NC (hD : HeightOneDVR) (E : WeierstrassCurve ℚ) (N : ℕ)
    (L : CentralNormalizationNC E) : Prop :=
  ∃ (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ), 0 ≤ CE ∧ 0 ≤ Cfix ∧ 0 ≤ Cg ∧ 0 ≤ Cr ∧ 0 ≤ Ce ∧
    ∀ fam : BinaryFamily N, Nonempty (EvenFamilyOutputH1NC hD E N L cE CE Cfix Cg Cr Ce fam)

/-- **`AppEOutputsNC` from the refined outputs and Krull** (PROVED). -/
theorem appEOutputs_of_H1NC {hD : HeightOneDVR} (hK : KrullIntersection) {E : WeierstrassCurve ℚ}
    {N : ℕ} {L : CentralNormalizationNC E} (h : AppEOutputsH1NC hD E N L) : AppEOutputsNC E N L := by
  obtain ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, h2, h3, h4, h5, hfam⟩ := h
  exact ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, h2, h3, h4, h5,
    fun fam => (hfam fam).map (fun O => O.toEvenFamilyOutput hK)⟩

end ZInQ.Manuscript.RC.Even
