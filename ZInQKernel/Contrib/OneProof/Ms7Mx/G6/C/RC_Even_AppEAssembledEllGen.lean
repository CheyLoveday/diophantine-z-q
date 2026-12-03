import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllGen
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_CharEvalHeightOneCone

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllGen` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.Even.Assembled

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.CloudB3RC53

/-- **The Appendix E family inputs for `E_ℓ` with general height-one data.** -/
structure EllFamilyInputsGNC (ℓ N : ℕ) (L : CentralNormalizationNC (Ecurve ℓ)) (cE : ℕ)
    (CE Cg Cr Ce : ℤ) (fam : BinaryFamily N)
    (cone : ∀ (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      K16ConeData (Localization.AtPrime 𝔭)) where
  u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2]
  rest : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
    @E4aRest 𝔭 _ (heightOneDVR 𝔭 h) (charEval u x) (cone x 𝔭 h)
  outer : ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
    ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • u g)
  const : ∀ x, CorankZero (Ecurve ℓ) (fam.h x) → L.Lstar (fam.h x) ≠ 0 →
    ∃ O : ConstituentOutputConcrete ℓ (fam.h x) (activePrimes (fam.h x) N)
      (unusedPrimes fam.support (fam.h x)) (2 * N).primeFactors CE Cg Cr Ce,
      O.len.v2u = (central (charEval u x)).valuation ∧
      O.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O.len.s = shaLen (Ecurve ℓ) (fam.h x)
  zero_iff : ∀ x, CorankZero (Ecurve ℓ) (fam.h x) →
    (central (charEval u x) = 0 ↔ L.Lstar (fam.h x) = 0)

/-- **The general family inputs give the split family output** (PROVED: assembly). -/
def EllFamilyInputsGNC.toH2 {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N) (hM : MilneEC2Cor42bAll)
    {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ} {CE Cfix Cg Cr Ce : ℤ} {fam : BinaryFamily N}
    {cone : ∀ (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      K16ConeData (Localization.AtPrime 𝔭)}
    (hF : ∀ (x : Fin fam.b → ZMod 2), ∀ v ∈ (2 * N).primeFactors,
      (ellLocalTorsLen (qtwist (Ecurve ℓ) (fam.h x)) v : ℤ) ≤ Cfix)
    (I : EllFamilyInputsGNC ℓ N L cE CE Cg Cr Ce fam cone) :
    EvenFamilyOutputH2NC heightOneDVR (Ecurve ℓ) N L cE CE Cfix Cg Cr Ce fam where
  u := I.u
  cone := cone
  rest := I.rest
  outer := I.outer
  const x hcz hL := by
    obtain ⟨O, h1, h2, h3⟩ := I.const x hcz hL
    exact ⟨O.toAbstractEll hℓ hN hM fam x (hF x), h1, h2, h3⟩
  zero_iff := I.zero_iff

/-- **(3.2) for `E_ℓ` from the general family inputs** (PROVED: assembly). -/
theorem evenScalar32_EcurveGNC {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N)
    (hM : MilneEC2Cor42bAll) {L : CentralNormalizationNC (Ecurve ℓ)}
    (cone : ∀ (fam : BinaryFamily N) (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      𝔭.height = 1 → K16ConeData (Localization.AtPrime 𝔭))
    (h : ∃ (cE : ℕ) (CE Cg Cr Ce : ℤ), 0 ≤ CE ∧ 0 ≤ Cg ∧ 0 ≤ Cr ∧ 0 ≤ Ce ∧
      ∀ fam : BinaryFamily N, Nonempty (EllFamilyInputsGNC ℓ N L cE CE Cg Cr Ce fam (cone fam))) :
    EvenScalar32NC (Ecurve ℓ) N L := by
  obtain ⟨cE, CE, Cg, Cr, Ce, h1, h3, h4, h5, hfam⟩ := h
  obtain ⟨Cfix, hCfix, hF⟩ := ellFixBound ℓ N
  exact evenScalar32_of_H2NC (hD := heightOneDVR) krullIntersection hN.ne_zero
    ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, hCfix, h3, h4, h5,
      fun fam => (hfam fam).map (EllFamilyInputsGNC.toH2 hℓ hN hM (hF fam))⟩

end ZInQ.Manuscript.RC.Even.Assembled
