import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputEll
import ZInQKernel.Contrib.OneProof.RC.Even.AppERestInputs
import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfKrull
import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfKrullNative

/-!
# Theorem 5.3, Lane RC11-even: (3.2) for `E_ℓ` from the remaining Appendix E inputs

This is the final receiver for `E = E_ℓ`. `EllFamilyInputs` is `EvenFamilyOutputK16` with the central
calibration given by concrete local terms (`ConstituentOutputConcrete`). The local identities at the
active, unused and fixed places are therefore proved (`ConstituentOutputEll`), not assumed.

`evenScalar32_Ecurve` (PROVED: assembly) derives (3.2) for `E_ℓ`, at every `N` carrying the conductor
pin `EllPinnedN`, from:

* `HeightOneDVR` and Krull's intersection for `A` (both PROVED: `heightOneDVR`,
  `krullIntersection`);
* Milne, *Elliptic Curves*, Corollary 4.2(b) with Remark 4.3 (`MilneEC2Cor42bAll`);
* for every family, `EllFamilyInputs`.

What `EllFamilyInputs` still asks for:

* `inputs`: the height-one inputs `E4aRestInputs` at the (K16) cones `cone`;
* `u`, `outer`, `zero_iff`: the even scalar, (E.5) and corank-zero duality;
* `const`: at a corank-zero constituent with `L_*(h) ≠ 0`, the concrete central calibration, that is,
  the exact sequences `len` and the (K3) data.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Contrib.CloudB3RC53

/-- **The Appendix E family inputs for `E_ℓ`**, with concrete local terms. -/
structure EllFamilyInputs (ℓ N : ℕ) (L : CentralNormalization (Ecurve ℓ)) (cE : ℕ)
    (CE Cg Cr Ce : ℤ) (fam : BinaryFamily N)
    (cone : ∀ (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      K16ConeData (Localization.AtPrime 𝔭)) where
  u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2]
  inputs : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
    @E4aRestInputs 𝔭 _ (heightOneDVR 𝔭 h) (charEval u x) (cone x 𝔭)
  outer : ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
    ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • u g)
  const : ∀ x, CorankZero (Ecurve ℓ) (fam.h x) → L.Lstar (fam.h x) ≠ 0 →
    ∃ O : ConstituentOutputConcrete ℓ (fam.h x) (activePrimes (fam.h x) N)
      (unusedPrimes fam.support (fam.h x)) (2 * N).primeFactors CE Cg Cr Ce,
      O.len.v2u = (central (charEval u x)).valuation ∧
      O.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O.len.s = shaLen (Ecurve ℓ) (fam.h x)
  zero_iff : ∀ x, CorankZero (Ecurve ℓ) (fam.h x) →
    (central (charEval u x) = 0 ↔ L.Lstar (fam.h x) = 0)

/-- **The family inputs give the family output** (PROVED: assembly), for a fixed-place constant
`Cfix` that bounds every constituent (`ellFixBound`). -/
def EllFamilyInputs.toK16 {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N) (hM : MilneEC2Cor42bAll)
    {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ} {CE Cfix Cg Cr Ce : ℤ} {fam : BinaryFamily N}
    {cone : ∀ (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      K16ConeData (Localization.AtPrime 𝔭)}
    (hF : ∀ (x : Fin fam.b → ZMod 2), ∀ v ∈ (2 * N).primeFactors,
      (ellLocalTorsLen (qtwist (Ecurve ℓ) (fam.h x)) v : ℤ) ≤ Cfix)
    (I : EllFamilyInputs ℓ N L cE CE Cg Cr Ce fam cone) :
    EvenFamilyOutputK16 heightOneDVR (Ecurve ℓ) N L cE CE Cfix Cg Cr Ce fam cone where
  u := I.u
  inputs := I.inputs
  outer := I.outer
  const x hcz hL := by
    obtain ⟨O, h1, h2, h3⟩ := I.const x hcz hL
    exact ⟨O.toAbstractEll hℓ hN hM fam x (hF x), h1, h2, h3⟩
  zero_iff := I.zero_iff

/-- **(3.2) for `E_ℓ`** (PROVED: assembly). Here `N` carries the conductor pin, `cone` is the (K16)
cone at every constituent and prime, and every family has its inputs. -/
theorem evenScalar32_Ecurve {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N)
    (hM : MilneEC2Cor42bAll) {L : CentralNormalization (Ecurve ℓ)}
    (cone : ∀ (fam : BinaryFamily N) (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      K16ConeData (Localization.AtPrime 𝔭))
    (h : ∃ (cE : ℕ) (CE Cg Cr Ce : ℤ), 0 ≤ CE ∧ 0 ≤ Cg ∧ 0 ≤ Cr ∧ 0 ≤ Ce ∧
      ∀ fam : BinaryFamily N, Nonempty (EllFamilyInputs ℓ N L cE CE Cg Cr Ce fam (cone fam))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨cE, CE, Cg, Cr, Ce, h1, h3, h4, h5, hfam⟩ := h
  obtain ⟨Cfix, hCfix, hF⟩ := ellFixBound ℓ N
  exact evenScalar32_of_K16 (hD := heightOneDVR) krullIntersection hN.ne_zero
    ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, hCfix, h3, h4, h5,
      fun fam => (hfam fam).map (EllFamilyInputs.toK16 hℓ hN hM (hF fam))⟩

end ZInQ.Manuscript.RC.Even
