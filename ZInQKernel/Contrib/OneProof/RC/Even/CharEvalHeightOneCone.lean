import ZInQKernel.Contrib.OneProof.RC.Even.CharEvalHeightOne
import ZInQKernel.Contrib.OneProof.RC.Even.K16ConeData

/-!
# Theorem 5.3, Lane RC11-even: the height-one data split into the (K16) cone and the rest

`E4aPrimeData` (`CharEvalHeightOne.lean`) bundles all inputs of (E.4a) at one height-one prime. This
file separates the part (K16) provides, `K16ConeData` (`K16ConeData.lean`, Mathlib only), from
Elliot's remaining inputs, `E4aRest`:

* (K15), with `𝐇²_loc` and `F_2`;
* the prime types with (E.1) and `F_bad`;
* the rank-one freeness of `H¹(C^{j_*})_𝔭`;
* the free model of the positive complex;
* the determinant identity of (E.4).

`E4aPrimeData.ofCone` (PROVED) assembles the two. `EvenFamilyOutputH2` is `EvenFamilyOutputH1` with
the height-one data given in this split form, and `appEOutputs_of_H2` and `evenScalar32_of_H2`
(PROVED) recover `AppEOutputs` and (3.2). The cone field is what the Iwasawa form of (K16)
delivers. The rest stays ELLIOT.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

/-- **Elliot's inputs of (E.4a) beyond the (K16) cone, at one height-one prime** (ELLIOT; tex
7256–7330, 7545–7589). -/
structure E4aRest (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime 𝔭)] (ux : PowerSeries ℚ_[2])
    (C : K16ConeData (Localization.AtPrime 𝔭)) where
  H2loc : Type
  [acgH2loc : AddCommGroup H2loc]
  [modH2loc : Module (Localization.AtPrime 𝔭) H2loc]
  loc : C.H2j →ₗ[Localization.AtPrime 𝔭] H2loc
  e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭
  y : C.Mj
  hy : y ≠ 0
  hK15 : Module.length (Localization.AtPrime 𝔭) (LinearMap.ker loc) ≤
    Module.length (Localization.AtPrime 𝔭)
      (Localization.AtPrime 𝔭 ⧸ Ideal.span {e y})
  F₂ : Localization.AtPrime 𝔭
  hF₂0 : F₂ ≠ 0
  hF₂ : Module.length (Localization.AtPrime 𝔭) H2loc ≤
    Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {F₂})
  type : C.ι → OddPrimeType
  E : C.ι → Localization.AtPrime 𝔭
  hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (C.φ q))
  hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (C.φ q) = E q
  hE0 : ∀ q, type q = .inactiveGood → E q ≠ 0
  Fbad : Localization.AtPrime 𝔭
  hFbad0 : Fbad ≠ 0
  hFbad : ∑ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
    Module.length (Localization.AtPrime 𝔭)
      (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det (C.φ q)}) ≤
    Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {Fbad})
  z : C.Mfull
  hE1 : z = C.f₁ ((F₂ * Fbad *
    ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) • y)
  F1 : Type
  F2 : Type
  [acgF1 : AddCommGroup F1]
  [modF1 : Module (Localization.AtPrime 𝔭) F1]
  [acgF2 : AddCommGroup F2]
  [modF2 : Module (Localization.AtPrime 𝔭) F2]
  d : F1 →ₗ[Localization.AtPrime 𝔭] F2
  κ : Type
  [finκ : Fintype κ]
  bF : Module.Basis κ (Localization.AtPrime 𝔭) F2
  hd : Module.finrank (Localization.AtPrime 𝔭) (LinearMap.range d) =
    Module.finrank (Localization.AtPrime 𝔭) F2
  eH2 : C.H2full ≃ₗ[Localization.AtPrime 𝔭] (F2 ⧸ LinearMap.range d)
  num : lamHalf
  den : lamHalf
  den_ne : den ≠ 0
  hfrac : (den : PowerSeries ℚ_[2]) * ux = num
  w : (Localization.AtPrime 𝔭)ˣ
  hdet : algebraMap lamHalf (Localization.AtPrime 𝔭) num *
      ∏ i, Submodule.smithNormalFormCoeffs bF hd i =
    2 * ((F₂ * Fbad * ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) *
      e y) * w * algebraMap lamHalf (Localization.AtPrime 𝔭) den

attribute [instance] E4aRest.acgH2loc E4aRest.modH2loc E4aRest.acgF1 E4aRest.modF1
  E4aRest.acgF2 E4aRest.modF2 E4aRest.finκ

/-- **The height-one data from the (K16) cone and the rest** (PROVED: assembly). -/
def E4aPrimeData.ofCone {𝔭 : Ideal lamHalf} [𝔭.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime 𝔭)] {ux : PowerSeries ℚ_[2]}
    (C : K16ConeData (Localization.AtPrime 𝔭)) (D : E4aRest 𝔭 ux C) : E4aPrimeData 𝔭 ux where
  Mj := C.Mj
  Mfull := C.Mfull
  H2j := C.H2j
  H2full := C.H2full
  H2loc := D.H2loc
  ι := C.ι
  W := C.W
  φ := C.φ
  hφ := C.hφ
  e := D.e
  y := D.y
  hy := D.hy
  f₁ := C.f₁
  hf₁ := C.hf₁
  π₁ := C.π₁
  h₁ := C.h₁
  f₂ := C.f₂
  c₂ := C.c₂
  hex := C.hex
  loc := D.loc
  hK15 := D.hK15
  F₂ := D.F₂
  hF₂0 := D.hF₂0
  hF₂ := D.hF₂
  type := D.type
  E := D.E
  hactive := D.hactive
  hinactive := D.hinactive
  hE0 := D.hE0
  Fbad := D.Fbad
  hFbad0 := D.hFbad0
  hFbad := D.hFbad
  z := D.z
  hE1 := D.hE1
  F1 := D.F1
  F2 := D.F2
  d := D.d
  κ := D.κ
  bF := D.bF
  hd := D.hd
  eH2 := D.eH2
  num := D.num
  den := D.den
  den_ne := D.den_ne
  hfrac := D.hfrac
  w := D.w
  hdet := D.hdet

/-- **`EvenFamilyOutput`, with the height-one data split** (ELLIOT apart from the cone): as
`EvenFamilyOutputH1`. For each constituent and each height-one prime there is a (K16) cone `cone`
and Elliot's remaining data `rest` over it. -/
structure EvenFamilyOutputH2 (hD : HeightOneDVR) (E : WeierstrassCurve ℚ) (N : ℕ)
    (L : CentralNormalization E) (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ) (fam : BinaryFamily N) where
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

/-- The split output gives `EvenFamilyOutputH1` (PROVED). -/
def EvenFamilyOutputH2.toH1 {hD : HeightOneDVR} {E : WeierstrassCurve ℚ} {N : ℕ}
    {L : CentralNormalization E} {cE : ℕ} {CE Cfix Cg Cr Ce : ℤ} {fam : BinaryFamily N}
    (O : EvenFamilyOutputH2 hD E N L cE CE Cfix Cg Cr Ce fam) :
    EvenFamilyOutputH1 hD E N L cE CE Cfix Cg Cr Ce fam where
  u := O.u
  heightOne := fun x 𝔭 _ h => @E4aPrimeData.ofCone 𝔭 _ (hD 𝔭 h) _ (O.cone x 𝔭 h) (O.rest x 𝔭 h)
  outer := O.outer
  const := O.const
  zero_iff := O.zero_iff

/-- **Appendix E with the split height-one data** (ELLIOT apart from the cones). -/
def AppEOutputsH2 (hD : HeightOneDVR) (E : WeierstrassCurve ℚ) (N : ℕ)
    (L : CentralNormalization E) : Prop :=
  ∃ (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ), 0 ≤ CE ∧ 0 ≤ Cfix ∧ 0 ≤ Cg ∧ 0 ≤ Cr ∧ 0 ≤ Ce ∧
    ∀ fam : BinaryFamily N, Nonempty (EvenFamilyOutputH2 hD E N L cE CE Cfix Cg Cr Ce fam)

/-- **`AppEOutputs` from the split outputs and Krull** (PROVED). -/
theorem appEOutputs_of_H2 {hD : HeightOneDVR} (hK : KrullIntersection) {E : WeierstrassCurve ℚ}
    {N : ℕ} {L : CentralNormalization E} (h : AppEOutputsH2 hD E N L) : AppEOutputs E N L := by
  obtain ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, h2, h3, h4, h5, hfam⟩ := h
  exact appEOutputs_of_H1 hK ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, h2, h3, h4, h5,
    fun fam => (hfam fam).map EvenFamilyOutputH2.toH1⟩

/-- **(3.2) from the split Appendix E output** (PROVED). -/
theorem evenScalar32_of_H2 {hD : HeightOneDVR} (hK : KrullIntersection) {E : WeierstrassCurve ℚ}
    {N : ℕ} (hN : N ≠ 0) {L : CentralNormalization E} (h : AppEOutputsH2 hD E N L) :
    EvenScalar32 E N L :=
  evenScalar32_of_appE hN (appEOutputs_of_H2 hK h)

end ZInQ.Manuscript.RC.Even
