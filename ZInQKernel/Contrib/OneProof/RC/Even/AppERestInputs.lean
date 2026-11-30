import ZInQKernel.Contrib.OneProof.RC.Even.AppELocalRestLength
import ZInQKernel.Contrib.OneProof.RC.Even.K16ConeH2
import ZInQKernel.Contrib.OneProof.RC.Even.CharEvalHeightOneCone

/-!
# Theorem 5.3, Lane RC11-even: the remaining inputs of (E.4a) at one height-one prime

Given the (K16) cone `C` at `R = A_𝔭`, `E4aRest` is built by `E4aRest.ofLength`. This file packages
the inputs that remain as one structure, `E4aRestInputs`, with each field's source recorded. Every
other field of `E4aRest` is derived (PROVED). The fields and their sources:

* `finMj`, `hrank`: `𝐇¹` is finitely generated of generic rank one. Kato, Astérisque 295, (12.2.1)
  and (12.2.2), p. 220, with Theorem 13.4(1), through the identification of `C.Mj` with `𝐇¹_𝔭`.
* `tfMj`: `𝐇¹_𝔭` is torsion-free. This is the manuscript's argument (tex ¶7); the published input
  is Ribet's theorem (appendix to Katz–Lang, Enseign. Math. 27 (1981), Theorems 1 and 3, p. 315).
* `y`, `hy`: the localized class `y_{2^∞}` and its nonvanishing. This is Kato's Euler system (tex ¶7).
* `H2loc`, `loc`, `v`, `a`, `hkill`: `𝐇²_loc` is finitely generated torsion, killed by
  `a ≠ 0`. Kato (12.2.3), p. 220.
* `hK15`: (K15), Kato Theorem 13.4 with the `J_𝔭 = (a)` argument (`k15_at_prime`).
* `type`, `E`, `hactive`, `hinactive`: the place types (`ellPlaceType`). The determinants are `1`
  at active places and `E_q(χ)` at inactive ones, from the curve inputs (Milne, *Elliptic Curves*,
  Propositions 8.1 and 8.3).
* `z`, `hE1`: (E.1), Kato Proposition 8.12.
* `finH2j`, `torH2j`: `𝐇²` is finitely generated torsion. Kato (12.2.1) and 13.4(1). The same for
  `H²(C_{S,x})_𝔭` follows (`K16ConeData.finite_H2full`, `isTorsion_H2full'`).
* `num`, `den`, `den_ne`, `hfrac`, `hval`: the determinant identity (E.4a) in valuation form,
  `v(num) + ℓ_R H² = v(2 · F · e y · den)`, from tex 7545–7589.

`E4aRestInputs.toRest` (PROVED: assembly) gives the `E4aRest`. `EvenFamilyOutputK16` is the family
output with the (K16) cones supplied by a given constructor. `evenScalar32_of_K16` (PROVED) derives
(3.2) from it.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

variable {𝔭 : Ideal lamHalf} [𝔭.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime 𝔭)]

/-- **The remaining inputs of (E.4a) at one height-one prime**, given the (K16) cone. -/
structure E4aRestInputs (ux : PowerSeries ℚ_[2]) (C : K16ConeData (Localization.AtPrime 𝔭)) where
  finMj : Module.Finite (Localization.AtPrime 𝔭) C.Mj
  tfMj : NoZeroSMulDivisors (Localization.AtPrime 𝔭) C.Mj
  hrank : Module.finrank (Localization.AtPrime 𝔭) C.Mj = 1
  y : C.Mj
  hy : y ≠ 0
  H2loc : Type
  [acgH2loc : AddCommGroup H2loc]
  [modH2loc : Module (Localization.AtPrime 𝔭) H2loc]
  loc : C.H2j →ₗ[Localization.AtPrime 𝔭] H2loc
  n : ℕ
  v : Fin n → H2loc
  hv : Submodule.span (Localization.AtPrime 𝔭) (Set.range v) = ⊤
  a : Localization.AtPrime 𝔭
  ha : a ≠ 0
  hkill : ∀ m : H2loc, a • m = 0
  hK15 : ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
    Module.length (Localization.AtPrime 𝔭) (LinearMap.ker loc) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {e y})
  type : C.ι → OddPrimeType
  E : C.ι → Localization.AtPrime 𝔭
  hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (C.φ q))
  hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (C.φ q) = E q
  z : C.Mfull
  hE1 : z = C.f₁ ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
      LinearMap.det (C.φ q)) *
    ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) • y)
  finH2j : Module.Finite (Localization.AtPrime 𝔭) C.H2j
  torH2j : Module.IsTorsion (Localization.AtPrime 𝔭) C.H2j
  num : lamHalf
  den : lamHalf
  den_ne : den ≠ 0
  hfrac : (den : PowerSeries ℚ_[2]) * ux = num
  hval : ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
    IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔭)
        (algebraMap lamHalf (Localization.AtPrime 𝔭) num) +
      Module.length (Localization.AtPrime 𝔭) C.H2full =
    IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔭)
      (2 * ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
          LinearMap.det (C.φ q)) *
        ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) * e y) *
        algebraMap lamHalf (Localization.AtPrime 𝔭) den)

attribute [instance] E4aRestInputs.acgH2loc E4aRestInputs.modH2loc

/-- **`E4aRest` from the remaining inputs** (PROVED: assembly). The finiteness and torsion of
`H²(C_{S,x})_𝔭` come from those of `H²(C^{j_*})_𝔭` through the cone. -/
def E4aRestInputs.toRest {ux : PowerSeries ℚ_[2]} {C : K16ConeData (Localization.AtPrime 𝔭)}
    (I : E4aRestInputs ux C) : E4aRest 𝔭 ux C :=
  letI := I.finMj
  letI := I.tfMj
  letI := I.finH2j
  letI : Module.Finite (Localization.AtPrime 𝔭) C.H2full := C.finite_H2full
  E4aRest.ofLength C I.hrank I.y I.hy I.H2loc I.loc I.v I.hv I.a I.ha I.hkill I.hK15 I.type I.E
    I.hactive I.hinactive I.z I.hE1 (C.isTorsion_H2full' I.torH2j) I.num I.den I.den_ne I.hfrac
    I.hval

/-! ## The family output with the (K16) cones supplied -/

/-- **The Appendix E family output, with the (K16) cones supplied by a given constructor.** The
`cone` argument is the (K16) cone at every constituent and prime, e.g. the hypothesis-free
construction at `E_ℓ`. The height-one inputs are `E4aRestInputs`. The remaining fields (`u`,
`outer`, `const`, `zero_iff`) are those of `EvenFamilyOutputH2`. -/
structure EvenFamilyOutputK16 (hD : HeightOneDVR) (E : WeierstrassCurve ℚ) (N : ℕ)
    (L : CentralNormalization E) (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ) (fam : BinaryFamily N)
    (cone : ∀ (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      K16ConeData (Localization.AtPrime 𝔭)) where
  u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2]
  inputs : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
    @E4aRestInputs 𝔭 _ (hD 𝔭 h) (charEval u x) (cone x 𝔭)
  outer : ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
    ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • u g)
  const : ∀ x, CorankZero E (fam.h x) → L.Lstar (fam.h x) ≠ 0 →
    ∃ O : ConstituentOutput (activePrimes (fam.h x) N) (unusedPrimes fam.support (fam.h x))
      (2 * N).primeFactors CE Cfix Cg Cr Ce,
      O.len.v2u = (central (charEval u x)).valuation ∧
      O.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O.len.s = shaLen E (fam.h x)
  zero_iff : ∀ x, CorankZero E (fam.h x) → (central (charEval u x) = 0 ↔ L.Lstar (fam.h x) = 0)

/-- The output with supplied cones gives `EvenFamilyOutputH2` (PROVED). -/
def EvenFamilyOutputK16.toH2 {hD : HeightOneDVR} {E : WeierstrassCurve ℚ} {N : ℕ}
    {L : CentralNormalization E} {cE : ℕ} {CE Cfix Cg Cr Ce : ℤ} {fam : BinaryFamily N}
    {cone : ∀ (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      K16ConeData (Localization.AtPrime 𝔭)}
    (O : EvenFamilyOutputK16 hD E N L cE CE Cfix Cg Cr Ce fam cone) :
    EvenFamilyOutputH2 hD E N L cE CE Cfix Cg Cr Ce fam where
  u := O.u
  cone := fun x 𝔭 _ _ => cone x 𝔭
  rest := fun x 𝔭 _ h => @E4aRestInputs.toRest 𝔭 _ (hD 𝔭 h) _ _ (O.inputs x 𝔭 h)
  outer := O.outer
  const := O.const
  zero_iff := O.zero_iff

/-- **Appendix E with the (K16) cones supplied.** -/
def AppEOutputsK16 (hD : HeightOneDVR) (E : WeierstrassCurve ℚ) (N : ℕ)
    (L : CentralNormalization E)
    (cone : ∀ (fam : BinaryFamily N) (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      K16ConeData (Localization.AtPrime 𝔭)) : Prop :=
  ∃ (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ), 0 ≤ CE ∧ 0 ≤ Cfix ∧ 0 ≤ Cg ∧ 0 ≤ Cr ∧ 0 ≤ Ce ∧
    ∀ fam : BinaryFamily N, Nonempty (EvenFamilyOutputK16 hD E N L cE CE Cfix Cg Cr Ce fam (cone fam))

/-- **(3.2) from Appendix E with the (K16) cones supplied** (PROVED). -/
theorem evenScalar32_of_K16 {hD : HeightOneDVR} (hK : KrullIntersection) {E : WeierstrassCurve ℚ}
    {N : ℕ} (hN : N ≠ 0) {L : CentralNormalization E}
    {cone : ∀ (fam : BinaryFamily N) (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      K16ConeData (Localization.AtPrime 𝔭)}
    (h : AppEOutputsK16 hD E N L cone) : EvenScalar32 E N L := by
  obtain ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, h2, h3, h4, h5, hfam⟩ := h
  exact evenScalar32_of_H2 hK hN ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, h2, h3, h4, h5,
    fun fam => (hfam fam).map EvenFamilyOutputK16.toH2⟩

end ZInQ.Manuscript.RC.Even
