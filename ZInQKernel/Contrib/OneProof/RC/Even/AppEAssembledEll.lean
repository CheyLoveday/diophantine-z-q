import ZInQKernel.Contrib.OneProof.RC.Even.AppEFinalEll
import ZInQKernel.Contrib.OneProof.RC.Even.AppEWedgeRest
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamHalf
import ZInQKernel.Contrib.OneProof.K16EllDet
import ZInQKernel.Contrib.OneProof.K16MjEllAtPrime

/-!
# Theorem 5.3, App E for `E_ℓ`: the assembled boundary (version 0)

`evenScalar32_Ecurve_assembled` proves the even scalar statement (3.2) for `E_ℓ` from
`evenScalar32_Ecurve`. Every field of the family inputs is filled from a lane theorem, a printed
leaf, or a named input, at the concrete cone `katoK16EllConeData` (the glue's (K16) cone of `E_ℓ`
and the constituent character `χ_x`).

Version 0 discharges:
* `outer`: lane (e)'s `EvenOuterModel.outer_lamHalf`, from the outer model;
* in `inputs`: `tfMj` (the coefficient lane's `katoK16EllConeData_noZeroSMulDivisors_Mj`, from
  Milne EC2 Prop. 8.1 and Ribet's Theorem 3), the place types and Euler factors, `hactive` and
  `hinactive` (glue `K16EllDet`, from Milne EC2 Props. 8.1 and 8.3), all assembled by lane (c)'s
  `restInputsOfWedgeModel`.

The rest of each field is the named input `EllPrimePending` (per prime) or a field-type hypothesis
(`const`, `zero_iff`), to be replaced by the lane theorems as they land.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.Assembled

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.CloudB3RC53

attribute [local instance] katoK16Ell_isElliptic

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

/-- **The cone of the assembly**: the glue's (K16) cone `katoK16EllConeData` of `E_ℓ` and `χ_x`. -/
abbrev ellCone (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    K16ConeData (Localization.AtPrime 𝔭) :=
  katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭

/-- **The pending per-prime inputs** (PENDING: C2 v9, lanes (a)–(c)), in the exact shape of lane
(c)'s `restInputsOfWedgeModel`, with the place types and Euler factors fixed to the glue's
`katoK16EllType` and `katoK16EllE`. -/
structure EllPrimePending (fam : BinaryFamily N) {cE : ℕ} (M : AppE.EvenWedgeModel lamHalf fam.b cE)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] where
  finMj : Module.Finite (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj
  hrank : Module.finrank (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj = 1
  finH2j : Module.Finite (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).H2j
  torH2j : Module.IsTorsion (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).H2j
  y : (ellCone ℓ fam x 𝔭).Mj
  hy : y ≠ 0
  H2loc : Type
  [acgH2loc : AddCommGroup H2loc]
  [modH2loc : Module (Localization.AtPrime 𝔭) H2loc]
  loc : (ellCone ℓ fam x 𝔭).H2j →ₗ[Localization.AtPrime 𝔭] H2loc
  n : ℕ
  v : Fin n → H2loc
  hv : Submodule.span (Localization.AtPrime 𝔭) (Set.range v) = ⊤
  a : Localization.AtPrime 𝔭
  ha : a ≠ 0
  hkill : ∀ m : H2loc, a • m = 0
  hK15 : ∀ e : (ellCone ℓ fam x 𝔭).Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
    Module.length (Localization.AtPrime 𝔭) (LinearMap.ker loc) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {e y})
  z : (ellCone ℓ fam x 𝔭).Mfull
  hE1 : z = (ellCone ℓ fam x 𝔭).f₁ ((a ^ n *
      (∏ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι (fun q => katoK16EllType ℓ fam x q = .oldBad)
        (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
        LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)) *
      ∏ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι (fun q => katoK16EllType ℓ fam x q = .inactiveGood)
        (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
        katoK16EllE ℓ fam x 𝔭 q) • y)
  L : AppE.EvenLocalModel M x (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj y
    (a ^ n * (∏ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι (fun q => katoK16EllType ℓ fam x q = .oldBad)
        (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
        LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)) *
      ∏ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι (fun q => katoK16EllType ℓ fam x q = .inactiveGood)
        (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
        katoK16EllE ℓ fam x 𝔭 q) (ellCone ℓ fam x 𝔭).H2full
  hrep : ∃ w, AppE.IsPowerSeriesRep lamHalf (M.scalar x) w

attribute [instance] EllPrimePending.acgH2loc EllPrimePending.modH2loc

/-- **(E.4a) at the concrete cone** (PROVED: assembly). Lane (c)'s `restInputsOfWedgeModel` at
`ellCone`, with `tfMj` from the coefficient lane and the place data from the glue. -/
def ellRestInputs (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2)
    (hRibet : ZInQ.Contrib.MjTorsionFree.RibetVanishing
      (fun g => (concσV (Ecurve ℓ) g).toAddMonoidHom) (ribetH (familySqrt Qb fam x)))
    {cE : ℕ} (M : AppE.EvenWedgeModel lamHalf fam.b cE) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (h : 𝔭.height = 1) (P : EllPrimePending ℓ fam M x 𝔭) :
    @E4aRestInputs 𝔭 _ (heightOneDVR 𝔭 h) (charEval M.u x) (ellCone ℓ fam x 𝔭) :=
  @AppE.restInputsOfWedgeModel 𝔭 _ (heightOneDVR 𝔭 h) fam.b cE M x (ellCone ℓ fam x 𝔭) P.finMj
    (katoK16EllConeData_noZeroSMulDivisors_Mj ℓ (NeZero.ne ℓ) fam x 𝔭 h hM81C hRibet) P.hrank
    P.y P.hy P.H2loc _ _ P.loc P.n P.v P.hv P.a P.ha P.hkill P.hK15 (katoK16EllType ℓ fam x)
    (katoK16EllE ℓ fam x 𝔭) (katoK16Ell_hactive ℓ fam x hM81C hM83C 𝔭)
    (katoK16Ell_hinactive ℓ fam x hM81C hM83C 𝔭) P.z P.hE1 P.finH2j P.torH2j P.L P.hrep

/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 0). Binders:
* PRINTED: `hM42b` (Milne EC2 Cor. 4.2(b) with Rem. 4.3), `hM81C` / `hM83C` (Milne EC2 Props. 8.1,
  8.3, constrained form), `hRibet` (Ribet's Theorem 3, at every twist);
* constants `cE CE Cg Cr Ce` with their signs;
* ELLIOT (tex 7371, 7388–7397): the wedge model `M` and outer model `O` of every family;
* PENDING: `EllPrimePending` at every height-one prime, and the `const` and `zero_iff` fields. -/
theorem evenScalar32_Ecurve_assembled (hN : EllPinnedN ℓ N) (L : CentralNormalization (Ecurve ℓ))
    (hM42b : MilneEC2Cor42bAll)
    (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (hRibet : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      ZInQ.Contrib.MjTorsionFree.RibetVanishing
        (fun g => (concσV (Ecurve ℓ) g).toAddMonoidHom) (ribetH (familySqrt Qb fam x)))
    (cE : ℕ) (CE Cg Cr Ce : ℤ) (hCE : 0 ≤ CE) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hCe : 0 ≤ Ce)
    (Hfam : ∀ fam : BinaryFamily N, ∃ (M : AppE.EvenWedgeModel lamHalf fam.b cE)
      (_ : Outer.EvenOuterModel M Outer.coeLam_mem_lamHalf),
      (∀ x, InLamHalf (M.ux x)) ∧ (∀ x, ∃ v, AppE.IsPowerSeriesRep lamHalf (M.scalar x) v) ∧
      (∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
        Nonempty (EllPrimePending ℓ fam M x 𝔭)) ∧
      (∀ x, CorankZero (Ecurve ℓ) (fam.h x) → L.Lstar (fam.h x) ≠ 0 →
        ∃ O' : ConstituentOutputConcrete ℓ (fam.h x) (activePrimes (fam.h x) N)
          (unusedPrimes fam.support (fam.h x)) (2 * N).primeFactors CE Cg Cr Ce,
          O'.len.v2u = (central (charEval M.u x)).valuation ∧
          O'.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O'.len.s = shaLen (Ecurve ℓ) (fam.h x)) ∧
      (∀ x, CorankZero (Ecurve ℓ) (fam.h x) →
        (central (charEval M.u x) = 0 ↔ L.Lstar (fam.h x) = 0))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  refine evenScalar32_Ecurve (NeZero.ne ℓ) hN hM42b
    (fun fam x 𝔭 _ => ellCone ℓ fam x 𝔭) ⟨cE, CE, Cg, Cr, Ce, hCE, hCg, hCr, hCe, fun fam => ?_⟩
  obtain ⟨M, O, hhalf, hrep, hP, hconst, hzero⟩ := Hfam fam
  exact ⟨{
    u := M.u
    inputs := fun x 𝔭 _ h => ellRestInputs ℓ hM81C hM83C fam x (hRibet fam x) M 𝔭 h (hP x 𝔭 h).some
    outer := O.outer_lamHalf hhalf hrep
    const := hconst
    zero_iff := hzero }⟩

end ZInQ.Manuscript.RC.Even.Assembled
