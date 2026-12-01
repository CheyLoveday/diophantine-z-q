import ZInQKernel.Contrib.OneProof.Ms4Address.Presentation

/-!
# The presentation inputs over the companion `K = ℚ(√k)` with the character `w6hFamΨ`

Manuscript `diophantine_zq.tex`, tex 2720 (`K = ℚ(√k)` imaginary), 2595–2603 (the companion
conditions), 3500–3702 (the moving character) and 4142–4146.

At every address with an unused prime of every final family, the inputs of
`stagedPresentationOf` are produced over the coefficient datum `companionCoef ℓ k S` and the
character `w6hFamΨ` of the final theorem:

* `sqrtGen`, `sqrtGen_sq`, `adjoin_sqrtGen` (definition, PROVED): `√k` generates `K`;
* `finrank_companion`, `isTotallyComplex_companion` (PROVED): `K` is imaginary quadratic;
* **`companionPresentationInputs`** (definition): the inputs, from the seven companion
  conjuncts, `hS2N`, `0 < ℓ`, the primes of `3ℓ` dividing `2N` (in the final theorem
  `cal2_hN hM hadm`), the final family, `U_x ≠ ∅` and `MovingConjInversion` for `w6hFamΨ`;
* `w6hPresentation` (definition): the staged presentation of the final theorem's data.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Address

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)

/-! ### The field `ℚ(√k)` -/

/-- **`√k` as an element of `K = ℚ(√k)`** (tex 2720). Definition. -/
def sqrtGen (k : ℤ) : ↥(quadField (sqrtQbar k)) :=
  IntermediateField.AdjoinSimple.gen ℚ (sqrtQbar k)

/-- `(√k)² = k` (tex 2720). PROVED. -/
theorem sqrtGen_sq (k : ℤ) : sqrtGen k ^ 2 = ((k : ℤ) : ↥(quadField (sqrtQbar k))) := by
  apply Subtype.ext
  change (sqrtQbar k) ^ 2 = _
  rw [sqrtQbar_sq]
  simp

/-- `√k` is integral over `ℚ`. PROVED. -/
theorem isIntegral_sqrtQbar (k : ℤ) : IsIntegral ℚ (sqrtQbar k) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (k : ℚ), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sqrtQbar_sq, sub_self]

/-- **`K = ℚ(√k)`** as an algebra: `ℚ[√k] = K` (tex 2720). PROVED. -/
theorem adjoin_sqrtGen (k : ℤ) : Algebra.adjoin ℚ {sqrtGen k} = ⊤ := by
  have h := PowerBasis.adjoin_gen_eq_top (IntermediateField.adjoin.powerBasis (isIntegral_sqrtQbar k))
  rw [IntermediateField.adjoin.powerBasis_gen] at h
  exact h

/-- `K` is quadratic when `k < 0`. PROVED. -/
theorem finrank_companion {k : ℤ} (hk : k < 0) :
    Module.finrank ℚ ↥(quadField (sqrtQbar k)) = 2 :=
  finrank_quadField_of_neg (sqrtQbar_sq k) (by exact_mod_cast hk)

/-- `K` is imaginary when `k < 0`. PROVED. -/
theorem isTotallyComplex_companion {k : ℤ} (hk : k < 0) :
    NumberField.IsTotallyComplex ↥(quadField (sqrtQbar k)) :=
  isTotallyComplex_quadField_of_neg (sqrtQbar_sq k) (by exact_mod_cast hk)

/-! ### The inputs at an address of a final family -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
  [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]

/-- The family character of the final theorem at a final family. Definition. -/
abbrev w6hChar (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    GenuineFamilyMovingCharacter (companionCoef ℓ W.toRCData.kfin S).K ℓ F.Q :=
  (w6hFamΨ hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter

/-- **The presentation inputs at an address with an unused prime of a final family, over the
companion** (tex 2595–2603, 2720, 3500–3702, 4142–4146). Definition. -/
def companionPresentationInputs (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) {x : Addr F.b}
    (hU : (unusedAt F x).Nonempty)
    (hconj : MovingConjInversion (w6hChar (S := S) hcomp hS2N hS hcm hℓ hT hF)) :
    PresentationInputs (C := companionCoef ℓ W.toRCData.kfin S) (D := W.toRCData) (x := x)
      (w6hChar (S := S) hcomp hS2N hS hcm hℓ hT hF) where
  r := sqrtGen W.toRCData.kfin
  hr := sqrtGen_sq W.toRCData.kfin
  hgen := adjoin_sqrtGen W.toRCData.kfin
  h2 := finrank_companion hcomp.1
  htc := isTotallyComplex_companion hcomp.1
  hF := hF.1
  hkS := hcomp.2.2.2.2.1
  hS2N := hS2N
  hℓ := hℓ
  hN := hN
  hex := w6hFamΨ_hex hcomp hS2N hF.1 hS hcm hℓ hT
  hU := hU
  hconj := hconj

/-- **The staged presentation of the final theorem's data at an address with an unused prime**
(tex 2720–2741, 2778–2788, 3455–3498, 4142–4146). Definition. -/
def w6hPresentation (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) {x : Addr F.b}
    (hU : (unusedAt F x).Nonempty)
    (hconj : MovingConjInversion (w6hChar (S := S) hcomp hS2N hS hcm hℓ hT hF)) :
    StagedPresentation (companionCoef ℓ W.toRCData.kfin S) W.toRCData F x
      (w6hChar (S := S) hcomp hS2N hS hcm hℓ hT hF).toFamily :=
  stagedPresentationOf (companionPresentationInputs hcomp hS2N hS hcm hℓ hT hN hF hU hconj)

end ZInQ.Contrib.OneProof.Ms4Address
