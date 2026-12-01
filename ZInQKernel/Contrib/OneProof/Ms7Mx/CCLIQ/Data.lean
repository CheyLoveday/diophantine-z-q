import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Producer
import ZInQKernel.Contrib.CloudB3RC53.Companion.Disc

/-!
# The Cai–Chen–Liu data over an imaginary quadratic coefficient field

`Ms4Repair.CCLData C` carries the print `CCLThm2_15AppliedWithUnits` over the coefficient field
`C.K` with no hypothesis on `C.K`. The print (Cai–Chen–Liu, Trans. AMS 370 (2018), Theorem 2.15,
tex 2914–2936) is a statement about Heegner points over an imaginary quadratic field of
discriminant `≠ −3, −4`. Here:

* `IQGuard K` (definition, a Prop): `K` is imaginary quadratic with discriminant `≠ −3, −4`;
* `CCLDataIQ C` (data): the parametrization, embedding and identification of `CCLData`, with the
  print asked only under `IQGuard C.K`;
* `CCLDataIQ.toCCLData`, `cclToIQ` (definitions), `toIQ_toCCLData` (PROVED, `rfl`);
* **`iq_of_companionFact`** (PROVED): at every index with a companion fact the coefficient field
  of the cores, `ℚ(√k)` with `k = kfin`, satisfies `IQGuard` (`k < 0`, squarefree, `k ≡ 1 mod 4`,
  `k ≠ −3`, all from `CompanionFact`), through `iq_of_sq`: inside any field over `ℚ`, the
  minimal polynomial of `s` with `s² = k < 0` is `X² − k`, so `[ℚ(s) : ℚ] = 2`, and the
  discriminant is `k` by the tree's `Companion.discr_eq_of_sq`. Stated for an abstract field, so
  the argument reads no definition of `ℚ̄`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (Qbar CCLThm2_15AppliedWithUnits)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam FullAnchor)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.Ms4Repair (CCLData)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (coreCoefK idxDataK)
open scoped IntermediateField

/-- **An imaginary quadratic field of discriminant `≠ −3, −4`** (the setting of Cai–Chen–Liu,
Theorem 2.15). Definition (a Prop). -/
def IQGuard (K : Type) [Field K] [NumberField K] : Prop :=
  Module.finrank ℚ K = 2 ∧ NumberField.discr K < 0 ∧ NumberField.discr K ≠ -3 ∧
    NumberField.discr K ≠ -4

/-- **The Cai–Chen–Liu data over `C.K`, with the print asked only when `C.K` is imaginary
quadratic of discriminant `≠ −3, −4`** (tex 2914–2936). Definition (data). -/
structure CCLDataIQ {ℓ : ℕ} (C : TateCoef (Ecurve ℓ)) where
  /-- the modular parametrization data -/
  cp : CSTParam (Ecurve ℓ)
  /-- the complex embedding of `ℚ̄` -/
  emb : Qbar →ₐ[ℚ] ℂ
  /-- the identification `ℚ̄ ≃ K̄` -/
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K
  /-- the print (Cai–Chen–Liu, Trans. AMS 370 (2018), Theorem 2.15), over an imaginary quadratic
  `C.K` of discriminant `≠ −3, −4` -/
  print : IQGuard C.K →
    CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ)

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)}

/-- The Cai–Chen–Liu data at a coefficient field satisfying the guard. Definition. -/
def CCLDataIQ.toCCLData (D : CCLDataIQ C) (hg : IQGuard C.K) : CCLData C :=
  ⟨D.cp, D.emb, D.κ, D.print hg⟩

/-- Unconditional Cai–Chen–Liu data give guarded data (the guard is not used). Definition. -/
def cclToIQ (D : CCLData C) : CCLDataIQ C :=
  ⟨D.cp, D.emb, D.κ, fun _ => D.print⟩

/-- Weakening and then using the guard gives back the data. PROVED (`rfl`). -/
theorem toIQ_toCCLData (D : CCLData C) (hg : IQGuard C.K) : (cclToIQ D).toCCLData hg = D :=
  rfl

/-- **`ℚ(s)` with `s² = k`, `k < 0` squarefree, `k ≡ 1 mod 4`, `k ≠ −3`, is imaginary quadratic of
discriminant `k ≠ −3, −4`**, inside any field `E` over `ℚ`. PROVED (the discriminant from the
tree's `Companion.discr_eq_of_sq`). -/
theorem iq_of_sq {E : Type} [Field E] [Algebra ℚ E] {s : E} {k : ℤ}
    (hs : s ^ 2 = algebraMap ℚ E k) (hneg : k < 0) (hsq : Squarefree k) (h3 : k ≠ -3)
    (h4 : k % 4 = 1) [NumberField ℚ⟮s⟯] : IQGuard ℚ⟮s⟯ := by
  have hmon : (Polynomial.X ^ 2 - Polynomial.C (k : ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have haev : Polynomial.aeval s (Polynomial.X ^ 2 - Polynomial.C (k : ℚ)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hs, sub_self]
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (k : ℚ)).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (k : ℚ)) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) ?_
    intro x hx
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hx
    have h0 : (0 : ℚ) ≤ x ^ 2 := sq_nonneg x
    have hk : (k : ℚ) < 0 := by exact_mod_cast hneg
    linarith
  have hint : IsIntegral ℚ s := ⟨_, hmon, by rw [← Polynomial.aeval_def]; exact haev⟩
  have hmin : Polynomial.X ^ 2 - Polynomial.C (k : ℚ) = minpoly ℚ s :=
    minpoly.eq_of_irreducible_of_monic hirr haev hmon
  have hfin0 : Module.finrank ℚ ℚ⟮s⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank hint, ← hmin, hdeg]
  have hfin : @Module.finrank ℚ ℚ⟮s⟯ _ Field.toSemifield.toAddCommMonoid Algebra.toModule = 2 := by
    convert hfin0
    exact Subsingleton.elim _ _
  have hg : (⟨s, IntermediateField.mem_adjoin_simple_self ℚ s⟩ : ℚ⟮s⟯) ^ 2 = (k : ℚ⟮s⟯) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    change s ^ 2 = ((k : ℚ⟮s⟯) : E)
    rw [hs]
    simp
  have hd : NumberField.discr ℚ⟮s⟯ = k :=
    ZInQ.Contrib.CloudB3RC53.Companion.discr_eq_of_sq hfin hsq h4 (by omega) hg
  refine ⟨hfin, ?_, ?_, ?_⟩
  · rw [hd]
    exact hneg
  · rw [hd]
    exact h3
  · rw [hd]
    intro e
    rw [e] at h4
    exact absurd h4 (by decide)

/-- **The coefficient field of the cores is imaginary quadratic of discriminant `≠ −3, −4` at
every index with a companion fact.** PROVED. -/
theorem iq_of_companionFact {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {h : ℤ}
    (hℓ : 0 < ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) :
    IQGuard (coreCoefK D₀ kSel ℓ h hℓ).K := by
  obtain ⟨hneg, hsq, -, h3, -, h4, -⟩ := hcf
  exact iq_of_sq
    (ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQbar_sq (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    hneg hsq h3 h4

end ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ
