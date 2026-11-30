import ZInQKernel.Contrib.OneProof.K16MjConcKernel

/-! # `M_n / a M_n` and its compatible families (interface for the bound `hC`)

For the concrete system `M_n = E[2ⁿ](χ) ⊗ ℤ/2ⁿ[Γ_n]` and `a ∈ Λ`:

* `concGAct n g : M_n →+ M_n`, the action of `g ∈ Gal(Qb/ℚ)`;
* `concQuot a n = M_n ⧸ a_n M_n`, with induced transitions `concQuotTrans a n` and Galois action
  `concQuotG a n g`;
* `concFam a := compatFamilies (concQuotTrans a)`, the compatible families, with the
  componentwise Galois action `concFamG a g`.

These are the module `N` and the action `σ` of `hC_of_ribet`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.MjTorsionFree

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section Quot

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (a : cycIwasawaRing)

/-- The action of `g` on `M_n`. -/
abbrev concGAct (n : ℕ) (g : Gal(Qb/ℚ)) : concMk E χ n →+ concMk E χ n :=
  (((concS E χ hχ).mod n).obj.ρ g).asHom.hom

omit [E.IsElliptic] in
theorem concGAct_act (n : ℕ) (g : Gal(Qb/ℚ)) (r : cycLevel n) (x : concMk E χ n) :
    concGAct E χ hχ n g (concActFun E χ hχ n r x) = concActFun E χ hχ n r (concGAct E χ hχ n g x) :=
  (congrArg (fun f => f.hom x) (((concS E χ hχ).act n r).asHom.hom.comm g)).symm

omit [E.IsElliptic] in
theorem concGAct_trans (n : ℕ) (g : Gal(Qb/ℚ)) (x : concMk E χ (n + 1)) :
    concGAct E χ hχ n g (concTransFun E χ hχ n x) =
      concTransFun E χ hχ n (concGAct E χ hχ (n + 1) g x) :=
  (congrArg (fun f => f.hom x) (((concS E χ hχ).trans n).hom.comm g)).symm

omit [E.IsElliptic] in
theorem concTransFun_act (n : ℕ) (x : concMk E χ (n + 1)) :
    concTransFun E χ hχ n (concActFun E χ hχ (n + 1) (seqRingLimProj cycTransition (n + 1) a) x) =
      concActFun E χ hχ n (seqRingLimProj cycTransition n a) (concTransFun E χ hχ n x) := by
  have h := (concS E χ hχ).compat n (seqRingLimProj cycTransition (n + 1) a)
  rw [seqRingLimProj_compat] at h
  exact congrArg (fun f => f.hom.hom.hom x) h

/-- `a_n M_n`. -/
abbrev concImg (n : ℕ) : AddSubgroup (concMk E χ n) :=
  (concActFun E χ hχ n (seqRingLimProj cycTransition n a)).range

/-- `M_n / a_n M_n`. -/
abbrev concQuot (n : ℕ) : Type := concMk E χ n ⧸ concImg E χ hχ a n

/-- The transitions of `M_n / a_n M_n`. -/
def concQuotTrans (n : ℕ) : concQuot E χ hχ a (n + 1) →+ concQuot E χ hχ a n :=
  QuotientAddGroup.map _ _ (concTransFun E χ hχ n) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨concTransFun E χ hχ n y, (concTransFun_act E χ hχ a n y).symm⟩)

/-- The Galois action on `M_n / a_n M_n`. -/
def concQuotG (n : ℕ) (g : Gal(Qb/ℚ)) : concQuot E χ hχ a n →+ concQuot E χ hχ a n :=
  QuotientAddGroup.map _ _ (concGAct E χ hχ n g) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨concGAct E χ hχ n g y, (concGAct_act E χ hχ n g _ y).symm⟩)

omit [E.IsElliptic] in
theorem concQuotG_trans (n : ℕ) (g : Gal(Qb/ℚ)) (x : concQuot E χ hχ a (n + 1)) :
    concQuotG E χ hχ a n g (concQuotTrans E χ hχ a n x) =
      concQuotTrans E χ hχ a n (concQuotG E χ hχ a (n + 1) g x) := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change ((concGAct E χ hχ n g (concTransFun E χ hχ n y) : concMk E χ n) : concQuot E χ hχ a n) =
      ((concTransFun E χ hχ n (concGAct E χ hχ (n + 1) g y) : concMk E χ n) : concQuot E χ hχ a n)
    rw [concGAct_trans]

/-- **`N`**: compatible families of `M_n / a_n M_n`. -/
abbrev concFam : AddSubgroup (∀ n, concQuot E χ hχ a n) := compatFamilies (concQuotTrans E χ hχ a)

/-- **`σ`**: the componentwise Galois action on `concFam`. -/
def concFamG (g : Gal(Qb/ℚ)) : concFam E χ hχ a →+ concFam E χ hχ a where
  toFun c := ⟨fun n => concQuotG E χ hχ a n g (c.1 n), fun n => by
    change concQuotTrans E χ hχ a n (concQuotG E χ hχ a (n + 1) g (c.1 (n + 1))) =
      concQuotG E χ hχ a n g (c.1 n)
    rw [← concQuotG_trans, c.2 n]⟩
  map_zero' := Subtype.ext (funext fun n => map_zero _)
  map_add' c d := Subtype.ext (funext fun n => map_add _ _ _)

end Quot

end ZInQ.Contrib.K16CoeffSheaf
