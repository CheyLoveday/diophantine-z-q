import ZInQKernel.Contrib.OneProof.EtaleGaloisCanonicalMapCor
import ZInQKernel.Contrib.OneProof.GaloisSixTermWitness
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCoeffLocal

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the six-term global limit as a limit of the étale–Galois package

The six-term construction computes `H¹_glob = lim_n Ext¹_{G_S}(ℤ, E[2ⁿ](K_S))` in the category `DiscMod G_S`
(abelian structure of the six-term development, `Ext` in universe `0`); the étale–Galois comparison computes
`lim_n Ext¹(ℤ, N n)` in `DiscreteModCat G_S` (abelian structure of the field/Galois package, `Ext` in universe `1`).
Both categories are the category of discrete `G_S`-modules; the identity equivalence (`sixToCqEquiv`) is exact,
so their `Ext` groups agree (`sixCqExt`, via `Adjunction.extEquiv`, the pattern of `galoisExtEquiv`):

* `sixCqExt` (a definition): `Ext¹` in the six-term setting `≃+` `Ext¹` in the package;
* `sixCqExt_comp_mk₀` (PROVED): it commutes with the transition maps;
* `towerCq_isFiniteTwoPower` (PROVED): the six-term coefficients `E[2ⁿ](K_S)` are finite of `2`-power order
  (the hypothesis `hN` of `etaleGaloisCqLim`);
* `sixCqLim` (a definition, PROVED compatible): `(gsTowerS (k16S M) E invv invR).sysH 1 h1).L ≃+ cqLimSrc M E`,
  where `cqLimSrc M E = invLimSubgroup (extTransition M (towerU (k16S M) E) 1)` is the source of
  `etaleGaloisCqLim` for the six-term tower.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

section Bridge

variable (S : Finset ℕ)

/-- The identity of the category of discrete `G_S`-modules, from the abelian structure of the six-term
development to the one of the étale–Galois package (a definition). -/
def sixToCqEquiv : DiscMod (GS S) ≌ DiscreteModCat (GS S) :=
  CategoryTheory.Equivalence.refl

/-- The identity functor is additive (PROVED). -/
theorem sixToCqEquiv_functor_additive : (sixToCqEquiv S).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The inverse identity functor is additive (PROVED). -/
theorem sixToCqEquiv_inverse_additive : (sixToCqEquiv S).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

attribute [local instance] sixToCqEquiv_functor_additive sixToCqEquiv_inverse_additive

/-- **`Ext` in the six-term setting is `Ext` in the étale–Galois package** (a definition). -/
def sixCqExt {X Y : DiscMod (GS S)} (n : ℕ) :
    Ext.{0} X Y n ≃+ Ext.{1} ((sixToCqEquiv S).functor.obj X) ((sixToCqEquiv S).functor.obj Y) n :=
  ((sixToCqEquiv S).toAdjunction.extEquiv (X := X) (Y := (sixToCqEquiv S).functor.obj Y) (n := n)).symm

/-- **The identification commutes with composition by a morphism** (PROVED). -/
theorem sixCqExt_comp_mk₀ {X Y Y' : DiscMod (GS S)} (n : ℕ) (e : Ext.{0} X Y n) (f : Y ⟶ Y') :
    sixCqExt S n (e.comp (Ext.mk₀ f) (add_zero n)) =
      (sixCqExt S n e).comp (Ext.mk₀ ((sixToCqEquiv S).functor.map f)) (add_zero n) :=
  (sixToCqEquiv S).toAdjunction.extEquiv_symm_naturality_right₀ (X := X)
    (Y₁ := (sixToCqEquiv S).functor.obj Y) (Y₂ := (sixToCqEquiv S).functor.obj Y') e
    ((sixToCqEquiv S).functor.map f)

/-- The six-term tower `E[2ⁿ](K_S)` as objects of the étale–Galois package (a definition). -/
abbrev towerCq (E : WeierstrassCurve ℚ) (n : ℕ) : DiscreteModCat (GS S) := towerA S E n

/-- The six-term transitions as morphisms of the étale–Galois package (a definition). -/
abbrev towerUCq (E : WeierstrassCurve ℚ) (n : ℕ) : towerCq S E (n + 1) ⟶ towerCq S E n := towerU S E n

/-- **The six-term coefficients are finite of `2`-power order** (PROVED: `E[2ⁿ](K_S) ≅ E[2ⁿ](ℚ̄)` under Milne's
hypotheses, of order `4ⁿ`). -/
theorem towerCq_isFiniteTwoPower (E : WeierstrassCurve ℚ) [E.IsElliptic] (hM : MilneEC2Prop81C E S)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (n : ℕ) :
    IsFiniteTwoPower (towerCq S E n) := by
  refine ⟨ksTors_finite S E n, 2 * n, ?_⟩
  refine (Nat.card_congr (ksTorsEquiv S E hM W hW h2 hgood n).toEquiv).trans ?_
  rw [natCard_ellTorsion_of_isAlgClosed, pow_mul]
  norm_num

end Bridge

section Lim

attribute [local instance] sixToCqEquiv_functor_additive sixToCqEquiv_inverse_additive

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (invv : ∀ v : placesS (k16S M),
    Ext.{0} (trivialZDisc (GvS (k16S M) v)) ((pullbackDisc (φvS (k16S M) v)).obj (μS (k16S M))) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS (k16S M)))
    ((pullbackDisc (subgroupIncl (HrealS (k16S M)))).obj (μS (k16S M))) 2 →+ Λ₂)
  (h1 : (gsDataS (k16S M) invv invR).FiniteCohGS)

/-- The source of `etaleGaloisCqLim` for a tower (a definition). -/
abbrev cqLimSrcGen {N : ℕ → DiscreteModCat (GS (k16S M))} (t : ∀ n, N (n + 1) ⟶ N n) :
    AddSubgroup (∀ n, Ext (trivialZS (GS (k16S M))) (N n) 1) :=
  invLimSubgroup (extTransition M t 1)

/-- The source of `etaleGaloisCqLim` for the six-term tower (a definition). -/
abbrev cqLimSrc := cqLimSrcGen M (N := towerCq (k16S M) E) (towerUCq (k16S M) E)

/-- The levelwise identification for the six-term tower, in the plain forms (a definition). -/
def sixCqExtLevel (n : ℕ) :
    Ext.{0} (trivialZDisc (GS (k16S M))) (towerA (k16S M) E n) 1 ≃+
      Ext.{1} (trivialZS (GS (k16S M))) (towerCq (k16S M) E n) 1 :=
  sixCqExt (k16S M) (X := trivialZDisc (GS (k16S M))) (Y := towerA (k16S M) E n) 1

omit [NeZero M] [E.IsElliptic] in
/-- The levelwise identification commutes with the transitions (PROVED). -/
theorem sixCqExtLevel_trans (n : ℕ) (e : Ext.{0} (trivialZDisc (GS (k16S M))) (towerA (k16S M) E (n + 1)) 1) :
    sixCqExtLevel M E n (e.comp (Ext.mk₀ (towerU (k16S M) E n)) (add_zero 1)) =
      (sixCqExtLevel M E (n + 1) e).comp (Ext.mk₀ (towerUCq (k16S M) E n)) (add_zero 1) :=
  sixCqExt_comp_mk₀ (k16S M) 1 e (towerU (k16S M) E n)

/-- **The six-term global limit as the source of `etaleGaloisCqLim`** (a definition; the levels are
identified by `sixCqExt`, compatibly with the transitions). -/
def sixCqLim : ((gsTowerS (k16S M) E invv invR).sysH 1 h1).L ≃+ ↥(cqLimSrc M E) where
  toFun x := ⟨fun n => sixCqExtLevel M E n (x.1 n), fun n =>
    (sixCqExtLevel_trans M E n (x.1 (n + 1))).symm.trans (congrArg (sixCqExtLevel M E n) (x.2 n))⟩
  invFun y := ⟨fun n => (sixCqExtLevel M E n).symm (y.1 n), fun n =>
    (sixCqExtLevel M E n).injective
      ((sixCqExtLevel_trans M E n ((sixCqExtLevel M E (n + 1)).symm (y.1 (n + 1)))).trans
        (((congrArg (fun e => e.comp (Ext.mk₀ (towerUCq (k16S M) E n)) (add_zero 1))
          ((sixCqExtLevel M E (n + 1)).apply_symm_apply (y.1 (n + 1)))).trans (y.2 n)).trans
          ((sixCqExtLevel M E n).apply_symm_apply (y.1 n)).symm))⟩
  left_inv x := Subtype.ext (funext fun n => (sixCqExtLevel M E n).symm_apply_apply (x.1 n))
  right_inv y := Subtype.ext (funext fun n => (sixCqExtLevel M E n).apply_symm_apply (y.1 n))
  map_add' x y := Subtype.ext (funext fun n => (sixCqExtLevel M E n).map_add (x.1 n) (y.1 n))

omit [NeZero M] in
/-- The levels of `sixCqLim` (by definition). -/
theorem sixCqLim_apply (x : ((gsTowerS (k16S M) E invv invR).sysH 1 h1).L) (n : ℕ) :
    (sixCqLim M E invv invR h1 x).1 n = sixCqExtLevel M E n (x.1 n) :=
  rfl

end Lim

end ZInQ.Manuscript.RC.Even.ExpStar
