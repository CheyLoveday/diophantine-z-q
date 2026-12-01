import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisComparison
import ZInQKernel.Contrib.OneProof.KatoFinitenessLiterature
import ZInQKernel.Contrib.OneProof.KatoEtaleGenericTower
import ZInQKernel.Contrib.OneProof.KatoEtaleK16Trace
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisDecomp
import ZInQKernel.Contrib.OneProof.GaloisMaxUnramified

/-! # Milne, *Arithmetic Duality Theorems*, II, Proposition 2.9, in its printed form

Source: J. S. Milne, *Arithmetic Duality Theorems*, second edition (2006), Chapter II, §2,
Proposition 2.9, p. 170, verbatim:

"PROPOSITION 2.9 Let F be a locally constant ℤ-constructible sheaf on an open affine subscheme U of X, and let M = F_η̄. Then H^r(U, F) is a torsion group for all r ⩾ 1, and H^r(U, F)(ℓ) = H^r(G_S, M)(ℓ) for all r if ℓ is invertible on U or ℓ = char(K)."

Here `X = Spec 𝓞_K`, `S` is the set of primes of `K` not corresponding to points of `U`
together with the archimedean primes, and `G_S = Gal(K_S/K) = π₁(U, η̄)` (Milne, II, §2).

## The instance stated here

`K = ℚ`, `U = Spec ℤ[1/(2M)]` (`katoTowU M`, an open affine subscheme of `Spec ℤ`) with its
generic point `katoGTEtaQ M`, `ℚ̄ = katoGTOmega = AlgebraicClosure ℚ`. The primes not on `U`
are those dividing `2M` (`k16S M`). `K_S = KS (k16S M)` is the compositum in `ℚ̄` of all finite
normal subextensions unramified at every prime outside `k16S M`; no condition is imposed at
the archimedean place, i.e. the archimedean place is in `S`, as in Milne. `G_S = GS (k16S M)`
and `resKS` is restriction from `Gal(ℚ̄/ℚ)`.

* `F` is a sheaf with `IsFiniteLocallyConstantTwoPower F`: trivialised by a finite étale
  surjective cover with constant value a finite group of order `2^k`. Such a sheaf is locally
  constant and ℤ-constructible (finite stalks), so this is a special case of the printed
  hypothesis.
* "`M = F_η̄`" (as a `G_S`-module) is the datum of a discrete `G_S`-module `N` with an isomorphism
  of discrete `Gal(ℚ̄/ℚ)`-modules between the generic stalk `genericStalk F` and the inflation
  of `N` along `resKS`.
* Only the case used is stated: `ℓ = 2`, which is invertible on `U` since `2 ∣ 2M`, and one
  given degree `r`. The torsion clause and the other primes are not used and not stated.
* `H^r(U, F)(2) = H^r(G_S, M)(2)` is stated as the existence of an additive isomorphism between
  the `2`-primary components (`AddCommGroup.primaryComponent`), with `H^r(U, F) = Sheaf.H F r`
  and `H^r(G_S, M) = Ext^r(ℤ, N)` in discrete `G_S`-modules (`DiscreteModCat`).

`MilneADTII29Printed M F hF N e r` is this one instance of the printed statement and nothing
more: no specified map, no naturality in `F` or `N`, no compatibility with inflation,
restriction or corestriction. It is not the hypothesis `MilneII29` of
`KatoEtaleGaloisComparison`, which is stronger than the printed text (one integral isomorphism per
degree, compatibility with inflation, naturality).

## Our step (not printed)

`milneII29_integral`: for `F` of `2`-power order and `N` finite of `2`-power order, the leaf
gives an additive isomorphism `H^r(U, F) ≃+ H^r(G_S, N)`, because
both groups are killed by a power of `2`, so their `2`-primary components are everything.
`F` is killed by `2^k` because its pullback to the trivialising cover is
(`sheaf_nsmul_id_eq_zero`, using faithfulness of restriction along a surjective étale map).

## Open (named, not assumed by the leaf)

* `GaloisSheafLocallyConstant M N`: the sheaf `sModuleSheaf N = η_* (inflated N)~` of a finite
  discrete `G_S`-module of `2`-power order satisfies `IsFiniteLocallyConstantTwoPower`. This is
  what lets the leaf be applied to `F = sModuleSheaf N` (with `genericStalk F ≅ inflation N` from
  the generic counit). It is not proved here.
* Any specific comparison map and any naturality of the isomorphisms in `N` (or `F`).

**Caveat on limits.** Because the leaf gives, for each finite level, only the existence of an
isomorphism, with no naturality, it does not by itself give an isomorphism
`lim_n H^r(U, F_n) ≅ lim_n H^r(G_S, N_n)` for a tower: compatible choices across the transition
maps are not provided. Such a comparison needs naturality, which is separate (open) work. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Abelian

noncomputable section

namespace ZInQ.Contrib.MilneII29Printed

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.GaloisPT ZInQ.Contrib.K16Finiteness

universe u v w

/-! ## Abstract helper lemmas -/

section Abstract

/-- In an abelian category, if `k • 𝟙 Y = 0` then every `Ext` group into `Y` is killed by `k`. -/
theorem ext_nsmul_eq_zero {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y : C}
    (k : ℕ) (hY : k • 𝟙 Y = 0) (n : ℕ) (e : Ext X Y n) : k • e = 0 := by
  have h1 : ∀ j : ℕ, e.comp (Ext.mk₀ (j • 𝟙 Y)) (add_zero n) = j • e := by
    intro j
    induction j with
    | zero => rw [zero_smul, zero_smul, Ext.mk₀_zero, Ext.comp_zero]
    | succ j ih => rw [succ_nsmul, Ext.mk₀_add, Ext.comp_add, ih, Ext.comp_mk₀_id, succ_nsmul]
  rw [← h1, hY, Ext.mk₀_zero, Ext.comp_zero]

/-- A group killed by `p^k` is its own `p`-primary component. -/
theorem primaryComponent_eq_top {G : Type u} [AddCommGroup G] (p k : ℕ)
    (h : ∀ x : G, (p ^ k : ℕ) • x = 0) : AddCommGroup.primaryComponent G p = ⊤ :=
  eq_top_iff.mpr fun x _ => ⟨k, h x⟩

/-- Two groups killed by powers of `p` whose `p`-primary components are isomorphic are
isomorphic. -/
def addEquivOfPrimary {G : Type u} {G'' : Type v} [AddCommGroup G]
    [AddCommGroup G''] (p k k' : ℕ) (hG : ∀ x : G, (p ^ k : ℕ) • x = 0)
    (hG' : ∀ x : G'', (p ^ k' : ℕ) • x = 0)
    (e : AddCommGroup.primaryComponent G p ≃+ AddCommGroup.primaryComponent G'' p) :
    G ≃+ G'' :=
  AddSubgroup.topEquiv.symm.trans
    ((AddEquiv.addSubgroupCongr (primaryComponent_eq_top p k hG).symm).trans
      (e.trans ((AddEquiv.addSubgroupCongr (primaryComponent_eq_top p k' hG')).trans
        AddSubgroup.topEquiv)))

end Abstract

/-! ## Finite locally constant sheaves of `2`-power order are killed by a power of `2` -/

section Killed

/-- The étale inverse image is additive (it is a left adjoint). -/
theorem etaleInverseImage_additive {X Y : Scheme.{u}} (p : Y ⟶ X) :
    (etaleInverseImage p).Additive := by
  have : (etaleInverseImage p).IsLeftAdjoint := (etaleInverseImageAdjunction p).isLeftAdjoint
  have : PreservesBinaryBiproducts (etaleInverseImage p) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- The constant-sheaf functor on the small étale site is additive (it is a left adjoint). -/
theorem constantSheaf_additive (X : Scheme.{u}) :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).Additive := by
  have : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).IsLeftAdjoint :=
    (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} terminalIsTerminal).isLeftAdjoint
  have : PreservesBinaryBiproducts (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- A sheaf satisfying `IsFiniteLocallyConstantTwoPower` is killed by a power of `2`. -/
theorem sheaf_nsmul_id_eq_zero {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (hF : IsFiniteLocallyConstantTwoPower F) : ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 F = 0 := by
  obtain ⟨V, p, _, het, hsurj, A, _, _, k, hk, ⟨e⟩⟩ := hF
  have := het
  have := hsurj
  refine ⟨k, ?_⟩
  have hA : (2 ^ k : ℕ) • 𝟙 (AddCommGrpCat.of A) = 0 := by
    ext x
    change (2 ^ k : ℕ) • x = 0
    rw [← hk]
    exact card_nsmul_eq_zero'
  have hC : (2 ^ k : ℕ) • 𝟙 ((constantSheaf V.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of A)) = 0 := by
    have := constantSheaf_additive V
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hA, Functor.map_zero]
  have := etaleInverseImage_additive p
  have hI : (etaleInverseImage p).map ((2 ^ k : ℕ) • 𝟙 F) = 0 := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    have h2 : (2 ^ k : ℕ) • 𝟙 ((etaleInverseImage p).obj F) =
        e.hom ≫ ((2 ^ k : ℕ) • 𝟙 _) ≫ e.inv := by
      rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, e.hom_inv_id]
    rw [h2, hC, zero_comp, comp_zero]
  have key : ∀ g : F ⟶ F, (etaleOrdinaryRestriction p AddCommGrpCat.{u}).map g =
      (etaleK16RestrictionIso p).hom.app F ≫ (etaleInverseImage p).map g ≫
        (etaleK16RestrictionIso p).inv.app F := fun g => by
    rw [← (etaleK16RestrictionIso p).hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  apply etaleGal_restriction_faithful p
  rw [key, key, hI, Functor.map_zero]

/-- The `Ext` groups out of anything into a finite locally constant sheaf of `2`-power order are
killed by a power of `2`; in particular `H^r(U, F)` is. -/
theorem sheafH_nsmul_eq_zero {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (hF : IsFiniteLocallyConstantTwoPower F) :
    ∃ k : ℕ, ∀ r : ℕ, ∀ x : Sheaf.H F r, (2 ^ k : ℕ) • x = 0 := by
  obtain ⟨k, hk⟩ := sheaf_nsmul_id_eq_zero F hF
  exact ⟨k, fun r x => ext_nsmul_eq_zero _ hk r x⟩

end Killed

/-! ## The leaf -/

section Leaf

/-- The primes not on `U = Spec ℤ[1/(2M)]`: those dividing `2M`. -/
abbrev k16S (M : ℕ) : Finset ℕ := (2 * M).primeFactors

/-- Inflation from `G_S` to `Gal(ℚ̄/ℚ)` along restriction to `K_S`. -/
abbrev k16Infl (M : ℕ) : DiscreteModCat (GS (k16S M)) ⥤ DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
  inflation (resKS (k16S M)) (continuous_resKS (k16S M))

/-- **Milne, ADT (2nd ed.), II, Proposition 2.9, p. 170, the instance used.** For
`U = Spec ℤ[1/(2M)]`, the given finite locally constant sheaf `F` of `2`-power order on `U`
(`hF`), the given discrete `G_S`-module `N` whose inflation to `Gal(ℚ̄/ℚ)` is the generic stalk
of `F` (`e`: `M = F_η̄`), the prime `ℓ = 2` (invertible on `U`) and the given degree `r`: the
`2`-primary components of `H^r(U, F)` and `H^r(G_S, N)` are isomorphic. No map and no
naturality are asserted. -/
def MilneADTII29Printed (M : ℕ) [NeZero M]
    (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0})
    (_hF : IsFiniteLocallyConstantTwoPower F) (N : DiscreteModCat (GS (k16S M)))
    (_e : Nonempty ((genericStalk (katoGTEtaQ M) katoGTOmega).obj F ≅ (k16Infl M).obj N))
    (r : ℕ) : Prop :=
  Nonempty (AddCommGroup.primaryComponent (Sheaf.H F r) 2 ≃+
    AddCommGroup.primaryComponent (Ext (trivialZS (GS (k16S M))) N r) 2)

/-- **Open (not assumed by the leaf).** The sheaf of a finite discrete `G_S`-module of
`2`-power order is finite locally constant of `2`-power order on `U`. -/
def GaloisSheafLocallyConstant (M : ℕ) [NeZero M] : Prop :=
  ∀ N : DiscreteModCat (GS (k16S M)), IsFiniteTwoPower N →
    IsFiniteLocallyConstantTwoPower
      ((sModuleSheaf (katoGTEtaQ M) katoGTOmega (resKS (k16S M))
        (continuous_resKS (k16S M))).obj N)

/-- A finite discrete module of `2`-power order is killed by that power of `2`. -/
theorem discreteMod_nsmul_eq_zero {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (N : DiscreteModCat H) (hN : IsFiniteTwoPower N) :
    ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 N = 0 := by
  obtain ⟨hfin, k, hk⟩ := hN
  refine ⟨k, ObjectProperty.hom_ext _ (Action.Hom.ext ?_)⟩
  ext x
  change (2 ^ k : ℕ) • x = 0
  rw [← hk]
  exact card_nsmul_eq_zero'

/-- **Our step (integral form, not printed).** From the leaf instance: for `F` finite locally
constant of `2`-power order and `N` finite of `2`-power order with `F_η̄ = N`, an additive
isomorphism `H^r(U, F) ≃+ H^r(G_S, N)` in the given degree `r`. Only existence is asserted. -/
theorem milneII29_integral (M : ℕ) [NeZero M]
    (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0})
    (hF : IsFiniteLocallyConstantTwoPower F) (N : DiscreteModCat (GS (k16S M)))
    (hN : IsFiniteTwoPower N)
    (e : Nonempty ((genericStalk (katoGTEtaQ M) katoGTOmega).obj F ≅ (k16Infl M).obj N))
    (r : ℕ) (h : MilneADTII29Printed M F hF N e r) :
    Nonempty (Sheaf.H F r ≃+ Ext (trivialZS (GS (k16S M))) N r) := by
  obtain ⟨k, hk⟩ := sheafH_nsmul_eq_zero F hF
  obtain ⟨k', hk'⟩ := discreteMod_nsmul_eq_zero N hN
  obtain ⟨eℓ⟩ := h
  exact ⟨addEquivOfPrimary 2 k k' (hk r)
    (fun (x : Ext (trivialZS (GS (k16S M))) N r) => ext_nsmul_eq_zero _ hk' r x) eℓ⟩

end Leaf

end ZInQ.Contrib.MilneII29Printed
