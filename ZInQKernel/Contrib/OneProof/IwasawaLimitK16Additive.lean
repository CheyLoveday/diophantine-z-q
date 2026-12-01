import ZInQKernel.Contrib.OneProof.KatoEtaleK16Naturality

/-!
# Lane L3, edition 3: the K16 ladder is additive

The coefficient-reduction lane's functor `katoK16Ladder K` sends an abelian étale sheaf `F` on
`U = Spec 𝓞_K[1/(2M)]` to the canonical K16 sequence
`H²(Y, j_* F) ⟶ H²(U, F) ⟶ H²(⨁_v RΓ(Spec K^h_v, tU_v^* F))`. This file proves that the three
term functors `katoK16H2Y`, `katoK16H2U`, `katoK16H2Loc` and the ladder functor itself are
additive. Consequently, a ring acting on `F` by sheaf endomorphisms acts on every term of the
sequence, and the maps of the sequence are linear for that action (see
`IwasawaLimitK16Induced.lean`).

The only new ingredients are the additivity of the degree-zero functor
(`k16DegreeZeroFunctor_additive`) and of the local functor (`k16LadderLocalFunctor_additive`);
the rest is composition of additive functors already available (direct image, localization to
the derived category, derived global sections, the inclusion of `D⁺` into `D`, homology).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.IwasawaLimit

open ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

theorem k16DegreeZeroMap_add (X : Scheme.{u}) {F G : EtaleAb X} (a b : F ⟶ G) :
    etaleSheafInDegreeZeroMap X (a + b) =
      etaleSheafInDegreeZeroMap X a + etaleSheafInDegreeZeroMap X b := by
  ext1
  exact (CochainComplex.singleFunctor (EtaleAb X) 0).map_add

instance k16DegreeZeroFunctor_additive (X : Scheme.{u}) :
    (etaleK16DegreeZeroFunctor X).Additive where
  map_add {_ _ a b} := k16DegreeZeroMap_add X a b

section OddPlaces

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]

instance k16LadderH2Y_additive : (katoK16H2Y K (M := M)).Additive := by
  unfold katoK16H2Y
  infer_instance

instance k16LadderH2U_additive : (katoK16H2U K (M := M)).Additive := by
  unfold katoK16H2U
  infer_instance

theorem k16LadderLocalMap_add
    {F G : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))}
    (a b : F ⟶ G) :
    katoK16LocalMap K (M := M) (a + b) = katoK16LocalMap K a + katoK16LocalMap K b := by
  apply biproduct.hom_ext
  intro v
  simp only [katoK16LocalMap, biproduct.map_π, Preadditive.add_comp, Preadditive.comp_add,
    Functor.map_add, k16DegreeZeroMap_add]

instance k16LadderLocalFunctor_additive : (katoK16LocalFunctor K (M := M)).Additive where
  map_add {_ _ a b} := k16LadderLocalMap_add K a b

instance k16LadderH2Loc_additive : (katoK16H2Loc K (M := M)).Additive := by
  unfold katoK16H2Loc
  infer_instance

/-- **The K16 ladder functor is additive.** -/
instance k16Ladder_additive : (katoK16Ladder K (M := M)).Additive where
  map_add {F G a b} := by
    apply ComposableArrows.hom_ext₂
    · dsimp only [ComposableArrows.app']
      rw [NatTrans.app_add]
      exact (katoK16H2Y K (M := M)).map_add
    · dsimp only [ComposableArrows.app']
      rw [NatTrans.app_add]
      exact (katoK16H2U K (M := M)).map_add
    · dsimp only [ComposableArrows.app']
      rw [NatTrans.app_add]
      exact (katoK16H2Loc K (M := M)).map_add

end OddPlaces

end ZInQ.Manuscript.RC.IwasawaLimit
