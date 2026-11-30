import ZInQKernel.Contrib.OneProof.KatoEtaleR1BaseChange
import ZInQKernel.Contrib.OneProof.KatoEtaleR1Split
import ZInQKernel.Contrib.OneProof.KatoEtaleR1Trivialize
import ZInQKernel.Contrib.OneProof.KatoEtaleR1Reflect
import ZInQKernel.Contrib.OneProof.KatoEtaleR1ShapiroSquare

/-! # Exactness of the direct image along a finite étale morphism

For a finite étale `R`-algebra `S` of constant rank, the direct image along
`π = Spec S ⟶ Spec R` preserves epimorphisms of abelian étale sheaves
(`etaleR1DirectImage_preservesEpi_of_finiteEtale`). Proof: choose an étale surjective
`ρ : V ⟶ Spec R` with `V ×_{Spec R} Spec S ≅ ∐_{Fin n} V` over `V`
(`etaleR1_exists_split_cover`); by étale base change `ρ^{-1} π_* ≅ πV_* ρ'^{-1}`
(`etaleR1DirectImageBaseChange`), the direct image along the split map preserves
epimorphisms (`etaleR1DirectImage_preservesEpi_of_split`), restriction along an étale map
preserves epimorphisms, and epimorphisms descend along the surjective `ρ`
(`etaleR1_epi_of_inverseImage_epi`). Over a domain the rank is constant
(`etaleR1_rankAtStalk_const`). Consequently the Shapiro isomorphism `etaleR1Shapiro` exists for
such `π` (Stacks 03SH: "the vanishing of the higher direct images (Proposition 59.55.2)"). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- Restriction along an étale map preserves epimorphisms (it is a left adjoint). -/
theorem etaleR1OrdinaryRestriction_map_epi {V U : Scheme.{u}} (ρ : V ⟶ U) [Etale ρ]
    {G G' : EtaleAb U} (φ : G ⟶ G') [Epi φ] :
    Epi ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).map φ) := by
  have := (etaleOrdinaryRestrictionAdjunction ρ AddCommGrpCat.{u}).isLeftAdjoint
  infer_instance

/-- **Exactness of a finite étale direct image.** -/
theorem etaleR1DirectImage_preservesEpi_of_finiteEtale {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] [Module.Finite R S] {n : ℕ}
    (hn : Module.rankAtStalk (R := R) S = n) :
    (etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap R S))) AddCommGrpCat.{u}).PreservesEpimorphisms where
  preserves {G G'} φ _ := by
    obtain ⟨V, ρ, hρ, hρs, σ, hσ, hiso⟩ := etaleR1_exists_split_cover hn
    let π := Spec.map (CommRingCat.ofHom (algebraMap R S))
    have hsplit := etaleR1DirectImage_preservesEpi_of_split (pullback.fst ρ π) σ hσ hiso
    have hpb : IsPullback (pullback.snd ρ π) (pullback.fst ρ π) π ρ :=
      (IsPullback.of_hasPullback ρ π).flip
    let e := etaleR1DirectImageBaseChange π ρ (pullback.snd ρ π) (pullback.fst ρ π) hpb
    have h1 : Epi ((etaleOrdinaryRestriction (pullback.snd ρ π) AddCommGrpCat.{u}).map φ) :=
      etaleR1OrdinaryRestriction_map_epi _ φ
    have h2 : Epi ((etaleDirectImage (pullback.fst ρ π) AddCommGrpCat.{u}).map
        ((etaleOrdinaryRestriction (pullback.snd ρ π) AddCommGrpCat.{u}).map φ)) :=
      (etaleDirectImage (pullback.fst ρ π) AddCommGrpCat.{u}).map_epi _
    have h3 : Epi ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).map
        ((etaleDirectImage π AddCommGrpCat.{u}).map φ)) := by
      have hn' := NatIso.naturality_2 e φ
      dsimp only [Functor.comp_map] at hn'
      rw [← hn']
      infer_instance
    have h4 : Epi ((etaleInverseImage ρ).map ((etaleDirectImage π AddCommGrpCat.{u}).map φ)) := by
      have hn' := NatIso.naturality_1 (etaleK16RestrictionIso ρ)
        ((etaleDirectImage π AddCommGrpCat.{u}).map φ)
      rw [← hn']
      infer_instance
    exact etaleR1_epi_of_inverseImage_epi ρ _ h4

/-- The same over a domain, where the rank is automatically constant. -/
theorem etaleR1DirectImage_preservesEpi_of_finiteEtale_domain {R S : Type u} [CommRing R]
    [IsDomain R] [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.Finite R S] :
    (etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap R S))) AddCommGrpCat.{u}).PreservesEpimorphisms := by
  obtain ⟨n, hn⟩ := etaleR1_rankAtStalk_const (R := R) (S := S)
  exact etaleR1DirectImage_preservesEpi_of_finiteEtale hn

end ZInQ.Manuscript.RC.KatoSupport
