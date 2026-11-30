module

public import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImage

/-! Closed-support recovery on the actual odd complement.

For the closed immersion of the odd complement, Stacks Project Tag 04CA
(Proposition 59.46.4(2)) states that the direct image on abelian étale sheaves
is fully faithful. That is the only cited input here; it enters as the
`Full`/`Faithful` hypotheses. From it we prove that a sheaf whose
restriction to the full-support open vanishes is the direct image of its
inverse image, by checking stalks at geometric points of the open and of the
complement. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- Support recovery for an open immersion and a complementary closed map whose
direct image is fully faithful: if `G` restricts to zero on the open, the unit
`G ⟶ i_* i^* G` is an isomorphism. -/
theorem etale_unit_isIso_of_restriction_zero {U Z Y : Scheme.{u}} (j : U ⟶ Y)
    [IsOpenImmersion j] (i : Z ⟶ Y) (hcover : Set.range j ∪ Set.range i = Set.univ)
    (hi : ∀ H : EtaleAb Z, IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj
      ((etaleDirectImage i AddCommGrpCat.{u}).obj H)))
    [(etaleDirectImage i AddCommGrpCat.{u}).Full] [(etaleDirectImage i AddCommGrpCat.{u}).Faithful]
    (G : EtaleAb Y) (hG : IsZero ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj G)) :
    IsIso ((etaleInverseImageAdjunction i).unit.app G) := by
  let adj := etaleInverseImageAdjunction i
  let Ω : U ⊕ Z → Type u := Sum.elim (fun x => SeparableClosure (U.residueField x))
    (fun z => SeparableClosure (Z.residueField z))
  let _ : ∀ p, Field (Ω p) := fun p => match p with
    | .inl x => (inferInstance : Field (SeparableClosure (U.residueField x)))
    | .inr z => (inferInstance : Field (SeparableClosure (Z.residueField z)))
  let _ : ∀ p, IsSepClosed (Ω p) := fun p => match p with
    | .inl x => (inferInstance : IsSepClosed (SeparableClosure (U.residueField x)))
    | .inr z => (inferInstance : IsSepClosed (SeparableClosure (Z.residueField z)))
  let s : ∀ p, Spec (.of (Ω p)) ⟶ Y := fun p => match p with
    | .inl x => etaleResiduePoint U x ≫ j
    | .inr z => etaleResiduePoint Z z ≫ i
  have hs : ⋃ p, Set.range (s p) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    rw [Set.mem_iUnion]
    have hy : y ∈ Set.range j ∪ Set.range i := by rw [hcover]; trivial
    rcases hy with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · refine ⟨.inl x, default, ?_⟩
      change j (etaleResiduePoint U x default) = j x
      rw [etaleResiduePoint_apply]
    · refine ⟨.inr z, default, ?_⟩
      change i (etaleResiduePoint Z z default) = i z
      rw [etaleResiduePoint_apply]
  rw [((Scheme.isConservative_pointSmallEtale s hs).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}).isIso_iff]
  rintro ⟨Φ, ⟨p⟩⟩
  cases p with
  | inl x =>
    change IsIso ((Scheme.pointSmallEtale (etaleResiduePoint U x ≫ j)).sheafFiber.map
      (adj.unit.app G))
    exact (pointSmallEtale_sheafFiber_isZero j _ G hG).isIso
      (pointSmallEtale_sheafFiber_isZero j _ _ (hi _)) _
  | inr z =>
    change IsIso ((Scheme.pointSmallEtale (etaleResiduePoint Z z ≫ i)).sheafFiber.map
      (adj.unit.app G))
    let e := etaleInverseImageStalkIso i (etaleResiduePoint Z z)
    have hη : IsIso ((etaleInverseImage i).map (adj.unit.app G)) := by
      have : IsIso (adj.counit.app ((etaleInverseImage i).obj G)) := inferInstance
      have : IsIso (𝟙 ((etaleInverseImage i).obj G)) := IsIso.id _
      exact IsIso.of_isIso_fac_right (adj.left_triangle_components G)
    have : IsIso ((etaleInverseImage i ⋙
        (Scheme.pointSmallEtale (etaleResiduePoint Z z)).sheafFiber).map (adj.unit.app G)) := by
      rw [Functor.comp_map]
      infer_instance
    have h : (Scheme.pointSmallEtale (etaleResiduePoint Z z ≫ i)).sheafFiber.map
        (adj.unit.app G) = e.inv.app G ≫
          (etaleInverseImage i ⋙ (Scheme.pointSmallEtale (etaleResiduePoint Z z)).sheafFiber).map
            (adj.unit.app G) ≫
          e.hom.app ((etaleInverseImage i ⋙ etaleDirectImage i AddCommGrpCat.{u}).obj G) := by
      rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
    rw [h]
    infer_instance

open NumberField in
/-- Every point of `Spec 𝓞_K[1/2]` lies in the full-support open or in the
odd closed complement. -/
theorem katoFullOpen_union_oddClosed (K : Type u) [Field K] [NumberField K] (M : ℕ) [NeZero M] :
    Set.range (katoFullOpen K M) ∪ Set.range (oddClosedImmersion K M) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  let d := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K))))
  have hd : Function.Injective d := fun a b h =>
    PrimeSpectrum.localization_comap_injective (Localization.Away (2 : 𝓞 K))
      (Submonoid.powers (2 : 𝓞 K)) h
  have h2 : (2 : 𝓞 K) ∉ (d y).asIdeal := by
    intro h
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
      (IsLocalization.Away.algebraMap_isUnit (2 : 𝓞 K)))
  by_cases hM : (M : 𝓞 K) ∈ (d y).asIdeal
  · right
    have hp : d y ∈ oddClosedSupport K M := ⟨hM, h2⟩
    rw [← oddClosedQuotientMap_range] at hp
    obtain ⟨z, hz⟩ := hp
    refine ⟨z, hd ?_⟩
    change PrimeSpectrum.comap (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K)))
      (PrimeSpectrum.comap (oddClosedQuotientMap K M) z) = d y
    rw [← PrimeSpectrum.comap_comp_apply]
    exact hz
  · left
    have h2M : (2 : 𝓞 K) * (M : 𝓞 K) ∉ (d y).asIdeal := fun h =>
      ((d y).isPrime.mem_or_mem h).elim h2 hM
    have hp : d y ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (𝓞 K) (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) := by
      rw [PrimeSpectrum.localization_away_comap_range
        (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) ((2 : 𝓞 K) * (M : 𝓞 K))]
      exact h2M
    obtain ⟨x, hx⟩ := hp
    refine ⟨x, hd ?_⟩
    have hc := congrArg (fun φ => φ x) (katoFullOpen_comp K M)
    exact hc.trans hx

open NumberField in
/-- K16 closed-support recovery on the actual odd complement, from Stacks Tag
04CA (Proposition 59.46.4(2)): a sheaf on `Spec 𝓞_K[1/2]` with zero restriction
to `Spec 𝓞_K[1/(2M)]` is the direct image of its inverse image. -/
theorem katoOdd_unit_isIso_of_restriction_zero (K : Type u) [Field K] [NumberField K]
    (M : ℕ) [NeZero M]
    [(katoOddDirectImage K M).Full] [(katoOddDirectImage K M).Faithful]
    (G : EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))
    (hG : IsZero ((etaleOrdinaryRestriction (katoFullOpen K M) AddCommGrpCat.{u}).obj G)) :
    IsIso ((etaleInverseImageAdjunction (oddClosedImmersion K M)).unit.app G) :=
  etale_unit_isIso_of_restriction_zero (katoFullOpen K M) (oddClosedImmersion K M)
    (katoFullOpen_union_oddClosed K M) (katoOddDirectImage_zero_on_fullOpen K M) G hG

end ZInQ.Manuscript.RC.KatoSupport
