import ZInQKernel.Contrib.OneProof.KatoEtaleNbhdDerivedStalk
import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointTrait
import ZInQKernel.Contrib.OneProof.KatoEtaleIteratedStrictHens
import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImageComp
import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityM4

/-! Stalk acyclicity at the closed point of the henselian trait.

Let `R^h` be the henselization of the local ring at a deleted odd place, `T = Spec R^h`,
`j_T : Spec Frac(R^h) ⟶ T` the generic point and `t_U : Spec Frac(R^h) ⟶ U` the map to the
full-support open. For an injective abelian étale sheaf `I` on `U` and `n ≥ 1`, the stalk of
`R^n j_{T*} (t_U^* I)` at the closed point of `T` vanishes
(`katoClosedPoint_stalkAcyclic`).

Proof: at the geometric point given by a separable closure `Ω` of the residue field, the stalk is
`colim_V H^n(V ×_T Spec Frac(R^h), t_U^* I)` over pointed affine étale neighbourhoods `V`
(`nbhdDerivedDirectImageStalkIsoCohomologyPresheaf`). These base changes present
`Y = Spec Frac(R^{sh}_Ω)` over `Spec Frac(R^h)` (`nbhdProPresentation`, `nbhdBaseChangeIso`), so by
continuity in all degrees the colimit is `H^n(Y, p'^* t_U^* I)` (`etaleContinuityComparisonIso`).
Since `p'^* t_U^* I ≅ p^* I` for the map `p : Y ⟶ U` (`etaleInverseImageComp`,
`katoHensGeneric_comp`), which is presented by affine étale `U`-schemes
(`katoOddPlaceProPresentation`), this group vanishes by the acyclicity lemma
(`etaleInverseImage_injective_subsingleton_H`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField IsLocalRing
  StrictHenselization

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

noncomputable local instance closedPointAcyclicDerivedCat (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  HasDerivedCategory.standard _

/-- Sheaf cohomology groups of isomorphic sheaves: subsingleton-ness transfers. -/
theorem katoClosedPt_sheafH_subsingleton_of_iso {X : Scheme.{u}}
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G) (n : ℕ)
    [Subsingleton (Sheaf.H G n)] : Subsingleton (Sheaf.H F n) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : Sheaf.H F n,
      (z.comp (Abelian.Ext.mk₀ e.hom) (add_zero n)).comp (Abelian.Ext.mk₀ e.inv) (add_zero n) =
        z := by
    intro z
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, e.hom_inv_id,
      Abelian.Ext.comp_mk₀_id]
  rw [← key x, ← key y, Subsingleton.elim (x.comp (Abelian.Ext.mk₀ e.hom) (add_zero n))
    (y.comp (Abelian.Ext.mk₀ e.hom) (add_zero n))]

section Closed

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)

/-- Stalk acyclicity at a geometric point `Ω` of the closed point of `Spec R^h`, for an arbitrary
separably closed field `Ω` over the residue field, with compatible algebra structures. -/
theorem katoClosedPoint_nbhdStalk_isZero (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (katoOddPlaceLocalRing K v) Ω]
    [Algebra (Localization.Away (2 : 𝓞 K)) Ω]
    [IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω]
    [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
    [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]
    [Algebra (katoHensRing K v) Ω]
    (hpt : ∀ x : katoHensRing K v, algebraMap _ Ω x =
      algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω (toK x))
    (I : Sheaf (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))).smallEtaleTopology
      AddCommGrpCat.{u})
    [Injective I] (m : ℕ) (hm : 1 ≤ m) :
    IsZero ((Scheme.pointSmallEtale (nbhdGeomPoint (katoHensRing K v) Ω)).sheafFiber.obj
      ((DerivedCategory.Plus.homologyFunctor _ m).obj
        ((etaleDerivedDirectImage (katoHensOpen K v)).obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
            ((etaleInverseImage (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
              (katoOddPlaceStrict_modulus_ne_zero K v
                (ResidueField (katoOddPlaceLocalRing K v))))).obj I)))))) := by
  let ψ := strictHensMap (A := katoOddPlaceLocalRing K v)
    (ResidueField (katoOddPlaceLocalRing K v)) Ω
  have hψ : ∀ r, ψ (algebraMap (katoOddPlaceLocalRing K v) _ r) =
      algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω) r :=
    strictHensMap_algebraMap (A := katoOddPlaceLocalRing K v)
      (ResidueField (katoOddPlaceLocalRing K v)) Ω
  let e := strictIteratedEquiv (A := katoOddPlaceLocalRing K v)
    (ResidueField (katoOddPlaceLocalRing K v)) Ω hpt
  have he : ∀ x, e (algebraMap (katoHensRing K v) _ x) = ψ x :=
    strictIteratedEquiv_algebraMap (A := katoOddPlaceLocalRing K v)
      (ResidueField (katoOddPlaceLocalRing K v)) Ω hpt
  let q' := katoHensGenericMap K v Ω ψ hψ
  have h' := katoHens_isPushout K v Ω ψ hψ e he
  let P' := nbhdProPresentation Ω _ q' h'
  let tU := katoTraitGenericToFull K (FractionRing (katoHensRing K v))
    (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v)))
  let F := (etaleInverseImage tU).obj I
  have hS₀ : Subsingleton (Sheaf.H ((etaleInverseImage
      (Spec.map (CommRingCat.ofHom q') ≫ tU)).obj I) m) := by
    have hc : Spec.map (CommRingCat.ofHom q') ≫ tU =
        katoTraitGenericToFull K (FractionRing (katoOddPlaceStrict K v Ω))
          (katoOddPlaceStrict_modulus_ne_zero K v Ω) :=
      katoHensGeneric_comp K v Ω ψ hψ
    rw [hc]
    exact etaleInverseImage_injective_subsingleton_H (katoOddPlaceProPresentation K v Ω) I m hm
  have hS : Subsingleton (Sheaf.H ((etaleInverseImage (Spec.map (CommRingCat.ofHom q'))).obj F) m) :=
    katoClosedPt_sheafH_subsingleton_of_iso
      ((etaleInverseImageComp (Spec.map (CommRingCat.ofHom q')) tU).app I) m
  refine IsZero.of_iso (AddCommGrpCat.isZero_of_subsingleton _)
    (nbhdDerivedDirectImageStalkIsoCohomologyPresheaf Ω (katoHensOpen K v) F m ≪≫
      HasColimit.isoOfNatIso (Functor.isoWhiskerRight
        (NatIso.op (nbhdBaseChangeIso (FractionRing (katoHensRing K v)) Ω))
        (F.cohomologyPresheaf m)) ≪≫
      etaleContinuityComparisonIso P' F m)

/-- **Stalk acyclicity at the closed point.** For an injective abelian étale sheaf `I` on `U`
and `n ≥ 1`, the stalk of `R^n j_{T*} (t_U^* I)` at a point `y` of `T = Spec R^h` outside the
generic point vanishes. -/
theorem katoClosedPoint_stalkAcyclic (y : Spec (CommRingCat.of (katoHensRing K v)))
    (hy : y ∉ Set.range (katoHensOpen K v))
    (I : Sheaf (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))).smallEtaleTopology AddCommGrpCat.{u})
    (hI : Injective I) (n : ℤ) (hn : 1 ≤ n) :
    IsZero ((Scheme.pointSmallEtale (etaleResiduePoint _ y)).sheafFiber.obj
      ((DerivedCategory.homologyFunctor _ n).obj (DerivedCategory.Plus.ι.obj
        ((etaleDirectImage (katoHensOpen K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
            ((etaleInverseImage (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
              (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))).obj I))))))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hm : 1 ≤ m := by omega
  let φ := katoHensClosedResidueMap K v y hy
  let : Algebra (ResidueField (katoOddPlaceLocalRing K v))
      (SeparableClosure ((Spec (CommRingCat.of (katoHensRing K v))).residueField y)) :=
    φ.toAlgebra
  let : Algebra (katoOddPlaceLocalRing K v)
      (SeparableClosure ((Spec (CommRingCat.of (katoHensRing K v))).residueField y)) :=
    (φ.comp (algebraMap (katoOddPlaceLocalRing K v)
      (ResidueField (katoOddPlaceLocalRing K v)))).toAlgebra
  let : Algebra (Localization.Away (2 : 𝓞 K))
      (SeparableClosure ((Spec (CommRingCat.of (katoHensRing K v))).residueField y)) :=
    ((algebraMap (katoOddPlaceLocalRing K v)
      (SeparableClosure ((Spec (CommRingCat.of (katoHensRing K v))).residueField y))).comp
        (algebraMap (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v))).toAlgebra
  let : Algebra (katoHensRing K v)
      (SeparableClosure ((Spec (CommRingCat.of (katoHensRing K v))).residueField y)) :=
    (φ.comp toK).toAlgebra
  have : IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v)
      (SeparableClosure ((Spec (CommRingCat.of (katoHensRing K v))).residueField y)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v))
      (SeparableClosure ((Spec (CommRingCat.of (katoHensRing K v))).residueField y)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [etaleResiduePoint_katoHens_eq K v y hy]
  exact katoClosedPoint_nbhdStalk_isZero K v
    (SeparableClosure ((Spec (CommRingCat.of (katoHensRing K v))).residueField y))
    (fun _ => rfl) I m hm

end Closed

end ZInQ.Manuscript.RC.KatoSupport
