import ZInQKernel.Contrib.OneProof.SerreRigidityZ30.Leaves
import ZInQKernel.Contrib.OneProof.BuzzardXDV15
import ZInQKernel.Contrib.OneProof.BuzzardFrameRepTorsor5
import ZInQKernel.Contrib.OneProof.Y3FullThreeRepZ30.FrameModuli

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LeafQM LeafQM.AV
open scoped CategoryTheory.Obj
namespace Y3Buzzard

/-!
# Buzzard's Lemma 2.2 at `N = 5` from the rows of Thm 2.1 / Cor. 2.3

`Y3Buzzard.buzzardLemma22Full5_of_xdv15` derives the row `BuzzardLemma22Full5` from the rows
`XDV15.BuzzardXDV15Lit` (Buzzard, Thm 2.1 and Cor. 2.3, at `V₁(5)`), `MilneProp207 5` and
`MilneRem84`. Over an algebraically closed field `k` with `30 ≠ 0`, `k` is a `ℤ[1/30]`-scheme. A
generator `P` of the 5-torsion over `k` makes `(A, P)` an object of the level-5 frame moduli
problem `moduli5`, the live chain's datum; an automorphism `θ` fixing `P` gives a second comparison
map `θ ≫ h` beside the comparison map `h`, and the uniqueness of comparison maps forces `θ = 1`.
-/

attribute [local instance] FEC.grp

namespace RowsEga1757Bz22

-- Adapted from ZInQKernel/Contrib/OneProof/BuzzardFrameRepTorsor5/FrameRepM.lean:481-512 (the
-- proof block of `Y3Buzzard.LevelM.surjM`), at base e6069e194a2da33cc12cea022cdf60ec26f464c1.
/-- A point `Q` over a field generating the `M`-torsion (`IsGenAt`) is a generator in the sense of
`IsGen`, given that `ι(M)` is étale and that every geometric fibre has a generator. Only the first
clause of `IsGenAt` is used, together with the fact that the spectrum of a field has one point. -/
theorem isGen_of_isGenAt (M : ℕ) [NeZero M] {S : Scheme.{0}} (A : FEC S)
    (het : AlgebraicGeometry.Etale (A.iota (M : O))) (hF : LevelM.GeomFreeAtM M A)
    {k : Type} [Field k] (s : Spec (CommRingCat.of k) ⟶ S) (Q : Over.mk s ⟶ A.F)
    (hQ : IsGenAt M A s Q) : IsGen M A Q.left := by
  obtain ⟨hQ1, -⟩ := hQ
  have hQM : Q ≫ (Over.homMk (A.iota (M : O)) (A.iota_over _) : A.F ⟶ A.F) = 1 :=
    (hQ1 _).2 ⟨1, (_root_.mul_one _).symm⟩
  have hw : Q.left ≫ A.F.hom = s := Over.w Q
  have hQt : Q.left ≫ A.iota (M : O) = (Q.left ≫ A.F.hom) ≫ torsZeroL A :=
    ((comp_iota_eq_one_iff A Q _).1 hQM).trans
      (congrArg (fun t => t ≫ torsZeroL A) hw.symm)
  obtain ⟨g, hg⟩ := (torsChar A M _ Q.left).2 ((torsPow_eq_one_iff A Q.left M).2 hQt)
  have hall : ∀ (t : ↥(Spec (CommRingCat.of k))) (a : O),
      ¬ (∃ b : O, a = (M : O) * b) → g t ∉ LevelM.KM M A a := by
    intro t a ha hK
    apply ha
    have hr : Set.range ⇑g ⊆ LevelM.KM M A a := by
      rintro _ ⟨t', rfl⟩
      have htt : t' = t := by
        have key : ∀ q : PrimeSpectrum k, q.asIdeal = ⊥ := fun q =>
          (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
        exact PrimeSpectrum.ext ((key t').trans (key t).symm)
      rw [htt]
      exact hK
    have hcond := (LevelM.range_sub_KM_iff M A het g a).1 hr
    have heq := (LevelM.geom_cond_iff M A g Q.left hg (𝟙 _) a).1
      (by simpa only [Category.id_comp] using hcond)
    have heq' : Q.left ≫ A.iota a = (Over.mk s).hom ≫ torsZeroL A := by
      have e := heq
      simp only [Category.id_comp] at e
      exact e.trans (congrArg (fun t => t ≫ torsZeroL A) hw)
    exact (hQ1 a).1 ((comp_iota_eq_one_iff A Q a).2 heq')
  exact LevelM.isGen_of_lift M A het hF g Q.left hg hall

end RowsEga1757Bz22

/-- Buzzard's Lemma 2.2 at `N = 5` (the row `BuzzardLemma22Full5`), derived from the rows of
Buzzard's Thm 2.1 and Cor. 2.3 at `V₁(5)` (`XDV15.BuzzardXDV15Lit`), Milne's Prop. 20.7 at `n = 5`
and Milne's Remark 8.4. The hypotheses `IsAlgClosed k`, `Function.Injective A.iota` and
`IsMonHom θ.hom` of the row are not used. -/
theorem buzzardLemma22Full5_of_xdv15 (hL : XDV15.BuzzardXDV15Lit) (hM5 : MilneProp207 5)
    (hR : MilneRem84) : BuzzardLemma22Full5 := by
  intro k _ _ h30 A _ θ _ hθι P hP hPθ
  have hu : IsUnit (Int.castRingHom k (30 : ℤ)) := by
    rw [map_ofNat]
    exact isUnit_iff_ne_zero.2 h30
  let φ : Spec (CommRingCat.of k) ⟶ Z30Base :=
    Spec.map (CommRingCat.ofHom
      (IsLocalization.Away.lift (30 : ℤ) (g := Int.castRingHom k) hu))
  let Sφ : Over Z30Base := Over.mk φ
  let M5 := moduli5 (b1Prime_of_literal hL hM5 (geomCard5_of_rem84 hR))
    (buzzardFrameRepTorsor5_of_milne hM5 (geomCard5_of_rem84 hR))
  have hsec : P.left ≫ A.F.hom = 𝟙 Sφ.left := Over.w P
  have hgen : IsGen 5 A P.left :=
    RowsEga1757Bz22.isGen_of_isGenAt 5 A (hM5 Sφ A).2
      (fun k' _ _ s => geomFree5_of_card (geomCard5_of_rem84 hR) Sφ A k' s) (𝟙 _) P hP
  obtain ⟨g, ⟨h, hpb, hlin, hP'⟩, -⟩ := M5.rep Sφ A P.left hsec hgen
  have hw : θ.hom.left ≫ A.F.hom = A.F.hom := Over.w θ.hom
  have hpb' : IsPullback (θ.hom.left ≫ h) A.F.hom M5.A.F.hom g.left := by
    have h1 : IsPullback θ.hom.left A.F.hom A.F.hom (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [hw, Category.comp_id]⟩
    simpa only [Category.id_comp] using h1.paste_horiz hpb
  have hlin' : ∀ a : O, A.iota a ≫ θ.hom.left ≫ h = (θ.hom.left ≫ h) ≫ M5.A.iota a := by
    intro a
    rw [← Category.assoc, hθι a, Category.assoc, hlin a, Category.assoc]
  have hP'' : P.left ≫ θ.hom.left ≫ h = g.left ≫ M5.P := by
    rw [← Category.assoc, ← Over.comp_left, hPθ, hP']
  have heq := M5.huniq Sφ A P.left hsec hgen g h (θ.hom.left ≫ h) ⟨hpb, hlin, hP'⟩
    ⟨hpb', hlin', hP''⟩
  have hid : 𝟙 _ = θ.hom.left :=
    hpb.hom_ext (by rw [Category.id_comp]; exact heq) (by rw [Category.id_comp, hw])
  exact Over.OverMorphism.ext (by rw [Over.id_left]; exact hid.symm)

end Y3Buzzard
