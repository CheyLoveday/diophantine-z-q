import ZInQKernel.Contrib.OneProof.RowsEga1757Bz22.BuzzardLemma22
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LeafQM LeafQM.AV
open scoped CategoryTheory.Obj
namespace Y3Buzzard.RowsCheck
open Y3Buzzard
attribute [local instance] FEC.grp
/-- Buzzard's Lemma 2.2 at `N = 5` (the row `BuzzardLemma22Full5`), derived from the rows of
Buzzard's Thm 2.1 and Cor. 2.3 at `V₁(5)` (`XDV15.BuzzardXDV15Lit`), Milne's Prop. 20.7 at `n = 5`
and Milne's Remark 8.4. The hypotheses `IsAlgClosed k`, `Function.Injective A.iota` and
`IsMonHom θ.hom` of the row are not used. -/
theorem checkNoAlgClosed (hL : XDV15.BuzzardXDV15Lit) (hM5 : MilneProp207 5)
    (hR : MilneRem84) : ∀ (k : Type) [Field k], (30 : k) ≠ 0 →
    ∀ (A : FEC (Spec (CommRingCat.of k))),
      ∀ θ : A.F ≅ A.F,
        (∀ a : O, A.iota a ≫ θ.hom.left = θ.hom.left ≫ A.iota a) →
        ∀ P : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.F, IsGenAt 5 A (𝟙 _) P →
          P ≫ θ.hom = P → θ.hom = 𝟙 A.F := by
  intro k _ h30 A θ hθι P hP hPθ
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
    Y3Buzzard.RowsEga1757Bz22.isGen_of_isGenAt 5 A (hM5 Sφ A).2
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

end Y3Buzzard.RowsCheck
