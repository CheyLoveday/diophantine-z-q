import ZInQKernel.Contrib.OneProof.ZeroPreservingLN.OfPushforward
import ZInQKernel.Contrib.OneProof.PicDictionary
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_forall_isAffineOpen
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_bijective_appTop_morphismRestrict
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_forall_isMaximal
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing
import ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected

/-!
# `𝒪_S ≅ p_*𝒪_X`, and `milneZeroPreservingHomLN`

`ZInQ.Contrib.MumfordRigidity.PushforwardStructureSheaf`: for `p : X → S` proper, smooth and geometrically connected
over a locally noetherian `S`, the map `p^# : Γ(S, U) → Γ(X, p⁻¹U)` is bijective for every open `U`.

Proof, from the vendored theorems of the Fermat's Last Theorem development (`ZInQKernel.Contrib.ProperPushforward`):
* it suffices to treat affine `U` (`bijective_app_of_forall_isAffineOpen`), and then the restriction `p⁻¹U → U`
  (`bijective_app_of_bijective_appTop_morphismRestrict`), composed with `U ≅ Spec Γ(S, U)`; `Γ(S, U)` is noetherian;
* over `Spec R` with `R` noetherian, it suffices to treat the localizations at maximal ideals
  (`bijective_appTop_of_forall_isMaximal`);
* over a noetherian local ring, `p` proper and flat, it suffices to treat the closed fibre
  (`bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing`);
* over a field: `H⁰` of a universally closed, geometrically reduced (smooth) and geometrically connected scheme
  (`bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected`).

With the product reduction of `ZInQKernel.Contrib.OneProof.ZeroPreservingLN.OfPushforward` this proves
`Y3Buzzard.ZeroPreservingIsHomLN` (`zeroPreservingIsHomLN_proof`).
-/

open CategoryTheory Limits AlgebraicGeometry

namespace Y3Buzzard.ZeroPreservingLN

/-- `𝒪 ≅ p_*𝒪` on global sections over a noetherian local ring. -/
theorem bijective_appTop_of_isLocalRing {X : Scheme.{0}} {A : CommRingCat.{0}} [IsNoetherianRing A]
    [IsLocalRing A] (p : X ⟶ Spec A) [IsProper p] [Smooth p] [GeometricallyConnected p] :
    Function.Bijective p.appTop := by
  refine AlgebraicGeometry.bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing p ?_
  let q := pullback.snd p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A))))
  have : GeometricallyReduced q := PicDict.geometricallyReduced_of_smooth _
  let _ : Field (A ⧸ IsLocalRing.maximalIdeal A) := Ideal.Quotient.field _
  exact AlgebraicGeometry.bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected
    (K := A ⧸ IsLocalRing.maximalIdeal A) q

/-- `𝒪 ≅ p_*𝒪` on global sections over the spectrum of a noetherian ring. -/
theorem bijective_appTop_of_isNoetherianRing {X : Scheme.{0}} {R : CommRingCat.{0}} [IsNoetherianRing R]
    (q : X ⟶ Spec R) [IsProper q] [Smooth q] [GeometricallyConnected q] : Function.Bijective q.appTop := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated q
  refine AlgebraicGeometry.bijective_appTop_of_forall_isMaximal q fun P _ => ?_
  have : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.instIsNoetherianRingLocalization P.primeCompl
  exact bijective_appTop_of_isLocalRing (A := CommRingCat.of (Localization.AtPrime P)) _

/-- **`𝒪_S ≅ p_*𝒪_X`** for `p` proper, smooth and geometrically connected over a locally noetherian `S`. -/
theorem pushforwardStructureSheaf : ZInQ.Contrib.MumfordRigidity.PushforwardStructureSheaf := by
  intro S X p _ _ _ _ U
  refine AlgebraicGeometry.bijective_app_of_forall_isAffineOpen p (fun V hV => ?_) U
  refine AlgebraicGeometry.bijective_app_of_bijective_appTop_morphismRestrict p V ?_
  have : IsNoetherianRing Γ(S, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let e := hV.isoSpec
  have hR : MorphismProperty.RespectsIso (C := Scheme) @GeometricallyConnected := by
    rw [GeometricallyConnected.eq_geometrically]; infer_instance
  have : GeometricallyConnected ((p ∣_ V) ≫ e.hom) :=
    (MorphismProperty.cancel_right_of_respectsIso @GeometricallyConnected (p ∣_ V) e.hom).2 inferInstance
  have h := bijective_appTop_of_isNoetherianRing ((p ∣_ V) ≫ e.hom)
  rw [Scheme.Hom.comp_appTop] at h
  have : IsIso (e.hom.appTop ≫ (p ∣_ V).appTop) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  have : IsIso e.hom.appTop := Scheme.Hom.instIsIsoCommRingCatApp e.hom ⊤
  have : IsIso (p ∣_ V).appTop := IsIso.of_isIso_comp_left e.hom.appTop _
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

/-- **`milneZeroPreservingHomLN`**: over a locally noetherian base, a morphism of FECs preserving the identity is a
monoid homomorphism. -/
theorem zeroPreservingIsHomLN_proof : Y3Buzzard.ZeroPreservingIsHomLN :=
  zeroPreservingIsHomLN_of_pushforward pushforwardStructureSheaf

end Y3Buzzard.ZeroPreservingLN
