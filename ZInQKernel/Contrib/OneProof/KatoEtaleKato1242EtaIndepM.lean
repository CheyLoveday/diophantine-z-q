import ZInQKernel.Contrib.OneProof.KatoEtaleKato1242Eta

/-! # The generic point of `Y_n = Spec 𝓞_{K_n}[1/2]` does not depend on `M`

`katoKFEtaY n M = k16GenericPoint (K_n) M ≫ katoFullOpen (K_n) M` is the composite
`Spec K_n ⟶ Spec 𝓞_{K_n}[1/(2M)] ⟶ Spec 𝓞_{K_n}[1/2]` of the maps induced by the canonical ring maps
`𝓞_{K_n}[1/2] ⟶ 𝓞_{K_n}[1/(2M)] ⟶ K_n`. Their composite is the canonical map `𝓞_{K_n}[1/2] ⟶ K_n`
(both restrict to the inclusion `𝓞_{K_n} ⟶ K_n`), so the generic point does not depend on `M`.

* `katoEtaIndepGen K`: `Spec K ⟶ Spec 𝓞_K[1/2]`, induced by the localization map
  `𝓞_K[1/2] ⟶ K` (`IsLocalization.Away.lift`); `M` does not occur.
* **`katoEtaIndep_comp`**: `k16GenericPoint K M hM ≫ katoFullOpen K M = katoEtaIndepGen K`.
* **`katoKFEtaY_eq`**: `katoKFEtaY n M = katoKFEtaYFix n` (`katoKFEtaYFix n = katoEtaIndepGen K_n`).
* **`katoKFEtaY_indep_M`**: `katoKFEtaY n M = katoKFEtaY n M'`.
* `katoEtaSheaf_indep_M`, `katoEtaLevel_indep_M`: the coefficient sheaves `(η_n ≫ j_n)_* Res(-)`
  and Kato's levels `H^q(Y_n, (η_n ≫ j_n)_* Res A_m)` do not depend on `M`. -/

open AlgebraicGeometry CategoryTheory NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois

/-- `2` is a unit in a number field. -/
theorem katoEtaIndep_isUnit_two (K : Type) [Field K] [NumberField K] :
    IsUnit (algebraMap (𝓞 K) K 2) := by
  rw [map_ofNat]
  exact two_ne_zero.isUnit

/-- The generic point `Spec K ⟶ Spec 𝓞_K[1/2]`, from the localization map `𝓞_K[1/2] ⟶ K`. -/
def katoEtaIndepGen (K : Type) [Field K] [NumberField K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))) :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (2 : 𝓞 K) (katoEtaIndep_isUnit_two K)))

/-- **`Spec K ⟶ Spec 𝓞_K[1/(2M)] ⟶ Spec 𝓞_K[1/2]` is the generic point of `Spec 𝓞_K[1/2]`.** -/
theorem katoEtaIndep_comp (K : Type) [Field K] [NumberField K] (M : ℕ) (hM : M ≠ 0) :
    k16GenericPoint K M hM ≫ katoFullOpen K M = katoEtaIndepGen K := by
  unfold katoFullOpen k16GenericPoint katoEtaIndepGen
  rw [← Spec.map_comp]
  congr 1
  ext1
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 K))
  ext x
  delta katoFullRingMap
  simp [IsLocalization.Away.awayToAwayRight_eq]

/-- The generic point of `Y_n = Spec 𝓞_{K_n}[1/2]`, with no `M`. -/
def katoKFEtaYFix (n : ℕ) : Spec (CommRingCat.of (Kn n)) ⟶ katoTowYn n :=
  katoEtaIndepGen (Kn n)

/-- **`katoKFEtaY n M` is the generic point `katoKFEtaYFix n`.** -/
theorem katoKFEtaY_eq (n M : ℕ) [NeZero M] : katoKFEtaY n M = katoKFEtaYFix n :=
  katoEtaIndep_comp (Kn n) M (NeZero.ne M)

/-- **`katoKFEtaY n M` does not depend on `M`.** -/
theorem katoKFEtaY_indep_M (n M M' : ℕ) [NeZero M] [NeZero M'] :
    katoKFEtaY n M = katoKFEtaY n M' :=
  (katoKFEtaY_eq n M).trans (katoKFEtaY_eq n M').symm

/-- Kato's coefficient sheaves `(η_n ≫ j_n)_* Res(-)` do not depend on `M`. -/
theorem katoEtaSheaf_indep_M (n M M' : ℕ) [NeZero M] [NeZero M'] :
    katoEtaSheaf M n = katoEtaSheaf M' n :=
  congrArg (fun f => katoGBRes n ⋙ galoisSheaf f katoGTOmega) (katoKFEtaY_indep_M n M M')

/-- Kato's levels `H^q(Y_n, (η_n ≫ j_n)_* Res A_m)` do not depend on `M`. -/
theorem katoEtaLevel_indep_M (M M' : ℕ) [NeZero M] [NeZero M'] (q : ℕ)
    (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (n m : ℕ) :
    katoEtaLevel M q A n m = katoEtaLevel M' q A n m :=
  congrArg (fun F => (katoEtaHqYn q n).obj (F.obj (A m))) (katoEtaSheaf_indep_M n M M')

end ZInQ.Manuscript.RC.KatoSupport
