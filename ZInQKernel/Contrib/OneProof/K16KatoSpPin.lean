import ZInQKernel.Contrib.OneProof.K16KatoLvl0Dy

/-!
# The Iwasawa action on Kato's levels: pinning the direction

For the natural global module `katoNAHMod` (C2's natural `Λ`-action, `Λ = fullIwasawaRing`; the
`KatoLam`-structure is the one through `katoFullEquiv`):

* `katoKOTheta_fullFiveLim`: the image of `[5] = katoFullEquiv (1 + X)` (`fullFiveLim`) in
  `ℤ/2^m[G_n]` is `[5]`.
* **`katoNAH_single_lvl`**: an element `l` of `Λ` with image `[γ]` in `ℤ/2^m[G_n]` acts on Kato's
  level `(n, m)` as the natural action `katoKOActK σ_γ⁻¹`, `σ_γ = (deltaCChi n).symm γ`
  (`σ_γ(ζ_{2^{n+2}}) = ζ_{2^{n+2}}^γ`);
* **`katoNAH_single_psiIso`**: in the Shapiro coefficient form (`katoKOPsiIso n`), it is
  `H¹` of the translation `f ↦ (x ↦ f (σ_γ⁻¹ x))` (`galCoindTensorTranslate σ_γ⁻¹`).
* `katoNAH_five_lvl`: in particular `(1 + X) • y` at level `(n, m)` is `katoKOActK σ_5⁻¹ (y_{n,m})`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

theorem katoKOGroupRed_fullFive {n k : ℕ} (h : n ≤ k) : katoKOGroupRed h (fullFive k) = fullFive n := by
  apply Units.ext
  change ZMod.castHom (katoKO_dvd_group h) (ZMod (2 ^ (n + 2))) ((fullFive k : FullGroup k) :
    ZMod (2 ^ (k + 2))) = ((fullFive n : FullGroup n) : ZMod (2 ^ (n + 2)))
  rw [coe_fullFive, coe_fullFive, map_ofNat]

/-- The image of `[5]` in `ℤ/2^m[G_n]` is `[5]`. -/
theorem katoKOTheta_fullFiveLim (n m : ℕ) :
    katoKOTheta n m fullFiveLim = MonoidAlgebra.single (fullFive n) 1 := by
  rw [katoKOTheta]
  change katoKORed (max n m) n m (le_max_left n m) (le_max_right n m)
    (MonoidAlgebra.of (ZMod (2 ^ (max n m))) (FullGroup (max n m)) (fullFive (max n m))) = _
  rw [MonoidAlgebra.of_apply, katoKORed_single, katoKOGroupRed_fullFive, map_one]

variable (M : ℕ) [NeZero M] (q : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  {t : ∀ m, A (m + 1) ⟶ A m} (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **An element with image `[γ]` acts on Kato's level `(n, m)` as `katoKOActK σ_γ⁻¹`.** -/
theorem katoNAH_single_lvl (l : fullIwasawaRing) (n m : ℕ) (γ : FullGroup n)
    (hl : katoKOTheta n m l = MonoidAlgebra.single γ 1) (x : katoNAHMod M q t hA) :
    ((l • x : katoNAHMod M q t hA) : katoKOH M q A t).1 n m =
      (katoKOActK M q n ((deltaCChi n).symm γ)⁻¹ ((katoKOSheaf M).obj (A m))).hom
        ((x : katoKOH M q A t).1 n m) := by
  change katoKOLevelAct m (katoKOLevel_torsion M q hA n m) (katoNAKatoG M q A n m)
      (katoKOTheta n m l) _ = _
  rw [hl, katoKOLevelAct_of, katoNAKatoG_apply]

/-- **In the Shapiro coefficient form**: the translation by `σ_γ⁻¹`. -/
theorem katoNAH_single_psiIso (l : fullIwasawaRing) (n m : ℕ) (γ : FullGroup n)
    (hl : katoKOTheta n m l = MonoidAlgebra.single γ 1) (x : katoNAHMod M q t hA) :
    (katoKOPsiIso M q n (A m)).hom (((l • x : katoNAHMod M q t hA) : katoKOH M q A t).1 n m) =
      ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n)
          ((deltaCChi n).symm γ)⁻¹).app (A m)))).hom
        ((katoKOPsiIso M q n (A m)).hom ((x : katoKOH M q A t).1 n m)) := by
  rw [katoNAH_single_lvl M q hA l n m γ hl]
  have h := congrArg (fun F => F.hom ((x : katoKOH M q A t).1 n m))
    (katoKOPsiIso_action M q n ((deltaCChi n).symm γ)⁻¹ (A m))
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
  exact h

/-- **`[5] = katoFullEquiv (1 + X)` acts on Kato's level `(n, m)` as `katoKOActK σ_5⁻¹`.** -/
theorem katoNAH_five_lvl (n m : ℕ) (x : katoNAHMod M q t hA) :
    ((katoFullEquiv (1 + PowerSeries.X) • x : katoNAHMod M q t hA) : katoKOH M q A t).1 n m =
      (katoKOActK M q n ((deltaCChi n).symm (fullFive n))⁻¹ ((katoKOSheaf M).obj (A m))).hom
        ((x : katoKOH M q A t).1 n m) := by
  rw [katoFullEquiv_one_add_X]
  exact katoNAH_single_lvl M q hA fullFiveLim n m (fullFive n) (katoKOTheta_fullFiveLim n m) x

end ZInQ.Manuscript.RC.KatoSupport
