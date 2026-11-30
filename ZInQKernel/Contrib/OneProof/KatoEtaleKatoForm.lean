import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisBridge
import Mathlib.CategoryTheory.Filtered.Final

/-! # Statement-level glue: Kato's tower and Kato's coefficient sheaves

* `katoKFShiftLimitIso`: for an inverse system `G : ℕᵒᵖ ⥤ C`, the limit of the shifted system
  `n ↦ G (n + k)` is the limit of `G` (cofinality). With `k = 2` this identifies limits over the
  tower `ℚ(ζ_{2^{n+2}})` with limits over Kato's tower `ℚ(ζ_{2^n})`.
* `katoKFGenericIso`: for `F = galoisSheaf_ℚ M` (L1's sheaf `η_* M̃` on `U = Spec ℤ[1/(2M)]`),
  `j_{n*} π_n^{-1} F ≅ (η_n ≫ j_n)_* (Res M)~`, the push-forward from the generic point of
  `Y_n = Spec 𝓞_{K_n}[1/2]`. So `H^q(Y_n, j_{n*} π_n^{-1} F)` is Kato's `H^q(𝓞_{K_n}[1/2], M)`
  (with `j` the inclusion of the generic point).
* `katoKF_ringOfIntegers`: `𝓞_{K_n} = ℤ[ζ_{2^{n+2}}]`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois

universe v w

section Cofinal

/-- The shift `n ↦ n + k` is monotone. -/
theorem katoKFShift_monotone (k : ℕ) : Monotone (fun n : ℕ => n + k) :=
  fun _ _ h => Nat.add_le_add_right h k

/-- The shift `n ↦ n + k` is final as a functor `ℕ ⥤ ℕ` (local instance). -/
local instance katoKFShift_final (k : ℕ) : (katoKFShift_monotone k).functor.Final :=
  (Monotone.final_functor_iff (katoKFShift_monotone k)).mpr fun j => ⟨j, Nat.le_add_right j k⟩

/-- **Cofinality.** For `G : ℕᵒᵖ ⥤ C` with a limit, `lim_n G (n + k) ≅ lim_n G n`. -/
def katoKFShiftLimitIso {C : Type w} [Category.{v} C] (G : ℕᵒᵖ ⥤ C) [HasLimit G] (k : ℕ) :
    limit ((katoKFShift_monotone k).functor.op ⋙ G) ≅ limit G :=
  Functor.Initial.limitIso (katoKFShift_monotone k).functor.op G

end Cofinal

variable (n M : ℕ) [NeZero M]

/-- The generic point of `Y_n = Spec 𝓞_{K_n}[1/2]`. -/
abbrev katoKFEtaY : Spec (CommRingCat.of (Kn n)) ⟶ katoTowYn n :=
  katoGTEtaN n M ≫ katoFullOpen (Kn n) M

/-- **Kato's coefficient sheaves.** `j_{n*} π_n^{-1} (galoisSheaf_ℚ M) ≅ η_{Y_n *} (Res M)~`. -/
def katoKFGenericIso :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoFullOpen (Kn n) M) AddCommGrpCat.{0} ≅
      katoGBRes n ⋙ galoisSheaf (katoKFEtaY n M) katoGTOmega :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (katoGBPullbackIso n M) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (katoGBRes n)
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (etaleSheafEquiv (Kn n) katoGTOmega).inverse
          (etaleDirectImageComp (katoGTEtaN n M) (katoFullOpen (Kn n) M) AddCommGrpCat.{0}))

/-- `𝓞_{K_n} = ℤ[ζ]` for a primitive `2^{n+2}`-th root of unity `ζ`. -/
def katoKF_ringOfIntegers {ζ : Kn n} (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) :
    Algebra.adjoin ℤ ({ζ} : Set (Kn n)) ≃ₐ[ℤ] NumberField.RingOfIntegers (Kn n) :=
  hζ.adjoinEquivRingOfIntegersOfPrimePow

end ZInQ.Manuscript.RC.KatoSupport
