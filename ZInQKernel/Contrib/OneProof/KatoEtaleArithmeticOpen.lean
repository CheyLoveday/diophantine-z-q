module

public import ZInQKernel.Contrib.OneProof.KatoEtaleDirectImage
public import ZInQKernel.Contrib.OneProof.KatoOddClosedSupport
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The actual arithmetic open immersion in the K16 comparison. The
underived and derived direct images are those of its small étale sites. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry NumberField

namespace ZInQ.Manuscript.RC.KatoSupport

universe u
variable (K : Type u) [Field K]

/-- The ring map inverting the remaining primes of `M = Nd`. -/
def katoFullRingMap (M : ℕ) : Localization.Away (2 : 𝓞 K) →+*
    Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)) :=
  IsLocalization.Away.awayToAwayRight (2 : 𝓞 K) (M : 𝓞 K)

@[simp] theorem katoFullRingMap_algebraMap (M : ℕ) (a : 𝓞 K) :
    katoFullRingMap K M (algebraMap (𝓞 K) _ a) = algebraMap (𝓞 K) _ a :=
  IsLocalization.Away.awayToAwayRight_eq _ _ a

/-- The genuine open immersion `Spec 𝓞_K[1/(2M)] → Spec 𝓞_K[1/2]`. -/
def katoFullOpen (M : ℕ) :
    Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))) ⟶
      Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))) :=
  Spec.map (CommRingCat.ofHom (katoFullRingMap K M))

/-- On the common ambient spectrum, this is the usual localization map. -/
theorem katoFullOpen_comp (M : ℕ) : katoFullOpen K M ≫
    Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K)))) =
      Spec.map (CommRingCat.ofHom
        (algebraMap (𝓞 K) (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) := by
  unfold katoFullOpen
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact katoFullRingMap_algebraMap K M a

instance katoFullOpen_isOpenImmersion (M : ℕ) : IsOpenImmersion (katoFullOpen K M) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K))))
  have : IsOpenImmersion (katoFullOpen K M ≫ g) := by
    change IsOpenImmersion (katoFullOpen K M ≫
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K)))))
    rw [katoFullOpen_comp]
    infer_instance
  exact IsOpenImmersion.of_comp _ g

/-- The two actual small étale direct images used on the dyadic open. -/
abbrev katoFullDirectImage (M : ℕ) := etaleDirectImage (katoFullOpen K M) AddCommGrpCat.{u}

/-- The ordinary-to-derived arrow for this exact arithmetic open immersion,
with the coefficient sheaf kept fixed on the full-support open. -/
abbrev katoFullLocalizationArrow (M : ℕ)
    (F : Sheaf (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))).smallEtaleTopology
      AddCommGrpCat.{u}) :=
  etaleLocalizationArrow (katoFullOpen K M) F

variable [NumberField K]

/-- Direct image from the reduced closed complement, along its actual
closed immersion into the same dyadic open. -/
abbrev katoOddDirectImage (M : ℕ) [NeZero M] :=
  etaleDirectImage (oddClosedImmersion K M) AddCommGrpCat.{u}

end ZInQ.Manuscript.RC.KatoSupport
