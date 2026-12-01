import ZInQKernel.Contrib.OneProof.KatoEtaleC2Corestriction
import ZInQKernel.Contrib.OneProof.KatoEtaleR1ShriekStar

/-! # Corestriction through the trace of a finite étale map

For a finite étale `R`-algebra `S` over a domain `R`, with `π = Spec S ⟶ Spec R`, the comparison
`π_! ⟶ π_*` is an isomorphism (`etaleR1ShriekToStar_isIso_of_finite`), so the trace
`tr : π_* π^* F ⟶ F` exists (`etaleR1TraceStar`; Stacks 03SH, Definition 59.66.1). This file
specialises the corestriction squares of the K16 sequences to `τ = tr`:

* `katoC2Cor_U`, `katoC2Cor_Y`: `cor : H²(U', π^* F) ⟶ H²(U, F)` and
  `cor : H²(Y', j'_* π^* F) ⟶ H²(Y, j_* F)` as maps of derived sections;
* `katoC2_trace_globalSquare`: the first maps of the K16 sequences of `K'` and `K` commute with
  `H²(cor_Y)` and `H²(cor_U)`;
* `katoC2_trace_localSquare`: `cor_U` followed by the local map of `K` is the Shapiro
  isomorphism, the local map for `π_* π^* F`, and `H²(⊕_v tU_v^* tr)` (the local trace);
* `katoC2_trace_rows_exact`: for `F` killed by `n > 0` both rows (for `π_* π^* F` and `F` on `U`)
  are exact, and `π^* F` on `U'` gives the exact row of `K'`.

Writing the local trace as `Σ_{w | v} cor_w` uses the splitting of the henselian trait along
`π`, which is not done here. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- `Spec` of an étale algebra map is étale. -/
local instance katoC2SpecMapEtale {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

section Trace

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Algebra.Etale R S]
  [Module.Finite R S]

/-- The comparison `π_! ⟶ π_*` is an isomorphism for finite étale `π` over a domain. -/
theorem katoC2ShriekToStar_isIso :
    IsIso (etaleR1ShriekToStar (Spec.map (CommRingCat.ofHom (algebraMap R S)))) := by
  obtain ⟨n, hn⟩ := etaleR1_rankAtStalk_const (R := R) (S := S)
  exact etaleR1ShriekToStar_isIso_of_finite hn

/-- The trace `π_* π^* F ⟶ F` of the finite étale `π = Spec S ⟶ Spec R`. -/
def katoC2Trace (F : EtaleAb (Spec (CommRingCat.of R))) :
    (etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap R S))) AddCommGrpCat.{u}).obj
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj F) ⟶ F :=
  (etaleR1TraceStar _ (katoC2ShriekToStar_isIso (R := R) (S := S))).app F

/-- It restricts to the trace `π_! π^* F ⟶ F` of the K16 trace ladder along `π_! ⟶ π_*`. -/
theorem katoC2Trace_comp (F : EtaleAb (Spec (CommRingCat.of R))) :
    (etaleR1ShriekToStar (Spec.map (CommRingCat.ofHom (algebraMap R S)))).app
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj F) ≫
      katoC2Trace F = (etaleK16Trace (Spec.map (CommRingCat.ofHom (algebraMap R S)))).app F :=
  congrArg (fun φ => NatTrans.app φ F)
    (etaleR1TraceStar_comp _ (katoC2ShriekToStar_isIso (R := R) (S := S)))

end Trace

section OddPlaces

variable (K K' : Type u) [Field K] [NumberField K] [Field K'] [NumberField K'] {M : ℕ} [NeZero M]
  [Algebra (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
    (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))]
  [IsDomain (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))]
  [Algebra.Etale (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
    (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))]
  [Module.Finite (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
    (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))]
  [Algebra (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))]
  [IsDomain (Localization.Away (2 : 𝓞 K))]
  [Algebra.Etale (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))]
  [Module.Finite (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))]
  (hsq : katoFullOpen K' M ≫ Spec.map (CommRingCat.ofHom (algebraMap
      (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K')))) =
    Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
      (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K'))))) ≫ katoFullOpen K M)
  (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))

/-- `π : U' = Spec 𝓞_{K'}[1/(2M)] ⟶ U = Spec 𝓞_K[1/(2M)]`. -/
abbrev katoC2PiU : Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))) ⟶
    Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
    (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))))

/-- **Corestriction on `U`**: `RΓ(U', π^* F) ≅ RΓ(U, π_* π^* F) ⟶ RΓ(U, F)` (trace). -/
def katoC2Cor_U :=
  etaleC2CorU (katoC2PiU K K' (M := M)) etaleR1DirectImage_preservesEpi_of_finiteEtale_domain
    (katoC2Trace (R := Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
      (S := Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K'))) F)

/-- **Corestriction on `Y`**: `RΓ(Y', j'_* π^* F) ≅ RΓ(Y, j_* π_* π^* F) ⟶ RΓ(Y, j_* F)`. -/
def katoC2Cor_Y :=
  etaleC2CorY (katoFullOpen K M) (katoFullOpen K' M) (katoC2PiU K K' (M := M)) _ hsq
    etaleR1DirectImage_preservesEpi_of_finiteEtale_domain
    (katoC2Trace (R := Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
      (S := Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K'))) F)

omit [NumberField K] [NumberField K'] [NeZero M] in
/-- **C2, left square.** `H²(Y', j'_* π^* F) ⟶ H²(U', π^* F)` followed by `H²(cor_U)` equals
`H²(cor_Y)` followed by `H²(Y, j_* F) ⟶ H²(U, F)`. -/
theorem katoC2_trace_globalSquare :
    (katoK16GlobalNat K' (M := M)).app ((etaleInverseImage (katoC2PiU K K' (M := M))).obj F) ≫
        katoC2H2 (katoC2Cor_U K K' F) =
      katoC2H2 (katoC2Cor_Y K K' hsq F) ≫ (katoK16GlobalNat K (M := M)).app F :=
  katoC2_globalSquare_H2 K K' _ _ hsq _ _ _

omit [NumberField K'] [Algebra (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))]
  [IsDomain (Localization.Away (2 : 𝓞 K))]
  [Algebra.Etale (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))]
  [Module.Finite (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))] in
/-- **C2, right square (local trace).** -/
theorem katoC2_trace_localSquare :
    katoC2H2 (katoC2Cor_U K K' F) ≫ (katoK16LocalNat K (M := M)).app F =
      katoC2H2 (etaleR1Shapiro (katoC2PiU K K' (M := M))
          etaleR1DirectImage_preservesEpi_of_finiteEtale_domain
          ((etaleInverseImage (katoC2PiU K K' (M := M))).obj F)).hom ≫
        (katoK16LocalNat K (M := M)).app ((etaleDirectImage (katoC2PiU K K' (M := M))
          AddCommGrpCat.{u}).obj ((etaleInverseImage (katoC2PiU K K' (M := M))).obj F)) ≫
        (katoK16H2Loc K (M := M)).map (katoC2Trace (R := Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
          (S := Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K'))) F) :=
  katoC2_localSquare_H2 K K' _ _ _

omit [IsDomain (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))]
  [Algebra.Etale (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
    (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))]
  [Module.Finite (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
    (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))]
  [Algebra (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))]
  [IsDomain (Localization.Away (2 : 𝓞 K))]
  [Algebra.Etale (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))]
  [Module.Finite (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))] in
/-- For `F` killed by `n > 0`, the rows of the C2 squares are exact: the K16 sequence of `K'`
for `π^* F` and the K16 sequences of `K` for `π_* π^* F` and for `F`. -/
theorem katoC2_trace_rows_exact (n : ℕ) (hn : 0 < n) (hF : n • 𝟙 F = 0) :
    ((katoK16Ladder K' (M := M)).obj ((etaleInverseImage (katoC2PiU K K' (M := M))).obj F)).Exact ∧
      ((katoK16Ladder K (M := M)).obj ((etaleDirectImage (katoC2PiU K K' (M := M))
        AddCommGrpCat.{u}).obj ((etaleInverseImage (katoC2PiU K K' (M := M))).obj F))).Exact ∧
      ((katoK16Ladder K (M := M)).obj F).Exact := by
  have h1 : n • 𝟙 ((etaleInverseImage (katoC2PiU K K' (M := M))).obj F) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hF, Functor.map_zero]
  have h2 : n • 𝟙 ((etaleDirectImage (katoC2PiU K K' (M := M)) AddCommGrpCat.{u}).obj
      ((etaleInverseImage (katoC2PiU K K' (M := M))).obj F)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, h1, Functor.map_zero]
  exact ⟨katoK16Ladder_obj_exact K' _ n hn h1, katoK16Ladder_obj_exact K _ n hn h2,
    katoK16Ladder_obj_exact K F n hn hF⟩

end OddPlaces

end ZInQ.Manuscript.RC.KatoSupport
