import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoNaturalT
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoRankTate

/-! # The K16 cone for `T(χ) = T₂(W_a)(χ)` from Kato's statements built from `T`

`katoNAConeTate_global`: for `E = W_a = ellWa a` (`a ≠ 0`) and `T(χ) = (ellTate E Qb, katoRTTwistRep E χ)`,
from Kato's hypotheses on `T(χ)` (`KatoGlobalTHyp`), (12.2.1) and (12.2.2) built from `T(χ)`
(`KatoNAProp1221`, `KatoNAProp1222 … qbConj`, `qbConj` a complex conjugation) and `KatoH2Torsion` for
`𝐇(T(χ))`: `rank_R C.Mj = 1`, `C.Mj`, `C.H2j` finitely generated, `C.H2j` torsion. The identification
of the glue's tower with `(T(χ)/2ᵐ)_m` is `katoRTLevelEquiv` (with `katoRTLevelEquiv_equivariant`,
`katoRT_concτA_proj`), and `rank_{ℤ₂} T(χ)⁻ = 1` is `katoRT_rankMinus_eq_one`.
`katoNAConeTateAtPrime_global`: the same over `R = A_𝔭`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct Pointwise

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoNAAlgOfCyc katoNAAlgLamOfCyc

section ConeData

open IsLocalRing ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.TwoAdicCohomology

variable {M : ℕ} [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {Ω : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  {Ω' : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v)) (FractionRing (katoOddPlaceStrict ℚ v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]
  (T : oddClosedSupport ℚ M → Type) [∀ v, AddCommGroup (T v)] [∀ v, Module ℤ_[2] (T v)]
  [∀ v, Module.Free ℤ_[2] (T v)] [∀ v, Module.Finite ℤ_[2] (T v)]
  [∀ v, DistribMulAction (katoOddPlaceD ℚ v (Ω v) (Ω' v)) (T v)]
  [∀ v, SMulCommClass (katoOddPlaceD ℚ v (Ω v) (Ω' v)) ℤ_[2] (T v)]
  (N : ∀ v, ℕ → DiscMod (katoOddPlaceD ℚ v (Ω v) (Ω' v)))
  (πN : ∀ v n, N v (n + 1) ⟶ N v n)
  (red : ∀ v k, T v →+ (N v k).obj.V)
  (hr : ∀ v k, IsLevelReduction (G := katoOddPlaceI ℚ v (Ω v) (Ω' v)) k (red v k))
  (hπr : ∀ v k t, (πN v k).hom.hom.hom (red v (k + 1) t) = red v k t)
  (hred : ∀ v k t, red v k (k16PlaceFrobLift ℚ v (Ω v) (Ω' v) • t) =
    ((N v k).obj.ρ (k16PlaceFrobLift ℚ v (Ω v) (Ω' v))).asHom.hom (red v k t))
  (ρT : ∀ v, katoOddPlaceD ℚ v (Ω v) (Ω' v) →* AddMonoid.End (T v))
  (hcont : ∀ v, IsTwoAdicContinuous (ρT v))
  (hρ : ∀ v (g : katoOddPlaceD ℚ v (Ω v) (Ω' v)) (t : T v), g • t = ρT v g t)
variable (Pmod : ∀ v, ℕ → DiscMod (katoOddPlaceD ℚ v (Ω v) (Ω' v) ⧸ katoOddPlaceI ℚ v (Ω v) (Ω' v)))
  (πPmod : ∀ v n, Pmod v (n + 1) ⟶ Pmod v n)
  (ePmod : ∀ v n, (Pmod v n).obj.V ≃+ cycLevel n)
  (γ : ∀ v n, katoOddPlaceD ℚ v (Ω v) (Ω' v) ⧸ katoOddPlaceI ℚ v (Ω v) (Ω' v) → CycGroup n)
  (hdeck : ∀ v n, IsModDeckAction (Pmod v n) (ePmod v n) (γ v n))
  (hcPmod : ∀ v n p, ePmod v n ((πPmod v n).hom.hom.hom p) = cycTransition n (ePmod v (n + 1) p))
variable (hNtors : ∀ v n (m : (N v n).obj.V), 2 ^ n • m = 0)

variable (rmulMod : ∀ v n, CycGroup n → (Pmod v n ⟶ Pmod v n))
    (hrmulMod : ∀ v n g p, ePmod v n ((rmulMod v n g).hom.hom.hom p) =
      ePmod v n p * MonoidAlgebra.single g 1)
    (hPmod : ∀ v n (p : (Pmod v n).obj.V), ePmod v n (((Pmod v n).obj.ρ
        (k16PlaceFrobLift ℚ v (Ω v) (Ω' v) :
          katoOddPlaceD ℚ v (Ω v) (Ω' v) ⧸ katoOddPlaceI ℚ v (Ω v) (Ω' v))).asHom.hom p) =
      seqRingLimProj cycTransition n (((cycFrobUnit (katoK16PlaceQ ℚ v)
          (katoK16PlaceQ_odd ℚ v (Ω v) (Ω' v)))⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        ePmod v n p)
    (ιs : ∀ v n, (katoGapANFunctor ℚ v (Ω v) (Ω' v)).obj (concX (M := M) E χ hχ n) ≅
      levelTwist (katoOddPlaceI ℚ v (Ω v) (Ω' v)) (Pmod v n) (N v n))
    (hτ : ∀ v n, (katoGapANFunctor ℚ v (Ω v) (Ω' v)).map
        (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n) ≫
          (ιs v n).hom =
      (ιs v (n + 1)).hom ≫ levelTwistMap (katoOddPlaceI ℚ v (Ω v) (Ω' v)) (πN v n) (πPmod v n))
    (hg : ∀ v n g, (katoGapANFunctor ℚ v (Ω v) (Ω' v)).map
        (coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n
          (MonoidAlgebra.single g 1)).asHom ≫
        (ιs v n).hom =
      (ιs v n).hom ≫ tensMapRight (N v n)
        ((inflationFunctor (katoOddPlaceI ℚ v (Ω v) (Ω' v))).map (rmulMod v n g)))
    (hNfin : ∀ v n,
      Finite ((katoGapANFunctor ℚ v (Ω v) (Ω' v)).obj (concX (M := M) E χ hχ n)).obj.V)
    (hrk : ∀ v, Module.finrank ℤ_[2] (T v) = 2)
section General

variable (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra cycIwasawaRing K]
    [IsScalarTower cycIwasawaRing R K] [IsFractionRing cycIwasawaRing K]

include K in
/-- **The cone for `T(χ) = T₂(W_a)(χ)`** from Kato's (12.2.1), (12.2.2) built from `T(χ)`, his
hypotheses on `T(χ)`, and `KatoH2Torsion` for `𝐇(T(χ))`. -/
theorem katoNAConeTate_global {a : ℚ} (hE : E = ellWa a) (ha : a ≠ 0)
    (hT : KatoGlobalTHyp katoGTOmega (ellTate E Qb) (katoRTTwistRep E χ))
    (h21 : KatoNAProp1221 M (ellTate E Qb) (katoRTTwistRep E χ))
    (h22 : KatoNAProp1222 M (ellTate E Qb) (katoRTTwistRep E χ) qbConj)
    (htor : KatoH2Torsion (katoNATH M (ellTate E Qb) (katoRTTwistRep E χ) hT.cont)) :
    Module.finrank R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj = 1 ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ∧
      Module.IsTorsion R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j := by
  have : E.IsElliptic := hE ▸ ellWa_isElliptic ha
  have hrank : katoRTRankMinus E χ = 1 := by
    rw [hE]
    exact katoRT_rankMinus_eq_one χ ha
  exact katoNAConeT_global E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 K (ellTate E Qb) (katoRTTwistRep E χ) qbConj
    (katoRTLevelEquiv E χ hχ) (fun m σ t => katoRTLevelEquiv_equivariant E χ hχ m σ t)
    (fun m t => katoRT_concτA_proj E χ hχ m t) hT h21 h22 htor hrank

end General

section AtPrime

attribute [local instance] katoCKCycDomain

variable (𝔭 : Ideal cycIwasawaRing) [𝔭.IsPrime] (h2 : IsUnit (2 : Localization.AtPrime 𝔭))

/-- **The cone for `T(χ) = T₂(W_a)(χ)` over `R = A_𝔭`**, `K = Frac A`. -/
theorem katoNAConeTateAtPrime_global {a : ℚ} (hE : E = ellWa a) (ha : a ≠ 0)
    (hT : KatoGlobalTHyp katoGTOmega (ellTate E Qb) (katoRTTwistRep E χ))
    (h21 : KatoNAProp1221 M (ellTate E Qb) (katoRTTwistRep E χ))
    (h22 : KatoNAProp1222 M (ellTate E Qb) (katoRTTwistRep E χ) qbConj)
    (htor : KatoH2Torsion (katoNATH M (ellTate E Qb) (katoRTTwistRep E χ) hT.cont)) :
    Module.finrank (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).Mj = 1 ∧
      Module.Finite (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).Mj ∧
      Module.Finite (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).H2j ∧
      Module.IsTorsion (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).H2j :=
  katoNAConeTate_global E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2
    (FractionRing cycIwasawaRing) hE ha hT h21 h22 htor

end AtPrime

end ConeData

end ZInQ.Manuscript.RC.KatoSupport
