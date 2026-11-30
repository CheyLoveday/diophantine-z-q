import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1KerCone
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1FlatKer
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoNaturalT
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoRankTate

/-! # Kato's localisation map on `𝐇²(T(χ))` built from the Tate module

* `katoR1TateEquiv q hc : 𝐇^q(T(χ)) ≃ₗ[Λ] 𝐇^q_nat(T(χ))`, `T(χ) = T₂E` with `ρ_χ`, for an arbitrary
  continuity witness `hc`: `katoNAHModIsoOfTower` along `katoRTLevelEquiv`
  (`katoRTLevelEquiv_equivariant`, `katoRT_concτA_proj`), as in `katoNAConeTate_global`.
* `katoR1LocTate hc : 𝐇²(T(χ)) →ₗ[Λ] 𝐇²_loc,Kato`, `katoR1KatoLoc` precomposed with
  `katoR1TateEquiv 2 hc`.
* `katoR1LocTateKerBC`: `R ⊗_Λ ker katoR1LocTate ≃ₗ[R] ker (R ⊗ katoGPLocLim 2)` for a flat
  `cycIwasawaRing`-algebra `R` with `2 ∈ Rˣ` (`Λ` acting on `R` through the untwisted `fullProj`).
* `katoR1LocTate_ker`: `R ⊗_Λ ker katoR1LocTate ≃ₗ[R] ker katoR1LocCone` for the glue's cone data;
  `katoR1LocTate_kerAtPrime` for `R = A_𝔭`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Tate

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- **`𝐇^q(T(χ)) ≃ₗ[Λ] 𝐇^q_nat(T(χ))`** for any continuity witness `hc`, from the identification
`T(χ)/2ᵐ ≅ A_m` of coefficient towers (`katoRTLevelEquiv`). -/
def katoR1TateEquiv (q : ℕ) (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) :
    katoNATH M (ellTate E Qb) (katoRTTwistRep E χ) hc q ≃ₗ[fullIwasawaRing] katoNAH M E χ hχ q :=
  (katoNAHModIsoOfTower M q (katoNATA_tors (ellTate E Qb) (katoRTTwistRep E χ) hc)
    (katoGL_concA_tors E χ hχ)
    (katoNATowerIso E χ hχ (ellTate E Qb) (katoRTTwistRep E χ) (katoRTLevelEquiv E χ hχ)
      (fun m σ t => katoRTLevelEquiv_equivariant E χ hχ m σ t) hc)
    (katoNATowerIso_comm E χ hχ (ellTate E Qb) (katoRTTwistRep E χ) (katoRTLevelEquiv E χ hχ)
      (fun m σ t => katoRTLevelEquiv_equivariant E χ hχ m σ t)
      (fun m t => katoRT_concτA_proj E χ hχ m t) hc)).toLinearEquiv

/-- **Kato's localisation map on `𝐇²(T(χ))` built from `T₂E`**, for any continuity witness `hc`:
`katoR1KatoLoc` precomposed with the tower isomorphism `katoR1TateEquiv 2 hc`. -/
def katoR1LocTate (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) :
    katoNATH M (ellTate E Qb) (katoRTTwistRep E χ) hc 2 →ₗ[fullIwasawaRing]
      katoKLHlocKato E χ hχ 2 :=
  katoR1KatoLoc M E χ hχ 2 ∘ₗ (katoR1TateEquiv M E χ hχ 2 hc).toLinearMap

/-- `ker katoR1LocTate ≃ₗ[Λ] ker katoR1KatoLoc` (along `katoR1TateEquiv`). -/
def katoR1LocTateKerEquiv (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) :
    LinearMap.ker (katoR1LocTate M E χ hχ hc) ≃ₗ[fullIwasawaRing]
      LinearMap.ker (katoR1KatoLoc M E χ hχ 2) :=
  katoKLKerCompEquiv (katoR1TateEquiv M E χ hχ 2 hc) (katoR1KatoLoc M E χ hχ 2)

attribute [local instance high] katoKLAlgOfCyc

/-- **`R ⊗_Λ ker katoR1LocTate ≃ₗ[R] ker (R ⊗ katoGPLocLim 2)`** for a flat `cycIwasawaRing`-algebra
`R` with `2 ∈ Rˣ` (flatness over `Λ` by `katoR1_flat_katoKLAlgOfCyc`). -/
def katoR1LocTateKerBC (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) (R : Type)
    [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R] (h2 : IsUnit (2 : R)) :
    R ⊗[fullIwasawaRing] LinearMap.ker (katoR1LocTate M E χ hχ hc) ≃ₗ[R]
      LinearMap.ker (LinearMap.baseChange R (katoGPLocLim M E χ hχ 2)) :=
  have := katoR1_flat_katoKLAlgOfCyc R h2
  (LinearEquiv.baseChange fullIwasawaRing R _ _ (katoR1LocTateKerEquiv M E χ hχ hc)).trans
    (katoR1KerKatoTwo M E χ hχ R h2).symm

end Tate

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

variable [E.IsElliptic]

attribute [local instance high] katoKLAlgOfCyc

/-- **`R ⊗_Λ ker katoR1LocTate ≃ₗ[R] ker katoR1LocCone`** for the glue's cone data and a flat
`cycIwasawaRing`-algebra `R` with `2 ∈ Rˣ` (`Λ` acting on `R` through `fullProj`). -/
def katoR1LocTate_ker (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) :
    R ⊗[fullIwasawaRing] LinearMap.ker (katoR1LocTate M E χ hχ hc) ≃ₗ[R]
      LinearMap.ker (katoR1LocCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2) :=
  (katoR1LocTateKerBC M E χ hχ hc R h2).trans
    (katoKLKerCompEquiv
      (katoR1ConeLim E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2)
      (LinearMap.baseChange R (katoGPLocLim M E χ hχ 2))).symm

end General

section AtPrime

attribute [local instance] katoCKCycDomain

attribute [local instance high] katoKLAlgOfCyc katoR1ModAtPrime

variable [E.IsElliptic] (𝔭 : Ideal cycIwasawaRing) [𝔭.IsPrime]
  (h2 : IsUnit (2 : Localization.AtPrime 𝔭))

/-- **`katoR1LocTate_ker` at `R = A_𝔭`**: `A_𝔭 ⊗_Λ ker katoR1LocTate ≃ ker katoR1LocCone`. -/
def katoR1LocTate_kerAtPrime (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) :
    Localization.AtPrime 𝔭 ⊗[fullIwasawaRing] LinearMap.ker (katoR1LocTate M E χ hχ hc) ≃ₗ[
      Localization.AtPrime 𝔭]
      LinearMap.ker (katoR1LocCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2) :=
  katoR1LocTate_ker E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2 hc

end AtPrime

end ConeData

end ZInQ.Manuscript.RC.KatoSupport
