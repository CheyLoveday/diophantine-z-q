import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoNatural
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNaturalT

/-! # The K16 cone from Kato's statements built from `T`

For a `ℤ₂`-module `T` with `ρ : Gal(Ω/ℚ) →* End_{ℤ₂}(T)` satisfying Kato's hypotheses
(`KatoGlobalTHyp`), and an identification of the glue's coefficient tower with `(T/2^m T)_m`
(`eT : T ⧸ 2^m T ≃+ concA E χ hχ m`, Galois equivariant, compatible with `concτA`; the shape of
`katoRTLevelEquiv`; in the statements `T`, `ρ`, `c` are named `Tk`, `ρk`, `ck`):

* `katoNATowerIso`: the induced isomorphisms `katoNATA T ρ _ m ≅ concA E χ hχ m` of discrete modules,
  compatible with the transitions (`katoNATowerIso_comm`);
* `katoNATLamEquiv q : 𝐇^q(T) ≃ₗ[KatoLam] 𝐇^q_nat(T(χ))` (`katoNAHModLamEquivOfTower`);
* `katoNAConeT_global`: from `KatoNAProp1221 M T ρ`, `KatoNAProp1222 M T ρ c` (with
  `finrank_{ℤ₂} ker(1 + ρ c) = 1`), `KatoGlobalTHyp` and `KatoH2Torsion` for `𝐇(T)`:
  `rank_R C.Mj = 1`, `C.Mj`, `C.H2j` finitely generated, `C.H2j` torsion;
  `katoNAConeTAtPrime_global` for `R = A_𝔭`.

Context for `KatoH2Torsion` (Kato, p. 220, after (12.2.2)): "It is conjectured that 𝐇²(T) is always a
torsion ℤ_p[[G_∞]]-module ([Pe3] Appendix 3: conjecture de Leopoldt faible), and hence (by (12.2.2))
that dim(𝐇¹(T)_𝔮) = rank_{ℤ_p}(T⁻)". The held hypothesis is Theorem 13.4 (1) for our Euler system. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct Pointwise

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Tower

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (Tk : Type) [AddCommGroup Tk] [Module ℤ_[2] Tk]
    (ρk : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (Tk →ₗ[ℤ_[2]] Tk))
    (eT : ∀ m, (Tk ⧸ ((2 : ℤ_[2]) ^ m • ⊤ : Submodule ℤ_[2] Tk)) ≃+ (concA E χ hχ m).obj.V)
    (heT : ∀ m σ t, eT m (Submodule.Quotient.mk (ρk σ t)) =
      ((concA E χ hχ m).obj.ρ σ).asHom.hom (eT m (Submodule.Quotient.mk t)))
    (hτT : ∀ m t, (concτA E χ hχ m).hom.hom.hom (eT (m + 1) (Submodule.Quotient.mk t)) =
      eT m (Submodule.Quotient.mk t))
  (hc : KatoContinuous Tk ρk)

/-- The identification `T/2^m T ≅ concA E χ hχ m` as discrete modules. -/
def katoNATowerIso (m : ℕ) : katoNATA Tk ρk hc m ≅ concA E χ hχ m :=
  katoNADiscIso (X := katoNATA Tk ρk hc m) (Y := concA E χ hχ m) (eT m) fun g x => by
    obtain ⟨t, rfl⟩ := katoNATMk_surjective Tk ρk m x
    exact heT m g t

include hτT in
theorem katoNATowerIso_comm (m : ℕ) :
    (katoNATowerIso E χ hχ Tk ρk eT heT hc (m + 1)).hom ≫ concτA E χ hχ m =
      katoNATτ Tk ρk hc m ≫ (katoNATowerIso E χ hχ Tk ρk eT heT hc m).hom := by
  refine DiscMod.hom_ext fun x => ?_
  obtain ⟨t, rfl⟩ := katoNATMk_surjective Tk ρk (m + 1) x
  exact hτT m t

/-- **`𝐇^q(T) ≃ₗ[KatoLam] 𝐇^q_nat(T(χ))`** from the identification of coefficient towers. -/
def katoNATLamEquiv (q : ℕ) : katoNATH M Tk ρk hc q ≃ₗ[KatoLam] katoNAH M E χ hχ q :=
  katoNAHModLamEquivOfTower M q (katoNATA_tors Tk ρk hc) (katoGL_concA_tors E χ hχ)
    (katoNATowerIso E χ hχ Tk ρk eT heT hc) (katoNATowerIso_comm E χ hχ Tk ρk eT heT hτT hc)

end Tower

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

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
/-- **The cone from Kato's statements built from `T`**: for `T` with `ρ` satisfying Kato's hypotheses,
an identification of `(T/2^m T)_m` with the glue's coefficient tower, (12.2.1) and (12.2.2) built from
`T` (`KatoNAProp1221`, `KatoNAProp1222`), `rank_{ℤ₂} T⁻ = finrank_{ℤ₂} ker(1 + ρk ck) = 1`, and
`KatoH2Torsion` for `𝐇(T)`: `rank_R C.Mj = 1`, `C.Mj`, `C.H2j` finitely generated, `C.H2j` torsion. -/
theorem katoNAConeT_global (Tk : Type) [AddCommGroup Tk] [Module ℤ_[2] Tk]
    (ρk : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (Tk →ₗ[ℤ_[2]] Tk)) (ck : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (eT : ∀ m, (Tk ⧸ ((2 : ℤ_[2]) ^ m • ⊤ : Submodule ℤ_[2] Tk)) ≃+ (concA E χ hχ m).obj.V)
    (heT : ∀ m σ t, eT m (Submodule.Quotient.mk (ρk σ t)) =
      ((concA E χ hχ m).obj.ρ σ).asHom.hom (eT m (Submodule.Quotient.mk t)))
    (hτT : ∀ m t, (concτA E χ hχ m).hom.hom.hom (eT (m + 1) (Submodule.Quotient.mk t)) =
      eT m (Submodule.Quotient.mk t))
    (hT : KatoGlobalTHyp katoGTOmega Tk ρk)
    (h21 : KatoNAProp1221 M Tk ρk) (h22 : KatoNAProp1222 M Tk ρk ck)
    (htor : KatoH2Torsion (katoNATH M Tk ρk hT.cont))
    (hrank : Module.finrank ℤ_[2] (LinearMap.ker (1 + ρk ck)) = 1) :
    Module.finrank R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj = 1 ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ∧
      Module.IsTorsion R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j := by
  have e := katoNATLamEquiv M E χ hχ Tk ρk eT heT hτT hT.cont
  have h22' := h22 hT
  rw [hrank] at h22'
  exact katoNACone_global E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 K (katoNA_kato1221_of_equiv e (h21 hT))
    (katoNA_kato1222_of_equiv e h22') (katoNA_h2Torsion_of_equiv e htor)

end General

section AtPrime

attribute [local instance] katoCKCycDomain

variable (𝔭 : Ideal cycIwasawaRing) [𝔭.IsPrime] (h2 : IsUnit (2 : Localization.AtPrime 𝔭))

/-- **The cone from Kato's statements built from `T`, over `R = A_𝔭`**, `K = Frac A`. -/
theorem katoNAConeTAtPrime_global (Tk : Type) [AddCommGroup Tk] [Module ℤ_[2] Tk]
    (ρk : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (Tk →ₗ[ℤ_[2]] Tk)) (ck : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (eT : ∀ m, (Tk ⧸ ((2 : ℤ_[2]) ^ m • ⊤ : Submodule ℤ_[2] Tk)) ≃+ (concA E χ hχ m).obj.V)
    (heT : ∀ m σ t, eT m (Submodule.Quotient.mk (ρk σ t)) =
      ((concA E χ hχ m).obj.ρ σ).asHom.hom (eT m (Submodule.Quotient.mk t)))
    (hτT : ∀ m t, (concτA E χ hχ m).hom.hom.hom (eT (m + 1) (Submodule.Quotient.mk t)) =
      eT m (Submodule.Quotient.mk t))
    (hT : KatoGlobalTHyp katoGTOmega Tk ρk)
    (h21 : KatoNAProp1221 M Tk ρk) (h22 : KatoNAProp1222 M Tk ρk ck)
    (htor : KatoH2Torsion (katoNATH M Tk ρk hT.cont))
    (hrank : Module.finrank ℤ_[2] (LinearMap.ker (1 + ρk ck)) = 1) :
    Module.finrank (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).Mj = 1 ∧
      Module.Finite (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).Mj ∧
      Module.Finite (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).H2j ∧
      Module.IsTorsion (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).H2j :=
  katoNAConeT_global E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2
    (FractionRing cycIwasawaRing) Tk ρk ck eT heT hτT hT h21 h22 htor hrank

end AtPrime

end ConeData

end ZInQ.Manuscript.RC.KatoSupport
