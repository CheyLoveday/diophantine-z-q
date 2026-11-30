import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1LamHalf
import ZInQKernel.Contrib.OneProof.RC.Even.KatoK15Transfer
import ZInQKernel.Contrib.OneProof.RC.Even.CycIwasawaFlat

/-! # The localisation bridge at a prime `𝔭` of `lamHalf`

Instantiation of `KatoEtaleKatoR1LamHalf` at `Q = katoPrime 𝔭`, `B = A_𝔭 = Localization.AtPrime 𝔭`
with the `cycIwasawaRing`-algebra `cycLocalizationAlgebra 𝔭 = (cycToLocalization 𝔭).toAlgebra`
(local instance) and `e = katoLocalizationEquiv 𝔭`. `KatoLam` acts on `A_𝔭` through the natural
`katoNAAlgLamOfCyc`, `fullIwasawaRing` through `katoNAAlgOfCyc`. Names are those of the abstract
file, in the namespace `...KatoSupport.LamHalf`.

* `katoR1LH_hcompat` / `katoR1LH_ringCompat` (2): `katoLocalizationEquiv 𝔭 ∘ algebraMap` is the
  natural map `KatoLam → A_𝔭` (`katoLocalizationEquiv_algebraMap`, `fullProj_katoFullEquiv`).
* `katoR1LHBridge 𝔭 X` (1), `katoR1LHBridge_smul`, `katoR1LHBridge_mk`; `katoR1LHBridgeFull`.
* `katoR1LHMjBridge 𝔭 H` (3), `katoR1LHMjBridgeNA 𝔭 M E χ hχ` at `H = 𝐇¹_nat`.
* `katoR1LH_isDomain`, `katoR1LH_flat`, `katoR1LH_injective`, `katoR1LH_two`: `A_𝔭` is a domain,
  flat over `cycIwasawaRing`, with injective structure map and `2 ∈ A_𝔭ˣ`.
* `katoR1LHKer 𝔭 …` (4) with `katoR1LHKer_eq` (it is the abstract `katoR1LHKer`, whose
  `katoR1LHKer_mk` gives `z/1 ↦ katoR1LocTate_ker (1 ⊗ z)`), and `katoR1LHKerFull`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport.LamHalf

open ZInQ.Manuscript.RC.KatoSupport
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

attribute [local instance] cycLocalizationAlgebra

section Ring

variable (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

/-- **The compatibility hypothesis of the abstract bridge** at `e = katoLocalizationEquiv 𝔭`,
`cycIwasawaRing → A_𝔭 = cycToLocalization 𝔭`. -/
theorem katoR1LH_hcompat :
    (katoLocalizationEquiv 𝔭).toRingHom.comp
        (algebraMap KatoLam (Localization.AtPrime (katoPrime 𝔭))) =
      (algebraMap cycIwasawaRing (Localization.AtPrime 𝔭)).comp
        (fullProj.comp katoFullEquiv.toRingHom) := by
  refine RingHom.ext fun a => ?_
  change katoLocalizationEquiv 𝔭 (algebraMap KatoLam (Localization.AtPrime (katoPrime 𝔭)) a) =
    cycToLocalization 𝔭 (fullProj (katoFullEquiv a))
  rw [katoLocalizationEquiv_algebraMap, fullProj_katoFullEquiv]
  simp only [katoToLocalization, cycToLocalization, cycToLamHalf, katoToLamHalf,
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]

/-- **(2)**: `KatoLam → (KatoLam)_{katoPrime 𝔭} → A_𝔭` (along `katoLocalizationEquiv 𝔭`) is the
natural structure map `katoNAAlgLamOfCyc A_𝔭` over `(cycToLocalization 𝔭).toAlgebra`. -/
theorem katoR1LH_ringCompat :
    (katoLocalizationEquiv 𝔭).toRingHom.comp
        (algebraMap KatoLam (Localization.AtPrime (katoPrime 𝔭))) =
      @algebraMap KatoLam (Localization.AtPrime 𝔭) _ _
        (katoNAAlgLamOfCyc (Localization.AtPrime 𝔭)) :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LH_ringCompat (katoPrime 𝔭) _
    (katoLocalizationEquiv 𝔭) (katoR1LH_hcompat 𝔭)

/-- `A_𝔭` is a domain. -/
theorem katoR1LH_isDomain : IsDomain (Localization.AtPrime 𝔭) :=
  inferInstance

/-- `A_𝔭` is flat over `cycIwasawaRing` (`cycLocalization_flat`). -/
theorem katoR1LH_flat : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) :=
  cycLocalization_flat 𝔭

/-- `cycIwasawaRing → A_𝔭` is injective (`cycToLocalization_injective`). -/
theorem katoR1LH_injective :
    Function.Injective (algebraMap cycIwasawaRing (Localization.AtPrime 𝔭)) :=
  cycToLocalization_injective 𝔭

/-- `2 ∈ A_𝔭ˣ` (`isUnit_two_lamHalf`). -/
theorem katoR1LH_two : IsUnit (2 : Localization.AtPrime 𝔭) := by
  have h := isUnit_two_lamHalf.map (algebraMap lamHalf (Localization.AtPrime 𝔭))
  rwa [map_ofNat] at h

end Ring

section Bridge

variable (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

attribute [local instance] katoNAAlgLamOfCyc

variable (X : Type) [AddCommGroup X] [Module KatoLam X]

/-- **(1)** `LocalizedModule (katoPrime 𝔭).primeCompl X ≃+ A_𝔭 ⊗[KatoLam] X`, `KatoLam` acting on
`A_𝔭` through `katoNAAlgLamOfCyc` over `(cycToLocalization 𝔭).toAlgebra`. -/
def katoR1LHBridge :
    LocalizedModule (katoPrime 𝔭).primeCompl X ≃+ Localization.AtPrime 𝔭 ⊗[KatoLam] X :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHBridge (katoPrime 𝔭) _ (katoLocalizationEquiv 𝔭)
    (katoR1LH_hcompat 𝔭) X

/-- `katoR1LHBridge` is semilinear along `katoLocalizationEquiv 𝔭`. -/
theorem katoR1LHBridge_smul (r : Localization.AtPrime (katoPrime 𝔭))
    (z : LocalizedModule (katoPrime 𝔭).primeCompl X) :
    katoR1LHBridge 𝔭 X (r • z) = katoLocalizationEquiv 𝔭 r • katoR1LHBridge 𝔭 X z :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHBridge_smul _ _ _ _ X r z

/-- `katoR1LHBridge (z/1) = 1 ⊗ z`. -/
theorem katoR1LHBridge_mk (z : X) :
    katoR1LHBridge 𝔭 X (LocalizedModule.mk z 1) = 1 ⊗ₜ z :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHBridge_mk _ _ _ _ X z

/-- **(3)** `A_𝔭 ⊗[KatoLam] H ≃+ LocalizedModule (katoPrime 𝔭).primeCompl H`, inverse of (1). -/
def katoR1LHMjBridge :
    Localization.AtPrime 𝔭 ⊗[KatoLam] X ≃+ LocalizedModule (katoPrime 𝔭).primeCompl X :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHMjBridge (katoPrime 𝔭) _ (katoLocalizationEquiv 𝔭)
    (katoR1LH_hcompat 𝔭) X

/-- `katoR1LHMjBridge` is semilinear along `(katoLocalizationEquiv 𝔭)⁻¹`. -/
theorem katoR1LHMjBridge_smul (b : Localization.AtPrime 𝔭)
    (w : Localization.AtPrime 𝔭 ⊗[KatoLam] X) :
    katoR1LHMjBridge 𝔭 X (b • w) = (katoLocalizationEquiv 𝔭).symm b • katoR1LHMjBridge 𝔭 X w :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHMjBridge_smul _ _ _ _ X b w

/-- `katoR1LHMjBridge (1 ⊗ z) = z/1`. -/
theorem katoR1LHMjBridge_tmul (z : X) :
    katoR1LHMjBridge 𝔭 X (1 ⊗ₜ z) = LocalizedModule.mk z 1 :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHMjBridge_tmul _ _ _ _ X z

end Bridge

section BridgeFull

variable (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

attribute [local instance] katoNAAlgOfCyc

variable (X : Type) [AddCommGroup X] [Module fullIwasawaRing X]

/-- **(1), `fullIwasawaRing` form**: `LocalizedModule (katoR1LHFullSubmonoid (katoPrime 𝔭)) X ≃+
A_𝔭 ⊗[Λ] X`, `Λ` acting on `A_𝔭` through `katoNAAlgOfCyc`. -/
def katoR1LHBridgeFull :
    LocalizedModule (katoR1LHFullSubmonoid (katoPrime 𝔭)) X ≃+
      Localization.AtPrime 𝔭 ⊗[fullIwasawaRing] X :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHBridgeFull (katoPrime 𝔭) _
    (katoLocalizationEquiv 𝔭) (katoR1LH_hcompat 𝔭) X

theorem katoR1LHBridgeFull_mk (z : X) :
    katoR1LHBridgeFull 𝔭 X (LocalizedModule.mk z 1) = 1 ⊗ₜ z :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHBridgeFull_mk _ _ _ _ X z

end BridgeFull

section NA

variable (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ)
  (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

attribute [local instance] katoNAAlgLamOfCyc

/-- **(3) at `H = 𝐇¹_nat(T(χ))`** (`katoNAHModuleLamInst`, the `KatoLam`-structure of the target of
`katoNAConeMj`; `KatoLam` acting on `A_𝔭` through `katoNAAlgLamOfCyc` over
`(cycToLocalization 𝔭).toAlgebra`). -/
def katoR1LHMjBridgeNA :
    Localization.AtPrime 𝔭 ⊗[KatoLam] katoNAH M E χ hχ 1 ≃+
      LocalizedModule (katoPrime 𝔭).primeCompl (katoNAH M E χ hχ 1) :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHMjBridgeNA (katoPrime 𝔭) _
    (katoLocalizationEquiv 𝔭) (katoR1LH_hcompat 𝔭) M E χ hχ

theorem katoR1LHMjBridgeNA_smul (b : Localization.AtPrime 𝔭)
    (w : Localization.AtPrime 𝔭 ⊗[KatoLam] katoNAH M E χ hχ 1) :
    katoR1LHMjBridgeNA 𝔭 M E χ hχ (b • w) =
      (katoLocalizationEquiv 𝔭).symm b • katoR1LHMjBridgeNA 𝔭 M E χ hχ w :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHMjBridgeNA_smul _ _ _ _ M E χ hχ b w

theorem katoR1LHMjBridgeNA_tmul (z : katoNAH M E χ hχ 1) :
    katoR1LHMjBridgeNA 𝔭 M E χ hχ (1 ⊗ₜ z) = LocalizedModule.mk z 1 :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHMjBridgeNA_tmul _ _ _ _ M E χ hχ z

end NA

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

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

section KerAtPrime

variable (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

attribute [local instance] katoR1LH_isDomain katoR1LH_flat katoNAAlgOfCyc

variable [E.IsElliptic] (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ))

/-- **(4), `fullIwasawaRing` form** at `R = A_𝔭`. -/
def katoR1LHKerFull :
    LocalizedModule (katoR1LHFullSubmonoid (katoPrime 𝔭))
        (LinearMap.ker (katoR1LocTate M E χ hχ hc)) ≃+
      LinearMap.ker (katoR1LocCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoR1LH_injective 𝔭) (katoR1LH_two 𝔭)) :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHKerFull E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (katoPrime 𝔭) _ (katoR1LH_injective 𝔭) (katoR1LH_two 𝔭)
    (katoLocalizationEquiv 𝔭) (katoR1LH_hcompat 𝔭) hc

attribute [local instance] katoR1LHKerModuleLam

/-- **(4)** `LocalizedModule (katoPrime 𝔭).primeCompl (ker katoR1LocTate) ≃+ ker katoR1LocCone` at
`R = A_𝔭` (`KatoLam` acting on the kernel through `katoFullEquiv`, `katoR1LHKerModuleLam`). -/
def katoR1LHKer :
    LocalizedModule (katoPrime 𝔭).primeCompl (LinearMap.ker (katoR1LocTate M E χ hχ hc)) ≃+
      LinearMap.ker (katoR1LocCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoR1LH_injective 𝔭) (katoR1LH_two 𝔭)) :=
  _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHKer E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (katoPrime 𝔭) _ (katoR1LH_injective 𝔭) (katoR1LH_two 𝔭)
    (katoLocalizationEquiv 𝔭) (katoR1LH_hcompat 𝔭) hc

/-- `katoR1LHKer 𝔭` is the abstract `katoR1LHKer` at `Q = katoPrime 𝔭`, `B = A_𝔭`,
`e = katoLocalizationEquiv 𝔭` (so the abstract `katoR1LHKer_mk` applies). -/
theorem katoR1LHKer_eq :
    katoR1LHKer E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk 𝔭 hc =
      _root_.ZInQ.Manuscript.RC.KatoSupport.katoR1LHKer E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (katoPrime 𝔭) _ (katoR1LH_injective 𝔭) (katoR1LH_two 𝔭)
        (katoLocalizationEquiv 𝔭) (katoR1LH_hcompat 𝔭) hc :=
  rfl

end KerAtPrime

end ConeData

end ZInQ.Manuscript.RC.KatoSupport.LamHalf
