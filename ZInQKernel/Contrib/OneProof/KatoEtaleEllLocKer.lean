import ZInQKernel.Contrib.OneProof.KatoEtaleEllLoc
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1LamHalfInst
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoH2locFG

/-! # The kernel of Kato's localisation map for `E_ℓ` at `A_𝔭`, and `H²_loc` finiteness

For `ℓ ≠ 0`, a binary family `fam`, a constituent `x` and a prime `𝔭` of `A = Λ[1/2]`, with
`A_𝔭` a `cycIwasawaRing`-algebra through `katoELAtPrimeAlgebra 𝔭 = cycLocalizationAlgebra 𝔭`:

* `katoR1LHKer_smul` (abstract): the localisation bridge `katoR1LHKer` is semilinear along
  `e : (KatoLam)_Q ≃+* B`; `LamHalf.katoR1LHKer_smul` at `Q = katoPrime 𝔭`, `B = A_𝔭`,
  `e = katoLocalizationEquiv 𝔭`.
* `katoELHL_fg_kill`: under Kato (12.2.3) for `𝐇²_loc` (`katoHLKato1223`), `katoELH2loc` is
  finitely generated over `A_𝔭` and killed by a nonzero element (`katoHL_fg_kill` at `R = A_𝔭`);
  `katoELHL_fg_kill'` with the hypothesis written through `Kato1223`.
* `katoELConeCast_heq`, `katoELKerCongr` (generic): a map transported along an equality of cones
  is heterogeneously equal to itself; kernels of heterogeneously equal maps are equivalent.
  `katoELLoc_heq`, `katoELLoc_heq_cone`: `katoELLoc` is heterogeneously equal to `katoELGLLoc` and
  to `katoR1LocCone` at the bridge cone; `katoELLocKerCast : ker katoR1LocCone ≃ₗ ker katoELLoc`.
* `katoELLocKerBC : A_𝔭 ⊗[fullIwasawaRing] ker katoR1LocTate ≃ₗ[A_𝔭] ker katoELLoc`
  (`katoR1LocTate_ker` at the bridge cone, then `katoELLocKerCast`).
* `katoELLocBridge : LocalizedModule (katoPrime 𝔭).primeCompl (ker katoR1LocTate) ≃+
  A_𝔭 ⊗[fullIwasawaRing] ker katoR1LocTate` (`katoR1LHBridge` and the change of rings, as in
  `katoR1LHKer`), with `katoELLocBridge_smul` and `katoELLocBridge_mk`.
* `katoELLocKer_equiv : LocalizedModule (katoPrime 𝔭).primeCompl (ker katoR1LocTate) ≃+
  ker katoELLoc` (`katoELLocBridge` then `katoELLocKerBC`), with `katoELLocKer_equiv_smul`
  (semilinear along `katoLocalizationEquiv 𝔭`, read through the linear `katoELLocKerBC`) and
  `katoELLocKer_equiv_mk`
  (`z/1 ↦ katoELLocKerBC (1 ⊗ z)`).

`KatoLam` acts on `ker katoR1LocTate` through `katoR1LHKerModuleLam` (bound by `letI` in the
statements). No instances are added.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField

open scoped TensorProduct

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.K16Shapiro

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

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

section KerAtB

variable (Q : Ideal KatoLam) [Q.IsPrime] (B : Type) [CommRing B] [IsDomain B]
  [Algebra cycIwasawaRing B] [Module.Flat cycIwasawaRing B]
  (hR : Function.Injective (algebraMap cycIwasawaRing B)) (h2 : IsUnit (2 : B))
  (e : Localization.AtPrime Q ≃+* B)
  (hcompat : e.toRingHom.comp (algebraMap KatoLam (Localization.AtPrime Q)) =
    (algebraMap cycIwasawaRing B).comp (fullProj.comp katoFullEquiv.toRingHom))

variable [E.IsElliptic] (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ))

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

attribute [local instance] katoR1LHKerModuleLam

/-- **The localisation bridge on kernels is semilinear** along `e`:
`katoR1LHKer (r • z) = e r • katoR1LHKer z`. -/
theorem katoR1LHKer_smul (r : Localization.AtPrime Q)
    (z : LocalizedModule Q.primeCompl (LinearMap.ker (katoR1LocTate M E χ hχ hc))) :
    katoR1LHKer E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk Q B hR h2 e hcompat hc (r • z) =
      e r • katoR1LHKer E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk Q B hR h2 e hcompat hc z := by
  simp only [katoR1LHKer, AddEquiv.trans_apply, katoR1LHBridge_smul, LinearEquiv.coe_toAddEquiv]
  exact (congrArg (katoR1LocTate_ker E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk B hR h2 hc)
    ((katoCKSurjBC katoFullEquiv.toRingHom katoFullEquiv.surjective B (katoR1LH_smulLam B)
      (LinearMap.ker (katoR1LocTate M E χ hχ hc)) (fun _ _ => rfl)).map_smul (e r) _)).trans
    ((katoR1LocTate_ker E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk B hR h2 hc).map_smul (e r) _)

end KerAtB

end ConeData

section Generic

/-- A map out of `C'.H2j`, transported along `h : C = C'`, is heterogeneously equal to itself. -/
theorem katoELConeCast_heq {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]
    {C C' : K16ConeData R} (h : C = C') (g : C'.H2j →ₗ[R] X) :
    HEq (h ▸ g : C.H2j →ₗ[R] X) g := by
  subst h
  rfl

/-- **Kernels along an equality of cones**: for `h : C = C'` and heterogeneously equal maps
`f : C.H2j →ₗ X`, `g : C'.H2j →ₗ X`, `ker f ≃ₗ ker g`. -/
def katoELKerCongr {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]
    {C C' : K16ConeData R} (h : C = C') (f : C.H2j →ₗ[R] X) (g : C'.H2j →ₗ[R] X)
    (hfg : HEq f g) : LinearMap.ker f ≃ₗ[R] LinearMap.ker g := by
  subst h
  exact LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (eq_of_heq hfg))

/-- `katoELKerCongr` as an additive equivalence (its additive structures are the ones instance
search finds on the two kernels). -/
def katoELKerCongrAdd {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]
    {C C' : K16ConeData R} (h : C = C') (f : C.H2j →ₗ[R] X) (g : C'.H2j →ₗ[R] X)
    (hfg : HEq f g) : LinearMap.ker f ≃+ LinearMap.ker g := by
  subst h
  exact (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (eq_of_heq hfg))).toAddEquiv

/-- The inverse of `katoELKerCongrAdd` is that of `katoELKerCongr`. -/
theorem katoELKerCongrAdd_symm_apply {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]
    {C C' : K16ConeData R} (h : C = C') (f : C.H2j →ₗ[R] X) (g : C'.H2j →ₗ[R] X)
    (hfg : HEq f g) (y : LinearMap.ker g) :
    (katoELKerCongrAdd h f g hfg).symm y = (katoELKerCongr h f g hfg).symm y := by
  subst h
  rfl

/-- The inverse of `katoELKerCongrAdd` is `R`-linear. -/
theorem katoELKerCongrAdd_symm_smul {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]
    {C C' : K16ConeData R} (h : C = C') (f : C.H2j →ₗ[R] X) (g : C'.H2j →ₗ[R] X)
    (hfg : HEq f g) (c : R) (y : LinearMap.ker g) :
    (katoELKerCongrAdd h f g hfg).symm (c • y) = c • (katoELKerCongrAdd h f g hfg).symm y := by
  rw [katoELKerCongrAdd_symm_apply, katoELKerCongrAdd_symm_apply, LinearEquiv.map_smul]

/-- An additive equivalence onto a kernel, built as `φ.trans ψ` with `φ` semilinear along `σ`
and `ψ` linear, is semilinear along `σ`. -/
theorem katoELKer_trans_smul {A R X M N : Type} [CommRing A] [CommRing R] [AddCommGroup X]
    [Module R X] {C : K16ConeData R} (f : C.H2j →ₗ[R] X) [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module R N] (σ : A ≃+* R) (φ : M ≃+ N) (ψ : N ≃ₗ[R] LinearMap.ker f)
    (hφ : ∀ (a : A) (m : M), φ (a • m) = σ a • φ m) (a : A) (m : M) :
    (φ.trans ψ.toAddEquiv) (a • m) = σ a • (φ.trans ψ.toAddEquiv) m := by
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hφ]
  exact ψ.map_smul (σ a) (φ m)

end Generic

section FG

variable {N₀ : ℕ}

/-- **`H²_loc` of `E_ℓ` at `A_𝔭` is finitely generated and killed by a nonzero element**, from
Kato (12.2.3) for `𝐇²_loc` (`katoHL_fg_kill` at `R = A_𝔭`, `katoELAtPrimeAlgebra 𝔭`). -/
theorem katoELHL_fg_kill (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (h23 : katoHLKato1223 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)) :
    ∃ (n : ℕ) (v : Fin n → katoELH2loc ℓ hℓ fam x 𝔭),
      Submodule.span (Localization.AtPrime 𝔭) (Set.range v) = ⊤ ∧
        ∃ a : Localization.AtPrime 𝔭, a ≠ 0 ∧ ∀ m : katoELH2loc ℓ hℓ fam x 𝔭, a • m = 0 := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  exact katoHL_fg_kill (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (ellFamilyM ℓ fam) (Localization.AtPrime 𝔭) (katoELAtPrime_injective 𝔭)
    (katoELAtPrime_isUnit_two 𝔭) h23

/-- `katoELHL_fg_kill` with the hypothesis written as Kato (12.2.3) for the family
`q ↦ 𝐇^q_loc,Kato` at `q = 2` (`KatoLam` acting through `katoHLModuleLam`). -/
theorem katoELHL_fg_kill' (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (h23 : @Kato1223 (fun q => (katoKLHlocKato (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) q : Type)) (fun _ => inferInstance)
      (fun q => katoHLModuleLam (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) q) 2) :
    ∃ (n : ℕ) (v : Fin n → katoELH2loc ℓ hℓ fam x 𝔭),
      Submodule.span (Localization.AtPrime 𝔭) (Set.range v) = ⊤ ∧
        ∃ a : Localization.AtPrime 𝔭, a ≠ 0 ∧ ∀ m : katoELH2loc ℓ hℓ fam x 𝔭, a • m = 0 :=
  katoELHL_fg_kill ℓ hℓ fam x 𝔭 h23

end FG

section Ker

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

attribute [local instance] katoK16ConcΩField katoK16ConcΩ'Field
attribute [local instance] katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
attribute [local instance] katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure
  katoK16ConcΩ_isSepClosed katoK16ConcΩ'_isSepClosed

variable {N₀ : ℕ}

/-- The compatibility `katoR1LH_hcompat` for the algebra `katoELAtPrimeAlgebra 𝔭`. -/
theorem katoELhcompat (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    (katoLocalizationEquiv 𝔭).toRingHom.comp
        (algebraMap KatoLam (Localization.AtPrime (katoPrime 𝔭))) =
      (@algebraMap cycIwasawaRing (Localization.AtPrime 𝔭) _ _ (katoELAtPrimeAlgebra 𝔭)).comp
        (fullProj.comp katoFullEquiv.toRingHom) :=
  LamHalf.katoR1LH_hcompat 𝔭

/-- `katoELLoc` and `katoELGLLoc` are heterogeneously equal (`katoELLoc_eq`). -/
theorem katoELLoc_heq (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    HEq (katoELLoc ℓ hℓ fam x 𝔭) (katoELGLLoc ℓ hℓ fam x 𝔭) :=
  katoELConeCast_heq (katoELGLCone_eq ℓ hℓ fam x 𝔭) (katoELGLLoc ℓ hℓ fam x 𝔭)

/-- `katoELLoc` and `katoR1LocCone` at the bridge cone are heterogeneously equal. -/
theorem katoELLoc_heq_cone (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    haveI _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
    haveI _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
    letI _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
        DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
          (ellTate (Ecurve ℓ) Qb) :=
      fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
    haveI _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
        SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
          (ellTate (Ecurve ℓ) Qb) :=
      fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
    HEq (katoELLoc ℓ hℓ fam x 𝔭) (katoR1LocCone
        (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
        (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
        (fun _ => ellTate (Ecurve ℓ) Qb)
        (fun v n => concN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) n)
        (fun v n => concπN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) n)
        (fun v k => concRed (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) k)
        (fun v k => concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) k)
        (fun v k t => concRed_hπr (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) k t)
        (fun v k t => concRed_twist (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) k _ t)
        (katoK16ConcρT (Ecurve ℓ) (familyChar Qb fam x))
        (katoK16ConcρT_cont (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
        (fun _ _ _ => rfl)
        (fun v n => concPd (katoK16ConcEmb v) n)
        (fun v n => concπP (katoK16ConcEmb v) n)
        (fun v n => concEPmod (katoK16ConcEmb v) n)
        (fun v n => deckGamma n (concDeckChar (katoK16ConcEmb v) n))
        (fun v n => concPd_isModDeckAction (katoK16ConcEmb v) n)
        (fun v => conc_hcPmod (katoK16ConcEmb v))
        (fun v n m => (concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) n).two_pow_nsmul m)
        (fun v n g => concRmul (katoK16ConcEmb v) n g)
        (fun v n g p => mul_comm (MonoidAlgebra.single g (1 : ZMod (2 ^ n)))
          (concEPmod (katoK16ConcEmb v) n p))
        (fun v n => conc_hPmod_frob (katoK16ConcEmb v)
          (k16PlaceFrobLift ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
          (k16PlaceFrobLift_mk ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
          (katoK16PlaceQ_odd ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) n)
        (fun v n => concιsK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
          (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
        (fun v n => conc_hτ (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) coeff_hGS n)
        (fun v n g => conc_hg (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) coeff_hGS n g)
        (fun v n => conc_hNfinK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
          (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
        (fun _ => finrank_ellTate (Ecurve ℓ) Qb)
        (Localization.AtPrime 𝔭) (katoELAtPrime_injective 𝔭) (katoELAtPrime_isUnit_two 𝔭)) :=
  (katoELLoc_heq ℓ hℓ fam x 𝔭).trans (heq_of_eq (katoELGLLoc_eq ℓ hℓ fam x 𝔭))

/-- **`ker katoR1LocCone` at the bridge cone `≃ₗ ker katoELLoc`**: `katoELKerCongr` along
`katoELCone_bridge` and `katoELLoc_heq_cone`. -/
def katoELLocKerCast (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    haveI _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
    haveI _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
    letI _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
        DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
          (ellTate (Ecurve ℓ) Qb) :=
      fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
    haveI _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
        SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
          (ellTate (Ecurve ℓ) Qb) :=
      fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
    LinearMap.ker (katoR1LocCone
        (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
        (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
        (fun _ => ellTate (Ecurve ℓ) Qb)
        (fun v n => concN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) n)
        (fun v n => concπN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) n)
        (fun v k => concRed (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) k)
        (fun v k => concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) k)
        (fun v k t => concRed_hπr (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) k t)
        (fun v k t => concRed_twist (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) k _ t)
        (katoK16ConcρT (Ecurve ℓ) (familyChar Qb fam x))
        (katoK16ConcρT_cont (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
        (fun _ _ _ => rfl)
        (fun v n => concPd (katoK16ConcEmb v) n)
        (fun v n => concπP (katoK16ConcEmb v) n)
        (fun v n => concEPmod (katoK16ConcEmb v) n)
        (fun v n => deckGamma n (concDeckChar (katoK16ConcEmb v) n))
        (fun v n => concPd_isModDeckAction (katoK16ConcEmb v) n)
        (fun v => conc_hcPmod (katoK16ConcEmb v))
        (fun v n m => (concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) n).two_pow_nsmul m)
        (fun v n g => concRmul (katoK16ConcEmb v) n g)
        (fun v n g p => mul_comm (MonoidAlgebra.single g (1 : ZMod (2 ^ n)))
          (concEPmod (katoK16ConcEmb v) n p))
        (fun v n => conc_hPmod_frob (katoK16ConcEmb v)
          (k16PlaceFrobLift ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
          (k16PlaceFrobLift_mk ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
          (katoK16PlaceQ_odd ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) n)
        (fun v n => concιsK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
          (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
        (fun v n => conc_hτ (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) coeff_hGS n)
        (fun v n g => conc_hg (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) coeff_hGS n g)
        (fun v n => conc_hNfinK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
          (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
        (fun _ => finrank_ellTate (Ecurve ℓ) Qb)
        (Localization.AtPrime 𝔭) (katoELAtPrime_injective 𝔭) (katoELAtPrime_isUnit_two 𝔭)) ≃ₗ[Localization.AtPrime 𝔭]
      LinearMap.ker (katoELLoc ℓ hℓ fam x 𝔭) :=
  (katoELKerCongr (katoELCone_bridge ℓ hℓ fam x 𝔭) (katoELLoc ℓ hℓ fam x 𝔭) _
    (katoELLoc_heq_cone ℓ hℓ fam x 𝔭)).symm

/-- `katoELLocKerCast` as an additive equivalence (`katoELKerCongrAdd`). -/
def katoELLocKerCastAdd (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    haveI _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
    haveI _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
    letI _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
        DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
          (ellTate (Ecurve ℓ) Qb) :=
      fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
    haveI _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
        SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
          (ellTate (Ecurve ℓ) Qb) :=
      fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
    LinearMap.ker (katoR1LocCone
        (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
        (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
        (fun _ => ellTate (Ecurve ℓ) Qb)
        (fun v n => concN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) n)
        (fun v n => concπN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) n)
        (fun v k => concRed (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) k)
        (fun v k => concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) k)
        (fun v k t => concRed_hπr (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) k t)
        (fun v k t => concRed_twist (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) k _ t)
        (katoK16ConcρT (Ecurve ℓ) (familyChar Qb fam x))
        (katoK16ConcρT_cont (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
        (fun _ _ _ => rfl)
        (fun v n => concPd (katoK16ConcEmb v) n)
        (fun v n => concπP (katoK16ConcEmb v) n)
        (fun v n => concEPmod (katoK16ConcEmb v) n)
        (fun v n => deckGamma n (concDeckChar (katoK16ConcEmb v) n))
        (fun v n => concPd_isModDeckAction (katoK16ConcEmb v) n)
        (fun v => conc_hcPmod (katoK16ConcEmb v))
        (fun v n m => (concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) n).two_pow_nsmul m)
        (fun v n g => concRmul (katoK16ConcEmb v) n g)
        (fun v n g p => mul_comm (MonoidAlgebra.single g (1 : ZMod (2 ^ n)))
          (concEPmod (katoK16ConcEmb v) n p))
        (fun v n => conc_hPmod_frob (katoK16ConcEmb v)
          (k16PlaceFrobLift ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
          (k16PlaceFrobLift_mk ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
          (katoK16PlaceQ_odd ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) n)
        (fun v n => concιsK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
          (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
        (fun v n => conc_hτ (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) coeff_hGS n)
        (fun v n g => conc_hg (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) coeff_hGS n g)
        (fun v n => conc_hNfinK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
          (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
        (fun _ => finrank_ellTate (Ecurve ℓ) Qb)
        (Localization.AtPrime 𝔭) (katoELAtPrime_injective 𝔭) (katoELAtPrime_isUnit_two 𝔭)) ≃+
      LinearMap.ker (katoELLoc ℓ hℓ fam x 𝔭) :=
  (katoELKerCongrAdd (katoELCone_bridge ℓ hℓ fam x 𝔭) (katoELLoc ℓ hℓ fam x 𝔭) _
    (katoELLoc_heq_cone ℓ hℓ fam x 𝔭)).symm

/-- **`A_𝔭 ⊗_Λ ker katoR1LocTate ≃ₗ[A_𝔭] ker katoELLoc`** (`Λ` acting on `A_𝔭` through
`fullProj`, `katoKLAlgOfCyc`): `katoR1LocTate_ker` at the bridge cone, then `katoELLocKerCast`. -/
def katoELLocKerBC (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hc : KatoContinuous (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    letI _iK : Algebra fullIwasawaRing (Localization.AtPrime 𝔭) :=
      katoKLAlgOfCyc (Localization.AtPrime 𝔭)
    Localization.AtPrime 𝔭 ⊗[fullIwasawaRing] LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc) ≃ₗ[Localization.AtPrime 𝔭]
      LinearMap.ker (katoELLoc ℓ hℓ fam x 𝔭) :=
  haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  haveI _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
  haveI _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
  letI _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  haveI _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  letI _iK : Algebra fullIwasawaRing (Localization.AtPrime 𝔭) :=
    katoKLAlgOfCyc (Localization.AtPrime 𝔭)
  (katoR1LocTate_ker
    (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
    (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (fun _ => ellTate (Ecurve ℓ) Qb)
    (fun v n => concN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) n)
    (fun v n => concπN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) n)
    (fun v k => concRed (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k)
    (fun v k => concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) k)
    (fun v k t => concRed_hπr (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k t)
    (fun v k t => concRed_twist (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k _ t)
    (katoK16ConcρT (Ecurve ℓ) (familyChar Qb fam x))
    (katoK16ConcρT_cont (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
    (fun _ _ _ => rfl)
    (fun v n => concPd (katoK16ConcEmb v) n)
    (fun v n => concπP (katoK16ConcEmb v) n)
    (fun v n => concEPmod (katoK16ConcEmb v) n)
    (fun v n => deckGamma n (concDeckChar (katoK16ConcEmb v) n))
    (fun v n => concPd_isModDeckAction (katoK16ConcEmb v) n)
    (fun v => conc_hcPmod (katoK16ConcEmb v))
    (fun v n m => (concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) n).two_pow_nsmul m)
    (fun v n g => concRmul (katoK16ConcEmb v) n g)
    (fun v n g p => mul_comm (MonoidAlgebra.single g (1 : ZMod (2 ^ n)))
      (concEPmod (katoK16ConcEmb v) n p))
    (fun v n => conc_hPmod_frob (katoK16ConcEmb v)
      (k16PlaceFrobLift ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (k16PlaceFrobLift_mk ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (katoK16PlaceQ_odd ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) n)
    (fun v n => concιsK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
      (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (fun v n => conc_hτ (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) coeff_hGS n)
    (fun v n g => conc_hg (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) coeff_hGS n g)
    (fun v n => conc_hNfinK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
      (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (fun _ => finrank_ellTate (Ecurve ℓ) Qb)
    (Localization.AtPrime 𝔭) (katoELAtPrime_injective 𝔭) (katoELAtPrime_isUnit_two 𝔭) hc).trans
    (katoELLocKerCast ℓ hℓ fam x 𝔭)

/-- **The localisation bridge for `ker katoR1LocTate` at `A_𝔭`**:
`LocalizedModule (katoPrime 𝔭).primeCompl (ker katoR1LocTate) ≃+ A_𝔭 ⊗[fullIwasawaRing] ker katoR1LocTate`,
`katoR1LHBridge` at `Q = katoPrime 𝔭`, `B = A_𝔭`, `e = katoLocalizationEquiv 𝔭`, followed by the change
of rings `katoCKSurjBC` along `katoFullEquiv` (as in `katoR1LHKer`). -/
def katoELLocBridge (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hc : KatoContinuous (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
    letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) :=
      katoR1LHKerModuleLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    letI _iK : Algebra fullIwasawaRing (Localization.AtPrime 𝔭) :=
      katoKLAlgOfCyc (Localization.AtPrime 𝔭)
    LocalizedModule (katoPrime 𝔭).primeCompl (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) ≃+
      Localization.AtPrime 𝔭 ⊗[fullIwasawaRing] LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc) :=
  haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  haveI _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
  haveI _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
  letI _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  haveI _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  letI _iK : Algebra fullIwasawaRing (Localization.AtPrime 𝔭) :=
    katoKLAlgOfCyc (Localization.AtPrime 𝔭)
  letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) :=
    katoR1LHKerModuleLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc
  letI _iN : Algebra KatoLam (Localization.AtPrime 𝔭) := katoNAAlgLamOfCyc (Localization.AtPrime 𝔭)
  (katoR1LHBridge (katoPrime 𝔭) (Localization.AtPrime 𝔭) (katoLocalizationEquiv 𝔭) (katoELhcompat 𝔭)
      (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc))).trans
    (katoCKSurjBC katoFullEquiv.toRingHom katoFullEquiv.surjective (Localization.AtPrime 𝔭)
      (katoR1LH_smulLam (Localization.AtPrime 𝔭)) (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) (fun _ _ => rfl)).toAddEquiv

/-- `katoELLocBridge` is semilinear along `katoLocalizationEquiv 𝔭`. -/
theorem katoELLocBridge_smul (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hc : KatoContinuous (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
    letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) :=
      katoR1LHKerModuleLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    letI _iK : Algebra fullIwasawaRing (Localization.AtPrime 𝔭) :=
      katoKLAlgOfCyc (Localization.AtPrime 𝔭)
    ∀ (a : Localization.AtPrime (katoPrime 𝔭))
      (m : LocalizedModule (katoPrime 𝔭).primeCompl (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc))),
      katoELLocBridge ℓ hℓ fam x 𝔭 hc (a • m) =
        katoLocalizationEquiv 𝔭 a • katoELLocBridge ℓ hℓ fam x 𝔭 hc m := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  have _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  have _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
  have _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
  let _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  have _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  let _iL : Module KatoLam (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) :=
    katoR1LHKerModuleLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc
  let _iK : Algebra fullIwasawaRing (Localization.AtPrime 𝔭) :=
    katoKLAlgOfCyc (Localization.AtPrime 𝔭)
  let _iN : Algebra KatoLam (Localization.AtPrime 𝔭) := katoNAAlgLamOfCyc (Localization.AtPrime 𝔭)
  intro a m
  simp only [katoELLocBridge, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv, katoR1LHBridge_smul]
  exact (katoCKSurjBC katoFullEquiv.toRingHom katoFullEquiv.surjective (Localization.AtPrime 𝔭)
      (katoR1LH_smulLam (Localization.AtPrime 𝔭)) (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) (fun _ _ => rfl)).map_smul _ _

/-- `katoELLocBridge (z/1) = 1 ⊗ z`. -/
theorem katoELLocBridge_mk (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hc : KatoContinuous (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
    letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) :=
      katoR1LHKerModuleLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    letI _iK : Algebra fullIwasawaRing (Localization.AtPrime 𝔭) :=
      katoKLAlgOfCyc (Localization.AtPrime 𝔭)
    ∀ z : LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc),
      katoELLocBridge ℓ hℓ fam x 𝔭 hc (LocalizedModule.mk z 1) = 1 ⊗ₜ z := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  have _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  have _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
  have _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
  let _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  have _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  let _iL : Module KatoLam (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) :=
    katoR1LHKerModuleLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc
  let _iK : Algebra fullIwasawaRing (Localization.AtPrime 𝔭) :=
    katoKLAlgOfCyc (Localization.AtPrime 𝔭)
  let _iN : Algebra KatoLam (Localization.AtPrime 𝔭) := katoNAAlgLamOfCyc (Localization.AtPrime 𝔭)
  intro z
  simp only [katoELLocBridge, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv, katoR1LHBridge_mk]
  exact katoCKSurjBC_tmul katoFullEquiv.toRingHom katoFullEquiv.surjective (Localization.AtPrime 𝔭)
    (katoR1LH_smulLam (Localization.AtPrime 𝔭)) _ (fun _ _ => rfl) 1 z

/-- **`LocalizedModule (katoPrime 𝔭).primeCompl (ker katoR1LocTate) ≃+ ker katoELLoc`**:
`katoELLocBridge` (the localisation bridge `katoR1LHBridge` at `Q = katoPrime 𝔭`, `B = A_𝔭`,
`e = katoLocalizationEquiv 𝔭`, and the change of rings along `katoFullEquiv`), then `katoELLocKerBC`
(`katoR1LocTate_ker` followed by `katoELLocKerCast`); this is the composite defining `katoR1LHKer`,
read on `ker katoELLoc`. `KatoLam` acts on the kernel through `katoR1LHKerModuleLam`. -/
def katoELLocKer_equiv (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hc : KatoContinuous (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
    letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) :=
      katoR1LHKerModuleLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc
    LocalizedModule (katoPrime 𝔭).primeCompl (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) ≃+
      LinearMap.ker (katoELLoc ℓ hℓ fam x 𝔭) :=
  (katoELLocBridge ℓ hℓ fam x 𝔭 hc).trans (katoELLocKerBC ℓ hℓ fam x 𝔭 hc).toAddEquiv

/-- **`katoELLocKer_equiv` is semilinear along `katoLocalizationEquiv 𝔭`**, read through the
`A_𝔭`-linear `katoELLocKerBC`: `katoELLocKer_equiv (r • z) = katoELLocKerBC (e r • katoELLocBridge z)`
with `e = katoLocalizationEquiv 𝔭`. -/
theorem katoELLocKer_equiv_smul (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hc : KatoContinuous (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)))
    (r : Localization.AtPrime (katoPrime 𝔭)) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
    letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) :=
      katoR1LHKerModuleLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    letI _iK : Algebra fullIwasawaRing (Localization.AtPrime 𝔭) :=
      katoKLAlgOfCyc (Localization.AtPrime 𝔭)
    ∀ z : LocalizedModule (katoPrime 𝔭).primeCompl (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)),
      katoELLocKer_equiv ℓ hℓ fam x 𝔭 hc (r • z) =
        katoELLocKerBC ℓ hℓ fam x 𝔭 hc
          (katoLocalizationEquiv 𝔭 r • katoELLocBridge ℓ hℓ fam x 𝔭 hc z) :=
  fun z => congrArg (katoELLocKerBC ℓ hℓ fam x 𝔭 hc) (katoELLocBridge_smul ℓ hℓ fam x 𝔭 hc r z)

/-- `katoELLocKer_equiv (z/1) = katoELLocKerBC (1 ⊗ z)`. -/
theorem katoELLocKer_equiv_mk (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hc : KatoContinuous (ellTate (Ecurve ℓ) Qb) (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
    letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc)) :=
      katoR1LHKerModuleLam (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    letI _iK : Algebra fullIwasawaRing (Localization.AtPrime 𝔭) :=
      katoKLAlgOfCyc (Localization.AtPrime 𝔭)
    ∀ z : LinearMap.ker (katoR1LocTate (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) hc),
      katoELLocKer_equiv ℓ hℓ fam x 𝔭 hc (LocalizedModule.mk z 1) =
        katoELLocKerBC ℓ hℓ fam x 𝔭 hc (1 ⊗ₜ z) :=
  fun z => congrArg (katoELLocKerBC ℓ hℓ fam x 𝔭 hc) (katoELLocBridge_mk ℓ hℓ fam x 𝔭 hc z)

end Ker

end ZInQ.Manuscript.RC.KatoSupport
