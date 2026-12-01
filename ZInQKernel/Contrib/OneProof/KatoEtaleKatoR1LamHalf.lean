import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1LocTate
import Mathlib.RingTheory.Localization.BaseChange

/-! # Localising at a height-one prime: the bridge `LocalizedModule ≃ A_𝔭 ⊗ -`

Abstract form (no reference to the ring the prime lives in). The data are

* a prime `Q` of `KatoLam` (in the application `Q = katoPrime 𝔭`);
* a ring `B` with a `cycIwasawaRing`-algebra structure (in the application `B = A_𝔭`, the
  structure coming from `cycToLocalization 𝔭`), on which `KatoLam` acts through the natural
  `katoNAAlgLamOfCyc B` and `fullIwasawaRing` through `katoNAAlgOfCyc B`;
* a ring isomorphism `e : Localization.AtPrime Q ≃+* B` (in the application
  `katoLocalizationEquiv 𝔭`) with the compatibility `hcompat`:
  `e ∘ algebraMap = algebraMap ∘ fullProj ∘ katoFullEquiv`.

Results.

* `katoR1LHAbs`: for a submonoid `S` of a commutative ring `A`, an `A`-algebra `B` and a ring
  isomorphism `e : Localization S ≃+* B` over `A`, `LocalizedModule S X ≃+ B ⊗[A] X`,
  `z/1 ↦ 1 ⊗ z`, semilinear along `e` (stated at `Type u`).
* `katoR1LHBridge Q B e hcompat X : LocalizedModule Q.primeCompl X ≃+ B ⊗[KatoLam] X` with
  `katoR1LHBridge_smul` and `katoR1LHBridge_mk`; `katoR1LH_ringCompat`; the `fullIwasawaRing`
  form `katoR1LHBridgeFull` (prime `katoR1LHFullPrime Q = Q.map katoFullEquiv`).
* `katoR1LHMjBridge` (the inverse at a module `H`), `katoR1LHMjBridgeNA` at `H = 𝐇¹_nat`.
* `katoR1LHKer`, `katoR1LHKerFull`: `LocalizedModule (ker katoR1LocTate) ≃+ ker katoR1LocCone`
  at `R = B` (for `B` a flat `cycIwasawaRing`-domain with `2 ∈ Bˣ` and injective structure map). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

universe u

section Abstract

variable {A : Type u} [CommRing A] (S : Submonoid A) {B : Type u} [CommRing B] [Algebra A B]
  (e : Localization S ≃+* B) (he : ∀ a : A, e (algebraMap A (Localization S) a) = algebraMap A B a)
  (X : Type u) [AddCommGroup X] [Module A X]

/-- `e` as an isomorphism of `A`-algebras. -/
def katoR1LHAlgEquiv : Localization S ≃ₐ[A] B :=
  AlgEquiv.ofRingEquiv (f := e) he

theorem katoR1LHAlgEquiv_apply (r : Localization S) : katoR1LHAlgEquiv S e he r = e r :=
  rfl

/-- `B ⊗[A] X ≃ₗ[A] Localization S ⊗[A] X` along `e⁻¹`. -/
def katoR1LHCongr : Localization S ⊗[A] X ≃ₗ[A] B ⊗[A] X :=
  TensorProduct.congr (katoR1LHAlgEquiv S e he).toLinearEquiv (LinearEquiv.refl A X)

theorem katoR1LHCongr_tmul (r : Localization S) (x : X) :
    katoR1LHCongr S e he X (r ⊗ₜ x) = e r ⊗ₜ x :=
  rfl

theorem katoR1LHCongr_smul (r : Localization S) (w : Localization S ⊗[A] X) :
    katoR1LHCongr S e he X (r • w) = e r • katoR1LHCongr S e he X w := by
  induction w using TensorProduct.inductionOn with
  | tmul s x =>
    rw [TensorProduct.smul_tmul', katoR1LHCongr_tmul, katoR1LHCongr_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, map_mul]
  | add w w' hw hw' => rw [smul_add, map_add, map_add, hw, hw', smul_add]

/-- **`LocalizedModule S X ≃+ B ⊗[A] X`** for a ring isomorphism `e : Localization S ≃+* B` over
`A`: `LocalizedModule S X ≃ Localization S ⊗[A] X` (`LocalizedModule.isBaseChange`), then `e ⊗ id`. -/
def katoR1LHAbs : LocalizedModule S X ≃+ B ⊗[A] X :=
  (LocalizedModule.isBaseChange S X).equiv.symm.toAddEquiv.trans
    (katoR1LHCongr S e he X).toAddEquiv

theorem katoR1LHAbs_apply (z : LocalizedModule S X) :
    katoR1LHAbs S e he X z =
      katoR1LHCongr S e he X ((LocalizedModule.isBaseChange S X).equiv.symm z) :=
  rfl

/-- `katoR1LHAbs (z/1) = 1 ⊗ z`. -/
theorem katoR1LHAbs_mk (z : X) : katoR1LHAbs S e he X (LocalizedModule.mk z 1) = 1 ⊗ₜ z := by
  rw [katoR1LHAbs_apply, ← LocalizedModule.mkLinearMap_apply, IsBaseChange.equiv_symm_apply,
    katoR1LHCongr_tmul, map_one]

/-- `katoR1LHAbs` is semilinear along `e`. -/
theorem katoR1LHAbs_smul (r : Localization S) (z : LocalizedModule S X) :
    katoR1LHAbs S e he X (r • z) = e r • katoR1LHAbs S e he X z := by
  rw [katoR1LHAbs_apply, katoR1LHAbs_apply, LinearEquiv.map_smul, katoR1LHCongr_smul]

/-- The inverse is semilinear along `e⁻¹`. -/
theorem katoR1LHAbs_symm_smul (b : B) (w : B ⊗[A] X) :
    (katoR1LHAbs S e he X).symm (b • w) = e.symm b • (katoR1LHAbs S e he X).symm w := by
  apply (katoR1LHAbs S e he X).injective
  rw [AddEquiv.apply_symm_apply, katoR1LHAbs_smul, AddEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]

/-- The inverse sends `1 ⊗ z` to `z/1`. -/
theorem katoR1LHAbs_symm_tmul (z : X) :
    (katoR1LHAbs S e he X).symm (1 ⊗ₜ z) = LocalizedModule.mk z 1 := by
  rw [AddEquiv.symm_apply_eq, katoR1LHAbs_mk]

end Abstract

section Bridge

variable (Q : Ideal KatoLam) [Q.IsPrime] (B : Type) [CommRing B] [Algebra cycIwasawaRing B]
  (e : Localization.AtPrime Q ≃+* B)
  (hcompat : e.toRingHom.comp (algebraMap KatoLam (Localization.AtPrime Q)) =
    (algebraMap cycIwasawaRing B).comp (fullProj.comp katoFullEquiv.toRingHom))

attribute [local instance] katoNAAlgLamOfCyc

include hcompat in
/-- **Ring compatibility**: `KatoLam → Localization.AtPrime Q → B` (along `e`) is the natural
structure map `katoNAAlgLamOfCyc B` (`KatoLam` acting through `fullProj ∘ katoFullEquiv`). -/
theorem katoR1LH_ringCompat :
    e.toRingHom.comp (algebraMap KatoLam (Localization.AtPrime Q)) = algebraMap KatoLam B :=
  hcompat

include hcompat in
theorem katoR1LH_compat_apply (a : KatoLam) :
    e (algebraMap KatoLam (Localization.AtPrime Q) a) = algebraMap KatoLam B a :=
  RingHom.congr_fun (katoR1LH_ringCompat Q B e hcompat) a

variable (X : Type) [AddCommGroup X] [Module KatoLam X]

/-- **(1) `LocalizedModule Q.primeCompl X ≃+ B ⊗[KatoLam] X`**, `KatoLam` acting on `B` through the
natural `katoNAAlgLamOfCyc B`. -/
def katoR1LHBridge : LocalizedModule Q.primeCompl X ≃+ B ⊗[KatoLam] X :=
  katoR1LHAbs Q.primeCompl e (katoR1LH_compat_apply Q B e hcompat) X

/-- `katoR1LHBridge` is semilinear along `e`. -/
theorem katoR1LHBridge_smul (r : Localization.AtPrime Q) (z : LocalizedModule Q.primeCompl X) :
    katoR1LHBridge Q B e hcompat X (r • z) = e r • katoR1LHBridge Q B e hcompat X z :=
  katoR1LHAbs_smul Q.primeCompl e _ X r z

/-- `katoR1LHBridge (z/1) = 1 ⊗ z`. -/
theorem katoR1LHBridge_mk (z : X) :
    katoR1LHBridge Q B e hcompat X (LocalizedModule.mk z 1) = 1 ⊗ₜ z :=
  katoR1LHAbs_mk Q.primeCompl e _ X z

/-- **(3) `B ⊗[KatoLam] H ≃+ LocalizedModule Q.primeCompl H`**, the inverse of (1). -/
def katoR1LHMjBridge : B ⊗[KatoLam] X ≃+ LocalizedModule Q.primeCompl X :=
  (katoR1LHBridge Q B e hcompat X).symm

/-- `katoR1LHMjBridge` is semilinear along `e⁻¹`. -/
theorem katoR1LHMjBridge_smul (b : B) (w : B ⊗[KatoLam] X) :
    katoR1LHMjBridge Q B e hcompat X (b • w) = e.symm b • katoR1LHMjBridge Q B e hcompat X w :=
  katoR1LHAbs_symm_smul Q.primeCompl e _ X b w

/-- `katoR1LHMjBridge (1 ⊗ z) = z/1`. -/
theorem katoR1LHMjBridge_tmul (z : X) :
    katoR1LHMjBridge Q B e hcompat X (1 ⊗ₜ z) = LocalizedModule.mk z 1 :=
  katoR1LHAbs_symm_tmul Q.primeCompl e _ X z

end Bridge

section Full

variable (Q : Ideal KatoLam) [Q.IsPrime] (B : Type) [CommRing B] [Algebra cycIwasawaRing B]
  (e : Localization.AtPrime Q ≃+* B)
  (hcompat : e.toRingHom.comp (algebraMap KatoLam (Localization.AtPrime Q)) =
    (algebraMap cycIwasawaRing B).comp (fullProj.comp katoFullEquiv.toRingHom))

attribute [local instance] katoNAAlgOfCyc

/-- `Q.primeCompl` transported to `fullIwasawaRing` along `katoFullEquiv`. -/
abbrev katoR1LHFullSubmonoid : Submonoid fullIwasawaRing :=
  Q.primeCompl.map katoFullEquiv.toMonoidHom

/-- `Localization (katoR1LHFullSubmonoid Q) ≃+* B`: `katoFullEquiv` on localizations, then `e`. -/
def katoR1LHFullEquiv : Localization (katoR1LHFullSubmonoid Q) ≃+* B :=
  (IsLocalization.ringEquivOfRingEquiv (M := Q.primeCompl) (T := katoR1LHFullSubmonoid Q)
      (Localization.AtPrime Q)
    (Localization (katoR1LHFullSubmonoid Q)) katoFullEquiv rfl).symm.trans e

include hcompat in
theorem katoR1LHFullEquiv_algebraMap (y : fullIwasawaRing) :
    katoR1LHFullEquiv Q B e (algebraMap fullIwasawaRing (Localization (katoR1LHFullSubmonoid Q)) y) =
      algebraMap fullIwasawaRing B y := by
  obtain ⟨a, rfl⟩ := katoFullEquiv.surjective y
  have h1 : (IsLocalization.ringEquivOfRingEquiv (M := Q.primeCompl) (T := katoR1LHFullSubmonoid Q)
      (Localization.AtPrime Q)
      (Localization (katoR1LHFullSubmonoid Q)) katoFullEquiv rfl).symm
        (algebraMap fullIwasawaRing (Localization (katoR1LHFullSubmonoid Q)) (katoFullEquiv a)) =
      algebraMap KatoLam (Localization.AtPrime Q) a := by
    rw [RingEquiv.symm_apply_eq, IsLocalization.ringEquivOfRingEquiv_eq]
  exact (congrArg e h1).trans (RingHom.congr_fun hcompat a)

variable (X : Type) [AddCommGroup X] [Module fullIwasawaRing X]

/-- **(1), `fullIwasawaRing` form**: `LocalizedModule (katoR1LHFullSubmonoid Q) X ≃+ B ⊗[Λ] X`,
`Λ = fullIwasawaRing` acting on `B` through the natural `katoNAAlgOfCyc B`. -/
def katoR1LHBridgeFull : LocalizedModule (katoR1LHFullSubmonoid Q) X ≃+ B ⊗[fullIwasawaRing] X :=
  katoR1LHAbs (katoR1LHFullSubmonoid Q) (katoR1LHFullEquiv Q B e)
    (katoR1LHFullEquiv_algebraMap Q B e hcompat) X

theorem katoR1LHBridgeFull_smul (r : Localization (katoR1LHFullSubmonoid Q))
    (z : LocalizedModule (katoR1LHFullSubmonoid Q) X) :
    katoR1LHBridgeFull Q B e hcompat X (r • z) =
      katoR1LHFullEquiv Q B e r • katoR1LHBridgeFull Q B e hcompat X z :=
  katoR1LHAbs_smul _ _ _ X r z

theorem katoR1LHBridgeFull_mk (z : X) :
    katoR1LHBridgeFull Q B e hcompat X (LocalizedModule.mk z 1) = 1 ⊗ₜ z :=
  katoR1LHAbs_mk _ _ _ X z

end Full

section NA

variable (Q : Ideal KatoLam) [Q.IsPrime] (B : Type) [CommRing B] [Algebra cycIwasawaRing B]
  (e : Localization.AtPrime Q ≃+* B)
  (hcompat : e.toRingHom.comp (algebraMap KatoLam (Localization.AtPrime Q)) =
    (algebraMap cycIwasawaRing B).comp (fullProj.comp katoFullEquiv.toRingHom))
  (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

attribute [local instance] katoNAAlgLamOfCyc

/-- **(3) at `H = 𝐇¹_nat(T(χ))`**, with the `KatoLam`-structure `katoNAHModuleLamInst` of the
target of `katoNAConeMj` and `KatoLam` acting on `B` through `katoNAAlgLamOfCyc B`:
`B ⊗[KatoLam] 𝐇¹_nat ≃+ LocalizedModule Q.primeCompl 𝐇¹_nat`. -/
def katoR1LHMjBridgeNA :
    B ⊗[KatoLam] katoNAH M E χ hχ 1 ≃+ LocalizedModule Q.primeCompl (katoNAH M E χ hχ 1) :=
  katoR1LHMjBridge Q B e hcompat (katoNAH M E χ hχ 1)

theorem katoR1LHMjBridgeNA_smul (b : B) (w : B ⊗[KatoLam] katoNAH M E χ hχ 1) :
    katoR1LHMjBridgeNA Q B e hcompat M E χ hχ (b • w) =
      e.symm b • katoR1LHMjBridgeNA Q B e hcompat M E χ hχ w :=
  katoR1LHMjBridge_smul Q B e hcompat _ b w

theorem katoR1LHMjBridgeNA_tmul (z : katoNAH M E χ hχ 1) :
    katoR1LHMjBridgeNA Q B e hcompat M E χ hχ (1 ⊗ₜ z) = LocalizedModule.mk z 1 :=
  katoR1LHMjBridge_tmul Q B e hcompat _ z

end NA

section SmulLam

variable (B : Type) [CommRing B] [Algebra cycIwasawaRing B]

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

/-- On `B`, `KatoLam` acts through `katoFullEquiv` and the `fullIwasawaRing`-action. -/
theorem katoR1LH_smulLam (s : KatoLam) (r : B) : s • r = katoFullEquiv.toRingHom s • r := by
  rw [Algebra.smul_def, Algebra.smul_def]
  rfl

end SmulLam

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section KerLam

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- `ker katoR1LocTate` as a `KatoLam`-module through `katoFullEquiv` (as `katoNAHModuleLam`). -/
abbrev katoR1LHKerModuleLam (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) :
    Module KatoLam (LinearMap.ker (katoR1LocTate M E χ hχ hc)) :=
  Module.compHom _ katoFullEquiv.toRingHom

end KerLam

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

/-- **(4), `fullIwasawaRing` form**: `LocalizedModule (katoR1LHFullSubmonoid Q) (ker katoR1LocTate)
≃+ ker katoR1LocCone` at `R = B`, from `katoR1LHBridgeFull` and `katoR1LocTate_ker`. -/
def katoR1LHKerFull :
    LocalizedModule (katoR1LHFullSubmonoid Q) (LinearMap.ker (katoR1LocTate M E χ hχ hc)) ≃+
      LinearMap.ker (katoR1LocCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk B hR h2) :=
  (katoR1LHBridgeFull Q B e hcompat (LinearMap.ker (katoR1LocTate M E χ hχ hc))).trans
    (katoR1LocTate_ker E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk B hR h2 hc).toAddEquiv

attribute [local instance] katoR1LHKerModuleLam

/-- **(4)**: `LocalizedModule Q.primeCompl (ker katoR1LocTate) ≃+ ker katoR1LocCone` at `R = B`
(`KatoLam` acting on the kernel through `katoFullEquiv`, `katoR1LHKerModuleLam`): (1), the change
of rings `katoCKSurjBC` along `katoFullEquiv`, and `katoR1LocTate_ker`. -/
def katoR1LHKer :
    LocalizedModule Q.primeCompl (LinearMap.ker (katoR1LocTate M E χ hχ hc)) ≃+
      LinearMap.ker (katoR1LocCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk B hR h2) :=
  ((katoR1LHBridge Q B e hcompat (LinearMap.ker (katoR1LocTate M E χ hχ hc))).trans
    (katoCKSurjBC katoFullEquiv.toRingHom katoFullEquiv.surjective B
      (katoR1LH_smulLam B)
      (LinearMap.ker (katoR1LocTate M E χ hχ hc)) (fun _ _ => rfl)).toAddEquiv).trans
    (katoR1LocTate_ker E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk B hR h2 hc).toAddEquiv

theorem katoR1LHKer_mk (z : LinearMap.ker (katoR1LocTate M E χ hχ hc)) :
    katoR1LHKer E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk Q B hR h2 e hcompat hc (LocalizedModule.mk z 1) =
      katoR1LocTate_ker E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk B hR h2 hc (1 ⊗ₜ z) := by
  rw [katoR1LHKer, AddEquiv.trans_apply, AddEquiv.trans_apply, katoR1LHBridge_mk]
  exact congrArg (katoR1LocTate_ker E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk B hR h2 hc).toAddEquiv
    (katoCKSurjBC_tmul katoFullEquiv.toRingHom katoFullEquiv.surjective B (katoR1LH_smulLam B)
      (LinearMap.ker (katoR1LocTate M E χ hχ hc)) (fun _ _ => rfl) 1 z)

end KerAtB

end ConeData

end ZInQ.Manuscript.RC.KatoSupport
