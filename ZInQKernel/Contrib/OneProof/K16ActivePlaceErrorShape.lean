import ZInQKernel.Contrib.OneProof.K16ActivePlaceError
import ZInQKernel.Contrib.OneProof.IwasawaLimitConeDataActive

/-! # The active summands in the shape of `K16ConeData.ofEtaleCycWithActive`

Lane L3's `K16ConeData.ofEtaleCycWithActive` takes each active summand as
`(E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module cycIwasawaRing (E n)]
(pE : ∀ n, E (n + 1) →ₗ[cycIwasawaRing] E n) (hE : ∀ n (z : E n), 2 • z = 0)`.

* `ActiveErrorSystem Λ` bundles exactly these data (fields `E`, `instAddCommGroup`,
  `instModule`, `p`, `two_nsmul`).
* `ActiveErrorSystem.pi S`: the product over a family of places (`E n = ∀ q, (S q).E n`,
  componentwise transitions), again killed by `2`.
* `activePlaceSystem … i`: the system of one active odd place, with
  `E n = H^i(cone(N n ⊗ P n))`, `Λ = cycIwasawaRing` acting through the named input `actP` on
  `P n` (compatible with `rP` by `hrP`), transitions induced by `tensRed N P rN rP`, and
  `two_nsmul` from `katoOddPlaceTwistActive`. The place's fields are taken in `Type`, so
  `E n : Type`; `activePlaceSystemEquiv` is the identification
  `E n ≃+ H^i(activeCone I_v (N n ⊗ P n))` (definitional).
* `ofEtaleCycWithActiveSystems`: `ofEtaleCycWithActive` with the two active summands given as
  `ActiveErrorSystem`s, the plug for the glue lane.
-/

open CategoryTheory Limits NumberField IsLocalRing TensorProduct DerivedCategory AlgebraicGeometry
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.DiscreteTensor ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Contrib.K16Finiteness ZInQ.Manuscript.RC.Even

noncomputable section

universe w

namespace ZInQ.Contrib.K16LocalCone

/-- An inverse system of `Λ`-modules killed by `2`, in the shape of the active summands of
`K16ConeData.ofEtaleCycWithActive`. -/
structure ActiveErrorSystem (Λ : Type) [CommRing Λ] where
  /-- the level-`n` module -/
  E : ℕ → Type
  /-- its group structure -/
  [instAddCommGroup : ∀ n, AddCommGroup (E n)]
  /-- its `Λ`-module structure -/
  [instModule : ∀ n, Module Λ (E n)]
  /-- the transition maps -/
  p : ∀ n, E (n + 1) →ₗ[Λ] E n
  /-- every level is killed by `2` -/
  two_nsmul : ∀ n (z : E n), 2 • z = 0

attribute [instance] ActiveErrorSystem.instAddCommGroup ActiveErrorSystem.instModule

namespace ActiveErrorSystem

variable {Λ : Type} [CommRing Λ]

/-- The product of a family of systems (e.g. over the finitely many active places). -/
def pi {ι : Type} (S : ι → ActiveErrorSystem Λ) : ActiveErrorSystem Λ where
  E n := ∀ q, (S q).E n
  instAddCommGroup _ := Pi.addCommGroup
  instModule _ := Pi.module _ _ _
  p n := LinearMap.pi fun q => (S q).p n ∘ₗ LinearMap.proj q
  two_nsmul n z := by
    funext q
    exact (S q).two_nsmul n (z q)

lemma pi_E {ι : Type} (S : ι → ActiveErrorSystem Λ) (n : ℕ) :
    (pi S).E n = ∀ q, (S q).E n := rfl

lemma pi_p_apply {ι : Type} (S : ι → ActiveErrorSystem Λ) (n : ℕ) (z : (pi S).E (n + 1))
    (q : ι) : (pi S).p n z q = (S q).p n (z q) := rfl

end ActiveErrorSystem

section Place

variable (K : Type) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}]

variable (N P : ℕ → DiscMod (katoOddPlaceD K v Ω Ω')) (k : ℕ → ℕ)
  (hN : ∀ n (x : (N n).obj.V), 2 ^ k n • x = 0)
  (hNI : ∀ n, ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ y : (N n).obj.V, ((N n).obj.ρ σ).asHom.hom y = y)
  (hPfix : ∀ n, KatoOddPlaceQuadFix K v Ω Ω' (P n))
  (hPneg : ∀ n, KatoOddPlaceQuadNeg K v Ω Ω' (P n))
  (rN : ∀ n, N (n + 1) ⟶ N n) (rP : ∀ n, P (n + 1) ⟶ P n)
  (actP : ∀ n, cycIwasawaRing →+* End (P n))
  (hrP : ∀ n a, (actP (n + 1) a).asHom ≫ rP n = rP n ≫ (actP n a).asHom)

/-- **The active summand of one active odd place**, degree `i` (`i = 1, 2`):
`E n = H^i(cone(N n ⊗ P n))` with the `cycIwasawaRing`-action through `actP`, transitions
induced by `rN n ⊗ rP n`, killed by `2`. -/
def activePlaceSystem (i : ℤ) : ActiveErrorSystem cycIwasawaRing where
  E n := (activeConeH (katoOddPlaceI K v Ω Ω') i).obj (tensObj (N n) (P n))
  instAddCommGroup _ := inferInstance
  instModule n := errModule (katoOddPlaceI K v Ω Ω') (fun n => tensObj (N n) (P n))
    (tensAct N P actP) i n
  p := errTransΛ (katoOddPlaceI K v Ω Ω') (fun n => tensObj (N n) (P n)) (tensRed N P rN rP)
    (tensAct N P actP) (tensAct_comm N P rN rP actP hrP) i
  two_nsmul n x := activePlaceError_two_nsmul K v Ω Ω' N P k hN hNI hPfix hPneg i n x

lemma activePlaceSystem_E (i : ℤ) (n : ℕ) :
    (activePlaceSystem K v Ω Ω' N P k hN hNI hPfix hPneg rN rP actP hrP i).E n =
      (activeConeH (katoOddPlaceI K v Ω Ω') i).obj (tensObj (N n) (P n)) := rfl

/-- The transition maps are those induced by the coefficient reduction `rN n ⊗ rP n`. -/
lemma activePlaceSystem_p_apply (i : ℤ) (n : ℕ)
    (x : (activePlaceSystem K v Ω Ω' N P k hN hNI hPfix hPneg rN rP actP hrP i).E (n + 1)) :
    (activePlaceSystem K v Ω Ω' N P k hN hNI hPfix hPneg rN rP actP hrP i).p n x =
      ((activeConeH (katoOddPlaceI K v Ω Ω') i).map (tensRed N P rN rP n)).hom x := rfl

/-- The scalar action is the action of `actP` through the functoriality of the cone. -/
lemma activePlaceSystem_smul (i : ℤ) (n : ℕ) (a : cycIwasawaRing)
    (x : (activePlaceSystem K v Ω Ω' N P k hN hNI hPfix hPneg rN rP actP hrP i).E n) :
    a • x = ((activeConeH (katoOddPlaceI K v Ω Ω') i).map
      (tensMapSnd (N n) (actP n a).asHom)).hom x := rfl

/-- **The identification with the cohomology of the package's local cone**
`H^i(localInflationTriangle (hsInflationChainMap I_v (N n ⊗ P n))).obj₃` (definitional). -/
def activePlaceSystemEquiv (i : ℤ) (n : ℕ) :
    (activePlaceSystem K v Ω Ω' N P k hN hNI hPfix hPneg rN rP actP hrP i).E n ≃+
      (homologyFunctor AddCommGrpCat.{0} i).obj
        (activeCone (katoOddPlaceI K v Ω Ω') (tensObj (N n) (P n))) :=
  AddEquiv.refl _

end Place

section Plug

variable (K : Type) [Field K] [NumberField K] (M : ℕ) {X : ℕ → EtaleAb (k16U K M)}
  {τ : ∀ n, X (n + 1) ⟶ X n} {act : ∀ n, cycLevel n →+* End (X n)}
  (hc : IsCompatAction cycTransition X τ act)

/-- **`K16ConeData.ofEtaleCycWithActive` with the active summands as `ActiveErrorSystem`s**
(for instance `ActiveErrorSystem.pi` of the `activePlaceSystem`s of the active places, in
degrees `1` and `2`). -/
def ofEtaleCycWithActiveSystems (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R))
    {ι : Type} [Fintype ι] [DecidableEq ι] (κι : ι → Type) [∀ q, Fintype (κι q)]
    [∀ q, DecidableEq (κι q)] (Wb : ι → Type) [∀ q, AddCommGroup (Wb q)]
    [∀ q, Module ℤ_[2] (Wb q)] [∀ q, Module.Free ℤ_[2] (Wb q)] [∀ q, Module.Finite ℤ_[2] (Wb q)]
    (b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)) (Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q)
    (σ : ι → cycIwasawaRingˣ)
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (S1 : ActiveErrorSystem cycIwasawaRing)
    (eOne : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 ≃ₗ[cycIwasawaRing]
      (∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n)) × S1.E n)
    (heOne : ∀ n x, eOne n ((katoK16LamTower K M hc).pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n)) (B := S1.E)
        (piTrans (P := fun q n => LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n))
          fun q => kerTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
            (cycConeN_isSeqHom (b q) (Fr q) (σ q))) S1.p n (eOne (n + 1) x))
    (S2 : ActiveErrorSystem cycIwasawaRing)
    (eTwo : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 ≃ₗ[cycIwasawaRing]
      (∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n) × S2.E n)
    (heTwo : ∀ n x, eTwo n ((katoK16LamTower K M hc).pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n) (B := S2.E)
        (piTrans (P := fun q n => cokFam (cycConeN (b q) (Fr q) (σ q)) n)
          fun q => cokTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
            (cycConeN_isSeqHom (b q) (Fr q) (σ q))) S2.p n (eTwo (n + 1) x)) :
    K16ConeData R :=
  K16ConeData.ofEtaleCycWithActive K M hc hL hM hloc R h2 κι Wb b Fr σ hφ
    S1.E S1.p S1.two_nsmul eOne heOne S2.E S2.p S2.two_nsmul eTwo heTwo

end Plug

end ZInQ.Contrib.K16LocalCone
