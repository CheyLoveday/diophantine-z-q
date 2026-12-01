import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoGam
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoPlus
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoRank

/-! # The K16 cone in Kato's terms

Kato's global objects `𝐇^q(T(χ)) = lim_n lim_m H^q(Y_n, j_{n*} π_n^{-1} F̃_m)` for the glue's
coefficient system `A_m = concA E χ hχ m` (`T/2ᵐ(χ)`), `katoCKH q` (`katoKOHMod`), a `KatoLam`-module
through `katoFullEquiv` (`katoCKHModuleLam`).

For a `cycIwasawaRing`-algebra `R` in which `2` is a unit, viewed over `Λ = fullIwasawaRing` through
`katoCKTwist = ι ∘ fullProj` (`katoCKAlgOfCyc`; `ι` is `[γ] ↦ [γ⁻¹]`, needed because the glue's
`ℤ/2ᵏ[Γ_k]` acts by the inverse deck action while Kato's `Λ` acts by the Galois action) and over
`KatoLam` through `katoCKTwist ∘ katoFullEquiv` (`katoCKAlgLamOfCyc`):

* **(F3)** `katoCKLimEquivKato q`: `R ⊗ lim_k H^q(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k]))) ≃ R ⊗_KatoLam 𝐇^q`,
  and `katoCKLimEquivPlus q` into `R ⊗_Λ 𝐇^q` (`= e₊(R ⊗_Λ 𝐇^q)`, `katoCKEPlusMap_eq_id`). For the
  glue's cone data `C = katoGLCone …`: `katoCKConeMj : C.Mj ≃ₗ[R] R ⊗_KatoLam 𝐇¹`,
  `katoCKConeH2j : C.H2j ≃ₗ[R] R ⊗_KatoLam 𝐇²` (and `…Plus` forms over `Λ`).
* **(F4)** From Kato (12.2.1), (12.2.2) (`Kato1221`, `Kato1222 _ 1`) and `KatoH2Torsion` for
  `H q = 𝐇^q`, with `K` a fraction field of both `R` and `cycIwasawaRing` (e.g. `R = A_𝔭`,
  `K = Frac A`): `katoCKCone_finite_Mj`, `katoCKCone_finite_H2j`, `katoCKCone_torsion_H2j`,
  `katoCKCone_finrank_Mj` (`rank_R C.Mj = 1`), bundled in `katoCKCone_global`, and
  `katoCKCone_global_of_prop` from the literal statements and Kato's hypotheses on `T`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoCKLimModule

section Kato

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- **Kato's `𝐇^q(T(χ))`** for the glue's coefficient system `A_m = concA E χ hχ m`:
`lim_n lim_m H^q(Y_n, j_{n*} π_n^{-1} galoisSheaf A_m)` (`katoKOHMod`). -/
abbrev katoCKH (q : ℕ) : Type := katoKOHMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)

/-- `𝐇^q(T(χ))` as a `KatoLam`-module through `katoFullEquiv` (`katoKOHModuleLam`). -/
instance katoCKHModuleLam (q : ℕ) : Module KatoLam (katoCKH M E χ hχ q) :=
  katoKOHModuleLam M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)

end Kato

section Ring

variable (S : Type) [CommRing S] [Algebra cycIwasawaRing S]

/-- A `cycIwasawaRing`-algebra as a `KatoLam`-algebra through `katoCKTwist ∘ katoFullEquiv`. -/
abbrev katoCKAlgLamOfCyc : Algebra KatoLam S :=
  ((algebraMap cycIwasawaRing S).comp (katoCKTwist.comp katoFullEquiv.toRingHom)).toAlgebra

/-- `ψ = ι ∘ iwasawaEquiv : ℤ₂[[T]] → cycIwasawaRing → S`. -/
def katoCKPsi : PowerSeries ℤ_[2] →+* S :=
  (algebraMap cycIwasawaRing S).comp (katoCKInv.comp iwasawaEquiv.toRingHom)

/-- The structure map of `S` over `KatoLam` is `ψ ∘ katoAug` (`katoFull_agreement`). -/
theorem katoCK_hψ :
    @algebraMap KatoLam S _ _ (katoCKAlgLamOfCyc S) = (katoCKPsi S).comp katoAug :=
  RingHom.ext fun f =>
    congrArg (algebraMap cycIwasawaRing S) (RingHom.congr_fun katoCKTwist_katoFullEquiv f)

/-- `cycIwasawaRing ≃ ℤ₂[[T]]`, `x ↦ iwasawaEquiv⁻¹ (ι x)`. -/
def katoCKPSEquiv : cycIwasawaRing ≃+* PowerSeries ℤ_[2] :=
  katoCKInvEquiv.trans iwasawaEquiv.symm

end Ring

attribute [local instance] katoCKAlgOfCyc katoCKAlgLamOfCyc

section Base

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (q : ℕ)
  (R : Type) [CommRing R] [Algebra cycIwasawaRing R] (h2 : IsUnit (2 : R))

/-- `R ⊗_cyc L ≃ R ⊗_Λ L` for the glue's limit `L` (`Λ` acting through `katoCKTwist`). -/
def katoCKBCLim :
    R ⊗[cycIwasawaRing] katoCKLim M E χ hχ q ≃ₗ[R] R ⊗[fullIwasawaRing] katoCKLim M E χ hχ q :=
  (katoCKSurjBC katoCKTwist katoCKTwist_surjective R
    (fun s r => by rw [Algebra.smul_def, Algebra.smul_def]; rfl) (katoCKLim M E χ hχ q)
    (fun _ _ => rfl)).symm

/-- `R ⊗_Λ 𝐇^q ≃ R ⊗_KatoLam 𝐇^q`. -/
def katoCKBCLam :
    R ⊗[fullIwasawaRing] katoKOHMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) ≃ₗ[R]
      R ⊗[KatoLam] katoCKH M E χ hχ q :=
  (katoCKSurjBC katoFullEquiv.toRingHom katoFullEquiv.surjective R
    (fun s r => by rw [Algebra.smul_def, Algebra.smul_def]; rfl) (katoCKH M E χ hχ q)
    (fun _ _ => rfl)).symm

/-- **(F3, `e₊` form)** `R ⊗ lim_k H^q(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k]))) ≃ R ⊗_Λ 𝐇^q(T(χ))`
(`= e₊(R ⊗_Λ 𝐇^q)`, since `e₊ = 𝟙` here, `katoCKEPlusMap_eq_id`). -/
def katoCKLimEquivPlus :
    R ⊗[cycIwasawaRing] katoCKLim M E χ hχ q ≃ₗ[R]
      R ⊗[fullIwasawaRing] katoKOHMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) :=
  (katoCKBCLim M E χ hχ q R).trans
    ((LinearEquiv.baseChange fullIwasawaRing R _ _ (katoCKGamEquivLam M E χ hχ q).symm).trans
      (katoCKPlusEquiv M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) R h2
        (katoCK_cyc_fullSign R)).symm)

/-- **(F3, core)** `R ⊗ lim_k H^q(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k]))) ≃ R ⊗_KatoLam 𝐇^q(T(χ))`. -/
def katoCKLimEquivKato :
    R ⊗[cycIwasawaRing] katoCKLim M E χ hχ q ≃ₗ[R] R ⊗[KatoLam] katoCKH M E χ hχ q :=
  (katoCKLimEquivPlus M E χ hχ q R h2).trans (katoCKBCLam M E χ hχ q R)

end Base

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
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))

/-- **(F3), `Mj`**: `C.Mj ≃ R ⊗_KatoLam 𝐇¹(T(χ))` for the glue's cone data `C`. -/
def katoCKConeMj : (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ≃ₗ[R] R ⊗[KatoLam] katoCKH M E χ hχ 1 :=
  (katoGLConeMj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).trans (katoCKLimEquivKato M E χ hχ 1 R h2)

/-- **(F3), `H2j`**: `C.H2j ≃ R ⊗_KatoLam 𝐇²(T(χ))`. -/
def katoCKConeH2j : (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ≃ₗ[R] R ⊗[KatoLam] katoCKH M E χ hχ 2 :=
  (katoGLConeH2j E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).trans (katoCKLimEquivKato M E χ hχ 2 R h2)

/-- **(F3), `Mj`, `e₊` form over `Λ`**: `C.Mj ≃ R ⊗_Λ 𝐇¹(T(χ)) = e₊(R ⊗_Λ 𝐇¹(T(χ)))`. -/
def katoCKConeMjPlus : (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ≃ₗ[R]
    R ⊗[fullIwasawaRing] katoKOHMod M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ) :=
  (katoGLConeMj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).trans (katoCKLimEquivPlus M E χ hχ 1 R h2)

/-- **(F3), `H2j`, `e₊` form over `Λ`**: `C.H2j ≃ R ⊗_Λ 𝐇²(T(χ))`. -/
def katoCKConeH2jPlus : (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ≃ₗ[R]
    R ⊗[fullIwasawaRing] katoKOHMod M 2 (concτA E χ hχ) (katoGL_concA_tors E χ hχ) :=
  (katoGLConeH2j E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).trans (katoCKLimEquivPlus M E χ hχ 2 R h2)

/-- **(F4), finiteness of `C.Mj`** from Kato (12.2.1). -/
theorem katoCKCone_finite_Mj (h21 : Kato1221 (katoCKH M E χ hχ)) : Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj := by
  have := (katoRk_finite_H R (katoCKH M E χ hχ) h21).1
  exact Module.Finite.equiv (katoCKConeMj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).symm

/-- **(F4), finiteness of `C.H2j`** from Kato (12.2.1). -/
theorem katoCKCone_finite_H2j (h21 : Kato1221 (katoCKH M E χ hχ)) : Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j := by
  have := (katoRk_finite_H R (katoCKH M E χ hχ) h21).2
  exact Module.Finite.equiv (katoCKConeH2j E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).symm

variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra cycIwasawaRing K]
  [IsScalarTower cycIwasawaRing R K] [IsFractionRing cycIwasawaRing K]

include K in
/-- **(F4), torsion of `C.H2j`** from `KatoH2Torsion`. -/
theorem katoCKCone_torsion_H2j (htor : KatoH2Torsion (katoCKH M E χ hχ)) :
    Module.IsTorsion R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j := by
  let _ : Algebra (PowerSeries ℤ_[2]) K :=
    ((algebraMap cycIwasawaRing K).comp katoCKPSEquiv.symm.toRingHom).toAlgebra
  have _ : IsFractionRing (PowerSeries ℤ_[2]) K :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv K katoCKPSEquiv).mp inferInstance
  have hK : (algebraMap R K).comp (katoCKPsi R) = algebraMap (PowerSeries ℤ_[2]) K :=
    RingHom.ext fun x => (IsScalarTower.algebraMap_apply cycIwasawaRing R K _).symm
  exact katoLit_torsion_of_equiv R (katoCKConeH2j E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).symm
    (katoRk_torsion_H2 R (katoCKPsi R) (katoCK_hψ R) K hK (katoCKH M E χ hχ) htor)

include K in
/-- **(F4), `rank_R C.Mj = 1`** from Kato (12.2.2) with `rank T(χ)⁻ = 1` and `KatoH2Torsion`. -/
theorem katoCKCone_finrank_Mj (h22 : Kato1222 (katoCKH M E χ hχ) 1)
    (htor : KatoH2Torsion (katoCKH M E χ hχ)) : Module.finrank R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj = 1 := by
  let _ : Algebra (PowerSeries ℤ_[2]) K :=
    ((algebraMap cycIwasawaRing K).comp katoCKPSEquiv.symm.toRingHom).toAlgebra
  have _ : IsFractionRing (PowerSeries ℤ_[2]) K :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv K katoCKPSEquiv).mp inferInstance
  have hK : (algebraMap R K).comp (katoCKPsi R) = algebraMap (PowerSeries ℤ_[2]) K :=
    RingHom.ext fun x => (IsScalarTower.algebraMap_apply cycIwasawaRing R K _).symm
  rw [(katoCKConeMj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).finrank_eq]
  exact katoRk_finrank_H1 R (katoCKPsi R) (katoCK_hψ R) K hK (katoCKH M E χ hχ) h22 htor

include K in
/-- **(F4), bundled**: from Kato (12.2.1), (12.2.2) with `rank T(χ)⁻ = 1`, and `KatoH2Torsion`
for `𝐇^q(T(χ))`: `rank_R C.Mj = 1`, `C.Mj` and `C.H2j` are finitely generated over `R`, and
`C.H2j` is `R`-torsion. -/
theorem katoCKCone_global (h21 : Kato1221 (katoCKH M E χ hχ)) (h22 : Kato1222 (katoCKH M E χ hχ) 1)
    (htor : KatoH2Torsion (katoCKH M E χ hχ)) :
    Module.finrank R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj = 1 ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ∧
      Module.IsTorsion R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j :=
  ⟨katoCKCone_finrank_Mj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 K h22 htor, katoCKCone_finite_Mj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 h21,
    katoCKCone_finite_H2j E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 h21, katoCKCone_torsion_H2j E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 K htor⟩

include K in
/-- **(F4), from the literal statements**: Kato's (12.2.1), (12.2.2) as implications from his
hypotheses on `T` (`KatoProp1221`, `KatoProp1222 … 1`), those hypotheses, and `KatoH2Torsion`. -/
theorem katoCKCone_global_of_prop (Ω₀ : Type) [Field Ω₀] [Algebra ℚ Ω₀] (Tχ : Type) [AddCommGroup Tχ]
    [Module ℤ_[2] Tχ] (ρ : (Ω₀ ≃ₐ[ℚ] Ω₀) →* (Tχ →ₗ[ℤ_[2]] Tχ))
    (hP21 : KatoProp1221 Ω₀ Tχ ρ (katoCKH M E χ hχ)) (hP22 : KatoProp1222 Ω₀ Tχ ρ (katoCKH M E χ hχ) 1)
    (hT : KatoGlobalTHyp Ω₀ Tχ ρ) (htor : KatoH2Torsion (katoCKH M E χ hχ)) :
    Module.finrank R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj = 1 ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ∧
      Module.IsTorsion R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j :=
  katoCKCone_global E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 K (hP21 hT) (hP22 hT) htor

end ConeData

end ZInQ.Manuscript.RC.KatoSupport
