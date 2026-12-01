import ZInQKernel.Contrib.OneProof.KatoEtaleConeKato
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoPrime
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoNaturalAlg

/-! # The K16 cone in Kato's terms, natural action, linear forms

Kato's global objects with the **natural** action (`katoNAHMod`, `[σ]` acting by transport of
structure `(Spec σ)^*`; see `katoNA_galSheafAct_degZero_tow_inv` for the degree-0 check), for the
glue's coefficient system `A_m = concA E χ hχ m`: `katoNAH q`, a `KatoLam`-module through
`katoFullEquiv` (`katoNAHModuleLamInst`).

A `cycIwasawaRing`-algebra `R` is viewed over `Λ = fullIwasawaRing` through the **untwisted**
projection `fullProj` (`katoNAAlgOfCyc`) and over `KatoLam` through `fullProj ∘ katoFullEquiv`
(`katoNAAlgLamOfCyc`, `= iwasawaEquiv ∘ katoAug` by `katoFull_agreement`).

* **(N3)** `katoNAConeMj : C.Mj ≃ₗ[R] R ⊗[KatoLam] 𝐇¹_nat`, `katoNAConeH2j : C.H2j ≃ₗ[R]
  R ⊗[KatoLam] 𝐇²_nat` (and `…Plus` forms over `Λ`), `R`-linear for the untwisted structures. They
  supersede the `ι`-semilinear forms `katoCKConeMj`, `katoCKConeH2j` of `KatoEtaleConeKato`, from
  which they are derived (`katoNATwistEquiv` along `ι = katoNAInv`, `katoNAHModAddEquiv_smul`).
* **(N4)** From Kato (12.2.1), (12.2.2) (`Kato1221`, `Kato1222 _ 1`) and `KatoH2Torsion` for
  `H q = 𝐇^q_nat`: `katoNACone_global` (`rank_R C.Mj = 1`, `C.Mj`, `C.H2j` finitely generated,
  `C.H2j` torsion), `katoNACone_global_of_prop`, and `katoNAConeAtPrime_global` (`R = A_𝔭`). The
  literature statements of `KatoEtaleKatoLiterature` are generic in `H`; here they are only
  instantiated at `H q = 𝐇^q_nat`, so only the module's action changes: their printed content is
  unchanged. These supersede `katoCKCone_global`, `katoCKCone_global_of_prop`,
  `katoCKConeAtPrime_global`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Kato

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- **Kato's `𝐇^q(T(χ))` with the natural action** for the glue's coefficient system
`A_m = concA E χ hχ m` (`katoNAHMod`). -/
abbrev katoNAH (q : ℕ) : Type := katoNAHMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)

/-- `𝐇^q_nat(T(χ))` as a `KatoLam`-module through `katoFullEquiv` (`katoNAHModuleLam`). -/
instance katoNAHModuleLamInst (q : ℕ) : Module KatoLam (katoNAH M E χ hχ q) :=
  katoNAHModuleLam M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ)

end Kato

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

section Base

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (q : ℕ) (R : Type) [CommRing R] [Algebra cycIwasawaRing R]

/-- `R ⊗_Λ 𝐇^q_nat ≃ R ⊗_KatoLam 𝐇^q_nat` (untwisted structures). -/
def katoNABCLam :
    R ⊗[fullIwasawaRing] katoNAHMod M q (concτA E χ hχ) (katoGL_concA_tors E χ hχ) ≃ₗ[R]
      R ⊗[KatoLam] katoNAH M E χ hχ q :=
  (katoCKSurjBC katoFullEquiv.toRingHom katoFullEquiv.surjective R
    (fun s r => by rw [Algebra.smul_def, Algebra.smul_def]; rfl) (katoNAH M E χ hχ q)
    (fun _ _ => rfl)).symm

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
section General

variable (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))

/-- **(N3), `Mj`, `e₊` form over `Λ`, linear**: `C.Mj ≃ₗ[R] R ⊗_Λ 𝐇¹_nat(T(χ))`, `Λ` acting on `R`
through `fullProj`. Supersedes the `ι`-semilinear `katoCKConeMjPlus`. -/
def katoNAConeMjPlus : (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ≃ₗ[R]
    R ⊗[fullIwasawaRing] katoNAHMod M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ) :=
  (katoCKConeMjPlus E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).trans
    (katoNATwistEquiv (katoCKAlgOfCyc R) (katoNAAlgOfCyc R) katoNAInv
      (fun s => by
        change algebraMap cycIwasawaRing R (katoCKInv (fullProj s)) =
          algebraMap cycIwasawaRing R (fullProj (katoNAInv s))
        rw [katoNA_fullProj_inv])
      katoNAInv_invol (katoNAHModAddEquiv M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
      (katoNAHModAddEquiv_smul M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ)))

/-- **(N3), `H2j`, `e₊` form over `Λ`, linear**: `C.H2j ≃ₗ[R] R ⊗_Λ 𝐇²_nat(T(χ))`. Supersedes the
`ι`-semilinear `katoCKConeH2jPlus`. -/
def katoNAConeH2jPlus : (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ≃ₗ[R]
    R ⊗[fullIwasawaRing] katoNAHMod M 2 (concτA E χ hχ) (katoGL_concA_tors E χ hχ) :=
  (katoCKConeH2jPlus E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).trans
    (katoNATwistEquiv (katoCKAlgOfCyc R) (katoNAAlgOfCyc R) katoNAInv
      (fun s => by
        change algebraMap cycIwasawaRing R (katoCKInv (fullProj s)) =
          algebraMap cycIwasawaRing R (fullProj (katoNAInv s))
        rw [katoNA_fullProj_inv])
      katoNAInv_invol (katoNAHModAddEquiv M 2 (concτA E χ hχ) (katoGL_concA_tors E χ hχ))
      (katoNAHModAddEquiv_smul M 2 (concτA E χ hχ) (katoGL_concA_tors E χ hχ)))

/-- **(N3), `Mj`, linear**: `C.Mj ≃ₗ[R] R ⊗_KatoLam 𝐇¹_nat(T(χ))` for the glue's cone data `C`,
`KatoLam` acting on `R` through `fullProj ∘ katoFullEquiv` and on `𝐇¹_nat` by the natural action.
Supersedes the `ι`-semilinear `katoCKConeMj`.

Convention anchor (Kato, Astérisque 295, proof of Theorem 12.4 (2), p. 228): "For n ⩾ 0, H^q(ℤ[ζ_{p^n}, 1/p], T) ≃ H^q(ℤ[1/p], T ⊗_{O_λ} O_λ[G_n]) where Gal(ℚ̄/ℚ) acts on the tensor product as follows : σ ∈ Gal(ℚ̄/ℚ) acts by σ ⊗ σ_n⁻¹ where σ_n denotes the canonical image of σ in G_n."
The glue's coefficient form carries this inverse-deck convention; under it the natural action
corresponds to the untwisted structure. "Acts naturally" (p. 225) read as transport of structure
is our reading, not printed; its degree-0 check is `katoNA_galSheafAct_degZero_tow_inv`. -/
def katoNAConeMj : (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E χ hχ 1 :=
  (katoNAConeMjPlus E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).trans (katoNABCLam M E χ hχ 1 R)

/-- **(N3), `H2j`, linear**: `C.H2j ≃ₗ[R] R ⊗_KatoLam 𝐇²_nat(T(χ))`. Supersedes the
`ι`-semilinear `katoCKConeH2j`.

Convention anchor (Kato, Astérisque 295, proof of Theorem 12.4 (2), p. 228): "For n ⩾ 0, H^q(ℤ[ζ_{p^n}, 1/p], T) ≃ H^q(ℤ[1/p], T ⊗_{O_λ} O_λ[G_n]) where Gal(ℚ̄/ℚ) acts on the tensor product as follows : σ ∈ Gal(ℚ̄/ℚ) acts by σ ⊗ σ_n⁻¹ where σ_n denotes the canonical image of σ in G_n."
"Acts naturally" (p. 225) read as transport of structure is our reading, not printed; its degree-0
check is `katoNA_galSheafAct_degZero_tow_inv`. -/
def katoNAConeH2j : (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ≃ₗ[R] R ⊗[KatoLam] katoNAH M E χ hχ 2 :=
  (katoNAConeH2jPlus E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).trans (katoNABCLam M E χ hχ 2 R)

theorem katoNAConeMj_apply (x : (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj) :
    katoNAConeMj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 x = katoNABCLam M E χ hχ 1 R (katoNAConeMjPlus E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 x) :=
  rfl

/-- **(N4), finiteness of `C.Mj`** from Kato (12.2.1) for `𝐇_nat`. -/
theorem katoNACone_finite_Mj (h21 : Kato1221 (katoNAH M E χ hχ)) : Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj := by
  have := (katoRk_finite_H R (katoNAH M E χ hχ) h21).1
  exact Module.Finite.equiv (katoNAConeMj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).symm

/-- **(N4), finiteness of `C.H2j`** from Kato (12.2.1) for `𝐇_nat`. -/
theorem katoNACone_finite_H2j (h21 : Kato1221 (katoNAH M E χ hχ)) : Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j := by
  have := (katoRk_finite_H R (katoNAH M E χ hχ) h21).2
  exact Module.Finite.equiv (katoNAConeH2j E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).symm

variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra cycIwasawaRing K]
  [IsScalarTower cycIwasawaRing R K] [IsFractionRing cycIwasawaRing K]

include K in
/-- **(N4), torsion of `C.H2j`** from `KatoH2Torsion` for `𝐇_nat`. -/
theorem katoNACone_torsion_H2j (htor : KatoH2Torsion (katoNAH M E χ hχ)) :
    Module.IsTorsion R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j := by
  let _ : Algebra (PowerSeries ℤ_[2]) K :=
    ((algebraMap cycIwasawaRing K).comp iwasawaEquiv.symm.symm.toRingHom).toAlgebra
  have _ : IsFractionRing (PowerSeries ℤ_[2]) K :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv K iwasawaEquiv.symm).mp inferInstance
  have hK : (algebraMap R K).comp (katoNAPsi R) = algebraMap (PowerSeries ℤ_[2]) K :=
    RingHom.ext fun x => (IsScalarTower.algebraMap_apply cycIwasawaRing R K _).symm
  exact katoLit_torsion_of_equiv R (katoNAConeH2j E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).symm
    (katoRk_torsion_H2 R (katoNAPsi R) (katoNA_hψ R) K hK (katoNAH M E χ hχ) htor)

include K in
/-- **(N4), `rank_R C.Mj = 1`** from Kato (12.2.2) with `rank T(χ)⁻ = 1` and `KatoH2Torsion`, for
`𝐇_nat`. -/
theorem katoNACone_finrank_Mj (h22 : Kato1222 (katoNAH M E χ hχ) 1)
    (htor : KatoH2Torsion (katoNAH M E χ hχ)) : Module.finrank R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj = 1 := by
  let _ : Algebra (PowerSeries ℤ_[2]) K :=
    ((algebraMap cycIwasawaRing K).comp iwasawaEquiv.symm.symm.toRingHom).toAlgebra
  have _ : IsFractionRing (PowerSeries ℤ_[2]) K :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv K iwasawaEquiv.symm).mp inferInstance
  have hK : (algebraMap R K).comp (katoNAPsi R) = algebraMap (PowerSeries ℤ_[2]) K :=
    RingHom.ext fun x => (IsScalarTower.algebraMap_apply cycIwasawaRing R K _).symm
  rw [(katoNAConeMj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).finrank_eq]
  exact katoRk_finrank_H1 R (katoNAPsi R) (katoNA_hψ R) K hK (katoNAH M E χ hχ) h22 htor

include K in
/-- **(N4), bundled, natural action**: from Kato (12.2.1), (12.2.2) with `rank T(χ)⁻ = 1`, and
`KatoH2Torsion` for `𝐇^q_nat(T(χ))` (the literature statements, unchanged, instantiated at the
natural module): `rank_R C.Mj = 1`, `C.Mj` and `C.H2j` are finitely generated over `R`, and
`C.H2j` is `R`-torsion. Supersedes `katoCKCone_global`. -/
theorem katoNACone_global (h21 : Kato1221 (katoNAH M E χ hχ)) (h22 : Kato1222 (katoNAH M E χ hχ) 1)
    (htor : KatoH2Torsion (katoNAH M E χ hχ)) :
    Module.finrank R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj = 1 ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ∧
      Module.IsTorsion R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j :=
  ⟨katoNACone_finrank_Mj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 K h22 htor, katoNACone_finite_Mj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 h21,
    katoNACone_finite_H2j E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 h21, katoNACone_torsion_H2j E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 K htor⟩

include K in
/-- **(N4), from the literal statements, natural action**: Kato's (12.2.1), (12.2.2) as
implications from his hypotheses on `T` (`KatoProp1221`, `KatoProp1222 … 1`, unchanged,
instantiated at `𝐇_nat`), those hypotheses, and `KatoH2Torsion`. Supersedes
`katoCKCone_global_of_prop`. -/
theorem katoNACone_global_of_prop (Ω₀ : Type) [Field Ω₀] [Algebra ℚ Ω₀] (Tχ : Type) [AddCommGroup Tχ]
    [Module ℤ_[2] Tχ] (ρ : (Ω₀ ≃ₐ[ℚ] Ω₀) →* (Tχ →ₗ[ℤ_[2]] Tχ))
    (hP21 : KatoProp1221 Ω₀ Tχ ρ (katoNAH M E χ hχ)) (hP22 : KatoProp1222 Ω₀ Tχ ρ (katoNAH M E χ hχ) 1)
    (hT : KatoGlobalTHyp Ω₀ Tχ ρ) (htor : KatoH2Torsion (katoNAH M E χ hχ)) :
    Module.finrank R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj = 1 ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ∧
      Module.IsTorsion R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j :=
  katoNACone_global E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 K (hP21 hT) (hP22 hT) htor

end General

section AtPrime

attribute [local instance] katoCKCycDomain

variable (𝔭 : Ideal cycIwasawaRing) [𝔭.IsPrime] (h2 : IsUnit (2 : Localization.AtPrime 𝔭))

/-- **(N4) over `R = A_𝔭`, natural action**, `K = Frac A`. Supersedes `katoCKConeAtPrime_global`. -/
theorem katoNAConeAtPrime_global (h21 : Kato1221 (katoNAH M E χ hχ))
    (h22 : Kato1222 (katoNAH M E χ hχ) 1) (htor : KatoH2Torsion (katoNAH M E χ hχ)) :
    Module.finrank (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).Mj = 1 ∧
      Module.Finite (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).Mj ∧
      Module.Finite (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).H2j ∧
      Module.IsTorsion (Localization.AtPrime 𝔭) (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2).H2j :=
  katoNACone_global E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk (Localization.AtPrime 𝔭) (katoCKAtPrime_injective 𝔭) h2
    (FractionRing cycIwasawaRing) h21 h22 htor

end AtPrime

end ConeData

end ZInQ.Manuscript.RC.KatoSupport
