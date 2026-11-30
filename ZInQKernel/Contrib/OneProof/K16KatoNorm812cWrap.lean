import ZInQKernel.Contrib.OneProof.K16KatoE1EllFinal

/-! # Consumer-facing forms with the literature leaf `KatoNorm812c`

`KatoNorm812c` (Kato, Astérisque 295, Prop. 8.12 with the hypotheses of (8.1.2)/(8.1.3), premise
`cd ⊥ 6N`; `K16KatoZDTwOne`) is the ONLY literature leaf for Kato 8.12. `KatoNorm812`
(`K16KatoZetaData`) is a derived predicate, obtained from `KatoNorm812c` by `katoNorm812_of_six`;
it is not a literature statement (its docstring's "with its full hypotheses" is stale: it omits
(8.1.2)'s `(cd, 6) = 1`). Every consumer-facing result is restated here with `KatoNorm812c` and
`hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N)`:

`katoZDE1_twistedc`, `katoZDE1_natc`, `katoZDE1_Mjc`, `katoZDE1_hE1c`, `katoZDTwClass_normc`,
`katoZDE1_dyNatc`, `katoZDE1_dyMjc`, `katoZDE1_dyHE1c` (the final `katoK16Ell_hE1` already takes
`KatoNorm812c`).

Also: `katoTwTowerIso_smul_lam`, `katoTwTowerLamEquiv`, `katoTwTowerLamEquiv_apply`: the tower
identification `𝐇¹(T₂E'(χ)) ≅ katoNAH` of `katoZDDyNat_eq_psi` is `KatoLam`-linear.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.K16KatoTwist

section W0

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

variable {χ hχ}

/-- **`katoZDE1_twisted` with the literature leaf `KatoNorm812c`** (premise `cd ⊥ 6N`, Kato (8.1.2)). -/
theorem katoZDE1_twistedc (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N)) {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ))
    (hcop : Nat.Coprime D' (Z.c * Z.ds)) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoZDPhiH Z χ hχ D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) (Z.z D') =
      ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFullD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ).prod • katoZDPhiH Z χ hχ D ψ hψ (Z.z D) := by
  apply katoZDE1_twisted (hP := katoNorm812_of_six Z hP hcd6) (hcd := katoCoprime_two_of_six hcd6) <;>
    assumption

end W0

section W1

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **`katoZDE1_nat` with the literature leaf `KatoNorm812c`** (premise `cd ⊥ 6N`, Kato (8.1.2)). -/
theorem katoZDE1_natc (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N)) {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ))
    (hcop : Nat.Coprime D' (Z.c * Z.ds)) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoZDYNat Z χ hχ D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) =
      ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFullD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ).prod • katoZDYNat Z χ hχ D ψ hψ := by
  apply katoZDE1_nat (hP := katoNorm812_of_six Z hP hcd6) (hcd := katoCoprime_two_of_six hcd6) <;>
    assumption

end W1

section W2

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
  {R : Type} [CommRing R] [Algebra cycIwasawaRing R] {Mj : Type} [AddCommGroup Mj] [Module R Mj]
  (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)

/-- **`katoZDE1_Mj` with the literature leaf `KatoNorm812c`** (premise `cd ⊥ 6N`, Kato (8.1.2)). -/
theorem katoZDE1_Mjc (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N)) {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ))
    (hcop : Nat.Coprime D' (Z.c * Z.ds)) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ)) :
    katoZDYMj Z e D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) =
      algebraMap cycIwasawaRing R ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFactorD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ).prod • katoZDYMj Z e D ψ hψ := by
  apply katoZDE1_Mj (hP := katoNorm812_of_six Z hP hcd6) (hcd := katoCoprime_two_of_six hcd6) <;>
    assumption

end W2

section W3

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
  {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (C : K16ConeData R)
  (e : C.Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)

/-- **`katoZDE1_hE1` with the literature leaf `KatoNorm812c`** (premise `cd ⊥ 6N`, Kato (8.1.2)). -/
theorem katoZDE1_hE1c (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N)) {d F : ℕ+} (h : (d : ℕ) ∣ F) (hodd : Odd (F : ℕ))
    (hcop : Nat.Coprime F (Z.c * Z.ds)) (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD d σ)) (type : C.ι → OddPrimeType) (E : C.ι → R) (a : R) (n : ℕ)
    (hmatch : ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q =
      algebraMap cycIwasawaRing R
        (∏ ℓ ∈ katoNewPrimes W d F, katoEulerFactorD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ)) :
    katoZDE1_z Z C e h ψ hψ type a n =
      C.f₁ ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
        LinearMap.det (C.φ q)) *
        ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) •
          katoZDYMj Z e d ψ hψ) := by
  apply katoZDE1_hE1 (hP := katoNorm812_of_six Z hP hcd6) (hcd := katoCoprime_two_of_six hcd6) <;>
    assumption

end W3

section W4

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD d σ))

/-- **`katoZDTwClass_norm` with the literature leaf `KatoNorm812c`** (premise `cd ⊥ 6N`, Kato (8.1.2)). -/
theorem katoZDTwClass_normc (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N))
    (hN0 : W.N ≠ 0) (hdodd : Odd (d : ℕ)) (hdcop : Nat.Coprime d (Z.c * Z.ds)) (Sg : Finset ℕ)
    (hSg : ∀ p, p.Prime → p ∣ 2 * (Z.c * Z.ds) * W.N * d → p ∈ Sg) (tr : ℕ → ℤ)
    (htr : ∀ ℓ, Nat.Coprime ℓ d → tr ℓ = ((ψ (katoUnitMod d ℓ) : ℤˣ) : ℤ) * W.a ℓ) :
    ∀ (D D' : ℕ+) (h : (D : ℕ) ∣ D'), (∀ p ∈ (D' : ℕ).primeFactors, p ∉ Sg) →
      katoShapProjH (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M h
          (katoZDTwClass Z χ hχ ψ hψ D') =
        katoEulerProd (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M D
          tr ((D' : ℕ).primeFactors \ (D : ℕ).primeFactors) (katoZDTwClass Z χ hχ ψ hψ D) := by
  apply katoZDTwClass_norm (hP := katoNorm812_of_six Z hP hcd6) (hcd := katoCoprime_two_of_six hcd6) <;>
    assumption

end W4

section W5

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (ψ₂ : FullGroup 1 →* ℤˣ)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψ₂ σ)

/-- **`katoZDE1_dyNat` with the literature leaf `KatoNorm812c`** (premise `cd ⊥ 6N`, Kato (8.1.2)). -/
theorem katoZDE1_dyNatc (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N))
    {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ)) (hcop : Nat.Coprime D' (Z.c * Z.ds))
    (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD D σ)) :
    katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) =
      ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFullD (W.a ℓ) (katoPsiAt ψ ℓ * katoPsi8At ψ₂ ℓ) ℓ).prod •
        katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ := by
  apply katoZDE1_dyNat (hP := katoNorm812_of_six Z hP hcd6) (hcd := katoCoprime_two_of_six hcd6) <;>
    assumption

end W5

section W6

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (ψ₂ : FullGroup 1 →* ℤˣ)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψ₂ σ)

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {R : Type} [CommRing R] [Algebra cycIwasawaRing R] {Mj : Type} [AddCommGroup Mj]
  [Module R Mj]

/-- **`katoZDE1_dyMj` with the literature leaf `KatoNorm812c`** (premise `cd ⊥ 6N`, Kato (8.1.2)). -/
theorem katoZDE1_dyMjc (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)
    (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N))
    {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hodd : Odd (D' : ℕ)) (hcop : Nat.Coprime D' (Z.c * Z.ds))
    (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD D σ)) :
    katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e D' (ψ.comp (ZMod.unitsMap h))
        (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ]) =
      algebraMap cycIwasawaRing R ((katoNewPrimes W D D').toList.map fun ℓ =>
          katoEulerFactorD (W.a ℓ) (katoPsiAt ψ ℓ * katoPsi8At ψ₂ ℓ) ℓ).prod •
        katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e D ψ hψ := by
  apply katoZDE1_dyMj (hP := katoNorm812_of_six Z hP hcd6) (hcd := katoCoprime_two_of_six hcd6) <;>
    assumption

end W6

section W7

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (ψ₂ : FullGroup 1 →* ℤˣ)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψ₂ σ)

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {R : Type} [CommRing R] [Algebra cycIwasawaRing R] {Mj : Type} [AddCommGroup Mj]
  [Module R Mj]

/-- **`katoZDE1_dyHE1` with the literature leaf `KatoNorm812c`** (premise `cd ⊥ 6N`, Kato (8.1.2)). -/
theorem katoZDE1_dyHE1c (C : K16ConeData R)
    (e : C.Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1)
    (hP : KatoNorm812c Z) (hcd6 : Nat.Coprime (Z.c * Z.ds) (6 * W.N)) {d F : ℕ+}
    (h : (d : ℕ) ∣ F) (hodd : Odd (F : ℕ)) (hcop : Nat.Coprime F (Z.c * Z.ds))
    (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ)) (type : C.ι → OddPrimeType)
    (E : C.ι → R) (a : R) (n : ℕ)
    (hmatch : ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q =
      algebraMap cycIwasawaRing R
        (∏ ℓ ∈ katoNewPrimes W d F, katoEulerFactorD (W.a ℓ) (katoPsiAt ψ ℓ * katoPsi8At ψ₂ ℓ) ℓ)) :
    C.f₁ ((a ^ n * ∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad), LinearMap.det (C.φ q)) •
        katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e F (ψ.comp (ZMod.unitsMap h))
          (fun σ => by rw [hψ σ, MonoidHom.comp_apply, katoCycD_unitsMap h σ])) =
      C.f₁ ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
        LinearMap.det (C.φ q)) *
        ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) •
          katoZDDyMj Z χo hχo ψ₂ χ hχ hfac e d ψ hψ) := by
  apply katoZDE1_dyHE1 (hP := katoNorm812_of_six Z hP hcd6) (hcd := katoCoprime_two_of_six hcd6) <;>
    assumption

end W7

section TowerLam

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] (M : ℕ) [NeZero M]
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **`katoTwTowerIso` is `KatoLam`-linear** for the natural `KatoLam`-structures
(`katoNATHModuleLam` on `𝐇¹(T₂E'(χ))`, `katoNAHModuleLamInst` on `katoNAH`; both through
`katoFullEquiv`): it is a `fullIwasawaRing`-linear isomorphism. -/
theorem katoTwTowerIso_smul_lam (r : KatoLam)
    (x : katoNATH M (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) 1) :
    (katoTwTowerIso M χ hχ).hom.hom (r • x) = r • (katoTwTowerIso M χ hχ).hom.hom x :=
  (katoTwTowerIso M χ hχ).hom.hom.map_smul (katoFullEquiv r) x

/-- **`katoTwTowerIso` as a `KatoLam`-linear equivalence.** -/
def katoTwTowerLamEquiv :
    katoNATH M (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) 1 ≃ₗ[KatoLam]
      katoNAH M E' χ hχ 1 where
  toFun := (katoTwTowerIso M χ hχ).hom.hom
  invFun := (katoTwTowerIso M χ hχ).inv.hom
  map_add' := map_add _
  map_smul' := katoTwTowerIso_smul_lam M χ hχ
  left_inv x := by
    change ((katoTwTowerIso M χ hχ).hom ≫ (katoTwTowerIso M χ hχ).inv).hom x = x
    rw [Iso.hom_inv_id]
    rfl
  right_inv x := by
    change ((katoTwTowerIso M χ hχ).inv ≫ (katoTwTowerIso M χ hχ).hom).hom x = x
    rw [Iso.inv_hom_id]
    rfl

theorem katoTwTowerLamEquiv_apply
    (x : katoNATH M (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) 1) :
    katoTwTowerLamEquiv M χ hχ x = (katoTwTowerIso M χ hχ).hom.hom x :=
  rfl

end TowerLam

end ZInQ.Manuscript.RC.KatoSupport
