import ZInQKernel.Contrib.OneProof.KatoEtaleEllCone

/-!
# ELLIOT E9 KC2 comparison, part A: the cone route unfolded (PROVED)

The engine-independent half of the KC2 comparison lemma (cone route = chain route at `x`): C2's
cone identification `katoELConeMj` (= `katoNAConeMj` at `E_ℓ`, `χ_x`, `R = A_𝔭`), inverted on
`1 ⊗ y`, and followed by `C.f₁`, written through the glue's sheaves.

* `katoConeRouteOur y ∈ lim_k H¹(Y, j_* galoisSheaf (A_k ⊗ ℤ[Γ_k]))`: Kato's `𝐇¹` (natural action,
  read through `katoNAHModAddEquiv`), then `p₊ = katoKOPKato`, then the diagonal `katoCKGamEquiv`;
  levelwise (`katoConeRouteOur_apply`, `_apply_katoKOE`, both `rfl`): the `k`-th entry is
  `H¹(Y, j_* aug_k)(katoKOE (y_{k,k}))` with the `Δ`-augmentation
  `aug_k = deltaCModProj (katoGBQ k) (deltaCPi k)` on `concA k`;
* **`katoELConeMj_symm_tmul`**: `katoGLMj (e⁻¹(1 ⊗ y)) = 1 ⊗ katoConeRouteOur y`;
* **`katoELConeMj_f₁_symm_tmul`**: `katoGLMfull (C.f₁ (e⁻¹(1 ⊗ y))) =
  1 ⊗ (lim_k H¹(f₁))(katoConeRouteOur y)`, `f₁ = k16FNat (katoFullOpen ℚ M) 1` levelwise;
* **`katoELConeMj_f₁_symm_tmul_glue`**: the same in the glue's `C.Mfull` (through `katoGLLimHf1⁻¹`).

Part B (after the six-term lane's engine): the engine's naturality at `aug_k` and the coefficient
descents identify `ε₁ ∘ chain_x` with this route.

Local instances: `etaleInverseImageDerivedCategory`, `etaleInverseImageDerivedAb`, `katoNAAlgOfCyc`,
`katoNAAlgLamOfCyc`, `katoCKLimModule` (as in the files defining these maps).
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
  katoNAAlgOfCyc katoNAAlgLamOfCyc

section Route

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- **The cone route at the Iwasawa level**: `y ↦ (p₊ y)_{k,k}` in `lim_k H¹(Y, j_* galoisSheaf
(A_k ⊗ ℤ[Γ_k]))` (Kato's `𝐇¹ → katoKOGamMod` by the `Δ`-augmentation `p₊`, then the diagonal). -/
def katoConeRouteOur (y : katoNAH M E χ hχ 1) : (katoGLOurTower M E χ hχ).limHj1 :=
  katoCKGamEquiv M E χ hχ 1 ((katoKOPKato M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ)).hom
    ((katoNAHModAddEquiv M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ)).symm y))

/-- **The cone route levelwise**: the `k`-th entry of `katoConeRouteOur y` is the image of the
`(k, k)`-entry of `y` under Kato's Shapiro iso `katoKOPsiIso` followed by `H¹(Y, j_* -)` of the
`Δ`-augmentation `aug_k = deltaCModProj (katoGBQ k) (deltaCPi k)` (on `concA k`). -/
theorem katoConeRouteOur_apply (y : katoNAH M E χ hχ 1) (k : ℕ) :
    (katoConeRouteOur M E χ hχ y).1 k =
      ((katoK16HqY ℚ M 1).map ((katoDCSheaf M).map ((deltaCModProj (katoGBQ k) (deltaCPi k)
        (katoGBQ_continuous k)).app (concA E χ hχ k)))).hom
        ((katoKOPsiIso M 1 k (concA E χ hχ k)).hom
          (((katoNAHModAddEquiv M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ)).symm y).1 k k)) :=
  rfl

/-- The same with Kato's Shapiro `katoKOE` (the levelwise equivalence of `katoKOHIso`). -/
theorem katoConeRouteOur_apply_katoKOE (y : katoNAH M E χ hχ 1) (k : ℕ) :
    (katoConeRouteOur M E χ hχ y).1 k =
      ((katoK16HqY ℚ M 1).map ((katoDCSheaf M).map ((deltaCModProj (katoGBQ k) (deltaCPi k)
        (katoGBQ_continuous k)).app (concA E χ hχ k)))).hom
        (katoKOE M 1 (concA E χ hχ) k k
          (((katoNAHModAddEquiv M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ)).symm y).1 k k)) :=
  rfl

end Route

section Twist

theorem katoNATwistEquiv_symm_tmul {S : Type} [CommRing S] {R : Type} [CommRing R]
    (iR : Algebra S R) {L : Type} [AddCommGroup L] [Module S L] {L' : Type} [AddCommGroup L']
    [Module S L'] (iR' : Algebra S R) (σ : S →+* S)
    (hR : ∀ s, @algebraMap S R _ _ iR s = @algebraMap S R _ _ iR' (σ s))
    (hσ : ∀ s, σ (σ s) = s) (e : L ≃+ L') (he : ∀ s x, e (s • x) = σ s • e x) (r : R) (x : L') :
    (katoNATwistEquiv iR iR' σ hR hσ e he).symm (katoNATmul iR' r x) =
      katoNATmul iR r (e.symm x) := by
  rw [LinearEquiv.symm_apply_eq, katoNATwistEquiv_tmul, AddEquiv.apply_symm_apply]

end Twist

section Ell

attribute [local instance] katoCKLimModule

variable {N₀ : ℕ}

theorem katoELConeMj_symm_tmul (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (y : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    katoGLMj (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
        (Localization.AtPrime 𝔭) ((katoELConeMj ℓ hℓ fam x 𝔭).symm (1 ⊗ₜ y)) =
      1 ⊗ₜ katoConeRouteOur (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) y := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  simp only [katoELConeMj, katoELGLConeMj, katoNAConeMj, katoNAConeMjPlus, katoCKConeMjPlus,
    katoGLConeMj]
  erw [LinearEquiv.symm_trans_apply]
  erw [LinearEquiv.symm_trans_apply]
  erw [LinearEquiv.symm_trans_apply]
  erw [LinearEquiv.apply_symm_apply]
  unfold katoNABCLam
  erw [LinearEquiv.symm_symm]
  rfl

/-- **The cone route, after `f₁`** (PROVED): through `katoGLMfull`, `C.f₁ (e⁻¹(1 ⊗ y))` is
`1 ⊗ (lim_k H¹(f₁))(katoConeRouteOur y)`, `f₁ = k16FNat (katoFullOpen ℚ M) 1` levelwise. -/
theorem katoELConeMj_f₁_symm_tmul (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (y : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    katoGLMfull (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x)
        (Localization.AtPrime 𝔭) ((katoK16EllConeData ℓ hℓ fam x 𝔭).f₁
          ((katoELConeMj ℓ hℓ fam x 𝔭).symm (1 ⊗ₜ y))) =
      1 ⊗ₜ (katoGLOurTower (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x)).limF₁ (katoConeRouteOur (ellFamilyM ℓ fam) (Ecurve ℓ)
          (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) y) := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  have h := LinearMap.congr_fun (katoGLMj_f₁ (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
    (isOpen_ker_familyChar Qb fam x) (Localization.AtPrime 𝔭))
    ((katoELConeMj ℓ hℓ fam x 𝔭).symm (1 ⊗ₜ y))
  exact h.trans ((congrArg (LinearMap.baseChange (Localization.AtPrime 𝔭)
    (katoGLOurTower (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x)).limF₁) (katoELConeMj_symm_tmul ℓ hℓ fam x 𝔭 y)).trans rfl)

/-- **The cone route in the glue's `Mfull`** (PROVED): `C.f₁ (e⁻¹(1 ⊗ y)) =
1 ⊗ katoGLLimHf1⁻¹ ((lim_k H¹(f₁))(katoConeRouteOur y))`, in
`C.Mfull = A_𝔭 ⊗ lim_k H¹(U, concX k)`. -/
theorem katoELConeMj_f₁_symm_tmul_glue (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (y : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    (katoK16EllConeData ℓ hℓ fam x 𝔭).f₁ ((katoELConeMj ℓ hℓ fam x 𝔭).symm (1 ⊗ₜ y)) =
      (1 : Localization.AtPrime 𝔭) ⊗ₜ (katoGLLimHf1 (ellFamilyM ℓ fam) (Ecurve ℓ)
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).symm
          ((katoGLOurTower (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
            (isOpen_ker_familyChar Qb fam x)).limF₁
            (katoConeRouteOur (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
              (isOpen_ker_familyChar Qb fam x) y)) := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  exact (katoGLMfull (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
    (isOpen_ker_familyChar Qb fam x) (Localization.AtPrime 𝔭)).injective
    ((katoELConeMj_f₁_symm_tmul ℓ hℓ fam x 𝔭 y).trans
      (congrArg (fun v => (1 : Localization.AtPrime 𝔭) ⊗ₜ[cycIwasawaRing] v)
        (LinearEquiv.apply_symm_apply _ _).symm))

end Ell

end ZInQ.Manuscript.RC.KatoSupport
