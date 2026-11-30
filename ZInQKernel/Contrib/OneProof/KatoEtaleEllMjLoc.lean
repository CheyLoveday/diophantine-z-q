import ZInQKernel.Contrib.OneProof.KatoEtaleEllCone
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1LamHalfInst
import ZInQKernel.Contrib.OneProof.K16Kato134Two

/-! # The localisation bridge for `C.Mj` of `E_ℓ` at `A_𝔭`, and `ker loc` as a submodule

For `ℓ ≠ 0`, a binary family `fam`, a constituent `x` and a prime `𝔭` of `A = Λ[1/2]`, with
`A_𝔭` a `cycIwasawaRing`-algebra through `katoELAtPrimeAlgebra 𝔭`, and `KatoLam` acting on `A_𝔭`
through `katoNAAlgLamOfCyc`:

* `katoELMjBridge`: `A_𝔭 ⊗[KatoLam] 𝐇¹_nat ≃+ LocalizedModule (katoPrime 𝔭).primeCompl 𝐇¹_nat`,
  the abstract `katoR1LHMjBridge` at `Q = katoPrime 𝔭`, `B = A_𝔭`, `e = katoLocalizationEquiv 𝔭`,
  instantiated here, in the instance context of `katoELConeMj`, so that its domain is the codomain
  of `katoELConeMj` on the nose (`katoELMjBridge_tmul`, `katoELMjBridge_smul`). The concrete
  `LamHalf.katoR1LHMjBridgeNA` is the same abstract bridge elaborated in another instance context
  (`cycLocalizationAlgebra 𝔭` as a local instance there).
* `katoELMjLoc : LocalizedModule (katoPrime 𝔭).primeCompl 𝐇¹_nat ≃+ C.Mj`
  (`katoELMjBridge.symm`, then `katoELConeMj.symm`; unfolded by `katoELMjLoc_eq`, `rfl`), with
  `katoELMjLoc_smul` (semilinear along
  `katoLocalizationEquiv 𝔭`) and `katoELConeMj_katoELMjLoc_mk`
  (`katoELConeMj (katoELMjLoc (z/1)) = 1 ⊗ z`).
* `katoELKerLocEquiv`: the `KatoLam`-submodule `katoKerLoc loc` and `ker loc` (with
  `katoR1LHKerModuleLam`) are `KatoLam`-linearly equivalent for `loc = katoR1LocTate … hc`;
  `katoELKerLocLocalizedEquiv` (the localised equivalence over `(KatoLam)_𝔮`) and
  `katoELKerLoc_length_eq` (equal lengths), also at `𝔮 = katoPrime 𝔭`.

Abstract helper lemmas (`katoELSymmSmul`, `katoELSymmTransSmul`, `katoELSymmTransApply`, at
`Type u`) carry the re-associations; their instance arguments are implicit, so that at the use site
they are read off the given equivalences instead of being synthesised and compared with the
instance terms inside `katoELConeMj` (that comparison, with instance arguments synthesised from
`AddCommGroup` classes, is what exceeds the heartbeat limit). No instances are declared (global or local; section `Mj` activates the existing
`katoNAAlgOfCyc`, `katoNAAlgLamOfCyc` as local instances, as `KatoEtaleEllCone` does), and no
`set_option` is used.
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

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Abstract

/-- The inverse of an additive equivalence `φ` semilinear along `σ⁻¹` is semilinear along `σ`
(instance arguments implicit, so that they are read off `φ`). -/
theorem katoELSymmSmul {A B M N : Type u} {iA : CommRing A} {iB : CommRing B}
    {iM : AddCommMonoid M} {iMA : Module A M} {iN : AddCommMonoid N} {iNB : Module B N}
    (σ : A ≃+* B) (φ : N ≃+ M)
    (hφ : ∀ (b : B) (n : N), φ (b • n) = σ.symm b • φ n) (a : A) (m : M) :
    φ.symm (a • m) = σ a • φ.symm m := by
  apply φ.injective
  rw [AddEquiv.apply_symm_apply, hφ, AddEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]

/-- `φ.symm.trans ψ.toAddEquiv` is semilinear along `σ` when `φ` is semilinear along `σ⁻¹` and
`ψ` is linear (instance arguments implicit). -/
theorem katoELSymmTransSmul {A B M N P : Type u} {iA : CommRing A} {iB : CommRing B}
    {iM : AddCommMonoid M} {iMA : Module A M} {iN : AddCommMonoid N} {iNB : Module B N}
    {iP : AddCommMonoid P} {iPB : Module B P} (σ : A ≃+* B)
    (φ : N ≃+ M) (ψ : N ≃ₗ[B] P) (hφ : ∀ (b : B) (n : N), φ (b • n) = σ.symm b • φ n) (a : A)
    (m : M) :
    (φ.symm.trans ψ.toAddEquiv) (a • m) = σ a • (φ.symm.trans ψ.toAddEquiv) m := by
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, katoELSymmSmul σ φ hφ]
  exact ψ.map_smul (σ a) (φ.symm m)

/-- `ψ ((φ.symm.trans ψ.symm.toAddEquiv) y) = w` whenever `φ w = y` (instance arguments
implicit). -/
theorem katoELSymmTransApply {B N L P : Type u} {iB : Semiring B} {iN : AddCommMonoid N}
    {iNB : Module B N} {iP : AddCommMonoid P} {iPB : Module B P} {iL : AddCommMonoid L}
    (φ : N ≃+ L) (ψ : P ≃ₗ[B] N) (y : L) (w : N)
    (hw : φ w = y) : ψ ((φ.symm.trans ψ.symm.toAddEquiv) y) = w := by
  rw [AddEquiv.trans_apply]
  change ψ (ψ.symm (φ.symm y)) = w
  rw [LinearEquiv.apply_symm_apply, ← hw, AddEquiv.symm_apply_apply]

end Abstract

section Mj

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {N₀ : ℕ}

/-- **The localisation bridge for `𝐇¹_nat(T₂(E_ℓ)(χ_x))` at `A_𝔭`**, in the instance context of
`katoELConeMj`: `A_𝔭 ⊗[KatoLam] 𝐇¹_nat ≃+ LocalizedModule (katoPrime 𝔭).primeCompl 𝐇¹_nat`
(`katoR1LHMjBridge` at `Q = katoPrime 𝔭`, `B = A_𝔭` with `katoELAtPrimeAlgebra 𝔭`,
`e = katoLocalizationEquiv 𝔭`). -/
def katoELMjBridge (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    Localization.AtPrime 𝔭 ⊗[KatoLam] katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ)
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 1 ≃+
      LocalizedModule (katoPrime 𝔭).primeCompl (katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ)
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 1) :=
  haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  katoR1LHMjBridge (katoPrime 𝔭) (Localization.AtPrime 𝔭) (katoLocalizationEquiv 𝔭)
    (LamHalf.katoR1LH_hcompat 𝔭)
    (katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 1)

/-- `katoELMjBridge` is semilinear along `(katoLocalizationEquiv 𝔭)⁻¹`. -/
theorem katoELMjBridge_smul (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    ∀ (b : Localization.AtPrime 𝔭) (w : Localization.AtPrime 𝔭 ⊗[KatoLam]
        katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) 1),
      katoELMjBridge ℓ hℓ fam x 𝔭 (b • w) =
        (katoLocalizationEquiv 𝔭).symm b • katoELMjBridge ℓ hℓ fam x 𝔭 w := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  intro b w
  exact katoR1LHMjBridge_smul (katoPrime 𝔭) (Localization.AtPrime 𝔭) (katoLocalizationEquiv 𝔭)
    (LamHalf.katoR1LH_hcompat 𝔭) _ b w

/-- `katoELMjBridge (1 ⊗ z) = z/1`. -/
theorem katoELMjBridge_tmul (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    ∀ z : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1,
      katoELMjBridge ℓ hℓ fam x 𝔭 (1 ⊗ₜ[KatoLam] z) = LocalizedModule.mk z 1 := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  intro z
  exact katoR1LHMjBridge_tmul (katoPrime 𝔭) (Localization.AtPrime 𝔭) (katoLocalizationEquiv 𝔭)
    (LamHalf.katoR1LH_hcompat 𝔭) _ z

/-- **(A) `LocalizedModule (katoPrime 𝔭).primeCompl 𝐇¹_nat ≃+ C.Mj`** for the K16 cone data `C` of
`E_ℓ` at `A_𝔭`: `katoELMjBridge.symm`, then `katoELConeMj.symm`. -/
def katoELMjLoc (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    LocalizedModule (katoPrime 𝔭).primeCompl (katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ)
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 1) ≃+
      (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj :=
  (katoELMjBridge ℓ hℓ fam x 𝔭).symm.trans (katoELConeMj ℓ hℓ fam x 𝔭).symm.toAddEquiv

/-- `katoELMjLoc` unfolded. -/
theorem katoELMjLoc_eq (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    katoELMjLoc ℓ hℓ fam x 𝔭 =
      (katoELMjBridge ℓ hℓ fam x 𝔭).symm.trans (katoELConeMj ℓ hℓ fam x 𝔭).symm.toAddEquiv :=
  rfl

/-- **(B) `katoELMjLoc` is semilinear along `katoLocalizationEquiv 𝔭`.** -/
theorem katoELMjLoc_smul (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (r : Localization.AtPrime (katoPrime 𝔭)) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    ∀ m : LocalizedModule (katoPrime 𝔭).primeCompl (katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ)
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 1),
      katoELMjLoc ℓ hℓ fam x 𝔭 (r • m) = katoLocalizationEquiv 𝔭 r • katoELMjLoc ℓ hℓ fam x 𝔭 m := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  intro m
  rw [katoELMjLoc_eq]
  exact katoELSymmTransSmul (katoLocalizationEquiv 𝔭) (katoELMjBridge ℓ hℓ fam x 𝔭)
    (katoELConeMj ℓ hℓ fam x 𝔭).symm (katoELMjBridge_smul ℓ hℓ fam x 𝔭) r m

/-- **(C) `katoELConeMj (katoELMjLoc (z/1)) = 1 ⊗ z`**, with `katoELConeMj`'s own codomain. -/
theorem katoELConeMj_katoELMjLoc_mk (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    ∀ z : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1,
      katoELConeMj ℓ hℓ fam x 𝔭 (katoELMjLoc ℓ hℓ fam x 𝔭 (LocalizedModule.mk z 1)) =
        1 ⊗ₜ[KatoLam] z := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  intro z
  exact katoELSymmTransApply (katoELMjBridge ℓ hℓ fam x 𝔭) (katoELConeMj ℓ hℓ fam x 𝔭)
    (LocalizedModule.mk z 1) (1 ⊗ₜ[KatoLam] z) (katoELMjBridge_tmul ℓ hℓ fam x 𝔭 z)

end Mj

section KerLoc

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))
  (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ))

/-- **`katoKerLoc loc ≃ₗ[KatoLam] ker loc`** for `loc = katoR1LocTate … hc` (`KatoLam` acting on
`ker loc` through `katoR1LHKerModuleLam`): the two have the same carrier and the same action. -/
def katoELKerLocEquiv :
    letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate M E χ hχ hc)) :=
      katoR1LHKerModuleLam M E χ hχ hc
    ZInQ.Contrib.K16Kato134.katoKerLoc (katoRTTwistRep E χ) hc M (katoR1LocTate M E χ hχ hc) ≃ₗ[KatoLam]
      LinearMap.ker (katoR1LocTate M E χ hχ hc) :=
  letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate M E χ hχ hc)) :=
    katoR1LHKerModuleLam M E χ hχ hc
  { toFun := fun y => ⟨y.1, y.2⟩
    invFun := fun y => ⟨y.1, y.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The localisation of `katoELKerLocEquiv` at a prime `𝔮` of `KatoLam`, linear over
`(KatoLam)_𝔮` (`IsLocalizedModule.mapEquiv`). -/
def katoELKerLocLocalizedEquiv (𝔮 : Ideal KatoLam) [𝔮.IsPrime] :
    letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate M E χ hχ hc)) :=
      katoR1LHKerModuleLam M E χ hχ hc
    LocalizedModule 𝔮.primeCompl
        (ZInQ.Contrib.K16Kato134.katoKerLoc (katoRTTwistRep E χ) hc M (katoR1LocTate M E χ hχ hc)) ≃ₗ[Localization.AtPrime 𝔮]
      LocalizedModule 𝔮.primeCompl (LinearMap.ker (katoR1LocTate M E χ hχ hc)) :=
  letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate M E χ hχ hc)) :=
    katoR1LHKerModuleLam M E χ hχ hc
  IsLocalizedModule.mapEquiv 𝔮.primeCompl (LocalizedModule.mkLinearMap 𝔮.primeCompl _)
    (LocalizedModule.mkLinearMap 𝔮.primeCompl _) (Localization.AtPrime 𝔮)
    (katoELKerLocEquiv M E χ hχ hc)

/-- **(D) Equal lengths**: `length (katoKerLoc loc)_𝔮 = length (ker loc)_𝔮` over `(KatoLam)_𝔮`. -/
theorem katoELKerLoc_length_eq' (𝔮 : Ideal KatoLam) [𝔮.IsPrime] :
    letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate M E χ hχ hc)) :=
      katoR1LHKerModuleLam M E χ hχ hc
    Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl
        (ZInQ.Contrib.K16Kato134.katoKerLoc (katoRTTwistRep E χ) hc M (katoR1LocTate M E χ hχ hc))) =
      Module.length (Localization.AtPrime 𝔮)
        (LocalizedModule 𝔮.primeCompl (LinearMap.ker (katoR1LocTate M E χ hχ hc))) :=
  (katoELKerLocLocalizedEquiv M E χ hχ hc 𝔮).length_eq

/-- **(D) at `𝔮 = katoPrime 𝔭`** for a prime `𝔭` of `lamHalf`. -/
theorem katoELKerLoc_length_eq (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    letI _iL : Module KatoLam (LinearMap.ker (katoR1LocTate M E χ hχ hc)) :=
      katoR1LHKerModuleLam M E χ hχ hc
    Module.length (Localization.AtPrime (katoPrime 𝔭)) (LocalizedModule (katoPrime 𝔭).primeCompl
        (ZInQ.Contrib.K16Kato134.katoKerLoc (katoRTTwistRep E χ) hc M (katoR1LocTate M E χ hχ hc))) =
      Module.length (Localization.AtPrime (katoPrime 𝔭))
        (LocalizedModule (katoPrime 𝔭).primeCompl (LinearMap.ker (katoR1LocTate M E χ hχ hc))) :=
  katoELKerLoc_length_eq' M E χ hχ hc (katoPrime 𝔭)

end KerLoc

end ZInQ.Manuscript.RC.KatoSupport
