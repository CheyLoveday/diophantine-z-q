import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescCoeff

/-!
# ELLIOT E9: the specialization square of the family descent (PROVED)

Part (B) of the family descent L2: at a character `x`, the `x`-specialization of the coefficient
map `e9CoeffMap` (lane (a)'s part (A)) matches, through lane (e)'s descents `famCoindIso` and
`e9XIso`, the `Δ`-augmentation of the cone route applied after lane (b)'s `ε_x`-specialization
`famSpec (sgnChar x)`.

* `towSpecMap D x k : towMDisc D k ⟶ towMxDisc D x k` (lane (c)'s `towSpec`, `r ↦ charTow x k r`);
* `e9FamSpecA`: `famTate/2^m → A_m = T/2^m(χ)` with `χ = χ₀ · (sgnChar x ∘ ψ)`, which is
  `katoNATAHom` of `famSpec` followed by the world's `katoNATowerIso` (the levels of
  `katoTwTowerIso`);
* **`e9AugSpec`**: `galCoindTensor (katoGBQ (k+1))` of `e9FamSpecA`, then the cone route's
  `Δ`-augmentation `deltaCModProj (katoGBQ (k+1)) (deltaCPi (k+1))`, then the glue's level
  identification `katoGLLevelIso⁻¹` into `(concS E χ _).mod (k+1)`;
  on elements `f ↦ ∑_g e9FamSpecA (f g) ⊗ [π_{k+1} g]` (`e9AugSpec_apply`);
* **`e9DescSpec_square`**: `(k16Infl M).map (e9CoeffMap F k ≫ towSpecMap D x k) ≫ (e9XIso L _ k).hom
  = (famCoindIso F hc (k+1) k).hom ≫ e9AugSpec …`, for an `x`-link `L` at `χ` whose points
  agree with the world's level projection: `hLF : e9XPt L k (F.φT k t) = katoRTLevelEquiv … [t]`.

The core (`e9towSpec_coeffFun`) is stated for plain functions on `Gal(K_{k+1}/ℚ)`.
-/

noncomputable section

open scoped TensorProduct
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.KatoDeltaComponent

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] TwTensor.instAddCommGroup TwTensor.instModule TwTensor.instModuleRight
  PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instDistribMulAction
  PosTowerData.instSMulCommClass TwTensor.instDistribMulAction TwTensor.instSMulCommClass

section Core

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) {E : WeierstrassCurve ℚ}
  (φT : ∀ k, ellTate E katoGTOmega →+ D.T k)
  (φT_ker : ∀ k t, φT k t = 0 ↔ ∃ u, t = (2 : ℤ_[2]) ^ (k + 1) • u)
  (χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))

section Spec

variable (x : Fin nb → ZMod 2)

theorem e9CharTow_famRed (k : ℕ) (y : famGR nb) :
    charTow x k (e9FamRed nb k y) =
      algebraMap (ZMod (2 ^ (k + 1))) (IwasawaLimit.cycLevel (k + 1))
        (PadicInt.toZModPow (k + 1) (famEps (sgnChar x) y)) := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, map_add]
  | single g a =>
    have hs : (AddMonoidAlgebra.single g (algebraMap (ZMod (2 ^ (k + 1)))
        (IwasawaLimit.cycLevel (k + 1)) (PadicInt.toZModPow (k + 1) a)) : towR nb k) =
        algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
          (algebraMap (ZMod (2 ^ (k + 1))) _ (PadicInt.toZModPow (k + 1) a)) *
        AddMonoidAlgebra.of (IwasawaLimit.cycLevel (k + 1)) (Fin nb → ZMod 2)
          (Multiplicative.ofAdd g) := by
      rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add,
        mul_one, toAdd_ofAdd]
    rw [e9FamRed_single, famEps_single, hs, map_mul, charTow_algebraMap, charTow_of, map_mul,
      map_intCast, map_mul, map_intCast]

include φT_ker in
/-- `φT ∘ famSpec ε` on the level `T/2^{k+1}` of the family coefficients. -/
def e9SpecLevel (k : ℕ) : katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1) →+ D.T k :=
  QuotientAddGroup.lift (katoNATPow (famTate nb E) (k + 1)).toAddSubgroup
    ((φT k).comp (famSpec (E' := E) (sgnChar x)).toAddMonoidHom) (fun v hv => by
      obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
      change φT k (famSpec (E' := E) (sgnChar x) ((2 : ℤ_[2]) ^ (k + 1) • y)) = 0
      rw [LinearMap.map_smul]
      exact (φT_ker k _).mpr ⟨_, rfl⟩)

theorem e9SpecLevel_mk (k : ℕ) (v : famTate nb E) :
    e9SpecLevel D φT φT_ker χ₀ ψ x k (katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) v) =
      φT k (famSpec (E' := E) (sgnChar x) v) := rfl

theorem e9towSpec_famBase (k : ℕ) (v : famTate nb E) :
    towSpec D x k (e9FamBase D φT φT_ker k v) =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k)
        (φT k (famSpec (E' := E) (sgnChar x) v)) 1 := by
  induction v using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, map_add, TwTensor.add_tmul]
  | tmul t y =>
    rw [e9FamBase_tmul, towSpec_tmul, famSpec_tmul, e9φT_smul D φT φT_ker, TwTensor.tmul_zsmul,
      e9CharTow_famRed, Algebra.smul_def, mul_one]

theorem e9towSpec_famLevel (k : ℕ) (v : katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) :
    towSpec D x k (e9FamLevel D φT φT_ker χ₀ ψ k v) =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) (e9SpecLevel D φT φT_ker χ₀ ψ x k v) 1 := by
  induction v using QuotientAddGroup.induction_on with
  | H w => exact e9towSpec_famBase D φT φT_ker x k w

/-- **The `x`-specialization of the coefficient map** (function form):
`towSpec (Θ f) = ∑_g φT(ε(f g)) ⊗ [π_{k+1} g]`. -/
theorem e9towSpec_coeffFun (k : ℕ)
    (f : katoTowG (k + 1) → katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) :
    towSpec D x k (e9CoeffFun D φT φT_ker χ₀ ψ k f) =
      ∑ g : katoTowG (k + 1), TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k)
        (e9SpecLevel D φT φT_ker χ₀ ψ x k (f g))
        (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1))
          (deltaCPi (k + 1) g)) := by
  change towSpec D x k (∑ g, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [towSpec_smul, charTow_algebraMap, e9towSpec_famLevel, TwTensor.smul_tmul, mul_one]

end Spec

end Core

section Wrap

open CategoryTheory ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.MilneII29Printed
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.KatoGaloisCoinduction
  ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] TwTensor.instTopologicalSpace TwTensor.instDiscreteTopology
  continuousSMul_towM continuousSMul_towMx famS.instAddCommGroup famS.instAction e9FamDecEq

variable {nb : ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
  (χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
  (x : Fin nb → ZMod 2) (hc : KatoContinuous (famTate nb E) (famRep χ₀ ψ))
  (hχo : IsOpen ((χ₀ * (sgnChar x).comp ψ).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **The `ε_x`-specialization on the levels**: `famTate/2^m → A_m = T/2^m(χ)`,
`χ = χ₀ · (sgnChar x ∘ ψ)`. -/
def e9FamSpecA (m : ℕ) :
    katoNATA (famTate nb E) (famRep χ₀ ψ) hc m ⟶ concA E (χ₀ * (sgnChar x).comp ψ) hχo m :=
  katoNATAHom hc (katoRTTwistRep_cont _ hχo) (famSpec_equivariant (sgnChar x) χ₀ ψ) m ≫
    (katoNATowerIso E _ hχo (ellTate E Qb) (katoRTTwistRep E _) (katoRTLevelEquiv E _ hχo)
      (katoRTLevelEquiv_equivariant E _ hχo) (katoRTTwistRep_cont _ hχo) m).hom

theorem e9FamSpecA_apply (m : ℕ) (v : katoNATLevel (famTate nb E) (famRep χ₀ ψ) m) :
    (e9FamSpecA χ₀ ψ x hc hχo m).hom.hom.hom v =
      katoRTLevelEquiv E _ hχo m
        (katoNATLevelHom (famRep χ₀ ψ) (katoRTTwistRep E (χ₀ * (sgnChar x).comp ψ))
          (famSpec (sgnChar x)) m v) := rfl

/-- **The specialized `Δ`-augmentation**: `galCoindTensor` of `e9FamSpecA`, the cone route's
`deltaCModProj (katoGBQ (k+1)) (deltaCPi (k+1))`, and the glue's level identification. -/
def e9AugSpec (k : ℕ) :
    (galCoindTensor (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).obj
        (katoNATA (famTate nb E) (famRep χ₀ ψ) hc (k + 1)) ⟶
      (concS E (χ₀ * (sgnChar x).comp ψ) hχo).mod (k + 1) :=
  (galCoindTensor (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).map
      (e9FamSpecA χ₀ ψ x hc hχo (k + 1)) ≫
    (deltaCModProj (katoGBQ (k + 1)) (deltaCPi (k + 1)) (katoGBQ_continuous (k + 1))).app
      (concA E (χ₀ * (sgnChar x).comp ψ) hχo (k + 1)) ≫
    (katoGLLevelIso (k + 1) (concA E (χ₀ * (sgnChar x).comp ψ) hχo (k + 1))
      (katoGL_concA_tors E _ hχo (k + 1))).inv

theorem e9AugSpec_apply (k : ℕ)
    (f : katoTowG (k + 1) → katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) :
    (e9AugSpec χ₀ ψ x hc hχo k).hom.hom.hom f =
      ∑ g : katoTowG (k + 1), katoRTLevelEquiv E _ hχo (k + 1)
          (katoNATLevelHom (famRep χ₀ ψ) (katoRTTwistRep E (χ₀ * (sgnChar x).comp ψ))
            (famSpec (sgnChar x)) (k + 1) (f g)) ⊗ₜ[ℤ]
        cycLevelDeck.mk (Qbar := Qb) (MonoidAlgebra.single (deltaCPi (k + 1) g) 1) :=
  katoGLLevelIso_proj (k + 1) (concA E (χ₀ * (sgnChar x).comp ψ) hχo (k + 1))
    (katoGL_concA_tors E _ hχo (k + 1))
    (fun g => (e9FamSpecA χ₀ ψ x hc hχo (k + 1)).hom.hom.hom (f g))

variable {M : ℕ} {D : PosTowerData (k16S M) nb}

omit [E.IsElliptic] in
/-- **The `x`-specialization** `towSpec` as a morphism of discrete `G_S`-modules. -/
def towSpecMap (D : PosTowerData (k16S M) nb) (x : Fin nb → ZMod 2) (k : ℕ) :
    towMDisc D k ⟶ towMxDisc D x k :=
  discModHomOfEquivariant _ _ (towSpec D x k) (towSpec_gsmul D x k)

variable {χ₀ ψ} (F : E9FamLink D E χ₀ ψ) (L : E9XLink D E (χ₀ * (sgnChar x).comp ψ) x)
  (hLF : ∀ k t, e9XPt L k (F.φT k t) =
    katoRTLevelEquiv E _ hχo (k + 1) (Submodule.Quotient.mk t))

include hLF in
theorem e9XPt_specLevel (k : ℕ) (v : katoNATLevel (famTate nb E) (famRep χ₀ ψ) (k + 1)) :
    e9XPt L k (e9SpecLevel D F.φT F.φT_ker χ₀ ψ x k v) =
      katoRTLevelEquiv E _ hχo (k + 1)
        (katoNATLevelHom (famRep χ₀ ψ) (katoRTTwistRep E (χ₀ * (sgnChar x).comp ψ))
          (famSpec (sgnChar x)) (k + 1) v) := by
  induction v using QuotientAddGroup.induction_on with
  | H w =>
    change e9XPt L k (e9SpecLevel D F.φT F.φT_ker χ₀ ψ x k
      (katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) w)) = katoRTLevelEquiv E _ hχo (k + 1)
        (katoNATLevelHom (famRep χ₀ ψ) (katoRTTwistRep E (χ₀ * (sgnChar x).comp ψ))
          (famSpec (sgnChar x)) (k + 1) (katoNATMk (famTate nb E) (famRep χ₀ ψ) (k + 1) w))
    rw [e9SpecLevel_mk, katoNATLevelHom_mk, hLF]
    rfl

include hLF in
/-- The specialization square on elements. -/
theorem e9DescSpec_elem (k : ℕ) (f : katoTowG (k + 1) → famS F k) :
    e9XEquiv L k (towSpec D x k (e9CoeffAdd F k f)) =
      (e9AugSpec χ₀ ψ x hc hχo k).hom.hom.hom (fun g => famS.lvl F (f g)) := by
  rw [e9AugSpec_apply]
  change e9XEquiv L k (towSpec D x k (e9CoeffFun D F.φT F.φT_ker χ₀ ψ k
    (fun g => famS.lvl F (f g)))) = _
  rw [e9towSpec_coeffFun, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [e9XEquiv_tmul, e9XPt_specLevel x hχo F L hLF, MonoidAlgebra.of_apply]
  rfl

include hLF in
/-- **The specialization square** (PROVED): the `x`-specialized coefficient map, read through the
descents, is the specialized `Δ`-augmentation `e9AugSpec`. -/
theorem e9DescSpec_square (k : ℕ) :
    (k16Infl M).map (e9CoeffMap F k ≫ towSpecMap D x k) ≫ (e9XIso L hχo k).hom =
      (famCoindIso F hc (k + 1) k).hom ≫ e9AugSpec χ₀ ψ x hc hχo k := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext f
  exact e9DescSpec_elem x hc hχo F L hLF k f

end Wrap

end ZInQ.Manuscript.RC.Even.AppE
