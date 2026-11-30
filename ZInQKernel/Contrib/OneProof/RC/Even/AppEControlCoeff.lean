import ZInQKernel.Contrib.OneProof.K16CoeffConcrete
import ZInQKernel.Contrib.OneProof.GaloisConcreteGS
import ZInQKernel.Contrib.OneProof.GaloisCentralEll
import ZInQKernel.Contrib.OneProof.GaloisRestrictionExt
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistTate
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateLevelsTwist

/-! # App E, control step 3: Kato's twisted coefficients are the inflated six-term torsion

Let `E = E_ℓ = Ecurve ℓ` and `E^{(h)} = ellE ℓ h = qtwist E h`, let `s ∈ ℚ̄` with `s² = h`, and let
`χ = quadChar s` (so `σ s = χ(σ) s`). Kato's coefficient `A_n = T/2ⁿ(χ)` (`concA E χ hχ n`) is the
group `E[2ⁿ](ℚ̄)` with the twisted action `σ ⋆ P = χ(σ) (σ P)`. The six-term lane's level module is
`towerA S E^{(h)} n = E^{(h)}[2ⁿ](K_S)`, a discrete `G_S`-module. We identify `A_n` with the inflation
of `towerA S E^{(h)} n` along the restriction `resKS S : Gal(ℚ̄/ℚ) → G_S`, as discrete
`Gal(ℚ̄/ℚ)`-modules, compatibly with the transitions. All PROVED:

* `qtwistTorsEquiv`: the scaling `(x, y) ↦ (s²x, s³y)` restricted to `2ⁿ`-torsion,
  `E[2ⁿ](F) ≃+ E^{(h)}[2ⁿ](F)` over any field `F` of characteristic zero;
* `qtwistTwistEquiv`, `qtwistTwistEquiv_smul`: on the twisted module `E[2ⁿ](χ)` it is equivariant
  for the twisted action on the source and the natural action on the target (`qtwistScale_smul`);
* `ksPtMap_resKS_smul`, `ksTorsMap_resKS_smul`: the inclusion `E(K_S) → E(ℚ̄)` is equivariant along
  `resKS S`;
* `resKSCont S : Gal(ℚ̄/ℚ) →ₜ* G_S`, the restriction as a continuous homomorphism;
* `coeffLevelEquiv`: `E[2ⁿ](χ) ≃+ E^{(h)}[2ⁿ](K_S)`, the scaling followed by the inverse of
  `ksTorsEquiv` (all `2ⁿ`-torsion of `E^{(h)}` is defined over `K_S`, under the hypotheses of
  Milne's Proposition 8.1 that `ksTorsEquiv` takes); `coeffLevelEquiv_smul` (equivariance along
  `resKS S`) and `coeffLevelEquiv_trans` (compatibility with `P ↦ 2P`);
* **`coeffInflIso`**: `concA E χ hχ n ≅ (pullbackDisc (resKSCont S)).obj (towerA S E^{(h)} n)` in
  `DiscMod Gal(ℚ̄/ℚ)`, with **`coeffInflIso_trans`** (`concτA` against `towerU`) and the elementwise
  description `coeffInflIso_hom_apply`;
* the same for the six-term tower `gsTowerS` (`coeffInflIso_trans_tower`) and for the inflation
  functor of the étale–Galois comparison (`coeffInflIsoInfl`, `coeffInflIsoInfl_trans`).
-/

universe u

noncomputable section

open CategoryTheory WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.EtaleGaloisComparison

namespace ZInQ.Manuscript.RC.Even.ExpStar

/-! ## The twist on `2ⁿ`-torsion -/

section Twist

variable {F : Type u} [Field F] [CharZero F] [DecidableEq F]

/-- An additive map between the point groups sends `E[2ⁿ]` into `E'[2ⁿ]`. -/
theorem map_mem_ellTorsion {E E' : WeierstrassCurve ℚ} (f : ellPoints E F →+ ellPoints E' F)
    (n : ℕ) (P : ellTorsion E F n) : f (P : ellPoints E F) ∈ ellTorsion E' F n := by
  rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp P.2, map_zero]

/-- **The scaling on `2ⁿ`-torsion** (PROVED): `(x, y) ↦ (s²x, s³y)`, `E[2ⁿ](F) ≃+ E^{(h)}[2ⁿ](F)`. -/
def qtwistTorsEquiv (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) {h : ℚ}
    (s : F) (hs : s ^ 2 = (h : F)) (hs0 : s ≠ 0) (n : ℕ) :
    ellTorsion E F n ≃+ ellTorsion (qtwist E h) F n where
  toFun P := ⟨appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0) (P : ellPoints E F),
    map_mem_ellTorsion _ n P⟩
  invFun Q := ⟨appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0).symm (Q : ellPoints (qtwist E h) F),
    map_mem_ellTorsion _ n Q⟩
  left_inv P := Subtype.ext (appEBdScale_symm_comp _ (P : ellPoints E F))
  right_inv Q := Subtype.ext ((appEBdScaleEquiv (qtwistScaleData E ha₁ ha₃ s hs hs0)).apply_symm_apply
    (Q : ellPoints (qtwist E h) F))
  map_add' P Q := Subtype.ext (map_add _ (P : ellPoints E F) (Q : ellPoints E F))

theorem coe_qtwistTorsEquiv (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) {h : ℚ}
    (s : F) (hs : s ^ 2 = (h : F)) (hs0 : s ≠ 0) (n : ℕ) (P : ellTorsion E F n) :
    ((qtwistTorsEquiv E ha₁ ha₃ s hs hs0 n P : ellTorsion (qtwist E h) F n) :
        ellPoints (qtwist E h) F) =
      appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0) (P : ellPoints E F) :=
  rfl

/-- **The scaling on the twisted module** `E[2ⁿ](χ) ≃+ E^{(h)}[2ⁿ](F)`, `χ = quadChar s`. -/
def qtwistTwistEquiv (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) {h : ℚ}
    (s : F) (hs : s ^ 2 = (h : F)) (hs0 : s ≠ 0) (n : ℕ) :
    ellTorsionTwist E F n (quadChar s hs hs0) ≃+ ellTorsion (qtwist E h) F n :=
  (ellTorsionTwistEquiv E F n (quadChar s hs hs0)).symm.trans (qtwistTorsEquiv E ha₁ ha₃ s hs hs0 n)

theorem coe_qtwistTwistEquiv (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) {h : ℚ}
    (s : F) (hs : s ^ 2 = (h : F)) (hs0 : s ≠ 0) (n : ℕ)
    (P : ellTorsionTwist E F n (quadChar s hs hs0)) :
    ((qtwistTwistEquiv E ha₁ ha₃ s hs hs0 n P : ellTorsion (qtwist E h) F n) :
        ellPoints (qtwist E h) F) =
      appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0) ((P.pt : ellTorsion E F n) : ellPoints E F) :=
  rfl

/-- **The scaling intertwines the twisted action with the natural one** (PROVED):
`φ(χ(σ) (σ P)) = σ φ(P)`. -/
theorem qtwistTwistEquiv_smul (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) {h : ℚ}
    (s : F) (hs : s ^ 2 = (h : F)) (hs0 : s ≠ 0) (n : ℕ) (σ : Gal(F/ℚ))
    (P : ellTorsionTwist E F n (quadChar s hs hs0)) :
    qtwistTwistEquiv E ha₁ ha₃ s hs hs0 n (σ • P) = σ • qtwistTwistEquiv E ha₁ ha₃ s hs hs0 n P := by
  apply Subtype.ext
  rw [coe_smul_ellTorsion, coe_qtwistTwistEquiv, coe_qtwistTwistEquiv, coe_smul_ellTorsionTwist]
  exact (qtwistScale_smul E ha₁ ha₃ s hs hs0 σ _).symm

end Twist

/-! ## The inclusion `E(K_S) → E(ℚ̄)` along `resKS S` -/

section KS

attribute [local instance high] ksDecEq

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ)

/-- `K_S ⊆ ℚ̄` intertwines `resKS S σ` with `σ`. -/
theorem val_resKS (σ : Gal(Qb/ℚ)) (x : KS S) : (KS S).val (resKS S σ x) = σ ((KS S).val x) :=
  coe_resKS_apply S σ x

/-- **The inclusion `E(K_S) → E(ℚ̄)` is equivariant along `resKS S`** (PROVED). -/
theorem ksPtMap_resKS_smul (σ : Gal(Qb/ℚ)) (P : ellPoints E (KS S)) :
    ksPtMap S E (resKS S σ • P) = σ • ksPtMap S E P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · change Affine.Point.map (W' := E) (KS S).val
        (Affine.Point.map (W' := E) (resKS S σ).toAlgHom (Affine.Point.some x y hxy)) =
      Affine.Point.map (W' := E) (σ : Gal(Qb/ℚ)).toAlgHom
        (Affine.Point.map (W' := E) (KS S).val (Affine.Point.some x y hxy))
    simp only [Affine.Point.map_some, AlgEquiv.coe_toAlgHom, val_resKS]

/-- **The inclusion `E[2ⁿ](K_S) → E[2ⁿ](ℚ̄)` is equivariant along `resKS S`** (PROVED). -/
theorem ksTorsMap_resKS_smul (n : ℕ) (σ : Gal(Qb/ℚ)) (P : ellTorsion E (KS S) n) :
    ksTorsMap S E n (ksGalTors S E n (resKS S σ) P) = σ • ksTorsMap S E n P :=
  Subtype.ext (ksPtMap_resKS_smul S E σ (P : ellPoints E (KS S)))

/-- **The restriction `Gal(ℚ̄/ℚ) → G_S` as a continuous homomorphism.** -/
def resKSCont : Gal(Qb/ℚ) →ₜ* GS S := ⟨resKS S, continuous_resKS S⟩

theorem resKSCont_apply (σ : Gal(Qb/ℚ)) : resKSCont S σ = resKS S σ := rfl

end KS

/-! ## The level isomorphism and the isomorphism of discrete modules -/

section Main

attribute [local instance high] ksDecEq

/-- `E_ℓ` has `a₁ = 0`. -/
theorem ecurve_a₁ (ℓ : ℕ) : (Ecurve ℓ).a₁ = 0 := rfl

/-- `E_ℓ` has `a₃ = 0`. -/
theorem ecurve_a₃ (ℓ : ℕ) : (Ecurve ℓ).a₃ = 0 := rfl

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (S : Finset ℕ)
  (hM : MilneEC2Prop81C (ellE ℓ h) S) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellE ℓ h).Δ = 0)
  (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)

/-- **The level isomorphism** `E[2ⁿ](χ) ≃+ E^{(h)}[2ⁿ](K_S)`: the scaling, then the inverse of the
inclusion `E^{(h)}[2ⁿ](K_S) ≃+ E^{(h)}[2ⁿ](ℚ̄)` (`ksTorsEquiv`). -/
def coeffLevelEquiv (n : ℕ) :
    ellTorsionTwist (Ecurve ℓ) Qb n (quadChar s hs hs0) ≃+ ellTorsion (ellE ℓ h) (KS S) n :=
  (qtwistTwistEquiv (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0 n).trans
    (ksTorsEquiv S (ellE ℓ h) hM W hW h2 hgood n).symm

/-- The inclusion into `E^{(h)}(ℚ̄)` of the level isomorphism is the scaling. -/
theorem ksTorsMap_coeffLevelEquiv (n : ℕ)
    (P : ellTorsionTwist (Ecurve ℓ) Qb n (quadChar s hs hs0)) :
    ksTorsMap S (ellE ℓ h) n (coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 n P) =
      qtwistTwistEquiv (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0 n P :=
  (ksTorsEquiv S (ellE ℓ h) hM W hW h2 hgood n).apply_symm_apply _

/-- **The level isomorphism is equivariant along `resKS S`** (PROVED). -/
theorem coeffLevelEquiv_smul (n : ℕ) (σ : Gal(Qb/ℚ))
    (P : ellTorsionTwist (Ecurve ℓ) Qb n (quadChar s hs hs0)) :
    coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 n (σ • P) =
      ksGalTors S (ellE ℓ h) n (resKS S σ) (coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 n P) := by
  apply ksTorsMap_injective S (ellE ℓ h) n
  rw [ksTorsMap_resKS_smul, ksTorsMap_coeffLevelEquiv, ksTorsMap_coeffLevelEquiv,
    qtwistTwistEquiv_smul]

/-- **The level isomorphism is compatible with the transitions `P ↦ 2P`** (PROVED). -/
theorem coeffLevelEquiv_trans (n : ℕ)
    (P : ellTorsionTwist (Ecurve ℓ) Qb (n + 1) (quadChar s hs hs0)) :
    coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 n
        (ellTorsionTwistTransition n (quadChar s hs hs0) P) =
      ellTorsionTransition (ellE ℓ h) (KS S) n
        (coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 (n + 1) P) := by
  apply ksTorsMap_injective S (ellE ℓ h) n
  apply Subtype.ext
  rw [ksTorsMap_coeffLevelEquiv, coe_qtwistTwistEquiv]
  change appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
      ((2 : ℤ) • ((P.pt : ellTorsion (Ecurve ℓ) Qb (n + 1)) : ellPoints (Ecurve ℓ) Qb)) =
    ksPtMap S (ellE ℓ h) ((2 : ℤ) •
      ((coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 (n + 1) P : ellTorsion (ellE ℓ h) (KS S) (n + 1)) :
        ellPoints (ellE ℓ h) (KS S)))
  rw [map_zsmul, ksPtMap_smul]
  congr 1
  exact (congrArg Subtype.val (ksTorsMap_coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 (n + 1) P)).symm

/-- **B1. Kato's coefficient `A_n = T/2ⁿ(χ)` is the inflation of `E^{(h)}[2ⁿ](K_S)`** (PROVED):
an isomorphism of discrete `Gal(ℚ̄/ℚ)`-modules
`concA E_ℓ χ hχ n ≅ resKS^* (towerA S E^{(h)} n)`, `χ = quadChar s`. -/
def coeffInflIso (n : ℕ) :
    concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n ≅
      (pullbackDisc (resKSCont S)).obj (towerA S (ellE ℓ h) n) :=
  ObjectProperty.isoMk _ (Action.mkIso
    (AddEquiv.toAddCommGrpIso (coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 n))
    (fun σ => by
      ext P
      exact coeffLevelEquiv_smul ℓ h S hM W hW h2 hgood s hs hs0 n σ P))

/-- The underlying map of `coeffInflIso` is the level isomorphism. -/
theorem coeffInflIso_hom_apply (n : ℕ)
    (P : ellTorsionTwist (Ecurve ℓ) Qb n (quadChar s hs hs0)) :
    (coeffInflIso ℓ h S hM W hW h2 hgood s hs hs0 n).hom.hom.hom.hom P =
      coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 n P :=
  rfl

/-- **Elementwise**: including the image into `E^{(h)}(ℚ̄)` gives the scaling `(s²x, s³y)` of the
point. -/
theorem ksPtMap_coeffInflIso_hom_apply (n : ℕ)
    (P : ellTorsionTwist (Ecurve ℓ) Qb n (quadChar s hs hs0)) :
    ksPtMap S (ellE ℓ h) ((coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 n P :
        ellTorsion (ellE ℓ h) (KS S) n) : ellPoints (ellE ℓ h) (KS S)) =
      appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
        ((P.pt : ellTorsion (Ecurve ℓ) Qb n) : ellPoints (Ecurve ℓ) Qb) :=
  congrArg Subtype.val (ksTorsMap_coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 n P)

/-- **B1, transitions**: `coeffInflIso` intertwines `concτA` with `resKS^* (towerU)` (PROVED). -/
theorem coeffInflIso_trans (n : ℕ) :
    concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n ≫
        (coeffInflIso ℓ h S hM W hW h2 hgood s hs hs0 n).hom =
      (coeffInflIso ℓ h S hM W hW h2 hgood s hs hs0 (n + 1)).hom ≫
        (pullbackDisc (resKSCont S)).map (towerU S (ellE ℓ h) n) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext P
  exact coeffLevelEquiv_trans ℓ h S hM W hW h2 hgood s hs hs0 n P

/-- **B1 for the six-term tower** `gsTowerS` (whose levels and transitions are `towerA`, `towerU`). -/
theorem coeffInflIso_trans_tower (invv : _) (invR : _) (n : ℕ) :
    concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n ≫
        (coeffInflIso ℓ h S hM W hW h2 hgood s hs hs0 n).hom =
      (coeffInflIso ℓ h S hM W hW h2 hgood s hs hs0 (n + 1)).hom ≫
        (pullbackDisc (resKSCont S)).map ((gsTowerS S (ellE ℓ h) invv invR).u n) :=
  coeffInflIso_trans ℓ h S hM W hW h2 hgood s hs hs0 n

/-- **B1 with the inflation functor of the étale–Galois comparison**:
`concA E_ℓ χ hχ n ≅ inflation (resKS S) (towerA S E^{(h)} n)` in `DiscreteGMod Gal(ℚ̄/ℚ)`. -/
def coeffInflIsoInfl (n : ℕ) :
    @Iso (DiscreteGMod Gal(Qb/ℚ)) _
      (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n)
      ((inflation (K := ℚ) (Ω := Qb) (resKS S) (continuous_resKS S)).obj (towerA S (ellE ℓ h) n)) :=
  ObjectProperty.isoMk _ (Action.mkIso
    (AddEquiv.toAddCommGrpIso (coeffLevelEquiv ℓ h S hM W hW h2 hgood s hs hs0 n))
    (fun σ => by
      ext P
      exact coeffLevelEquiv_smul ℓ h S hM W hW h2 hgood s hs hs0 n σ P))

/-- Transitions for `coeffInflIsoInfl` (PROVED). -/
theorem coeffInflIsoInfl_trans (n : ℕ) :
    @CategoryStruct.comp (DiscreteGMod Gal(Qb/ℚ)) _ _ _ _
        (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n)
        (coeffInflIsoInfl ℓ h S hM W hW h2 hgood s hs hs0 n).hom =
      (coeffInflIsoInfl ℓ h S hM W hW h2 hgood s hs hs0 (n + 1)).hom ≫
        (inflation (K := ℚ) (Ω := Qb) (resKS S) (continuous_resKS S)).map
          (towerU S (ellE ℓ h) n) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext P
  exact coeffLevelEquiv_trans ℓ h S hM W hW h2 hgood s hs hs0 n P

end Main

end ZInQ.Manuscript.RC.Even.ExpStar
