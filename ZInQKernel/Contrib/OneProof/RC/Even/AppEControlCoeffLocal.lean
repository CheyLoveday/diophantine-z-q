import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCoeff
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarLocalCompare

/-! # App E, control step 3 (local part B2a): Kato's coefficients at the decomposition group at `2`

The decomposition group at `2` of the étale–Galois comparison is
`katoLCIota : Gal(Ω₂/ℚ₂) →* Gal(ℚ̄/ℚ)`, restriction along the embedding `j : ℚ̄ → Ω₂` of
`katoLCAlgebraQbar`. Restricting Kato's coefficient `A_n = T/2ⁿ(χ)` (`concA E_ℓ χ hχ n`, `χ = quadChar s`,
`s² = h`) along it gives the module `E^{(h)}[2ⁿ](Ω₂)` of lane (d)'s local system `sysΩ2`
(`torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n`), as discrete `Gal(Ω₂/ℚ₂)`-modules,
compatibly with the transitions. All PROVED:

* `ptBaseChange`, `torsBaseChange`: base change of points along a field embedding `K → L`
  (characteristic zero), equivariant for compatible automorphisms (`ptBaseChange_map`); on
  `2ⁿ`-torsion it is bijective when `K` and `L` are algebraically closed and `E` is elliptic
  (`torsBaseChange_bijective`: injective, and both sides have `4ⁿ` elements);
* `katoLCJ`, the embedding `j`, with `katoLCJ_iota`: `j (ι σ y) = σ (j y)`;
* `katoLCIotaCont`, `ι` as a continuous homomorphism;
* `coeffLocLevel`: `E[2ⁿ](χ) ≃+ E^{(h)}[2ⁿ](Ω₂)`, the scaling `(x, y) ↦ (s²x, s³y)` followed by `j`,
  with `coeffLocLevel_smul` (equivariance along `ι`) and `coeffLocLevel_trans` (`P ↦ 2P`);
* **`coeffLocIso`**: `ι^* (concA E_ℓ χ hχ n) ≅ torsMod (ellE ℓ h) (id) isOpenStab2 n`, with
  **`coeffLocIso_trans`** (`concτA` against `torsU`) and the elementwise form `coeffLocIso_hom_apply`.

The comparison of `coeffLocIso` with the six-term comparison `torsCompare` (through `K_S ⊆ ℚ̄`) involves
the embedding `qbarEmb (Ωp 2)` used by `locMap`/`φvS`/`torsCompare`, which is a different choice from
`j`; that square is not part of this file.
-/

universe u

noncomputable section

open CategoryTheory WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois ZInQ.Manuscript.RC.KatoSupport

namespace ZInQ.Manuscript.RC.Even.ExpStar

/-! ## Base change of points along a field embedding -/

section BaseChange

variable {K L : Type u} [Field K] [CharZero K] [DecidableEq K] [Field L] [CharZero L]
  [DecidableEq L]

/-- **Base change of points** `E(K) → E(L)` along a field embedding `j : K → L`. -/
def ptBaseChange (E : WeierstrassCurve ℚ) (j : K →+* L) : ellPoints E K →+ ellPoints E L :=
  Affine.Point.map (W' := E) j.toRatAlgHom

theorem ptBaseChange_injective (E : WeierstrassCurve ℚ) (j : K →+* L) :
    Function.Injective (ptBaseChange E j) :=
  Affine.Point.map_injective _

/-- **Naturality of base change** (PROVED): if `j ∘ a = b ∘ j` then base change intertwines the
point maps of `a` and `b`. -/
theorem ptBaseChange_map (E : WeierstrassCurve ℚ) (j : K →+* L) (a : K →ₐ[ℚ] K) (b : L →ₐ[ℚ] L)
    (hab : ∀ x, j (a x) = b (j x)) (P : ellPoints E K) :
    ptBaseChange E j (Affine.Point.map (W' := E) a P) =
      Affine.Point.map (W' := E) b (ptBaseChange E j P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · simp only [ptBaseChange, Affine.Point.map_some, RingHom.toRatAlgHom_apply, hab]

theorem ptBaseChange_mem_ellTorsion (E : WeierstrassCurve ℚ) (j : K →+* L) (n : ℕ)
    (P : ellTorsion E K n) : ptBaseChange E j (P : ellPoints E K) ∈ ellTorsion E L n := by
  rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp P.2, map_zero]

/-- **Base change on `2ⁿ`-torsion** `E[2ⁿ](K) → E[2ⁿ](L)`. -/
def torsBaseChange (E : WeierstrassCurve ℚ) (j : K →+* L) (n : ℕ) :
    ellTorsion E K n →+ ellTorsion E L n where
  toFun P := ⟨ptBaseChange E j (P : ellPoints E K), ptBaseChange_mem_ellTorsion E j n P⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ (P : ellPoints E K) (Q : ellPoints E K))

theorem coe_torsBaseChange (E : WeierstrassCurve ℚ) (j : K →+* L) (n : ℕ) (P : ellTorsion E K n) :
    ((torsBaseChange E j n P : ellTorsion E L n) : ellPoints E L) =
      ptBaseChange E j (P : ellPoints E K) :=
  rfl

theorem torsBaseChange_injective (E : WeierstrassCurve ℚ) (j : K →+* L) (n : ℕ) :
    Function.Injective (torsBaseChange E j n) :=
  fun _ _ hPQ => Subtype.ext (ptBaseChange_injective E j (congrArg Subtype.val hPQ))

/-- `#E[2ⁿ](K) = 4ⁿ` for `K` algebraically closed of characteristic zero. -/
theorem natCard_ellTorsion_of_isAlgClosed [IsAlgClosed K] (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) : Nat.card (ellTorsion E K n) = 4 ^ n := by
  obtain ⟨e⟩ := WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed
    (K := K) E (n := 2 ^ n) (Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero))
  rw [← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, ← mul_pow]
  norm_num

/-- **Base change on `2ⁿ`-torsion is bijective** between algebraically closed fields (PROVED). -/
theorem torsBaseChange_bijective [IsAlgClosed K] [IsAlgClosed L] (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (j : K →+* L) (n : ℕ) : Function.Bijective (torsBaseChange E j n) := by
  have : Finite (ellTorsion E L n) := Nat.finite_of_card_ne_zero (by
    rw [natCard_ellTorsion_of_isAlgClosed]
    positivity)
  refine (torsBaseChange_injective E j n).bijective_of_nat_card_le ?_
  rw [natCard_ellTorsion_of_isAlgClosed, natCard_ellTorsion_of_isAlgClosed]

/-- **`E[2ⁿ](K) ≃+ E[2ⁿ](L)`** by base change, for `K`, `L` algebraically closed. -/
def torsBaseChangeEquiv [IsAlgClosed K] [IsAlgClosed L] (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (j : K →+* L) (n : ℕ) : ellTorsion E K n ≃+ ellTorsion E L n :=
  AddEquiv.ofBijective (torsBaseChange E j n) (torsBaseChange_bijective E j n)

end BaseChange

/-! ## The decomposition group at `2` -/

section Local

attribute [local instance] katoLCAlgebraQbar

/-- The decidable equality on `Ω₂` of the six-term local modules (`omegaDecEq`). -/
abbrev omega2DecEq : DecidableEq (Ωp 2) := omegaDecEq (Ωp 2)

attribute [local instance high] omega2DecEq

/-- **The embedding `j : ℚ̄ → Ω₂`** underlying `katoLCIota`. -/
abbrev katoLCJ : Qb →+* Ωp 2 := algebraMap katoGTOmega katoLCOmega2

/-- `j (ι σ y) = σ (j y)`. -/
theorem katoLCJ_iota (σ : Gp 2) (y : Qb) : katoLCJ (katoLCIota σ y) = σ (katoLCJ y) :=
  katoLCIota_apply σ y

/-- **The decomposition group at `2` as a continuous homomorphism** `Gal(Ω₂/ℚ₂) →ₜ* Gal(ℚ̄/ℚ)`. -/
def katoLCIotaCont : Gp 2 →ₜ* Gal(Qb/ℚ) := ⟨katoLCIota, katoLCIota_continuous⟩

theorem katoLCIotaCont_apply (σ : Gp 2) : katoLCIotaCont σ = katoLCIota σ := rfl

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb))
  (hs0 : s ≠ 0)

omit [(ellE ℓ h).IsElliptic] in
/-- Base change along `j` is equivariant along `ι` (PROVED). -/
theorem torsBaseChange_iota (n : ℕ) (σ : Gp 2) (Q : ellTorsion (ellE ℓ h) Qb n) :
    torsBaseChange (ellE ℓ h) katoLCJ n (katoLCIota σ • Q) =
      galTors (ellE ℓ h) n σ (torsBaseChange (ellE ℓ h) katoLCJ n Q) := by
  apply Subtype.ext
  change ptBaseChange (ellE ℓ h) katoLCJ
      (Affine.Point.map (W' := ellE ℓ h) (katoLCIota σ : Gal(Qb/ℚ)).toAlgHom
        (Q : ellPoints (ellE ℓ h) Qb)) =
    Affine.Point.map (W' := ellE ℓ h) σ.toRingEquiv.toRingHom.toRatAlgHom
      (ptBaseChange (ellE ℓ h) katoLCJ (Q : ellPoints (ellE ℓ h) Qb))
  exact ptBaseChange_map _ _ _ _ (fun x => katoLCJ_iota σ x) _

/-- **The local level isomorphism** `E[2ⁿ](χ) ≃+ E^{(h)}[2ⁿ](Ω₂)`: the scaling, then `j`. -/
def coeffLocLevel (n : ℕ) :
    ellTorsionTwist (Ecurve ℓ) Qb n (quadChar s hs hs0) ≃+ ellTorsion (ellE ℓ h) (Ωp 2) n :=
  (qtwistTwistEquiv (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0 n).trans
    (torsBaseChangeEquiv (ellE ℓ h) katoLCJ n)

/-- **Elementwise**: the local level isomorphism is `j` applied to the scaling `(s²x, s³y)`. -/
theorem coe_coeffLocLevel (n : ℕ) (P : ellTorsionTwist (Ecurve ℓ) Qb n (quadChar s hs hs0)) :
    ((coeffLocLevel ℓ h s hs hs0 n P : ellTorsion (ellE ℓ h) (Ωp 2) n) :
        ellPoints (ellE ℓ h) (Ωp 2)) =
      ptBaseChange (ellE ℓ h) katoLCJ (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ)
        (ecurve_a₃ ℓ) s hs hs0) ((P.pt : ellTorsion (Ecurve ℓ) Qb n) : ellPoints (Ecurve ℓ) Qb)) :=
  rfl

/-- **The local level isomorphism is equivariant along `ι`** (PROVED). -/
theorem coeffLocLevel_smul (n : ℕ) (σ : Gp 2)
    (P : ellTorsionTwist (Ecurve ℓ) Qb n (quadChar s hs hs0)) :
    coeffLocLevel ℓ h s hs hs0 n (katoLCIota σ • P) =
      galTors (ellE ℓ h) n σ (coeffLocLevel ℓ h s hs hs0 n P) := by
  change torsBaseChange (ellE ℓ h) katoLCJ n
      (qtwistTwistEquiv (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0 n (katoLCIota σ • P)) =
    galTors (ellE ℓ h) n σ (torsBaseChange (ellE ℓ h) katoLCJ n
      (qtwistTwistEquiv (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0 n P))
  rw [qtwistTwistEquiv_smul, torsBaseChange_iota]

/-- **The local level isomorphism is compatible with `P ↦ 2P`** (PROVED). -/
theorem coeffLocLevel_trans (n : ℕ)
    (P : ellTorsionTwist (Ecurve ℓ) Qb (n + 1) (quadChar s hs hs0)) :
    coeffLocLevel ℓ h s hs hs0 n (ellTorsionTwistTransition n (quadChar s hs hs0) P) =
      torsUHom (ellE ℓ h) n (coeffLocLevel ℓ h s hs hs0 (n + 1) P) := by
  apply Subtype.ext
  rw [coe_coeffLocLevel]
  change ptBaseChange (ellE ℓ h) katoLCJ (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ)
      (ecurve_a₃ ℓ) s hs hs0)
      ((2 : ℤ) • ((P.pt : ellTorsion (Ecurve ℓ) Qb (n + 1)) : ellPoints (Ecurve ℓ) Qb))) =
    (2 : ℤ) • ((coeffLocLevel ℓ h s hs hs0 (n + 1) P : ellTorsion (ellE ℓ h) (Ωp 2) (n + 1)) :
      ellPoints (ellE ℓ h) (Ωp 2))
  rw [coe_coeffLocLevel, map_zsmul, map_zsmul]

/-- **B2a. Kato's coefficient at the decomposition group at `2`** (PROVED): an isomorphism of
discrete `Gal(Ω₂/ℚ₂)`-modules `ι^* (concA E_ℓ χ hχ n) ≅ E^{(h)}[2ⁿ](Ω₂)`, `χ = quadChar s`. -/
def coeffLocIso (n : ℕ) :
    (pullbackDisc katoLCIotaCont).obj
        (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n) ≅
      torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n :=
  ObjectProperty.isoMk _ (Action.mkIso
    (AddEquiv.toAddCommGrpIso (coeffLocLevel ℓ h s hs hs0 n))
    (fun σ => by
      ext P
      exact coeffLocLevel_smul ℓ h s hs hs0 n σ P))

/-- The underlying map of `coeffLocIso` is the local level isomorphism. -/
theorem coeffLocIso_hom_apply (n : ℕ)
    (P : ellTorsionTwist (Ecurve ℓ) Qb n (quadChar s hs hs0)) :
    (coeffLocIso ℓ h s hs hs0 n).hom.hom.hom.hom P = coeffLocLevel ℓ h s hs hs0 n P :=
  rfl

/-- **B2a, transitions**: `coeffLocIso` intertwines `ι^* concτA` with `torsU` (PROVED). -/
theorem coeffLocIso_trans (n : ℕ) :
    (pullbackDisc katoLCIotaCont).map
        (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n) ≫
        (coeffLocIso ℓ h s hs hs0 n).hom =
      (coeffLocIso ℓ h s hs hs0 (n + 1)).hom ≫
        torsU (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext P
  exact coeffLocLevel_trans ℓ h s hs hs0 n P

end Local

end ZInQ.Manuscript.RC.Even.ExpStar
