import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9TwistWrap
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowSigma
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescEll
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9FamChar
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlSixBridge
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescCoeff

/-!
# ELLIOT E9, H4's input: the Galois-side σ₀ coefficient map `e9SigmaCoeffCq` and its generator identity

At `E_ℓ`'s tower `D = ellTowerData` over `S = k16S (ellFamilyM ℓ fam)` and a root `s` of `h_x`:

* **`e9SigmaCoeffCq … x s hs hs0 k : towMDisc D k ⟶ towerCq S E^{(h_x)} (k+1)`** (a definition): the `σ_x`-specialization
  `towSigmaCoeff D x k : towM D k → T_k(χ_x)` followed by the coefficient identification
  `towTwTwistEquiv … s k : T_k(χ_x) ≃ E^{(h_x)}[2^{k+1}](K_S)` (the twist at `s`); `e9SigmaCoeffCq_apply` (rfl) and the
  `G_S`-equivariance `e9SigmaCoeffAdd_smul`;
* **`e9SigmaCoeffCq_hgen`** (PROVED): H4's generator identity `hgen` for `g = e9SigmaCoeffCq … s … k`, at lane (e)'s
  `F = e9EllFamLink`, with `ε = famEpsX fam x`, for every root `s`, every character `χ` in `katoRTLevelEquiv` and every
  integral model of `E^{(h_x)}`:
  `g (φT_k t ⊗ [π_{k+1} g'] · red y) = coeffLevelEquiv … s … (k+1) (katoRTLevelEquiv … (k+1) (mk (ε(y) • t)))`.

The proof: `σ_x` kills the cyclotomic coordinate and sends `red y` to `ε(y)` (`towSigma_e9FamRed`); `ε(y)` acts through
its reduction mod `2^{k+1}`; and at `t`, both sides are the scaling `(x, y) ↦ (s²x, s³y)` of the level-`(k+1)` projection
of `t`, read in `E^{(h_x)}(K_S)` (`twistTors_ellTatePhi`, through the injective inclusion into `E^{(h_x)}(ℚ̄)` and
`ksPtMap_qtwistScale`).
-/

noncomputable section

open CategoryTheory ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.EtaleGaloisComparison
open scoped TensorProduct Pointwise

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance 2000] ksDecEq

attribute [local instance] TowTw.instAddCommGroup TowTw.instTopologicalSpace TowTw.instDistribMulAction
  instAddCommGroupDiscModCarrier instTopologicalSpaceDiscModCarrier instDiscreteTopologyDiscModCarrier
  instDistribMulActionDiscModCarrier ellT.instAddCommGroup ellT.instDistribMulAction TowTw.instDiscreteTopology
  TwTensor.instAddCommGroup TwTensor.instModule TwTensor.instModuleRight
  PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instDistribMulAction
  PosTowerData.instSMulCommClass TwTensor.instDistribMulAction TwTensor.instSMulCommClass

section Scale

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) {h : ℚ}

/-- **The inclusion `E(K_S) → E(ℚ̄)` intertwines the scalings** (PROVED): at a root `c ∈ K_S` of `h` and its image
`s ∈ ℚ̄`. -/
theorem ksPtMap_qtwistScale (c : KS S) (hc : c ^ 2 = (h : KS S)) (hc0 : c ≠ 0) (s : Qbar)
    (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) (hcs : (KS S).val c = s) (P : ellPoints E (KS S)) :
    ksPtMap S (qtwist E h) (appEBdScale (qtwistScaleData E ha₁ ha₃ c hc hc0) P) =
      appEBdScale (qtwistScaleData E ha₁ ha₃ s hs hs0) (ksPtMap S E P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · change WeierstrassCurve.Affine.Point.map (W' := qtwist E h) (KS S).val
        (WeierstrassCurve.Affine.Point.some _ _ _) =
      appEBdScale _ (WeierstrassCurve.Affine.Point.map (W' := E) (KS S).val
        (WeierstrassCurve.Affine.Point.some x y hxy))
    rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
    change WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
    refine appEBd_some_congr ?_ ?_ _ _
    · rw [map_mul, map_pow, hcs]
    · rw [map_mul, map_pow, hcs]

end Scale

section Sigma

variable {nb : ℕ}

/-- **`σ_x` on the reduced family coefficients is `ε_x` mod `2^{k+1}`** (PROVED). -/
theorem towSigma_e9FamRed (x : Fin nb → ZMod 2) (k : ℕ) :
    (towSigma x k).comp (e9FamRed nb k) =
      (PadicInt.toZModPow (k + 1)).comp (famEps (sgnChar x)).toRingHom := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    have h1 : e9FamRed nb k (AddMonoidAlgebra.single 0 c) =
        algebraMap (ZMod (2 ^ (k + 1))) (towR nb k) (PadicInt.toZModPow (k + 1) c) := by
      rw [e9FamRed, AddMonoidAlgebra.mapRingHom_single]
      rfl
    rw [RingHom.comp_apply, h1, towSigma_algebraMap, RingHom.comp_apply]
    congr 1
    simp [famEps, AddMonoidAlgebra.lift_single]
  · intro g
    have h1 : e9FamRed nb k (AddMonoidAlgebra.single g 1) =
        AddMonoidAlgebra.of (IwasawaLimit.cycLevel (k + 1)) (Fin nb → ZMod 2) (Multiplicative.ofAdd g) := by
      rw [e9FamRed, AddMonoidAlgebra.mapRingHom_single, map_one]
      rfl
    rw [RingHom.comp_apply, h1, towSigma, RingHom.comp_apply, charTow_of, map_intCast, RingHom.comp_apply]
    simp [famEps, AddMonoidAlgebra.lift_single]

/-- **`σ_x` on R1's image** (PROVED): the cyclotomic coordinate goes to `1`. -/
theorem towSigma_coeff (x : Fin nb → ZMod 2) (k : ℕ) (δ : IwasawaLimit.CycGroup (k + 1)) (y : famGR nb) :
    towSigma x k (algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
        (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1)) δ) * e9FamRed nb k y) =
      PadicInt.toZModPow (k + 1) (famEps (sgnChar x) y) := by
  rw [map_mul]
  have h1 : towSigma x k (algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k)
      (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1)) δ)) = 1 := by
    rw [towSigma, RingHom.comp_apply, charTow_algebraMap]
    simp [cycAugTow, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.of_apply, MonoidAlgebra.liftNC_single]
  rw [h1, one_mul]
  exact congrArg (fun φ : famGR nb →+* ZMod (2 ^ (k + 1)) => φ y) (towSigma_e9FamRed x k)

/-- A scalar of `ℤ₂` acts on a `2ⁿ`-level quotient through its reduction mod `2ⁿ` (PROVED). -/
theorem quotMk_smul_toZModPow {T : Type} [AddCommGroup T] [Module ℤ_[2] T] (n : ℕ) (c : ℤ_[2]) (t : T) :
    (Submodule.Quotient.mk (c • t) : T ⧸ ((2 : ℤ_[2]) ^ n • (⊤ : Submodule ℤ_[2] T))) =
      Submodule.Quotient.mk ((PadicInt.toZModPow n c).val • t) := by
  rw [Submodule.Quotient.eq]
  have hker : c - ((PadicInt.toZModPow n c).val : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  obtain ⟨d, hd⟩ := hker
  have : c • t - (PadicInt.toZModPow n c).val • t = ((2 : ℤ_[2]) ^ n) • (d • t) := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[2], ← sub_smul, smul_smul, hd, Nat.cast_ofNat]
  rw [this]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

end Sigma

section Coeff

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0) [(Ecurve ℓ).IsElliptic]
  (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
  (x : Fin fam.b → ZMod 2) (s : Qbar) (hs : s ^ 2 = (((fam.h x : ℤ) : ℚ) : Qbar)) (hs0 : s ≠ 0)

/-- **The σ₀ coefficient map, additively** (a definition): `towTwTwistEquiv … s k ∘ towSigmaCoeff D x k`. -/
def e9SigmaCoeffAdd (k : ℕ) :
    towM (ellTowerData ℓ fam hℓ hM W hW hgood) k →+
      DiscModCarrier (GS (k16S (ellFamilyM ℓ fam))) (towerA (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1)) :=
  (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k).toLinearMap.toAddMonoidHom.comp
    (towSigmaCoeff (ellTowerData ℓ fam hℓ hM W hW hgood) x k)

/-- **The σ₀ coefficient map is `G_S`-equivariant** (PROVED: `towSigmaCoeff_gsmul`, `towTwTwistEquiv_smul`). -/
theorem e9SigmaCoeffAdd_smul (k : ℕ) (σ : GS (k16S (ellFamilyM ℓ fam)))
    (m : towM (ellTowerData ℓ fam hℓ hM W hW hgood) k) :
    e9SigmaCoeffAdd ℓ fam hℓ hM W hW hgood x s hs hs0 k (σ • m) =
      σ • e9SigmaCoeffAdd ℓ fam hℓ hM W hW hgood x s hs hs0 k m := by
  change towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k
      (towSigmaCoeff (ellTowerData ℓ fam hℓ hM W hW hgood) x k (σ • m)) =
    σ • towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k
      (towSigmaCoeff (ellTowerData ℓ fam hℓ hM W hW hgood) x k m)
  rw [towSigmaCoeff_gsmul]
  exact towTwTwistEquiv_smul ℓ fam hℓ hM W hW hgood x s hs hs0 k σ _

/-- **The Galois-side σ₀ coefficient map** (a definition): `e9SigmaCoeffAdd` as a morphism of discrete
`G_S`-modules `towMDisc D k ⟶ towerCq S E^{(h_x)} (k+1)`. -/
def e9SigmaCoeffCq (k : ℕ) :
    towMDisc (ellTowerData ℓ fam hℓ hM W hW hgood) k ⟶
      towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1) :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (e9SigmaCoeffAdd ℓ fam hℓ hM W hW hgood x s hs hs0 k)
      comm := fun g => by
        ext m
        exact e9SigmaCoeffAdd_smul ℓ fam hℓ hM W hW hgood x s hs hs0 k g m }

/-- **`e9SigmaCoeffCq` is lane (b)'s posC-side composite** (PROVED, by definition). -/
theorem e9SigmaCoeffCq_apply (k : ℕ) (m : towM (ellTowerData ℓ fam hℓ hM W hW hgood) k) :
    (e9SigmaCoeffCq ℓ fam hℓ hM W hW hgood x s hs hs0 k).hom.hom.hom m =
      towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k
        (towSigmaCoeff (ellTowerData ℓ fam hℓ hM W hW hgood) x k m) :=
  rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- **The inclusion into `E^{(h_x)}(ℚ̄)` of the twist at `s` is the scaling at `s`** (PROVED). -/
theorem ksTorsMap_twistTorsEquiv (n : ℕ) (P : ellTorsion (Ecurve ℓ) (KS (k16S (ellFamilyM ℓ fam))) n) :
    ((ksTorsMap (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n
        (twistTorsEquiv fam (ker_resKS_le_familyChar_k16S fam hℓ) x s hs hs0 ℓ n P) :
          ellTorsion (ellE ℓ (fam.h x)) Qbar n) : ellPoints (ellE ℓ (fam.h x)) Qbar) =
      appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
        ((ksTorsMap (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n P : ellTorsion (Ecurve ℓ) Qbar n) :
          ellPoints (Ecurve ℓ) Qbar) := by
  change ksPtMap _ _ (twistTorsEquiv fam (ker_resKS_le_familyChar_k16S fam hℓ) x s hs hs0 ℓ n P).1 = _
  rw [twistTorsEquiv, coe_qtwistTorsEquiv, ksPtMap_qtwistScale (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ)
    ZInQ.Manuscript.PoleRC.curve_a₁ ZInQ.Manuscript.PoleRC.curve_a₃
    (sqrtKS fam (ker_resKS_le_familyChar_k16S fam hℓ) x s hs) (sqrtKS_sq fam (ker_resKS_le_familyChar_k16S fam hℓ) x s hs)
    (sqrtKS_ne_zero fam (ker_resKS_le_familyChar_k16S fam hℓ) x s hs hs0) s hs hs0 rfl]
  rfl

/-- **The twist of the level-`(k+1)` projection is the six-term level isomorphism of Kato's class** (PROVED): at `t`,
`twistTorsEquiv … s (k+1) (φT_k t) = coeffLevelEquiv … s … (k+1) (katoRTLevelEquiv … (k+1) (mk t))`, for any
character `χ` and any integral model of `E^{(h_x)}`. -/
theorem twistTors_ellTatePhi [(ellE ℓ (fam.h x)).IsElliptic]
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S (ellFamilyM ℓ fam))) (W' : WeierstrassCurve ℤ)
    (hW' : W'.map (Int.castRingHom ℚ) = ellE ℓ (fam.h x)) (h2 : 2 ∈ k16S (ellFamilyM ℓ fam))
    (hgood' : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (k : ℕ) (t : ellTate (Ecurve ℓ) Qbar) :
    twistTorsEquiv fam (ker_resKS_le_familyChar_k16S fam hℓ) x s hs hs0 ℓ (k + 1)
        ((e9EllFamLink ℓ fam hℓ hM W hW hgood).φT k t) =
      coeffLevelEquiv ℓ (fam.h x) (k16S (ellFamilyM ℓ fam)) hM' W' hW' h2 hgood' s hs hs0 (k + 1)
        (katoRTLevelEquiv (Ecurve ℓ) χ hχ (k + 1) (Submodule.Quotient.mk t)) := by
  apply ksTorsMap_injective _ _ (k + 1)
  refine Eq.trans ?_ (ksTorsMap_coeffLevelEquiv ℓ (fam.h x) (k16S (ellFamilyM ℓ fam)) hM' W' hW' h2 hgood' s hs
    hs0 (k + 1) _).symm
  apply Subtype.ext
  refine Eq.trans ?_ (coe_qtwistTwistEquiv (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0 (k + 1) _).symm
  refine (ksTorsMap_twistTorsEquiv ℓ fam hℓ x s hs hs0 (k + 1)
    (P := (e9EllFamLink ℓ fam hℓ hM W hW hgood).φT k t)).trans ?_
  congr 1
  exact congrArg Subtype.val
    ((ksTorsEquiv _ (Ecurve ℓ) hM W hW
      (haveI : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩; two_mem_k16S _) hgood (k + 1)).apply_symm_apply _)

/-- **H4's generator identity for `e9SigmaCoeffCq`** (PROVED), at lane (e)'s `F = e9EllFamLink`, with
`ε = famEpsX fam x`, for any root `s`, any character `χ` in `katoRTLevelEquiv` and any integral model of
`E^{(h_x)}`. -/
theorem e9SigmaCoeffCq_hgen [(ellE ℓ (fam.h x)).IsElliptic]
    (hM' : MilneEC2Prop81C (ellE ℓ (fam.h x)) (k16S (ellFamilyM ℓ fam))) (W' : WeierstrassCurve ℤ)
    (hW' : W'.map (Int.castRingHom ℚ) = ellE ℓ (fam.h x)) (h2 : 2 ∈ k16S (ellFamilyM ℓ fam))
    (hgood' : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (ellE ℓ (fam.h x)).Δ = 0)
    (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (k : ℕ)
    (g' : katoTowG (k + 1)) (t : ellTate (Ecurve ℓ) katoGTOmega) (y : famGR fam.b) :
    (e9SigmaCoeffCq ℓ fam hℓ hM W hW hgood x s hs hs0 k).hom.hom.hom
        (TwTensor.tmul (ZMod (2 ^ (k + 1))) ((ellTowerData ℓ fam hℓ hM W hW hgood).wt k)
          ((e9EllFamLink ℓ fam hℓ hM W hW hgood).φT k t)
          (algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR fam.b k)
            (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (IwasawaLimit.CycGroup (k + 1)) (deltaCPi (k + 1) g')) *
            e9FamRed fam.b k y)) =
      coeffLevelEquiv ℓ (fam.h x) (k16S (ellFamilyM ℓ fam)) hM' W' hW' h2 hgood' s hs hs0 (k + 1)
        (katoRTLevelEquiv (Ecurve ℓ) χ hχ (k + 1) (Submodule.Quotient.mk (famEps (famEpsX fam x) y • t))) := by
  rw [e9SigmaCoeffCq_apply, towSigmaCoeff_tmul, towSigma_coeff]
  set n := (PadicInt.toZModPow (k + 1) (famEps (sgnChar x) y)).val with hn
  have hsm : (PadicInt.toZModPow (k + 1) (famEps (sgnChar x) y)) •
      (e9EllFamLink ℓ fam hℓ hM W hW hgood).φT k t = n • (e9EllFamLink ℓ fam hℓ hM W hW hgood).φT k t := by
    rw [hn, ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (k + 1))), ZMod.natCast_zmod_val]
  have hq : (Submodule.Quotient.mk (famEps (famEpsX fam x) y • t) :
      ellTate (Ecurve ℓ) Qb ⧸ ((2 : ℤ_[2]) ^ (k + 1) • (⊤ : Submodule ℤ_[2] (ellTate (Ecurve ℓ) Qb)))) =
      n • Submodule.Quotient.mk t := by
    rw [quotMk_smul_toZModPow, ← Submodule.Quotient.mk_smul]
    rfl
  rw [hq]
  refine Eq.trans ?_ (congrArg (coeffLevelEquiv ℓ (fam.h x) (k16S (ellFamilyM ℓ fam)) hM' W' hW' h2 hgood' s hs hs0
    (k + 1)) (map_nsmul (katoRTLevelEquiv (Ecurve ℓ) χ hχ (k + 1)) n (Submodule.Quotient.mk t))).symm
  refine Eq.trans ?_ (map_nsmul (coeffLevelEquiv ℓ (fam.h x) (k16S (ellFamilyM ℓ fam)) hM' W' hW' h2 hgood' s hs hs0
    (k + 1)) n _).symm
  refine (congrArg (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k) hsm).trans ?_
  refine (map_nsmul (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k) n _).trans ?_
  exact congrArg (n • ·) (twistTors_ellTatePhi ℓ fam hℓ hM W hW hgood x s hs hs0 hM' W' hW' h2 hgood' χ hχ k t)

end Coeff

end ZInQ.Manuscript.RC.Even.AppE
