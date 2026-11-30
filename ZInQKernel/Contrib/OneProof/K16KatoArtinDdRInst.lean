import ZInQKernel.Contrib.OneProof.K16KatoSpAct
import ZInQKernel.Contrib.OneProof.K16KatoShapiro
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalEmbedding
import ZInQKernel.Contrib.PAdicHodge.Basic
import ZInQKernel.Contrib.PAdicHodge.ArtinDdR

/-!
# The Artin factor of Kato's induced representation at P1's model (`S6`, instance)

The generic descent `ZInQ.Contrib.PAdicHodge.ArtinDdR.artinEquiv`, instantiated once at P1's model:
`E = ℚ_[2]`, `Ω = PadicAlgCl 2`, `G = GK 2 ⊥ = G_{ℚ₂}` (acting through `(GK 2 ⊥).subtype`), and, uniformly in
`m : ℕ` at Kato's level `n = Nat.toPNat' m` (level `0` read as level `1`):

* `F = CyclotomicField m ℚ`, an `n`-th cyclotomic extension (`katoArtin_isCyc`), with its level-`n` root
  `katoArtinZeta m` and `katoArtinSig m : (ℤ/n)ˣ ≃* Gal(F/ℚ)` (`ζ ↦ ζ^g`, `katoArtinSig_zeta`);
* `ε = katoLEEmb ∘ e_m` (`katoArtinEps`), where `e_m : F → ℚ̄` sends the root to `katoZetaRoot n` (`katoArtinEmb`);
* `κ = katoCycD n ∘ katoLCIota` restricted to `G_{ℚ₂}` (`katoArtinKappa`), so that `σ (ε z) = ε (σ_{κ σ} z)`
  (`katoArtin_hκ`, from `katoCycD_spec` and `katoLCIota_apply`);
* `Ω^{G} = ℚ₂` by Galois theory (`katoArtin_hfix`).

Results (PROVED):

* **`katoArtinPhi m : (PadicAlgCl 2 ⊗ ℚ₂[(ℤ/n)ˣ])^{G_{ℚ₂}} ≃ₗ[ℚ₂] ℚ₂ ⊗_ℚ CyclotomicField m ℚ`**, for every `m`;
* **`katoArtinPhi_mulG`**: for `m ≠ 0` and `g : (ℤ/m)ˣ`,
  `Φ_m ∘ (id ⊗ [katoUnitsCast m g]) = (id ⊗ katoCycSigma m g) ∘ Φ_m` (no inverse; the shape of
  `KatoExpStarEquivariant`: `katoLocAct … (Nat.toPNat' m) (katoUnitsCast m g)` against `katoCycAct … m g`);
* `katoArtinPhi_symm_apply`: the explicit inverse `y ↦ Σ_a ε((id ⊗ σ_a⁻¹) y) ⊗ [a]`.

Local instances: `katoArtin_isCyc`, `katoArtin_isCycM` (Prop-valued), in this file only.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.PAdicHodge.ArtinDdR TensorProduct

section ArtinInst

/-- `CyclotomicField m ℚ` is a cyclotomic extension of Kato's level `Nat.toPNat' m` (level `0` read as `1`). -/
theorem katoArtin_isCyc (m : ℕ) :
    IsCyclotomicExtension {((Nat.toPNat' m : ℕ+) : ℕ)} ℚ (CyclotomicField m ℚ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : ((Nat.toPNat' 0 : ℕ+) : ℕ) = 1 := by simp
    rw [h1]
    exact isCyclotomicExtension_one_zero
  · have h1 : ((Nat.toPNat' m : ℕ+) : ℕ) = m := by simp [Nat.toPNat'_coe, hm]
    rw [h1]
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast hm.ne'⟩
    exact CyclotomicField.isCyclotomicExtension m ℚ

theorem katoArtin_neZeroQ (m : ℕ) [NeZero m] : NeZero ((m : ℕ) : ℚ) :=
  ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩

theorem katoArtin_isCycM (m : ℕ) [NeZero m] : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := by
  have := katoArtin_neZeroQ m
  exact CyclotomicField.isCyclotomicExtension m ℚ

attribute [local instance] katoArtin_isCyc katoArtin_isCycM

variable (m : ℕ)

/-- The level-`Nat.toPNat' m` primitive root of `CyclotomicField m ℚ`. -/
abbrev katoArtinZeta : CyclotomicField m ℚ :=
  IsCyclotomicExtension.zeta ((Nat.toPNat' m : ℕ+) : ℕ) ℚ (CyclotomicField m ℚ)

theorem katoArtinZeta_spec : IsPrimitiveRoot (katoArtinZeta m) ((Nat.toPNat' m : ℕ+) : ℕ) :=
  IsCyclotomicExtension.zeta_spec _ _ _

/-- `σ_g` at Kato's level: `(ℤ/n)ˣ →* Gal(ℚ(ζ)/ℚ)`, `ζ ↦ ζ^g`. -/
def katoArtinSig : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ →* (CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ) :=
  (IsCyclotomicExtension.autEquivPow (CyclotomicField m ℚ)
    (Polynomial.cyclotomic.irreducible_rat (PNat.pos (Nat.toPNat' m)))).symm.toMonoidHom

theorem katoArtinSig_zeta (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    katoArtinSig m g (katoArtinZeta m) = katoArtinZeta m ^ ((g : ZMod ((Nat.toPNat' m : ℕ+) : ℕ))).val := by
  change ((IsCyclotomicExtension.autEquivPow (CyclotomicField m ℚ) _).symm g) _ = _
  rw [IsCyclotomicExtension.autEquivPow_symm_apply]
  exact PowerBasis.equivOfMinpoly_gen _ _ _

/-- A primitive `n`-th root is a root of the `n`-th cyclotomic polynomial over `ℚ`. -/
theorem katoArtin_aeval_cyclotomic {L : Type*} [Field L] [Algebra ℚ L] {n : ℕ} (hn : 0 < n) {μ : L}
    (h : IsPrimitiveRoot μ n) : Polynomial.aeval μ (Polynomial.cyclotomic n ℚ) = 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
  exact h.isRoot_cyclotomic hn

theorem katoArtin_minpoly :
    minpoly ℚ (katoArtinZeta m) = Polynomial.cyclotomic ((Nat.toPNat' m : ℕ+) : ℕ) ℚ :=
  (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat (PNat.pos (Nat.toPNat' m)))
    (katoArtin_aeval_cyclotomic (PNat.pos _) (katoArtinZeta_spec m))
    (Polynomial.cyclotomic.monic _ ℚ)).symm

/-- `e_m : CyclotomicField m ℚ →ₐ[ℚ] ℚ̄`, the root `↦ katoZetaRoot n`. -/
def katoArtinEmb : CyclotomicField m ℚ →ₐ[ℚ] katoGTOmega :=
  ((katoArtinZeta_spec m).powerBasis ℚ).lift (katoZetaRoot ((Nat.toPNat' m : ℕ+) : ℕ)) (by
    rw [IsPrimitiveRoot.powerBasis_gen, katoArtin_minpoly]
    exact katoArtin_aeval_cyclotomic (PNat.pos _) (katoZetaRoot_spec _))

theorem katoArtinEmb_zeta : katoArtinEmb m (katoArtinZeta m) = katoZetaRoot ((Nat.toPNat' m : ℕ+) : ℕ) := by
  have h := PowerBasis.lift_gen ((katoArtinZeta_spec m).powerBasis ℚ) (katoZetaRoot ((Nat.toPNat' m : ℕ+) : ℕ))
    (by rw [IsPrimitiveRoot.powerBasis_gen, katoArtin_minpoly]
        exact katoArtin_aeval_cyclotomic (PNat.pos _) (katoZetaRoot_spec _))
  exact (congrArg (katoArtinEmb m) (IsPrimitiveRoot.powerBasis_gen ℚ (katoArtinZeta_spec m))).symm.trans h

/-- `ε = katoLEEmb ∘ e_m : CyclotomicField m ℚ → PadicAlgCl 2`. -/
def katoArtinEps : CyclotomicField m ℚ →ₐ[ℚ] PadicAlgCl 2 :=
  katoLEEmb.comp (katoArtinEmb m)

/-- `κ = katoCycD n ∘ katoLCIota` on `G_{ℚ₂} = GK 2 ⊥`. -/
def katoArtinKappa :
    GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)) →* (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ :=
  (katoCycD ((Nat.toPNat' m : ℕ+) : ℕ)).comp
    (katoLCIota.comp (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype)

/-- `katoLCIota` as the restriction along `katoLEEmb`. -/
theorem katoLEEmb_katoLCIota (τ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (y : katoGTOmega) :
    katoLEEmb (katoLCIota τ y) = τ (katoLEEmb y) :=
  katoLCIota_apply τ y

theorem katoArtinEps_zeta :
    katoArtinEps m (katoArtinZeta m) = katoLEEmb (katoZetaRoot ((Nat.toPNat' m : ℕ+) : ℕ)) := by
  rw [katoArtinEps, AlgHom.comp_apply, katoArtinEmb_zeta]

/-- `σ` on the image of the root: `σ (j ζ) = (j ζ)^{κ σ}`. -/
theorem katoArtin_act_root (σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))) :
    (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype σ
        (katoLEEmb (katoZetaRoot ((Nat.toPNat' m : ℕ+) : ℕ))) =
      katoLEEmb (katoZetaRoot ((Nat.toPNat' m : ℕ+) : ℕ)) ^
        ((katoArtinKappa m σ : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) : ZMod ((Nat.toPNat' m : ℕ+) : ℕ)).val := by
  have h1 := katoLEEmb_katoLCIota ((GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype σ)
    (katoZetaRoot ((Nat.toPNat' m : ℕ+) : ℕ))
  have h2 := katoCycD_spec ((Nat.toPNat' m : ℕ+) : ℕ)
    (katoLCIota ((GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype σ))
    (katoZetaRoot_spec ((Nat.toPNat' m : ℕ+) : ℕ)).pow_eq_one
  rw [← h1, h2, map_pow]
  rfl

/-- **`hκ`**: `σ (ε z) = ε (σ_{κ σ} z)` (PROVED). -/
theorem katoArtin_hκ (σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))) (z : CyclotomicField m ℚ) :
    (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype σ (katoArtinEps m z) =
      katoArtinEps m (katoArtinSig m (katoArtinKappa m σ) z) := by
  have key : (((GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype σ : PadicAlgCl 2 →ₐ[ℚ_[2]] PadicAlgCl 2).restrictScalars ℚ).comp
      (katoArtinEps m) = (katoArtinEps m).comp (katoArtinSig m (katoArtinKappa m σ) : CyclotomicField m ℚ →ₐ[ℚ] CyclotomicField m ℚ) := by
    apply ((katoArtinZeta_spec m).powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype σ (katoArtinEps m (katoArtinZeta m)) =
      katoArtinEps m (katoArtinSig m (katoArtinKappa m σ) (katoArtinZeta m))
    rw [katoArtinSig_zeta, map_pow, katoArtinEps_zeta, katoArtin_act_root]
  exact DFunLike.congr_fun key z

/-- **`hfix`**: `(PadicAlgCl 2)^{G_{ℚ₂}} = ℚ₂` (PROVED, Galois theory). -/
theorem katoArtin_hfix (c : PadicAlgCl 2)
    (hc : ∀ σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)),
      (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype σ c = c) :
    ∃ e, algebraMap ℚ_[2] (PadicAlgCl 2) e = c :=
  fixed_of_isGalois _ (fun σ => ⟨⟨σ, by simp⟩, rfl⟩) c hc

/-- **`Φ_m`**: `(PadicAlgCl 2 ⊗ ℚ₂[(ℤ/n)ˣ])^{G_{ℚ₂}} ≃ ℚ₂ ⊗_ℚ CyclotomicField m ℚ`, `n = Nat.toPNat' m` (PROVED). -/
def katoArtinPhi :
    artinInv (E := ℚ_[2]) (Ω := PadicAlgCl 2)
        (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype (katoArtinKappa m) ≃ₗ[ℚ_[2]]
      ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ :=
  (artinEquiv (E := ℚ_[2]) (katoArtinZeta_spec m) (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype
    (katoArtinEps m) (katoArtinKappa m) (katoArtinSig m) (katoArtin_hκ m) (katoArtinSig_zeta m)
    katoArtin_hfix).symm

/-- The inverse of `Φ_m` is `y ↦ Σ_a ε((id ⊗ σ_a⁻¹) y) ⊗ [a]`. -/
theorem katoArtinPhi_symm_apply (y : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ) :
    ((katoArtinPhi m).symm y : PadicAlgCl 2 ⊗[ℚ_[2]] W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ)) =
      artinPsi ℚ_[2] (katoArtinEps m) (katoArtinSig m) y :=
  rfl

/-- `σ` with `σ ζ = ζ^a` on a primitive root raises every `m`-th root of unity to the `a`. -/
theorem katoArtin_pow_of_prim {L : Type*} [Field L] [Algebra ℚ L] {k : ℕ} [NeZero k] {ζ ξ : L} (hζ : IsPrimitiveRoot ζ k)
    (hξ : ξ ^ k = 1) (s : L ≃ₐ[ℚ] L) (a : ℕ) (hs : s ζ = ζ ^ a) : s ξ = ξ ^ a := by
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  rw [map_pow, hs, ← pow_mul, ← pow_mul, mul_comm]

/-- `katoCycSigma m g` raises a primitive `m`-th root to the `g` (term-mode, through its definition). -/
theorem katoCycSigma_exists_root [NeZero m] (g : (ZMod m)ˣ) :
    ∃ ζ : CyclotomicField m ℚ, IsPrimitiveRoot ζ m ∧ katoCycSigma m g ζ = ζ ^ ((g : ZMod m)).val := by
  refine ⟨_, ?_, (DFunLike.congr_fun (IsCyclotomicExtension.autEquivPow_symm_apply (CyclotomicField m ℚ)
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne m))) g) _).trans
      (PowerBasis.equivOfMinpoly_gen _ _ _)⟩
  exact IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)

/-- At `m ≠ 0`, `σ_{katoUnitsCast m g}` at Kato's level is `katoCycSigma m g`. -/
theorem katoArtinSig_unitsCast [NeZero m] (g : (ZMod m)ˣ) :
    katoArtinSig m (katoUnitsCast m g) = katoCycSigma m g := by
  have hval : ((katoUnitsCast m g : ZMod ((Nat.toPNat' m : ℕ+) : ℕ))).val = ((g : ZMod m)).val := by
    change (ZMod.ringEquivCongr (katoToPNat_eq m).symm (g : ZMod m)).val = _
    exact ZMod.ringEquivCongr_val _ _
  have hξ : katoArtinZeta m ^ m = 1 := by
    have h := (katoArtinZeta_spec m).pow_eq_one
    rwa [katoToPNat_eq m] at h
  apply AlgEquiv.coe_toAlgHom_injective
  apply ((katoArtinZeta_spec m).powerBasis ℚ).algHom_ext
  rw [IsPrimitiveRoot.powerBasis_gen]
  change katoArtinSig m (katoUnitsCast m g) (katoArtinZeta m) = katoCycSigma m g (katoArtinZeta m)
  rw [katoArtinSig_zeta, hval]
  obtain ⟨ζ', hζ', hs⟩ := katoCycSigma_exists_root m g
  exact (katoArtin_pow_of_prim hζ' hξ (katoCycSigma m g) _ hs).symm

/-- **The intertwining at P1's model** (PROVED; no inverse): for `m ≠ 0` and `g : (ℤ/m)ˣ`,
`Φ_m ∘ (id ⊗ [katoUnitsCast m g]) = (id ⊗ katoCycSigma m g) ∘ Φ_m`. -/
theorem katoArtinPhi_mulG [NeZero m] (g : (ZMod m)ˣ)
    (x : artinInv (E := ℚ_[2]) (Ω := PadicAlgCl 2)
      (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype (katoArtinKappa m)) :
    katoArtinPhi m ⟨LinearMap.lTensor (PadicAlgCl 2) (mulG ℚ_[2] _ (katoUnitsCast m g)) x,
        lTensor_mulG_mem _ _ _ x.2⟩ =
      LinearMap.lTensor ℚ_[2] (katoCycSigma m g).toLinearMap (katoArtinPhi m x) := by
  rw [katoArtinPhi, artinEquiv_symm_mulG, katoArtinSig_unitsCast]

end ArtinInst

end ZInQ.Manuscript.RC.KatoSupport
