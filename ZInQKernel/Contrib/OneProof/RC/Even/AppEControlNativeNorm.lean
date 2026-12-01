import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlPartC

/-!
# ELLIOT, T7(iv): the lattice normalization of the native dual-exponential identification (PROVED)

`NativeExpStarIdentification P hMk` (`AppEControlPartC`) asserts
`(2^{c_E})⁻¹ · ellDexp(Ξ) = P.κ` for the six-term image `Ξ` of the native class. `P.κ` is pinned by
`P.hT`, the twist link of the `L`-integral native class `P.Zl.zlocLvlAt`, while the six-term class
passes through `katoPhiLat Z.L (katoLatIdx Z.L)` (`e(1 ⊗ ι v) = 2^{katoLatIdx} v`). This file
isolates the 2-power:

* `NativeTwistLinkLat P hMk` (lane (d)'s residual (i), a Prop): the six-term `ellDexp(Ξ)` is the
  `χ_h`-coefficient, in the basis `f₀ ⊗ √h` of `P.hT`, of `exp*_f` of
  `2^{katoLatIdx P.Z.L} • zlocLvlAt`;
* **`nativeExpStarIdentificationLat_of_link`**: from it, `P.hT` and `f₀ ≠ 0`,
  `(2^{katoLatIdx P.Z.L})⁻¹ · ellDexp(Ξ) = P.κ` (`NativeExpStarIdentificationLat`), with no `c_E`
  hypothesis;
* `nativeTwistLinkLat_of_lat`, `nativeTwistLinkLat_iff`: the converse, so `NativeTwistLinkLat` is
  equivalent to the lattice-normalized binder (a reformulation; no new assumption);
* `nativeExpStarIdentification_of_link`: the existing `c_E` binder under
  `hcE : cE = katoLatIdx P.Z.L`.

Generic: `katoTwistLinkOf_smul` (homogeneity), `katoTwistLinkOf_smul_unique` (uniqueness of the
coefficient for `f₀ ≠ 0`, `s ≠ 0`), `nnTmul_ne_zero`.

`hf0 : P.Z.f₀ ≠ 0` is discharged at the headline by `hmain`'s `_hSf1` conjunct through `hZ`.
`c_E` is the manuscript's lattice exponent of tex 6867 / 6921 (not the trace bound of the same name,
tex 3509–3635); it depends only on `E`, so `hcE` is met at the headline when every family's node
uses one lattice.
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE

section Generic

/-- A pure tensor of nonzero vectors over a field is nonzero (PROVED). -/
theorem nnTmul_ne_zero {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[K] w ≠ 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K V, φ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff K v).mp h)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual K W, ψ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hw ((Module.forall_dual_apply_eq_zero_iff K w).mp h)
  intro h0
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul K K).compl₁₂ φ ψ)) h0
  rw [TensorProduct.lift.tmul, map_zero] at h1
  exact mul_ne_zero hφ hψ h1

/-- `pushF` is semilinear for `ℚ₂ → ℚ̄₂` (PROVED). -/
theorem nnPushF_smul (X : Type) [AddCommGroup X] [Module ℚ X] (c : ℚ_[2])
    (t : TensorProduct ℚ ℚ_[2] X) :
    ZD.pushF X (c • t) = algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) c • ZD.pushF X t := by
  induction t using TensorProduct.inductionOn with
  | tmul a y =>
    rw [TensorProduct.smul_tmul', ZD.pushF, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.smul_tmul']
    congr 1
    change algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) (c • a) =
      algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) c • algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) a
    rw [smul_eq_mul, map_mul, smul_eq_mul]
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]

/-- `lTensor` of a `ℚ`-linear map commutes with the left `ℚ̄₂`-action (PROVED). -/
theorem nnLTensor_smul {N P : Type} [AddCommGroup N] [Module ℚ N] [AddCommGroup P] [Module ℚ P]
    (f : N →ₗ[ℚ] P) (a : AlgebraicClosure ℚ_[2]) (t : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) N) :
    LinearMap.lTensor (AlgebraicClosure ℚ_[2]) f (a • t) =
      a • LinearMap.lTensor (AlgebraicClosure ℚ_[2]) f t := by
  induction t using TensorProduct.inductionOn with
  | tmul b n => rw [TensorProduct.smul_tmul', LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.smul_tmul']
  | add t₁ t₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The twist link is homogeneous, and its coefficient is unique** (PROVED): if the class `c • zl`
has coefficient `v₁` and `zl` has coefficient `v₂` (same character, basis `f₀ ⊗ (1 ⊗ s)`), and
`f₀ ≠ 0`, `s ≠ 0`, then `v₁ = c · v₂`. -/
theorem katoTwistLinkOf_smul_unique (Z : KatoZetaData W M) (m : ℕ) [NeZero m] (zl : Z.H1loc m)
    (c : ℚ_[2]) {K : Type} [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2]) (χK : (ZMod m)ˣ →* Kˣ)
    {s : CyclotomicField m ℚ} (hs : s ≠ 0) (hf0 : Z.f₀ ≠ 0) {v₁ v₂ : AlgebraicClosure ℚ_[2]}
    (h1 : katoTwistLinkOf Z m (c • zl) ιF χK ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) v₁)
    (h2 : katoTwistLinkOf Z m zl ιF χK ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) v₂) :
    v₁ = algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) c * v₂ := by
  unfold katoTwistLinkOf at h1 h2
  rw [map_smul, nnPushF_smul] at h1
  simp only [nnLTensor_smul] at h1
  rw [show (∑ b : (ZMod m)ˣ, ιF ((χK b : Kˣ) : K) •
      algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) c •
        (LinearMap.lTensor (AlgebraicClosure ℚ_[2])
          (LinearMap.lTensor Z.Sf (cycSigma m b).toLinearMap)) (ZD.pushF _ (Z.expStarF m zl))) =
      algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) c • ∑ b : (ZMod m)ˣ, ιF ((χK b : Kˣ) : K) •
        (LinearMap.lTensor (AlgebraicClosure ℚ_[2])
          (LinearMap.lTensor Z.Sf (cycSigma m b).toLinearMap)) (ZD.pushF _ (Z.expStarF m zl)) by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _, ← h2, smul_smul] at h1
  have hX : ∀ a : AlgebraicClosure ℚ_[2], a • (LinearMap.lTensor (AlgebraicClosure ℚ_[2])
      (TensorProduct.mk ℚ Z.Sf (CyclotomicField m ℚ) Z.f₀)) ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) =
      a ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s) := fun a => by
    rw [LinearMap.lTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  rw [hX, hX] at h1
  by_contra hne
  have h0 : (v₁ - algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) c * v₂) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s) = 0 := by
    rw [TensorProduct.sub_tmul, h1, sub_self]
  exact nnTmul_ne_zero (sub_ne_zero.mpr hne) (nnTmul_ne_zero hf0 hs) h0

/-- **The twist link is homogeneous in the class** (PROVED): if `zl` has coefficient `v`, then
`c • zl` has coefficient `c · v`. -/
theorem katoTwistLinkOf_smul (Z : KatoZetaData W M) (m : ℕ) [NeZero m] (zl : Z.H1loc m)
    (c : ℚ_[2]) {K : Type} [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2]) (χK : (ZMod m)ˣ →* Kˣ)
    (g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField m ℚ))
    {v : AlgebraicClosure ℚ_[2]}
    (h : katoTwistLinkOf Z m zl ιF χK g v) :
    katoTwistLinkOf Z m (c • zl) ιF χK g (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) c * v) := by
  unfold katoTwistLinkOf at h ⊢
  rw [map_smul, nnPushF_smul]
  simp only [nnLTensor_smul]
  rw [mul_smul, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _

end Generic

section Native

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
  {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-- **The native identification, lattice-normalized** (a Prop): as `NativeExpStarIdentification`
with
`2^{katoLatIdx P.Z.L}` (the lattice index of the constituent's own node) in place of `2^{c_E}`. -/
def NativeExpStarIdentificationLat (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) : Prop :=
  ∀ Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L,
    (∀ m, Ξ.1 m = nativeSix P hMk (ctrlψ₄ P) (ctrlψ₂_eq P) m) →
      ((2 : ℚ_[2]) ^ katoLatIdx P.Z.L)⁻¹ * ellDexp K fam x invv invR hloc P.hM Ξ = P.κ

/-- **The native twist link** (a Prop; lane (d)'s residual (i)): the six-term dual exponential of
the
native class is the `χ_h`-coefficient, in the basis `f₀ ⊗ √h` (the same root `P.s` and character as
`P.hT`), of `exp*_f` of the native class read back in `V(f)`, i.e. of
`2^{katoLatIdx P.Z.L} • zlocLvlAt` (the six-term class passes through `katoPhiLat`, whose lattice
inclusion is `e(1 ⊗ ι v) = 2^{katoLatIdx} v`). -/
def NativeTwistLinkLat (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) : Prop :=
  ∀ Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L,
    (∀ m, Ξ.1 m = nativeSix P hMk (ctrlψ₄ P) (ctrlψ₂_eq P) m) →
      katoTwistLinkOf P.Z (4 * (fam.h x).natAbs)
        ((2 : ℚ_[2]) ^ katoLatIdx P.Z.L •
          (P.Zl.zlocLvlAt (ellOddLevel (fam.h x) (fam.sqfree x).ne_zero)
            (ellOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)) :
              P.Z.H1loc (4 * (fam.h x).natAbs)))
        (algebraMap ℚ (AlgebraicClosure ℚ_[2]))
        (cycQuadChar (4 * (fam.h x).natAbs) P.s P.hs ((fam.h x : ℤ) : ℚ) P.hs2)
        ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] P.s)
        (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) (ellDexp K fam x invv invR hloc P.hM Ξ))

/-- **(iv): the lattice normalization** (PROVED): from the native twist link and `P.hT`, the
lattice-normalized identification holds. `hf0 : f₀ ≠ 0` is the headline's `_hSf1` (via `hZ`). -/
theorem nativeExpStarIdentificationLat_of_link (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hf0 : P.Z.f₀ ≠ 0) (hi : NativeTwistLinkLat P hMk) :
    NativeExpStarIdentificationLat P hMk := by
  intro Ξ hΞ
  have h := katoTwistLinkOf_smul_unique P.Z (4 * (fam.h x).natAbs) _ _ _ _ P.hs hf0 (hi Ξ hΞ) P.hT
  rw [← map_mul] at h
  rw [(algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).injective h, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

/-- **The converse** (PROVED): given `P.hT`, the lattice-normalized identification gives the native
twist link. With `nativeExpStarIdentificationLat_of_link`, the two are equivalent (`hf0`). -/
theorem nativeTwistLinkLat_of_lat (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hlat : NativeExpStarIdentificationLat P hMk) :
    NativeTwistLinkLat P hMk := by
  intro Ξ hΞ
  have h := katoTwistLinkOf_smul P.Z (4 * (fam.h x).natAbs) _ ((2 : ℚ_[2]) ^ katoLatIdx P.Z.L) _ _ _
    P.hT
  have he : ellDexp K fam x invv invR hloc P.hM Ξ = (2 : ℚ_[2]) ^ katoLatIdx P.Z.L * P.κ := by
    rw [← hlat Ξ hΞ, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  rw [he, map_mul]
  exact h

/-- **The equivalence** (PROVED): `hi ↔` the lattice-normalized identification, given `P.hT` and
`f₀ ≠ 0`. So `hi` is a reformulation of the binder; no new assumption enters. -/
theorem nativeTwistLinkLat_iff (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hf0 : P.Z.f₀ ≠ 0) :
    NativeTwistLinkLat P hMk ↔ NativeExpStarIdentificationLat P hMk :=
  ⟨nativeExpStarIdentificationLat_of_link P hMk hf0, nativeTwistLinkLat_of_lat P hMk⟩

/-- **The existing binder** (PROVED) under `hcE : cE = katoLatIdx P.Z.L` (the headline's choice
`cE := katoLatIdx L₀` with every family's node on `L₀`). -/
theorem nativeExpStarIdentification_of_link (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hf0 : P.Z.f₀ ≠ 0) (hi : NativeTwistLinkLat P hMk)
    (hcE : cE = katoLatIdx P.Z.L) : NativeExpStarIdentification P hMk := by
  intro Ξ hΞ
  have h := nativeExpStarIdentificationLat_of_link P hMk hf0 hi Ξ hΞ
  have h2 : ((2 : ℚ_[2]) ^ cE) = (2 : ℚ_[2]) ^ katoLatIdx P.Z.L := congrArg _ hcE
  rw [h2]
  exact h

end Native

end ZInQ.Manuscript.RC.Even.ExpStar
