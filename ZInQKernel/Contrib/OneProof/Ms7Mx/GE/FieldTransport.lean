import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Pin

/-!
# G-E, field transport (layers 1–3): `C.K ≃ ℚ(√k)`, points, places

Manuscript `diophantine_zq.tex`: the imaginary quadratic field `K = ℚ(√k)` of the base
(tex 2595–2603, 2720). The tree uses two models of it: the coefficient field `C.K` of the Tate
data, with a generator `r`, `r² = k`, and `QuadraticField k = ℚ(√k)` inside `ℚˢᵉᵖ`. This file
transports along the `ℚ`-algebra isomorphism between them. It reuses main's
`GenuineSelmerW.quadFieldEquiv` (`ℚ(s) ≃ ℚ(t)` for two square roots of `k < 0`) and `sqrtQF`, and
Mathlib's point maps and `HeightOneSpectrum.equivOfRingEquiv`; it adds no new input.

* Layer 1. `adjoin_simple_eq_top` (PROVED); **`quadFieldEquiv_gen`** (PROVED): main's
  `quadFieldEquiv` sends the generator to the generator; **`fieldEquivOf`** (definition):
  `K ≃ₐ[ℚ] QuadraticField k` for a generator `r` of `K` with `r² = k < 0`;
  **`fieldEquivOf_sqrt`** (PROVED): it sends `r` to `sqrtQF k`.
* Layer 2. **`pointEquiv`** (definition): `E(K) ≃+ E(L)` along `K ≃ₐ[ℚ] L` for every
  `E : WeierstrassCurve ℚ` (in particular for the quadratic twists `qtwist E h`);
  `pointEquiv_apply`, `pointEquiv_symm_apply` (PROVED).
* Layer 3. **`placeEquiv`** (definition): the height-one primes of `𝓞 K` and `𝓞 L` along
  `K ≃ₐ[ℚ] L`; `mem_placeEquiv_iff`, **`natCast_mem_placeEquiv_iff`** (PROVED): a natural number
  lies in the transported prime iff it lies in the prime; `mem_image_placeEquiv_iff` (PROVED): the
  transport of a support.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open IntermediateField IsDedekindDomain NumberField
open ZInQ.Contrib.OneProof.GenuineSelmerW (quadFieldEquiv sqrtQF isIntegral_sqrt minpoly_sqrt)
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent (sqrtK sqrtK_sq sepMap)

/-! ### Layer 1: the field -/

section Field

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- `ℚ⟮r⟯ = ⊤` for a generator of the `ℚ`-algebra `K` (PROVED). -/
theorem adjoin_simple_eq_top {r : K} (hgen : Algebra.adjoin ℚ {r} = ⊤) : ℚ⟮r⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin ℚ {r} := hgen ▸ Algebra.mem_top
  exact (IntermediateField.algebra_adjoin_le_adjoin ℚ {r}) hx

/-- `AdjoinRoot.algEquivOfEq` sends the root to the root (PROVED). -/
theorem algEquivOfEq_root (f g : Polynomial ℚ) (h : f = g) :
    AdjoinRoot.algEquivOfEq ℚ f g h (AdjoinRoot.root f) = AdjoinRoot.root g := by
  subst h
  simp [AdjoinRoot.algEquivOfEq]

/-- **Main's `quadFieldEquiv` sends the generator to the generator** (PROVED). -/
theorem quadFieldEquiv_gen {k : ℤ} (hk : k < 0) {L' : Type*} [Field L'] [Algebra ℚ L'] {s : K}
    {t : L'} (hs : s ^ 2 = algebraMap ℚ K (k : ℚ)) (ht : t ^ 2 = algebraMap ℚ L' (k : ℚ)) :
    quadFieldEquiv hk hs ht (AdjoinSimple.gen ℚ s) = AdjoinSimple.gen ℚ t := by
  have h1 : (RingEquiv.symm ((IntermediateField.adjoinRootEquivAdjoin ℚ (isIntegral_sqrt hs)) :
      AdjoinRoot (minpoly ℚ s) ≃+* ↥ℚ⟮s⟯)) (AdjoinSimple.gen ℚ s) =
      AdjoinRoot.root (minpoly ℚ s) := by
    rw [RingEquiv.symm_apply_eq]
    exact (IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ (isIntegral_sqrt hs)).symm
  have h2 : ((IntermediateField.adjoinRootEquivAdjoin ℚ (isIntegral_sqrt ht)) :
      AdjoinRoot (minpoly ℚ t) ≃+* ↥ℚ⟮t⟯) (AdjoinRoot.root (minpoly ℚ t)) =
      AdjoinSimple.gen ℚ t :=
    IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ (isIntegral_sqrt ht)
  have h3 : ((AdjoinRoot.algEquivOfEq ℚ _ _
      ((minpoly_sqrt hk hs).trans (minpoly_sqrt hk ht).symm)) :
        AdjoinRoot (minpoly ℚ s) ≃+* AdjoinRoot (minpoly ℚ t)) (AdjoinRoot.root (minpoly ℚ s)) =
      AdjoinRoot.root (minpoly ℚ t) :=
    algEquivOfEq_root _ _ ((minpoly_sqrt hk hs).trans (minpoly_sqrt hk ht).symm)
  change ((IntermediateField.adjoinRootEquivAdjoin ℚ (isIntegral_sqrt ht)) :
      AdjoinRoot (minpoly ℚ t) ≃+* ↥ℚ⟮t⟯)
    (((AdjoinRoot.algEquivOfEq ℚ _ _ ((minpoly_sqrt hk hs).trans (minpoly_sqrt hk ht).symm)) :
        AdjoinRoot (minpoly ℚ s) ≃+* AdjoinRoot (minpoly ℚ t))
      ((RingEquiv.symm ((IntermediateField.adjoinRootEquivAdjoin ℚ (isIntegral_sqrt hs)) :
        AdjoinRoot (minpoly ℚ s) ≃+* ↥ℚ⟮s⟯)) (AdjoinSimple.gen ℚ s))) = _
  rw [h1, h3, h2]

/-- `(√k)² = k` in `ℚˢᵉᵖ`, in the form of `quadFieldEquiv` (PROVED). -/
theorem sqrtK_sq' (k : ℤ) : sqrtK k ^ 2 = algebraMap ℚ (SeparableClosure ℚ) (k : ℚ) := by
  have h := sqrtK_sq k
  simpa only [sepMap] using h

/-- The ring isomorphism `K ≃ ℚ⟮r⟯ ≃ ℚ(√k)` underlying `fieldEquivOf` (definition). -/
def fieldRingEquivOf {k : ℤ} (hk : k < 0) {r : K} (hr : r ^ 2 = algebraMap ℚ K (k : ℚ))
    (hgen : Algebra.adjoin ℚ {r} = ⊤) : K ≃+* QuadraticField k :=
  RingEquiv.trans
    (RingEquiv.symm ((IntermediateField.topEquiv (F := ℚ) (E := K)) : ↥(⊤ : IntermediateField ℚ K) ≃+* K))
    (RingEquiv.trans
      ((IntermediateField.equivOfEq (adjoin_simple_eq_top hgen).symm) :
        ↥(⊤ : IntermediateField ℚ K) ≃+* ↥ℚ⟮r⟯)
      ((quadFieldEquiv hk hr (sqrtK_sq' k)) : ↥ℚ⟮r⟯ ≃+* QuadraticField k))

/-- **The isomorphism `K ≃ₐ[ℚ] ℚ(√k)`** for a generator `r` of `K` with `r² = k < 0` (definition:
`K = ℚ⟮r⟯`, then main's `quadFieldEquiv`; `ℚ`-linear as every ring map is). -/
def fieldEquivOf {k : ℤ} (hk : k < 0) {r : K} (hr : r ^ 2 = algebraMap ℚ K (k : ℚ))
    (hgen : Algebra.adjoin ℚ {r} = ⊤) : K ≃ₐ[ℚ] QuadraticField k :=
  AlgEquiv.ofRingEquiv (f := fieldRingEquivOf hk hr hgen) fun x =>
    congrArg (· x) (RingHom.ext_rat
      ((fieldRingEquivOf hk hr hgen : K →+* QuadraticField k).comp (algebraMap ℚ K))
      (algebraMap ℚ (QuadraticField k)))

/-- **`fieldEquivOf` sends the generator `r` to `√k`** (PROVED). -/
theorem fieldEquivOf_sqrt {k : ℤ} (hk : k < 0) {r : K} (hr : r ^ 2 = algebraMap ℚ K (k : ℚ))
    (hgen : Algebra.adjoin ℚ {r} = ⊤) : fieldEquivOf hk hr hgen r = sqrtQF k := by
  change quadFieldEquiv hk hr (sqrtK_sq' k) (AdjoinSimple.gen ℚ r) = sqrtQF k
  exact quadFieldEquiv_gen hk hr (sqrtK_sq' k)

end Field

/-! ### Layer 2: points -/

section Points

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] [DecidableEq K]
  [DecidableEq L]

/-- **The points of `E` over two isomorphic fields** (definition): `E(K) ≃+ E(L)` along
`e : K ≃ₐ[ℚ] L`, for every Weierstrass curve `E` over `ℚ`. -/
def pointEquiv (e : K ≃ₐ[ℚ] L) (E : WeierstrassCurve ℚ) :
    (E.baseChange K).toAffine.Point ≃+ (E.baseChange L).toAffine.Point :=
  AddEquiv.mk'
    { toFun := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (e : K →ₐ[ℚ] L)
      invFun := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (e.symm : L →ₐ[ℚ] K)
      left_inv := fun P => by
        rw [WeierstrassCurve.Affine.Point.map_map, AlgEquiv.symm_comp]
        exact WeierstrassCurve.Affine.Point.map_id P
      right_inv := fun P => by
        rw [WeierstrassCurve.Affine.Point.map_map, AlgEquiv.comp_symm]
        exact WeierstrassCurve.Affine.Point.map_id P }
    (fun P Q => map_add
      (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (e : K →ₐ[ℚ] L)) P Q)

theorem pointEquiv_apply (e : K ≃ₐ[ℚ] L) (E : WeierstrassCurve ℚ)
    (P : (E.baseChange K).toAffine.Point) :
    pointEquiv e E P = WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (e : K →ₐ[ℚ] L) P :=
  rfl

theorem pointEquiv_symm_apply (e : K ≃ₐ[ℚ] L) (E : WeierstrassCurve ℚ)
    (P : (E.baseChange L).toAffine.Point) :
    (pointEquiv e E).symm P =
      WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (e.symm : L →ₐ[ℚ] K) P :=
  rfl

end Points

/-! ### Layer 3: places -/

section Places

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]

/-- **The height-one primes of `𝓞 K` and `𝓞 L` along `e : K ≃ₐ[ℚ] L`** (definition). -/
def placeEquiv (e : K ≃ₐ[ℚ] L) : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 L) :=
  HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv e).toRingEquiv

/-- Membership in the transported prime (PROVED). -/
theorem mem_placeEquiv_iff (e : K ≃ₐ[ℚ] L) (v : HeightOneSpectrum (𝓞 K)) (y : 𝓞 L) :
    y ∈ (placeEquiv e v).asIdeal ↔ (RingOfIntegers.mapAlgEquiv e).symm y ∈ v.asIdeal := by
  rw [placeEquiv, HeightOneSpectrum.equivOfRingEquiv_apply]
  rfl

/-- **A natural number lies in the transported prime iff it lies in the prime** (PROVED). -/
theorem natCast_mem_placeEquiv_iff (e : K ≃ₐ[ℚ] L) (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (n : 𝓞 L) ∈ (placeEquiv e v).asIdeal ↔ (n : 𝓞 K) ∈ v.asIdeal := by
  rw [mem_placeEquiv_iff, map_natCast]

/-- The transport of a support (PROVED). -/
theorem mem_image_placeEquiv_iff (e : K ≃ₐ[ℚ] L) (S : Set (HeightOneSpectrum (𝓞 K)))
    (w : HeightOneSpectrum (𝓞 L)) : w ∈ placeEquiv e '' S ↔ (placeEquiv e).symm w ∈ S := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [Equiv.symm_apply_apply]
  · intro hw
    exact ⟨_, hw, Equiv.apply_symm_apply _ w⟩

end Places

end ZInQ.Contrib.OneProof.Ms7Mx.GE
