import ZInQKernel.Contrib.OneProof.K16ConcMilneDet
import ZInQKernel.Contrib.OneProof.RC.Even.K16Kato134EllInst
import ZInQKernel.HDecomp.C10.C10
import ZInQKernel.Contrib.Chebotarev.Exists
import ZInQKernel.Contrib.TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import ZInQKernel.Contrib.OneProof.K16CoeffInertiaRoots
import ZInQKernel.Contrib.OneProof.K16CoeffFrobenius

/-!
# The determinant of the `2`-adic Tate representation is the cyclotomic character

For an elliptic curve `E` over `ℚ` with an integral model satisfying Milne's Prop. 8.3 (at every
arithmetic Frobenius element `σ` at a prime `p` outside a finite set `S`, `det ρ(σ) = p` on the
`2`-adic Tate module), the determinant of the `2`-adic Tate representation equals the `2`-adic
cyclotomic character on all of `Gal(ℚ̄/ℚ)` (`ellTate_det_eq_cyclotomicCharacter`).

The proof is level by level. For each `n`, the field `ℚ(E[2^n], μ_{2^n})` is finite over `ℚ`, and
by the density of Frobenius elements (the Chebotarev theorem proved in this development,
`ZInQ.Contrib.chebotarevExists_c10`) every Galois element agrees on it with an arithmetic Frobenius
element at an odd prime outside `S`. There `det ρ = p` (Milne) and `χ_cyc = p` (the `2`-power roots
of unity stay distinct modulo a prime not dividing `2`), and both sides only depend on the action
on `ℚ(E[2^n], μ_{2^n})` modulo `2^n`.

At an odd place, the cyclotomic character is trivial on inertia and equals the residue
cardinality `q` at the Frobenius lift, so the determinant is `1` on inertia and `q` at Frobenius
(`gen_ellTate_det_inertia_of`, `gen_ellTate_det_frob_of`, and for the headline curve
`gen_ellTate_det_inertia`, `gen_ellTate_det_frob`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16CoeffSheaf
open scoped Pointwise

section RootsOfUnity

variable {S : Type*} [CommRing S] [IsDomain S] {P : Ideal S}

theorem eq_one_of_pow_two_pow_eq_one_of_one_sub_mem (h2 : (2 : S) ∉ P) :
    ∀ (k : ℕ) {ω : S}, ω ^ 2 ^ k = 1 → 1 - ω ∈ P → ω = 1
  | 0, ω, h, _ => by simpa using h
  | k + 1, ω, h, hm => by
    have h' : (ω ^ 2) ^ 2 ^ k = 1 := by rw [← pow_mul, ← pow_succ']; exact h
    have hm' : 1 - ω ^ 2 ∈ P := by
      have e : 1 - ω ^ 2 = (1 - ω) * (1 + ω) := by ring
      rw [e]
      exact P.mul_mem_right _ hm
    have hsq := eq_one_of_pow_two_pow_eq_one_of_one_sub_mem h2 k h' hm'
    have e2 : (ω - 1) * (ω + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp e2 with h1 | h1
    · linear_combination h1
    · exfalso
      apply h2
      have e3 : (2 : S) = 1 - ω := by linear_combination h1
      rw [e3]
      exact hm

theorem eq_of_pow_two_pow_eq_one_of_sub_mem (hP : P.IsPrime) (h2 : (2 : S) ∉ P) {n : ℕ}
    {ζ ζ' : S} (hζ : ζ ^ 2 ^ n = 1) (hζ' : ζ' ^ 2 ^ n = 1) (h : ζ - ζ' ∈ P) : ζ = ζ' := by
  have hmul : ζ * ζ ^ (2 ^ n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, hζ]
  have hu : IsUnit ζ := ⟨⟨ζ, ζ ^ (2 ^ n - 1), hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  set ω : S := ζ' * ↑hu.unit⁻¹ with hω
  have hωζ : ω * ζ = ζ' := by
    rw [hω, mul_assoc]
    nth_rewrite 2 [← hu.unit_spec]
    rw [Units.inv_mul, mul_one]
  have hω2 : ω ^ 2 ^ n = 1 := by
    have e := congrArg (· ^ 2 ^ n) hωζ
    simp only [mul_pow, hζ, hζ', mul_one] at e
    exact e
  have hζP : ζ ∉ P := fun hz => hP.ne_top ((Ideal.eq_top_iff_one P).2 (by
    rw [← hζ]; exact P.pow_mem_of_mem hz _ (pow_pos two_pos n)))
  have hm : (1 - ω) * ζ ∈ P := by
    have e : (1 - ω) * ζ = ζ - ζ' := by rw [sub_mul, one_mul, hωζ]
    rw [e]; exact h
  have h1ω : 1 - ω ∈ P := (hP.mem_or_mem hm).resolve_right hζP
  have := eq_one_of_pow_two_pow_eq_one_of_one_sub_mem h2 n hω2 h1ω
  rw [← hωζ, this, one_mul]

end RootsOfUnity

section Global

theorem two_not_mem_of_odd {R : Type*} [CommRing R] {P : Ideal R} (hP : P.IsPrime) {p : ℕ}
    (hp : Odd p) (hpP : ((p : ℤ) : R) ∈ P) : (2 : R) ∉ P := by
  intro h2
  obtain ⟨k, hk⟩ := hp
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one]
  have e : (1 : R) = ((p : ℤ) : R) - 2 * (k : R) := by rw [hk]; push_cast; ring
  rw [e]
  exact P.sub_mem hpP (P.mul_mem_right _ h2)

/-- At an arithmetic Frobenius element at an odd prime `p`, the `2`-adic cyclotomic character
takes the value `p`. -/
theorem cyclotomicCharacter_of_isGalArithFrobAt {σ : Gal(Qb/ℚ)} {p : ℕ} (hp : Odd p)
    (hσ : IsGalArithFrobAt Qb σ p) :
    ((cyclotomicCharacter Qb 2 σ.toRingEquiv : ℤ_[2]ˣ) : ℤ_[2]) = p := by
  obtain ⟨𝔓, h𝔓, hp𝔓, hfr⟩ := hσ
  have h2 : (2 : integralClosure ℤ Qb) ∉ 𝔓 := two_not_mem_of_odd h𝔓 hp hp𝔓
  refine TauCeti.coe_cyclotomicCharacter_eq_natCast 2 (fun n t ht => ?_)
  have hti : IsIntegral ℤ t :=
    IsIntegral.of_pow (pow_pos two_pos n) (by rw [ht]; exact isIntegral_one)
  let x : integralClosure ℤ Qb := ⟨t, hti⟩
  obtain ⟨y, hy, hym⟩ := hfr x
  have hy2 : y ^ 2 ^ n = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hy, ← map_pow, ht, map_one]
    rfl
  have hx2 : (x ^ p) ^ 2 ^ n = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, ← pow_mul, mul_comm, pow_mul]
    show (t ^ 2 ^ n) ^ p = _
    rw [ht, one_pow]
    rfl
  have e := eq_of_pow_two_pow_eq_one_of_sub_mem h𝔓 h2 hy2 hx2 hym
  show σ t = t ^ p
  rw [← hy, e, SubmonoidClass.coe_pow]

/-- A Frobenius element in the sense of `GlueC10.IsFrobAt` is an arithmetic Frobenius element in
the sense of `IsGalArithFrobAt`. -/
theorem isGalArithFrobAt_of_isFrobAt {g : GlueC10.GQ} {p : ℕ} (h : GlueC10.IsFrobAt g p) :
    IsGalArithFrobAt Qb g p := by
  obtain ⟨P, hP, hunder, hfr⟩ := h
  refine ⟨P, hP, ?_, fun x => ?_⟩
  · have hmem : (p : ℤ) ∈ Ideal.under ℤ P := by
      rw [hunder]; exact Ideal.mem_span_singleton_self _
    exact hmem
  · let x' : GlueC10.Zbar := x
    let y : GlueC10.Zbar := ⟨g x, x.2.map (g.toAlgHom.restrictScalars ℤ)⟩
    refine ⟨y, rfl, ?_⟩
    exact hfr x' (y - x' ^ p) (by rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow])

end Global


section Congruence

variable (E : WeierstrassCurve ℚ)

/-- Two Galois elements agreeing on the `2^n`-torsion field act in the same way on the `2^n`-torsion
points. -/
theorem smul_ellTorsion_eq_of_eqOn {g h : Gal(Qb/ℚ)} (n : ℕ)
    (hgh : ∀ x ∈ ellTorsionField E Qb n, g x = h x) (P : ellTorsion E Qb n) : g • P = h • P := by
  apply Subtype.ext
  rw [coe_smul_ellTorsion, coe_smul_ellTorsion]
  have hc : ∀ z ∈ ellPointCoords E Qb (P : ellPoints E Qb), g z = h z :=
    fun z hz => hgh z (mem_ellTorsionField E Qb P hz)
  generalize (P : ellPoints E Qb) = Q at hc
  rcases Q with _ | ⟨x, y, hxy⟩
  · rfl
  · have hx : g x = h x := hc x (by simp [ellPointCoords])
    have hy : g y = h y := hc y (by simp [ellPointCoords])
    show WeierstrassCurve.Affine.Point.map _ _ = WeierstrassCurve.Affine.Point.map _ _
    simp only [WeierstrassCurve.Affine.Point.map_some]
    congr 1


/-- Two Galois elements agreeing on the `2^n`-torsion field have congruent actions on the Tate
module modulo `2^n`. -/
theorem ellTateRep_sub_mem [E.IsElliptic] {g h : Gal(Qb/ℚ)} (n : ℕ)
    (hgh : ∀ x ∈ ellTorsionField E Qb n, g x = h x) (t : ellTate E Qb) :
    ellTateRep E Qb g t - ellTateRep E Qb h t ∈
      ((2 : ℤ_[2]) ^ n • ⊤ : Submodule ℤ_[2] (ellTate E Qb)) := by
  rw [← Submodule.Quotient.eq]
  apply (ellTateLevelEquiv E Qb n).injective
  rw [ellTateLevelEquiv_mk_ellTateRep, ellTateLevelEquiv_mk_ellTateRep]
  exact smul_ellTorsion_eq_of_eqOn E n hgh _

theorem toZModPow_two_pow (n : ℕ) : PadicInt.toZModPow n ((2 : ℤ_[2]) ^ n) = 0 := by
  rw [map_pow, map_ofNat]
  exact_mod_cast ZMod.natCast_self (2 ^ n)

/-- Two Galois elements agreeing on the `2^n`-torsion field have determinants congruent modulo
`2^n`. -/
theorem toZModPow_det_ellTateRep_eq [E.IsElliptic] {g h : Gal(Qb/ℚ)} (n : ℕ)
    (hgh : ∀ x ∈ ellTorsionField E Qb n, g x = h x) :
    PadicInt.toZModPow n (LinearMap.det (ellTateRep E Qb g :
      ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb)) =
    PadicInt.toZModPow n (LinearMap.det (ellTateRep E Qb h :
      ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb)) := by
  have : Module.Free ℤ_[2] (ellTate E Qb) := free_ellTate E Qb
  have : Module.Finite ℤ_[2] (ellTate E Qb) :=
    Module.finite_of_finrank_pos (by rw [finrank_ellTate E Qb]; norm_num)
  let b := Module.finBasisOfFinrankEq ℤ_[2] (ellTate E Qb) (finrank_ellTate E Qb)
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
    (ellTateRep_sub_mem E n hgh (b j))
  have e : b.repr (ellTateRep E Qb g (b j)) i - b.repr (ellTateRep E Qb h (b j)) i =
      (2 : ℤ_[2]) ^ n * b.repr w i := by
    rw [← Finsupp.sub_apply, ← map_sub, ← hw, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [← sub_eq_zero, ← map_sub]
  show PadicInt.toZModPow n (b.repr (ellTateRep E Qb g (b j)) i -
    b.repr (ellTateRep E Qb h (b j)) i) = 0
  rw [e, map_mul, toZModPow_two_pow, zero_mul]

/-- Two Galois elements agreeing on the `2^n`-th roots of unity have values of the `2`-adic
cyclotomic character congruent modulo `2^n`. -/
theorem toZModPow_cyclotomicCharacter_eq {g h : Gal(Qb/ℚ)} (n : ℕ)
    (hgh : ∀ t : Qb, t ^ 2 ^ n = 1 → g t = h t) :
    PadicInt.toZModPow n ((cyclotomicCharacter Qb 2 g.toRingEquiv : ℤ_[2]ˣ) : ℤ_[2]) =
    PadicInt.toZModPow n ((cyclotomicCharacter Qb 2 h.toRingEquiv : ℤ_[2]ˣ) : ℤ_[2]) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qb (2 ^ n)
  have hg := cyclotomicCharacter.spec 2 g.toRingEquiv ζ hζ.pow_eq_one
  have hh := cyclotomicCharacter.spec 2 h.toRingEquiv ζ hζ.pow_eq_one
  have e : ζ ^ (PadicInt.toZModPow n
      ((cyclotomicCharacter Qb 2 g.toRingEquiv : ℤ_[2]ˣ) : ℤ_[2])).val =
      ζ ^ (PadicInt.toZModPow n
      ((cyclotomicCharacter Qb 2 h.toRingEquiv : ℤ_[2]ˣ) : ℤ_[2])).val := by
    rw [← hg, ← hh]
    exact hgh ζ hζ.pow_eq_one
  exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e)

end Congruence

section DetCyc

/-- **`det ρ = χ_cyc` on the `2`-adic Tate module.** For an elliptic curve `E` over `ℚ` with an
integral model `W` satisfying Milne's Prop. 8.3 (`det ρ(σ) = p` at arithmetic Frobenius elements
outside `S`), the determinant of the `2`-adic Tate representation is the `2`-adic cyclotomic
character on all of `Gal(ℚ̄/ℚ)`. The proof uses the density of Frobenius elements (Chebotarev, as
proved in the world) and the congruences modulo `2^n` on `ℚ(E[2^n], μ_{2^n})`. -/
theorem ellTate_det_eq_cyclotomicCharacter (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic]
    (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ) (h83 : MilneEC2Prop83 W S)
    (g : Gal(Qb/ℚ)) :
    LinearMap.det (ellTateRep E Qb g : ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) =
      ((cyclotomicCharacter Qb 2 g.toRingEquiv : ℤ_[2]ˣ) : ℤ_[2]) := by
  subst hW
  have hD := GlueC10.frobDense ZInQ.Contrib.chebotarevExists_c10 (insert 2 S)
  refine PadicInt.ext_of_toZModPow.1 (fun n => ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qb (2 ^ n)
  set T : IntermediateField ℚ Qb := ellTorsionField (W.map (Int.castRingHom ℚ)) Qb n with hT
  set Z : IntermediateField ℚ Qb := IntermediateField.adjoin ℚ ({ζ} : Set Qb) with hZ
  have hTf : FiniteDimensional ℚ T := finiteDimensional_ellTorsionField _ Qb n
  have hζi : IsIntegral ℚ ζ := (hζ.isIntegral (pow_pos two_pos n)).tower_top
  have hZf : FiniteDimensional ℚ Z := IntermediateField.adjoin.finiteDimensional hζi
  have hFf : FiniteDimensional ℚ (T ⊔ Z : IntermediateField ℚ Qb) := inferInstance
  obtain ⟨h, p, hp, hpS, hfrob, hagree⟩ := hD (T ⊔ Z) hFf g
  have hTle : T ≤ T ⊔ Z := le_sup_left
  have hZle : Z ≤ T ⊔ Z := le_sup_right
  have h1 : ∀ x ∈ T, h x = g x := fun x hx => hagree x (hTle hx)
  have h2 : ∀ t : Qb, t ^ 2 ^ n = 1 → h t = g t := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
    have hmem : ζ ^ i ∈ Z := pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i
    exact hagree _ (hZle hmem)
  have hgal := isGalArithFrobAt_of_isFrobAt hfrob
  have hp2 : p ≠ 2 := fun e => hpS (e ▸ Finset.mem_insert_self 2 S)
  have hpS' : p ∉ S := fun e => hpS (Finset.mem_insert_of_mem e)
  have hdet := (h83 p hp hpS' h hgal).2
  have hχ := cyclotomicCharacter_of_isGalArithFrobAt (hp.odd_of_ne_two hp2) hgal
  rw [← toZModPow_det_ellTateRep_eq _ n h1, hdet, ← hχ, toZModPow_cyclotomicCharacter_eq n h2]

/-- `det ρ = χ_cyc` for the headline curve `E_ℓ`, from Milne's Prop. 8.3 on its integral model. -/
theorem ecurve_ellTate_det_eq_cyclotomicCharacter (ℓ : ℕ) [NeZero ℓ]
    (h83 : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) (g : Gal(Qb/ℚ)) :
    LinearMap.det (ellTateRep (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb g :
      ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb →ₗ[ℤ_[2]]
        ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb) =
      ((cyclotomicCharacter Qb 2 g.toRingEquiv : ℤ_[2]ˣ) : ℤ_[2]) := by
  have := katoK16Ell_isElliptic ℓ
  exact ellTate_det_eq_cyclotomicCharacter _ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
    (Assembled.ecurveZ_milne83 h83 (subset_refl _)) g

end DetCyc

section Local

attribute [local instance] katoOddPlaceFracAlgebra

variable {M : ℕ} [NeZero M] {Ω : ↑(oddClosedSupport ℚ M) → Type}
    {i1 : ∀ v, Field (Ω v)} {i2 : ∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)}
    {i3 : ∀ v, Algebra (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)}
    [i4 : ∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v)
      (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
    {Ω' : ↑(oddClosedSupport ℚ M) → Type} {i5 : ∀ v, Field (Ω' v)}
    {i6 : ∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)}
    {i7 : ∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)}
    [i8 : ∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
      (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
    {i9 : ∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)}
    [i10 : ∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v))
      (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
    [i11 : ∀ v, IsSepClosure (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
    [i12 : ∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
    [i15 : ∀ v, IsSepClosed (Ω' v)]

/-- If `det ρ = χ_cyc`, the determinant is `1` on the inertia group at an odd place. -/
theorem gen_ellTate_det_inertia_of (E : WeierstrassCurve ℚ)
    (hdet : ∀ g : Gal(Qb/ℚ), LinearMap.det (ellTateRep E Qb g :
      ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) =
        ((cyclotomicCharacter Qb 2 g.toRingEquiv : ℤ_[2]ˣ) : ℤ_[2]))
    (v : ↑(oddClosedSupport ℚ M)) (σ : ↥(katoOddPlaceD ℚ v (Ω v) (Ω' v)))
    (hσ : σ ∈ katoOddPlaceI ℚ v (Ω v) (Ω' v)) :
    LinearMap.det ((ellTateRep E Qb ((katoK16GenEmb Ω Ω' v).ρ σ) :
      ellTate E Qb ≃ₗ[ℤ_[2]] ellTate E Qb) : ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) = 1 := by
  rw [hdet]
  have h1 : cyclotomicCharacter Qb 2 ((katoK16GenEmb Ω Ω' v).ρ σ).toRingEquiv = 1 :=
    (TauCeti.cyclotomicCharacter_eq_one_iff 2).2 fun n t ht =>
      OddPlaceEmbedding.ρ_fix_twoPowRoot (katoK16GenEmb Ω Ω' v) σ hσ n t ht
  rw [h1, Units.val_one]

/-- If `det ρ = χ_cyc`, the determinant at the Frobenius lift of an odd place is the order `q` of
the residue field. -/
theorem gen_ellTate_det_frob_of (E : WeierstrassCurve ℚ)
    (hdet : ∀ g : Gal(Qb/ℚ), LinearMap.det (ellTateRep E Qb g :
      ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) =
        ((cyclotomicCharacter Qb 2 g.toRingEquiv : ℤ_[2]ˣ) : ℤ_[2]))
    (v : ↑(oddClosedSupport ℚ M)) :
    LinearMap.det ((ellTateRep E Qb ((katoK16GenEmb Ω Ω' v).ρ (katoK16GenΦ Ω Ω' v)) :
      ellTate E Qb ≃ₗ[ℤ_[2]] ellTate E Qb) : ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) =
      ((Nat.card (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ_[2]) := by
  rw [hdet]
  exact TauCeti.coe_cyclotomicCharacter_eq_natCast 2 fun n t ht =>
    OddPlaceEmbedding.ρ_frob_twoPowRoot (katoK16GenEmb Ω Ω' v) (katoK16GenΦ Ω Ω' v)
      (ZInQ.Contrib.K16LocalCone.k16PlaceFrobLift_mk ℚ v (Ω v) (Ω' v)) n t ht

/-- **(D1)** For the headline curve `E_ℓ`, the determinant of the `2`-adic Tate representation is
`1` on the inertia group at an odd place. -/
theorem gen_ellTate_det_inertia (ℓ : ℕ) [NeZero ℓ]
    (h83 : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (v : ↑(oddClosedSupport ℚ M)) (σ : ↥(katoOddPlaceD ℚ v (Ω v) (Ω' v)))
    (hσ : σ ∈ katoOddPlaceI ℚ v (Ω v) (Ω' v)) :
    LinearMap.det ((ellTateRep (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb
      ((katoK16GenEmb Ω Ω' v).ρ σ) :
      ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb ≃ₗ[ℤ_[2]]
        ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb) :
      ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb →ₗ[ℤ_[2]]
        ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb) = 1 :=
  gen_ellTate_det_inertia_of _ (ecurve_ellTate_det_eq_cyclotomicCharacter ℓ h83) v σ hσ

/-- **(D2)** For the headline curve `E_ℓ`, the determinant of the `2`-adic Tate representation at
the Frobenius lift of an odd place is the order `q` of the residue field. -/
theorem gen_ellTate_det_frob (ℓ : ℕ) [NeZero ℓ]
    (h83 : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) (v : ↑(oddClosedSupport ℚ M)) :
    LinearMap.det ((ellTateRep (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb
      ((katoK16GenEmb Ω Ω' v).ρ (katoK16GenΦ Ω Ω' v)) :
      ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb ≃ₗ[ℤ_[2]]
        ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb) :
      ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb →ₗ[ℤ_[2]]
        ellTate (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) Qb) =
      ((Nat.card (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ) : ℤ_[2]) :=
  gen_ellTate_det_frob_of _ (ecurve_ellTate_det_eq_cyclotomicCharacter ℓ h83) v

end Local

end ZInQ.Manuscript.RC.KatoSupport
