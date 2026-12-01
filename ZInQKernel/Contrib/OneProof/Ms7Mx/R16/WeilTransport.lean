import ZInQKernel.Contrib.OneProof.GaloisSixTermRows
import ZInQKernel.Contrib.OneProof.GaloisWeilCompat
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilne81Native
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
import ZInQKernel.Contrib.RC53Assist.DerivedKummerActual.Actual
import ZInQKernel.Contrib.OneProof.Ms7Mx.R16.WeilPerfect

/-!
# Weil pairings on `E[2ⁿ](K_S)`

For an elliptic curve `E` over `ℚ` with an integral model whose discriminant is a unit outside a
finite set of primes `S ∋ 2`, this file transports the Weil pairing
`e_{2ⁿ} : E[2ⁿ](ℚ̄) × E[2ⁿ](ℚ̄) → μ_{2ⁿ}(ℚ̄)` to the discrete `G_S`-module `A n = E[2ⁿ](K_S)`
with values in `μ_{2^∞}(K_S)`, and proves that the result is a Galois-equivariant perfect pairing
in the sense of `WeilPairingData`. It is alternating and skew-symmetric, and the family over `n`
satisfies the level compatibility `2 · e_{n+1}(a, a') = eₙ(2a, 2a')`.

The inputs are:
* every `2ⁿ`-torsion point of `E(ℚ̄)` has coordinates in `K_S` (Milne, *Elliptic Curves*,
  Prop. 8.1), so `E[2ⁿ](K_S) → E[2ⁿ](ℚ̄)` is a bijection;
* the values of the Weil pairing on such points are fixed by `Gal(ℚ̄/K_S)` (Galois equivariance),
  hence lie in `K_S`; since the pairing is onto `μ_{2ⁿ}(ℚ̄)`, all of `μ_{2ⁿ}(ℚ̄)` lies in `K_S`;
* the pairing over `ℚ̄` is perfect, alternating, Galois equivariant, and compatible with
  multiplication by `2` between levels.
-/

noncomputable section

open ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.Even TauCeti TauCeti.Isogeny

namespace ZInQKernel.OneProof.R16.WeilTransport

attribute [local instance] ksDecEq

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]

theorem two_pow_ne_zero (n : ℕ) : ((2 ^ n : ℕ) : Qbar) ≠ 0 := by
  exact_mod_cast pow_ne_zero n two_ne_zero

/-- The Weil pairing on `E[2ⁿ](ℚ̄)`. -/
def eQ (n : ℕ) : ellTorsion E Qbar n →+ ellTorsion E Qbar n →+ Additive (rootsOfUnity (2 ^ n) Qbar) :=
  weilPairing (E.baseChange Qbar) (2 ^ n) (two_pow_ne_zero n)

/-- The value in `ℚ̄` of an element of `μ_N(ℚ̄)`, written additively. -/
def rootVal {N : ℕ} (x : Additive (rootsOfUnity N Qbar)) : Qbar :=
  ((Additive.toMul x : rootsOfUnity N Qbar) : Qbarˣ)

theorem rootVal_injective {N : ℕ} : Function.Injective (rootVal (N := N)) := by
  intro x y h
  exact Additive.toMul.injective (Subtype.ext (Units.ext h))

/-- The value in `ℚ̄` of an element of `μ_{2^∞}(K_S)`, written additively. -/
def muVal (x : Additive (twoPowUnits (KS S))) : Qbar :=
  (((Additive.toMul x : twoPowUnits (KS S)) : (KS S)ˣ) : KS S)

theorem muVal_injective : Function.Injective (muVal S) := by
  intro x y h
  exact Additive.toMul.injective (Subtype.ext (Units.ext (Subtype.ext h)))

theorem muVal_add (x y : Additive (twoPowUnits (KS S))) :
    muVal S (x + y) = muVal S x * muVal S y :=
  rfl

theorem muVal_two_nsmul (x : Additive (twoPowUnits (KS S))) : muVal S (2 • x) = muVal S x ^ 2 :=
  rfl

/-- The action of `τ ∈ Gal(ℚ̄/ℚ)` on `E[2ⁿ](ℚ̄)`. -/
def galQ (n : ℕ) (τ : Gal(Qbar/ℚ)) (P : ellTorsion E Qbar n) : ellTorsion E Qbar n :=
  (Multiplicative.toAdd ((E.torsionGaloisAction ((2 ^ n : ℕ) : ℤ)) τ)) P

omit [E.IsElliptic] in
theorem coe_galQ (n : ℕ) (τ : Gal(Qbar/ℚ)) (P : ellTorsion E Qbar n) :
    (galQ E n τ P : ellPoints E Qbar) =
      WeierstrassCurve.Affine.Point.map (τ : Qbar →ₐ[ℚ] Qbar) (P : ellPoints E Qbar) :=
  rfl

theorem rootVal_eQ_galQ (n : ℕ) (τ : Gal(Qbar/ℚ)) (P Q : ellTorsion E Qbar n) :
    rootVal (eQ E n (galQ E n τ P) (galQ E n τ Q)) = τ (rootVal (eQ E n P Q)) := by
  have h := WeierstrassCurve.weilPairing_torsionGaloisAction (K := Qbar) E (2 ^ n)
    (two_pow_ne_zero n) τ P Q
  unfold rootVal eQ galQ
  rw [h]
  rfl

omit [E.IsElliptic] in
/-- The inclusion `E[2ⁿ](K_S) → E[2ⁿ](ℚ̄)` commutes with the Galois action. -/
theorem ksTorsMap_galQ (n : ℕ) (σ : GS S) (P : ellTorsion E (KS S) n) :
    ksTorsMap S E n (ksGalTors S E n σ P) =
      galQ E n (σ.liftNormal Qbar) (ksTorsMap S E n P) := by
  apply Subtype.ext
  change WeierstrassCurve.Affine.Point.map (W' := E) (KS S).val
      (WeierstrassCurve.Affine.Point.map (σ : KS S →ₐ[ℚ] KS S) (P : ellPoints E (KS S))) =
    WeierstrassCurve.Affine.Point.map ((σ.liftNormal Qbar : Gal(Qbar/ℚ)) : Qbar →ₐ[ℚ] Qbar)
      (WeierstrassCurve.Affine.Point.map (W' := E) (KS S).val (P : ellPoints E (KS S)))
  have h : ((σ.liftNormal Qbar : Gal(Qbar/ℚ)) : Qbar →ₐ[ℚ] Qbar).comp (KS S).val =
      (KS S).val.comp (σ : KS S →ₐ[ℚ] KS S) := by
    ext x
    exact AlgEquiv.liftNormal_commutes σ Qbar x
  rw [WeierstrassCurve.Affine.Point.map_map, WeierstrassCurve.Affine.Point.map_map, h]

omit [E.IsElliptic] in
/-- An element of `Gal(ℚ̄/K_S)` fixes the image of `E[2ⁿ](K_S)`. -/
theorem galQ_ksTorsMap_of_mem (n : ℕ) {τ : Gal(Qbar/ℚ)} (hτ : τ ∈ (KS S).fixingSubgroup)
    (P : ellTorsion E (KS S) n) : galQ E n τ (ksTorsMap S E n P) = ksTorsMap S E n P := by
  apply Subtype.ext
  change WeierstrassCurve.Affine.Point.map (τ : Qbar →ₐ[ℚ] Qbar)
      (WeierstrassCurve.Affine.Point.map (W' := E) (KS S).val (P : ellPoints E (KS S))) =
    WeierstrassCurve.Affine.Point.map (W' := E) (KS S).val (P : ellPoints E (KS S))
  have h : (τ : Qbar →ₐ[ℚ] Qbar).comp (KS S).val = (KS S).val := by
    ext x
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ x x.2
  rw [WeierstrassCurve.Affine.Point.map_map, h]

/-- The Weil pairing of two points of `E[2ⁿ](K_S)` takes its value in `K_S`. -/
theorem rootVal_eQ_mem (n : ℕ) (a b : ellTorsion E (KS S) n) :
    rootVal (eQ E n (ksTorsMap S E n a) (ksTorsMap S E n b)) ∈ KS S := by
  have hfix : ∀ τ ∈ (KS S).fixingSubgroup,
      τ (rootVal (eQ E n (ksTorsMap S E n a) (ksTorsMap S E n b))) =
        rootVal (eQ E n (ksTorsMap S E n a) (ksTorsMap S E n b)) := by
    intro τ hτ
    rw [← rootVal_eQ_galQ, galQ_ksTorsMap_of_mem S E n hτ, galQ_ksTorsMap_of_mem S E n hτ]
  generalize rootVal (eQ E n (ksTorsMap S E n a) (ksTorsMap S E n b)) = x at hfix ⊢
  have hx : x ∈ IntermediateField.fixedField (KS S).fixingSubgroup := fun τ => hfix τ.1 τ.2
  rwa [IntermediateField.fixedField_fixingSubgroup] at hx

section Good

variable {S E}
variable {W : WeierstrassCurve ℤ} (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)

include hW h2 hgood

theorem ksTorsMap_bijective (n : ℕ) : Function.Bijective (ksTorsMap S E n) :=
  ⟨ksTorsMap_injective S E n, ksTorsMap_surjective S E
    (Milne81Native.milneEC2Prop81All_proved E S) W hW h2 hgood n⟩

/-- Every `2ⁿ`-th root of unity of `ℚ̄` lies in `K_S`. -/
theorem roots_mem (n : ℕ) (ζ : rootsOfUnity (2 ^ n) Qbar) : ((ζ : Qbarˣ) : Qbar) ∈ KS S := by
  obtain ⟨P0, hP0⟩ := exists_surjective_weilPairing (E.baseChange Qbar) (2 ^ n) (two_pow_ne_zero n)
  obtain ⟨Q, hQ⟩ := hP0 (Additive.ofMul ζ)
  obtain ⟨a, rfl⟩ := (ksTorsMap_bijective hW h2 hgood n).2 P0
  obtain ⟨b, rfl⟩ := (ksTorsMap_bijective hW h2 hgood n).2 Q
  have h := rootVal_eQ_mem S E n a b
  unfold eQ at h
  rw [hQ] at h
  exact h

/-- `μ_{2ⁿ}(ℚ̄) → μ_{2^∞}(K_S)`. -/
def liftRoots (n : ℕ) : rootsOfUnity (2 ^ n) Qbar →* twoPowUnits (KS S) where
  toFun ζ := ⟨⟨⟨((ζ : Qbarˣ) : Qbar), roots_mem hW h2 hgood n ζ⟩,
      ⟨(((ζ⁻¹ : rootsOfUnity (2 ^ n) Qbar) : Qbarˣ) : Qbar), roots_mem hW h2 hgood n ζ⁻¹⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩,
    ⟨n, Units.ext (Subtype.ext (by
      have hz := (mem_rootsOfUnity _ _).1 ζ.2
      have hz' := congrArg (fun u : Qbarˣ => (u : Qbar)) hz
      simpa using hz'))⟩⟩
  map_one' := Subtype.ext (Units.ext (Subtype.ext (by simp)))
  map_mul' ζ η := Subtype.ext (Units.ext (Subtype.ext (by simp)))

theorem muVal_liftRoots (n : ℕ) (ζ : rootsOfUnity (2 ^ n) Qbar) :
    muVal S (Additive.ofMul (liftRoots hW h2 hgood n ζ)) = ((ζ : Qbarˣ) : Qbar) :=
  rfl

/-- The Weil pairing on `E[2ⁿ](K_S)` with values in `μ_{2^∞}(K_S)`. -/
def eS (n : ℕ) :
    ellTorsion E (KS S) n →+ ellTorsion E (KS S) n →+ Additive (twoPowUnits (KS S)) :=
  (((eQ E n).compl₂ (ksTorsMap S E n)).comp (ksTorsMap S E n)).compr₂
    (MonoidHom.toAdditive (liftRoots hW h2 hgood n))

theorem muVal_eS (n : ℕ) (a b : ellTorsion E (KS S) n) :
    muVal S (eS hW h2 hgood n a b) = rootVal (eQ E n (ksTorsMap S E n a) (ksTorsMap S E n b)) :=
  rfl

theorem eS_self (n : ℕ) (a : ellTorsion E (KS S) n) : eS hW h2 hgood n a a = 0 := by
  apply muVal_injective S
  rw [muVal_eS]
  unfold eQ
  rw [weilPairing_self]
  rfl

theorem eS_skew (n : ℕ) (a b : ellTorsion E (KS S) n) :
    eS hW h2 hgood n a b = -eS hW h2 hgood n b a := by
  unfold eS
  simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.comp_apply, AddMonoidHom.compl₂_apply]
  rw [← map_neg]
  unfold eQ
  rw [neg_weilPairing]

/-- **Perfectness**: `a ↦ e(a, ·)` is a bijection `E[2ⁿ](K_S) → Hom(E[2ⁿ](K_S), μ_{2^∞}(K_S))`. -/
theorem eS_bijective (n : ℕ) : Function.Bijective (eS hW h2 hgood n) := by
  have hι := ksTorsMap_bijective hW h2 hgood n
  have hQ := WeilPerfect.weilPairing_bijective (E.baseChange Qbar) (2 ^ n) (two_pow_ne_zero n)
  refine ⟨fun a a' h => ?_, fun f => ?_⟩
  · apply hι.1
    apply hQ.1
    refine AddMonoidHom.ext fun Q => ?_
    obtain ⟨b, rfl⟩ := hι.2 Q
    apply rootVal_injective
    exact congrArg (fun g => muVal S (g b)) h
  · let ι := AddEquiv.ofBijective (ksTorsMap S E n) hι
    have htors : ∀ b : ellTorsion E (KS S) n,
        (Additive.toMul (f b) : twoPowUnits (KS S)) ^ (2 ^ n) = 1 := by
      intro b
      have hb : (2 ^ n : ℕ) • b = 0 := by
        apply Subtype.ext
        change (2 ^ n : ℕ) • (b : ellPoints E (KS S)) = 0
        rw [← natCast_zsmul]
        exact (Submodule.mem_torsionBy_iff _ _).mp b.2
      have h0 := congrArg f hb
      rw [map_nsmul, map_zero] at h0
      exact congrArg Additive.toMul h0
    let g : ellTorsion E Qbar n →+ Additive (rootsOfUnity (2 ^ n) Qbar) :=
      AddMonoidHom.mk' (fun Q => Additive.ofMul
        ⟨Units.map (KS S).val.toMonoidHom
          ((Additive.toMul (f (ι.symm Q)) : twoPowUnits (KS S)) : (KS S)ˣ), by
          rw [mem_rootsOfUnity, ← map_pow, ← Subgroup.coe_pow, htors, Subgroup.coe_one, map_one]⟩)
        (fun Q Q' => by
          apply rootVal_injective
          change muVal S (f (ι.symm (Q + Q'))) = muVal S (f (ι.symm Q)) * muVal S (f (ι.symm Q'))
          rw [map_add, map_add, muVal_add])
    obtain ⟨P, hP⟩ := hQ.2 g
    refine ⟨ι.symm P, AddMonoidHom.ext fun b => ?_⟩
    apply muVal_injective S
    change rootVal (eQ E n (ksTorsMap S E n (ι.symm P)) (ksTorsMap S E n b)) = muVal S (f b)
    have h1 : ksTorsMap S E n (ι.symm P) = P := ι.apply_symm_apply P
    have h3 : ι.symm (ksTorsMap S E n b) = b := ι.symm_apply_apply b
    rw [h1]
    unfold eQ
    rw [hP]
    change muVal S (f (ι.symm (ksTorsMap S E n b))) = muVal S (f b)
    rw [h3]

/-- **Galois equivariance**: `e(σa, σb) = σ e(a, b)` for `σ ∈ G_S`. -/
theorem eS_equivariant (n : ℕ) (σ : GS S) (a b : ellTorsion E (KS S) n) :
    eS hW h2 hgood n (ksGalTors S E n σ a) (ksGalTors S E n σ b) =
      muSMap S σ (eS hW h2 hgood n a b) := by
  apply muVal_injective S
  rw [muVal_eS, ksTorsMap_galQ, ksTorsMap_galQ, rootVal_eQ_galQ]
  exact AlgEquiv.liftNormal_commutes σ Qbar
    ((Additive.toMul (eS hW h2 hgood n a b) : twoPowUnits (KS S)) : (KS S)ˣ)

/-- **Level compatibility** (Milne, *Abelian Varieties*, Lemma 16.1):
`2 · e_{n+1}(a, a') = eₙ(2a, 2a')`. -/
theorem eS_levelCompat (n : ℕ) (a a' : ellTorsion E (KS S) (n + 1)) :
    2 • eS hW h2 hgood (n + 1) a a' =
      eS hW h2 hgood n (ellTorsionTransition E (KS S) n a) (ellTorsionTransition E (KS S) n a') := by
  apply muVal_injective S
  rw [muVal_two_nsmul, muVal_eS, muVal_eS]
  have hT : ∀ x : ellTorsion E (KS S) (n + 1),
      ksTorsMap S E n (ellTorsionTransition E (KS S) n x) =
        (ZInQ.Contrib.RC53Assist.DerivedKummerActual.WeilLevel.torsionMultiply
          (E.baseChange Qbar) (2 ^ n) 2 (ksTorsMap S E (n + 1) x) : ellTorsion E Qbar n) := by
    intro x
    apply Subtype.ext
    change WeierstrassCurve.Affine.Point.map (W' := E) (KS S).val (2 • (x : ellPoints E (KS S))) =
      2 • WeierstrassCurve.Affine.Point.map (W' := E) (KS S).val (x : ellPoints E (KS S))
    exact map_nsmul (WeierstrassCurve.Affine.Point.map (W' := E) (KS S).val) 2 _
  rw [hT, hT]
  have key := (ZInQ.Contrib.RC53Assist.DerivedKummerActual.WeilLevel.weilPairing_multiplication_transition
    (E.baseChange Qbar) (2 ^ n) 2 (two_pow_ne_zero n) (by norm_num)
    (ksTorsMap S E (n + 1) a) (ksTorsMap S E (n + 1) a')).symm
  have key' := congrArg (fun u : Qbarˣ => (u : Qbar)) key
  simp only [Units.val_pow_eq_pow_val] at key'
  unfold rootVal eQ
  exact key'

/-- The Weil pairing on `E[2ⁿ](K_S)` as `WeilPairingData`. -/
def eData (n : ℕ) : WeilPairingData S E n :=
  ⟨eS hW h2 hgood n, eS_bijective hW h2 hgood n, fun σ x y => eS_equivariant hW h2 hgood n σ x y⟩

end Good

/-- **Weil pairings on `E[2ⁿ](K_S)`** for an elliptic curve over `ℚ` with good reduction outside
`S ∋ 2`: a family of Galois-equivariant perfect pairings, compatible between levels, alternating
and skew-symmetric. -/
theorem exists_weilFamily {S : Finset ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic] (h2 : 2 ∈ S)
    (hE : GoodRedOutside S E) :
    ∃ e : (n : ℕ) → WeilPairingData S E n, WeilLevelCompat S E e ∧
      (∀ (n : ℕ) (a : (towerA S E n).obj.V), (e n).1 a a = 0) ∧
      ∀ (n : ℕ) (a b : (towerA S E n).obj.V), (e n).1 a b = -((e n).1 b a) := by
  obtain ⟨⟨W, hW⟩, hgood⟩ := hE
  exact ⟨eData hW h2 hgood, fun n a a' => eS_levelCompat hW h2 hgood n a a',
    fun n a => eS_self hW h2 hgood n a, fun n a b => eS_skew hW h2 hgood n a b⟩

/-- The Weil-pairing input of the Poonen–Rains statement `PRKummerAt`: at every level `n` there
is a family of Weil pairings alternating at level `n`. -/
theorem exists_weil_alternating {S : Finset ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h2 : 2 ∈ S) (hE : GoodRedOutside S E) (n : ℕ) :
    ∃ e' : (m : ℕ) → WeilPairingData S E m, ∀ a : (towerA S E n).obj.V, (e' n).1 a a = 0 := by
  obtain ⟨e, -, halt, -⟩ := exists_weilFamily h2 hE
  exact ⟨e, halt n⟩

theorem familyF_ne_zero {N : ℕ} (fam : BinaryFamily N) : familyF fam ≠ 0 := by
  intro h
  rw [familyF, Finset.lcm_eq_zero_iff] at h
  obtain ⟨x, -, hx⟩ := h
  have h0 : fam.h x = 0 := Int.natAbs_eq_zero.1 hx
  have hodd := fam.odd x
  rw [h0] at hodd
  simp at hodd

theorem two_mem_k16S (ℓ : ℕ) [NeZero ℓ] {N : ℕ} (fam : BinaryFamily N) :
    2 ∈ ZInQ.Contrib.MilneII29Printed.k16S (ellFamilyM ℓ fam) := by
  show 2 ∈ (2 * (3 * ℓ * familyF fam)).primeFactors
  rw [Nat.mem_primeFactors]
  exact ⟨Nat.prime_two, dvd_mul_right 2 _,
    mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero (NeZero.ne ℓ)) (familyF_ne_zero fam))⟩

/-- **The Weil-pairing row `WeilAVRow`** (Milne, *Abelian Varieties*, §16, for `E_ℓ`): at the prime
set of every admissible binary family outside which `E_ℓ` has good reduction, there is a family of
Galois-equivariant perfect Weil pairings on `E_ℓ[2ⁿ](K_S)`, compatible between levels and
skew-symmetric. -/
theorem weilAVRow (ℓ : ℕ) [NeZero ℓ] (N : ℕ) : WeilAVRow ℓ N := by
  intro fam hE
  have : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic :=
    ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic ℓ
  obtain ⟨e, hc, -, hskew⟩ := exists_weilFamily (two_mem_k16S ℓ fam) hE
  exact ⟨e, hc, hskew⟩

end ZInQKernel.OneProof.R16.WeilTransport
