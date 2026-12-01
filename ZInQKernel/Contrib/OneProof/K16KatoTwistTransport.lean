import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Transport along a semilinear bijection (generic)

For a ring automorphism `α` of a commutative ring `A` and an additive bijection `G : M ≃+ N` with
`G (r • x) = α r • G x`:

* `isTorsionFree_of_semilinear` (PROVED): `N` torsion-free ⇒ `M` torsion-free;
* `rationalFree_of_semilinear` (PROVED): for `s` with `α s = s` (e.g. `s = 2`), if
  `N[1/s] ≃ A[1/s]` as `A[1/s]`-modules then `M[1/s] ≃ A[1/s]`.

No local instances.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

section Transport

variable {A : Type*} [CommRing A] {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N]
  [Module A N]

theorem isRegular_ringEquiv (α : A ≃+* A) {r : A} (hr : IsRegular r) : IsRegular (α r) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩
  · apply α.symm.injective
    apply hr.1
    have := congrArg α.symm h
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  · apply α.symm.injective
    apply hr.2
    have := congrArg α.symm h
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this

/-- **Torsion-freeness transports back along a semilinear bijection** (PROVED). -/
theorem isTorsionFree_of_semilinear (α : A ≃+* A) (G : M ≃+ N)
    (hG : ∀ (r : A) (x : M), G (r • x) = α r • G x) [h : Module.IsTorsionFree A N] :
    Module.IsTorsionFree A M := by
  refine ⟨fun r hr x y hxy => G.injective ?_⟩
  apply h.isSMulRegular (isRegular_ringEquiv α hr)
  change α r • G x = α r • G y
  rw [← hG, ← hG]
  exact congrArg G hxy

variable (s : A)

theorem powers_fixed (α : A ≃+* A) (hs : α s = s) (t : A) (ht : t ∈ Submonoid.powers s) :
    α t = t := by
  obtain ⟨k, rfl⟩ := ht
  rw [map_pow, hs]

/-- The localization of a semilinear bijection at the powers of a fixed element. -/
def locMap (α : A ≃+* A) (hs : α s = s) (G : M ≃+ N)
    (hG : ∀ (r : A) (x : M), G (r • x) = α r • G x) :
    LocalizedModule (Submonoid.powers s) M → LocalizedModule (Submonoid.powers s) N :=
  fun z => z.liftOn (fun p => LocalizedModule.mk (G p.1) p.2) (by
    rintro ⟨m, t⟩ ⟨m', t'⟩ ⟨u, hu⟩
    have hGS : ∀ (v : Submonoid.powers s) (x : M), G (v • x) = v • G x := fun v x => by
      rw [Submonoid.smul_def, hG, powers_fixed s α hs v v.2, ← Submonoid.smul_def]
    refine LocalizedModule.mk_eq.2 ⟨u, ?_⟩
    have := congrArg G hu
    simp only [hGS] at this
    exact this)

theorem locMap_mk (α : A ≃+* A) (hs : α s = s) (G : M ≃+ N)
    (hG : ∀ (r : A) (x : M), G (r • x) = α r • G x) (m : M) (t : Submonoid.powers s) :
    locMap s α hs G hG (LocalizedModule.mk m t) = LocalizedModule.mk (G m) t := rfl

theorem locMap_inv (α : A ≃+* A) (hs : α s = s) (G : M ≃+ N)
    (hG : ∀ (r : A) (x : M), G (r • x) = α r • G x)
    (hs' : α.symm s = s) (hG' : ∀ (r : A) (y : N), G.symm (r • y) = α.symm r • G.symm y)
    (z : LocalizedModule (Submonoid.powers s) M) :
    locMap s α.symm hs' G.symm hG' (locMap s α hs G hG z) = z := by
  induction z using LocalizedModule.induction_on with
  | h m t => rw [locMap_mk, locMap_mk, AddEquiv.symm_apply_apply]

/-- The ring automorphism of `A[1/s]` induced by `α`. -/
def locRing (α : A ≃+* A) (hs : α s = s) : Localization.Away s ≃+* Localization.Away s :=
  IsLocalization.ringEquivOfRingEquiv (Localization.Away s) (Localization.Away s) α (by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      change α y ∈ Submonoid.powers s
      rw [powers_fixed s α hs y hy]
      exact hy
    · intro ht
      exact ⟨t, ht, powers_fixed s α hs t ht⟩)

theorem locRing_mk (α : A ≃+* A) (hs : α s = s) (r : A) (t : Submonoid.powers s) :
    locRing s α hs (Localization.mk r t) = Localization.mk (α r) t := by
  rw [Localization.mk_eq_mk', locRing, IsLocalization.ringEquivOfRingEquiv_mk']
  congr 1
  exact Subtype.ext (powers_fixed s α hs t t.2)

theorem locMap_smul (α : A ≃+* A) (hs : α s = s) (G : M ≃+ N)
    (hG : ∀ (r : A) (x : M), G (r • x) = α r • G x) (a : Localization.Away s)
    (z : LocalizedModule (Submonoid.powers s) M) :
    locMap s α hs G hG (a • z) = locRing s α hs a • locMap s α hs G hG z := by
  induction a using Localization.induction_on with
  | H y =>
    induction z using LocalizedModule.induction_on with
    | h m t' =>
      rw [LocalizedModule.mk_smul_mk, locMap_mk, locMap_mk, locRing_mk, LocalizedModule.mk_smul_mk,
        hG]

/-- **Free of rank one after inverting `s` transports back** (PROVED). -/
theorem rationalFree_of_semilinear (α : A ≃+* A) (hs : α s = s) (G : M ≃+ N)
    (hG : ∀ (r : A) (x : M), G (r • x) = α r • G x)
    (e : LocalizedModule (Submonoid.powers s) N ≃ₗ[Localization.Away s] Localization.Away s) :
    Nonempty (LocalizedModule (Submonoid.powers s) M ≃ₗ[Localization.Away s]
      Localization.Away s) := by
  have hs' : α.symm s = s := by rw [RingEquiv.symm_apply_eq, hs]
  have hG' : ∀ (r : A) (y : N), G.symm (r • y) = α.symm r • G.symm y := fun r y => by
    apply G.injective
    rw [AddEquiv.apply_symm_apply, hG, RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  let L := locMap s α hs G hG
  let L' := locMap s α.symm hs' G.symm hG'
  have hLL' : ∀ z, L' (L z) = z := locMap_inv s α hs G hG hs' hG'
  have hL'L : ∀ w, L (L' w) = w := fun w => by
    have := locMap_inv s α.symm hs' G.symm hG' (by rwa [RingEquiv.symm_symm])
      (fun r x => by rw [AddEquiv.symm_symm, RingEquiv.symm_symm]; exact hG r x) w
    simpa only [RingEquiv.symm_symm, AddEquiv.symm_symm] using this
  have hLinj : Function.Injective L := fun z z' h => by rw [← hLL' z, ← hLL' z', h]
  let b := e.symm 1
  let x := L' b
  let f : Localization.Away s →ₗ[Localization.Away s]
      LocalizedModule (Submonoid.powers s) M := LinearMap.toSpanSingleton _ _ x
  have hLx : L x = b := hL'L b
  have hLa : ∀ a, L (f a) = locRing s α hs a • b := fun a => by
    change L (a • x) = _
    exact (locMap_smul s α hs G hG a x).trans (congrArg (locRing s α hs a • ·) hLx)
  have heb : ∀ c, e (c • b) = c := fun c => by
    rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hf : Function.Bijective f := by
    constructor
    · intro a a' h
      have h2 := congrArg (fun z => e (L z)) h
      simp only [hLa, heb] at h2
      exact (locRing s α hs).injective h2
    · intro z
      refine ⟨(locRing s α hs).symm (e (L z)), hLinj ?_⟩
      rw [hLa, RingEquiv.apply_symm_apply]
      apply e.injective
      rw [heb]
  exact ⟨(LinearEquiv.ofBijective f hf).symm⟩

end Transport

end ZInQ.Contrib.K16KatoTwist
