import ZInQKernel.Contrib.OneProof.K16ConcMilneDet

/-! # The twisted Tate action at an odd place: fixed by inertia and Frobenius implies fixed by decomposition

For the χ-twisted action `katoK16GenρT` of the local decomposition group `D` at an odd place on the 2-adic Tate
module, a vector fixed by the inertia subgroup and by the Frobenius lift is fixed by all of `D`.

The stabiliser of the vector modulo `2ⁿ` is an open subgroup (two-adic continuity of the action). It contains the
inertia subgroup and the Frobenius lift, so its image in `D ⧸ I ≃ Gal(Ω/𝔽_q)` is an open subgroup containing the
Frobenius, hence everything (`FiniteFieldGalois.exists_pow_apply_eq`). As the Tate module is 2-adically separated,
the vector is fixed.

Main result: `katoK16GenρT_fixed_of_inertia_frob`.
-/

set_option autoImplicit false

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16CoeffSheaf

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] katoOddPlaceFracAlgebra

/-- An open subgroup of the absolute Galois group of a finite field containing the Frobenius is everything. -/
theorem finiteFieldGal_eq_top_of_frobenius_mem (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω]
    [Algebra.IsSeparable k Ω] (V : Subgroup Gal(Ω/k)) (hV : IsOpen (V : Set Gal(Ω/k)))
    (hF : ZInQ.Contrib.FiniteFieldGalois.frobenius k Ω ∈ V) : V = ⊤ := by
  obtain ⟨L, hL, hLV⟩ := (krullTopology_mem_nhds_one_iff k Ω V).mp (hV.mem_nhds V.one_mem)
  rw [eq_top_iff]
  intro σ _
  obtain ⟨n, hn⟩ := ZInQ.Contrib.FiniteFieldGalois.exists_pow_apply_eq k Ω σ L
  have hmem : (ZInQ.Contrib.FiniteFieldGalois.frobenius k Ω ^ n)⁻¹ * σ ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [AlgEquiv.mul_apply, hn x hx, ← ZInQ.Contrib.FiniteFieldGalois.frobenius_pow_apply, ← AlgEquiv.mul_apply,
      inv_mul_cancel, AlgEquiv.one_apply]
  have e : σ = ZInQ.Contrib.FiniteFieldGalois.frobenius k Ω ^ n *
      ((ZInQ.Contrib.FiniteFieldGalois.frobenius k Ω ^ n)⁻¹ * σ) := by
    rw [mul_inv_cancel_left]
  rw [e]
  exact V.mul_mem (V.pow_mem hF n) (hLV hmem)

/-- A subgroup lifted from an open quotient: an open subgroup `H ≥ I` of `D` whose image in `D ⧸ I ≃ G` contains
an element `g₀` with the property that every open subgroup of `G` containing `g₀` is everything, is everything. -/
theorem eq_top_of_open_of_quotient {D G : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group G]
    [TopologicalSpace G] {I : Subgroup D} [I.Normal] (e : D ⧸ I ≃ₜ* G) {g₀ : G}
    (hG : ∀ V : Subgroup G, IsOpen (V : Set G) → g₀ ∈ V → V = ⊤) (H : Subgroup D) (hH : IsOpen (H : Set D))
    (hIH : I ≤ H) {Φ : D} (hΦ : Φ ∈ H) (hΦe : (Φ : D ⧸ I) = e.symm g₀) : H = ⊤ := by
  let V : Subgroup G := (H.map (QuotientGroup.mk' I)).comap e.symm.toMulEquiv.toMonoidHom
  have hVo : IsOpen (V : Set G) := by
    have h1 : IsOpen ((H.map (QuotientGroup.mk' I) : Subgroup (D ⧸ I)) : Set (D ⧸ I)) := by
      rw [Subgroup.coe_map, QuotientGroup.coe_mk']
      exact QuotientGroup.isOpenMap_coe _ hH
    exact h1.preimage e.symm.continuous
  have hV : V = ⊤ := hG V hVo (by
    change e.symm g₀ ∈ H.map (QuotientGroup.mk' I)
    rw [← hΦe]
    exact Subgroup.mem_map_of_mem _ hΦ)
  rw [eq_top_iff]
  intro δ _
  have hδ : e (δ : D ⧸ I) ∈ V := hV ▸ Subgroup.mem_top _
  change e.symm (e (δ : D ⧸ I)) ∈ H.map (QuotientGroup.mk' I) at hδ
  rw [ContinuousMulEquiv.symm_apply_apply] at hδ
  obtain ⟨h, hh, hhδ⟩ := Subgroup.mem_map.mp hδ
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq] at hhδ
  have e2 : δ = h * (h⁻¹ * δ) := by rw [mul_inv_cancel_left]
  rw [e2]
  exact H.mul_mem hh (hIH hhδ)

theorem addMonoidEnd_mul_apply {T : Type} [AddCommGroup T] (f g : AddMonoid.End T) (x : T) :
    (f * g) x = f (g x) :=
  rfl

/-- The stabiliser of `t` modulo `2ⁿ` for an action by additive endomorphisms. -/
def stabModTwoPow {D T : Type} [Group D] [AddCommGroup T] (ρ : D →* AddMonoid.End T) (t : T) (n : ℕ) :
    Subgroup D where
  carrier := {g | ρ g t - t ∈ ZInQ.Contrib.K16LocalCone.twoPowSub T n}
  one_mem' := by
    show ρ 1 t - t ∈ ZInQ.Contrib.K16LocalCone.twoPowSub T n
    rw [map_one, AddMonoid.End.coe_one, id_eq, sub_self]
    exact zero_mem _
  mul_mem' := by
    intro g g' hg hg'
    show ρ (g * g') t - t ∈ ZInQ.Contrib.K16LocalCone.twoPowSub T n
    have hmap : ∀ x ∈ ZInQ.Contrib.K16LocalCone.twoPowSub T n,
        ρ g x ∈ ZInQ.Contrib.K16LocalCone.twoPowSub T n := by
      intro x hx
      obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.mp hx
      exact AddMonoidHom.mem_range.mpr ⟨ρ g y, by rw [nsmulAddMonoidHom_apply, nsmulAddMonoidHom_apply, map_nsmul]⟩
    have e : ρ (g * g') t - t = ρ g (ρ g' t - t) + (ρ g t - t) := by
      rw [map_mul, addMonoidEnd_mul_apply, map_sub]
      abel
    rw [e]
    exact add_mem (hmap _ hg') hg
  inv_mem' := by
    intro g hg
    show ρ g⁻¹ t - t ∈ ZInQ.Contrib.K16LocalCone.twoPowSub T n
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.mp hg
    have e : ρ g⁻¹ t - t = -(ρ g⁻¹ (ρ g t - t)) := by
      rw [map_sub, ← addMonoidEnd_mul_apply, ← map_mul, inv_mul_cancel, map_one, AddMonoid.End.coe_one, id_eq]
      abel
    rw [e, ← hy, nsmulAddMonoidHom_apply, map_nsmul]
    exact neg_mem (AddMonoidHom.mem_range.mpr ⟨ρ g⁻¹ y, nsmulAddMonoidHom_apply _ _⟩)

/-- The 2-adic Tate module is 2-adically separated. -/
theorem ellTate_eq_zero_of_mem_twoPowSub {E : WeierstrassCurve ℚ} {x : ellTate E Qb}
    (hx : ∀ n, x ∈ ZInQ.Contrib.K16LocalCone.twoPowSub (ellTate E Qb) n) : x = 0 := by
  refine TauCeti.TateModule.ext fun k => ?_
  obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.mp (hx k)
  have h0 : PadicInt.toZModPow k ((2 ^ k : ℕ) : ℤ_[2]) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  rw [map_zero, nsmulAddMonoidHom_apply, ← Nat.cast_smul_eq_nsmul ℤ_[2], TauCeti.TateModule.proj_smul, h0,
    zero_smul]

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

/-- **Fixed by inertia and Frobenius ⇒ fixed by the decomposition group**, for the twisted Tate action. -/
theorem katoK16GenρT_fixed_of_inertia_frob (E : WeierstrassCurve ℚ) (s : Qb) {h : ℚ} (hs : s ^ 2 = ↑h)
    (hs0 : s ≠ 0) (v : ↑(oddClosedSupport ℚ M)) (t : ellTate E Qb)
    (hI : ∀ σ ∈ katoOddPlaceI ℚ v (Ω v) (Ω' v), katoK16GenρT Ω Ω' E (quadChar s hs hs0) v σ t = t)
    (hΦ : katoK16GenρT Ω Ω' E (quadChar s hs hs0) v (katoK16GenΦ Ω Ω' v) t = t)
    (δ : ↥(katoOddPlaceD ℚ v (Ω v) (Ω' v))) :
    katoK16GenρT Ω Ω' E (quadChar s hs hs0) v δ t = t := by
  have hcont := katoK16GenρT_cont (Ω := Ω) (Ω' := Ω') E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) v
  refine sub_eq_zero.mp (ellTate_eq_zero_of_mem_twoPowSub fun n => ?_)
  have hH := eq_top_of_open_of_quotient (katoOddPlaceQuotientInertiaEquiv ℚ v (Ω v) (Ω' v))
    (finiteFieldGal_eq_top_of_frobenius_mem _ _)
    (stabModTwoPow (katoK16GenρT Ω Ω' E (quadChar s hs hs0) v) t n) (hcont n t)
    (fun σ hσ => by
      show katoK16GenρT Ω Ω' E (quadChar s hs hs0) v σ t - t ∈
        ZInQ.Contrib.K16LocalCone.twoPowSub (ellTate E Qb) n
      rw [hI σ hσ, sub_self]
      exact zero_mem _)
    (Φ := katoK16GenΦ Ω Ω' v)
    (by
      show katoK16GenρT Ω Ω' E (quadChar s hs hs0) v (katoK16GenΦ Ω Ω' v) t - t ∈
        ZInQ.Contrib.K16LocalCone.twoPowSub (ellTate E Qb) n
      rw [hΦ, sub_self]
      exact zero_mem _)
    (ZInQ.Contrib.K16LocalCone.k16PlaceFrobLift_mk ℚ v (Ω v) (Ω' v))
  have hδ : δ ∈ stabModTwoPow (katoK16GenρT Ω Ω' E (quadChar s hs hs0) v) t n := hH ▸ Subgroup.mem_top δ
  exact hδ

end ZInQ.Manuscript.RC.KatoSupport
