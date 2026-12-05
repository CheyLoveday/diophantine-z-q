import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPGlue
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.LocInvNC

/-!
# S2-OP: a3-ii's `datU` (the old-place contractions off `(t)`), and MovingDataP at `dat`

Manuscript `diophantine_zq.tex`, tex 3756–3763: off `(t)`, the active places contribute the
inertia contraction with `c = −1` (scalar `4`) and the moving places the inertia contraction with
`c − 1 = X · w` exactly (scalar `X² w²`), using `χ_{h_x}(σ) = 1` at the moving places (`√h_x` is
unramified at `v ∤ 2 h_x`).

* **`dat_hcX`** (MovingDataP): at a moving place, the `MovingData` of `dat` has
  `c − 1 = mk (X · w)` with `w ∈ Λ` a unit;
* **`datU`**: a3-ii's `datU : ∀ s' v, v ∉ placesTwoN → LocPlaceU N s' v`.

The moving-place `datT` is the S2-datT line's (split by the integrator); the active-place `datT` is
a3-ii's `LocPlaceT.ofActive` applied to `dat`'s `ActiveData`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageIdeal Lambda)
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms4Address (pinnedSupport exists_sqrt_pinned)
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (ActiveData MovingData LocPlaceU)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} {N : NoChainPres C D F x Ψ}

omit [(Ecurve ℓ).IsElliptic] in
/-- The pinned support of `h_x` (no moving primes) sits inside `S₀(s)`. -/
theorem pinned_subset_S₀ (s : ℕ) : pinnedSupport ℓ (F.h x) ∅ ⊆ N.S₀ s := by
  show placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ ∅ ⊆ _
  rw [N.hS₀ s]
  exact Set.union_subset_union_right _ (Set.empty_subset _)

omit [(Ecurve ℓ).IsElliptic] in
/-- A moving place is outside the pinned support of `h_x`. -/
theorem moving_not_mem_pinned (I : DatInputs (C := C) (x := x) (Ψ := Ψ)) {s' : ℕ}
    (v : Places C.K (N.S₀ (s' + 1))) (h2N : v.1 ∉ placesTwoN C.K ℓ)
    (hA : ¬ IsActive (N := N) v) : v.1 ∉ pinnedSupport (K := C.K) ℓ (F.h x) ∅ := by
  show v.1 ∉ placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ ∅
  simp only [Set.union_empty, Set.mem_union, not_or]
  refine ⟨h2N, fun hh => I.hdisj (s' + 1) v.1 hh ?_⟩
  rw [I.hex]
  exact moving_of_not_active I v h2N hA

/-- **MovingDataP at `dat`**: at a moving place, `c − 1 = mk (X · w)` with `w ∈ Λ` a unit. -/
theorem dat_hcX (I : DatInputs (C := C) (x := x) (Ψ := Ψ)) {s' : ℕ}
    (v : Places C.K (N.S₀ (s' + 1))) (h2N : v.1 ∉ placesTwoN C.K ℓ) {M : MovingData N s' v}
    (h : dat I s' v h2N = Sum.inr M) :
    ∃ w : Lambda, IsUnit w ∧
      M.c - 1 = Ideal.Quotient.mk (stageIdeal (s' + 1)) (PowerSeries.X * w) := by
  unfold dat at h
  split_ifs at h with hA
  obtain rfl := Sum.inr_injective h
  refine movingData_hcX N _ ?_ ?_
  · rw [xi_locMap N]
    exact psi_odd_moving' Ψ (by omega) I.hdeg (I.Cc (s' + 1)) (I.hκ (s' + 1)) (I.hconj (s' + 1))
      (moving_of_not_active I v h2N hA)
      (exists_triple I v h2N).choose_spec.choose_spec.choose_spec (two_not_mem_of_not_twoN h2N)
  exact quadChar_eq_one_of_unram (pinned_subset_S₀ (s' + 1)) _ _ _
    (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) ∅).choose
    (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) ∅).choose_spec.1
    (moving_not_mem_pinned I v h2N hA) _
    (exists_triple I v h2N).choose_spec.choose_spec.choose_spec.mem_inertia

/-- **a3-ii's `datU`**: the old-place contraction off `(t)` at every old place `v ∤ 2N`. -/
noncomputable def datU (I : DatInputs (C := C) (x := x) (Ψ := Ψ)) (s' : ℕ)
    (v : Places C.K (N.S₀ (s' + 1))) (h2N : v.1 ∉ placesTwoN C.K ℓ) : LocPlaceU N s' v :=
  match h : dat I s' v h2N with
  | .inl A => LocPlaceU.ofActive A
  | .inr M => LocPlaceU.ofMoving M (dat_hcX I v h2N h).choose (dat_hcX I v h2N h).choose_spec.1
      (dat_hcX I v h2N h).choose_spec.2

/-! ### Non-vacuity: `DatInputs` from the no-chain inputs -/

omit [(Ecurve ℓ).IsElliptic] in
/-- `r_s ∤ h_x` at the level of places: a place dividing `h_x` is not above `r_s`. -/
theorem placesOf_h_disjoint_r {S : Finset ℕ} {k : ℤ} (hF : F.Admissible S k)
    {r : ℕ} (hr : r.Prime) (hrQ : r ∉ F.Q) {v : HeightOneSpectrum (𝓞 C.K)}
    (hv : v ∈ placesOf C.K (F.h x)) : v ∉ placesOf C.K (r : ℤ) := by
  intro hvr
  obtain ⟨q, hq, -, hqv⟩ := exists_lam_of_mem_placesOf (K := C.K) x hv
  have hne : q ≠ r := fun h => hrQ (h ▸ hq)
  have hcop : IsCoprime (q : ℤ) (r : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hF q hq).1 hr).mpr hne)
  obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom (𝓞 C.K))
  have h1 : (1 : 𝓞 C.K) ∈ v.asIdeal := by
    rw [← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hqv) (Ideal.mul_mem_left _ _ hvr)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

omit [(Ecurve ℓ).IsElliptic] in
/-- The pinned support with `h = 1` and no moving primes is inside `placesTwoN`. -/
theorem pinned_one_subset : pinnedSupport (K := C.K) ℓ 1 ∅ ⊆ placesTwoN C.K ℓ := by
  intro w hw
  rcases hw with (hw | hw) | hw
  · exact hw
  · have h1 : (((1 : ℤ) : 𝓞 C.K)) ∈ w.asIdeal := hw
    rw [Int.cast_one] at h1
    exact absurd ((Ideal.eq_top_iff_one _).mpr h1) w.isPrime.ne_top
  · exact hw.elim

/-- **Non-vacuity of `DatInputs`**: every field comes from the no-chain inputs, the counted
`IwasawaGenerators`, and the non-triviality of the restricted conjugations. -/
noncomputable def DatInputs.ofNoChainInputs {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : ZInQ.Contrib.OneProof.Ms7Mx.E9.NoChainInputs (D := D) (x := x) G)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators)
    (hκ : ∀ s, (I.conjOnSr s).κ ≠ RingEquiv.refl C.K) :
    DatInputs (C := C) (x := x) (Ψ := G.toFamily) where
  hI := hI
  S := D.S
  k := D.kfin
  hF := I.hF
  hsplit := fun q hq => orient_mul_orientBar_genuine G hq
  hex := I.hex
  hdisj := fun s v hv hvS => placesOf_h_disjoint_r I.hF (G.r_prime s) (G.r_notQ s) hv
    (by rw [← I.hex s]; exact hvS)
  S' := pinnedSupport ℓ 1 ∅
  full' := ZInQ.Contrib.OneProof.Ms4Address.hasFullTwoTorsion_pinned I.hℓ I.hN 1 ∅
  hS' := pinned_one_subset
  hdeg := I.h2
  Cc := I.conjOnSr
  hκ := hκ
  hconj := fun s g => I.hconj s (I.conjOnSr s) (hκ s) g

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP
