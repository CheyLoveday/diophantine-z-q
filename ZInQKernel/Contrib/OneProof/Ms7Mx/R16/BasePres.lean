import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.Base77M
import ZInQKernel.Contrib.OneProof.Ms4Address.Support
import ZInQKernel.Contrib.OneProof.Ms7Mx.R16.QuadSplitFrob

/-!
# The presentation of the base datum from the moving character carrying the trace bounds

The base presentation (tex 3837–3862) over the rough companion field `K = ℚ(√k)` of a ring instance
`(h, k)`: the moving character is a genuine moving character carrying the trace bounds
(`GenuineFamilyMovingCharacterT`, tex 3686–3693), the stage supports are `S_{2N} ∪ S_h ∪ S_{r_s}`
(the support text), with the full `2`-power torsion of `E_K`, an actual conjugation, `√h` and the
moving units at each stage.

* `adjoin_gen_eq_top` (PROVED): `ℚ[√k] = ℚ(√k)`;
* `toEmptyQ` (definition): the moving character with no orientation primes;
* `presOfGT` (definition) and `presOfGT_supportText`, `presOfGT_r`, `presOfGT_cong`,
  `presOfGT_trace` (PROVED): the presentation, its support text, and its moving primes (those of
  the character, with the congruences and trace bounds);
* `JointGT` (data): the single joint witness — one moving character carrying the trace bounds at
  `c_E = cEE`, with its square root of `k` — shared by the presentation, the congruence row and
  the moving trace bound.

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQKernel.OneProof.R16.BasePres

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.TateWiring (quadField)
open ZInQ.Manuscript.RC.PrintsArith (Qbar)
open ZInQ.Manuscript.RC.Wiring (placesTwoN placesOf FamilyMovingCharacter expU)
open ZInQ.Contrib.OneProof.Ms4Address (pinnedSupport)
open ZInQ.Contrib.OneProof.Ms2Calibration (GenuineFamilyMovingCharacterT)
open ZInQKernel.OneProof.R16.QuadSplit (intPlaces_stable)

/-- **`ℚ[√k] = ℚ(√k)`.** PROVED. -/
theorem adjoin_gen_eq_top (s : Qbar) :
    Algebra.adjoin ℚ {(⟨s, IntermediateField.mem_adjoin_simple_self ℚ s⟩ : quadField s)} = ⊤ := by
  apply Subalgebra.map_injective (f := (quadField s).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, IntermediateField.range_val]
  exact (IntermediateField.adjoin_toSubalgebra {s}).symm

/-- **The moving character with no orientation primes.** Definition. -/
def toEmptyQ {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}
    (Ψ : FamilyMovingCharacter K ℓ Q) : FamilyMovingCharacter K ℓ ∅ where
  r := Ψ.r
  r_prime := Ψ.r_prime
  r_injective := Ψ.r_injective
  r_notQ := fun _ h => (Finset.notMem_empty _ h).elim
  r_not_twoN := Ψ.r_not_twoN
  Sr := Ψ.Sr
  Sr_finite := Ψ.Sr_finite
  Sr_r := Ψ.Sr_r
  ψ := Ψ.ψ
  ψ_open := Ψ.ψ_open
  twoN := Ψ.twoN
  placeR := Ψ.placeR
  placeR_over := Ψ.placeR_over
  inertia_onto := Ψ.inertia_onto
  orient := Ψ.orient
  orient_over := fun _ h => (Finset.notMem_empty _ h).elim
  orient_one := fun _ _ h => (Finset.notMem_empty _ h).elim
  orientBar := Ψ.orientBar
  orientBar_over := fun _ h => (Finset.notMem_empty _ h).elim
  orientBar_neg := fun _ _ h => (Finset.notMem_empty _ h).elim

/-- The stage supports are stable under every ring automorphism. -/
theorem pinnedSupport_stable {K : Type} [Field K] (ℓ : ℕ) (h : ℤ) (r : ℕ) (κ : K ≃+* K)
    (v w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal = Ideal.map (↑(NumberField.RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    (v ∈ pinnedSupport ℓ h (placesOf K (r : ℤ)) ↔ w ∈ pinnedSupport ℓ h (placesOf K (r : ℤ))) := by
  have h1 := intPlaces_stable ((2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel
    (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) : ℕ) : ℤ) κ v w hw
  have h2 := intPlaces_stable h κ v w hw
  have h3 := intPlaces_stable (r : ℤ) κ v w hw
  simp only [Int.cast_natCast] at h1 h3
  change ((((2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) : ℕ)
      : 𝓞 K) ∈ v.asIdeal ∨ (h : 𝓞 K) ∈ v.asIdeal) ∨ ((r : ℤ) : 𝓞 K) ∈ v.asIdeal) ↔
    ((((2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) : ℕ)
      : 𝓞 K) ∈ w.asIdeal ∨ (h : 𝓞 K) ∈ w.asIdeal) ∨ ((r : ℤ) : 𝓞 K) ∈ w.asIdeal)
  simp only [Int.cast_natCast] at h3 ⊢
  rw [h1, h2, h3]

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]

/-- **The base presentation** from a moving character carrying the trace bounds over
`K = ℚ(√k)` (tex 3837–3862). Definition. -/
def presOfGT {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) {s : Qbar}
    (hs : s ^ 2 = algebraMap ℚ Qbar r.k) {Q : Finset ℕ} {cE : ℕ}
    (G : GenuineFamilyMovingCharacterT (quadField s) ℓ Q cE)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf (quadField s) (G.r i)) (hℓ : 0 < ℓ)
    (h3ℓ : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
    ZInQ.Manuscript.MsEq35.RIPresentation ℓ r.h r.k :=
  haveI : NumberField (quadField s) := ZInQ.Contrib.CloudB3E1RingClass.quadField_numberField s
  haveI : NumberField.IsTotallyComplex (quadField s) :=
    ZInQ.Contrib.CloudB3E1RingClass.isTotallyComplex_quadField_of_neg (D := (r.k : ℚ))
      (by rw [hs])
      (by exact_mod_cast ZInQ.Contrib.OneProof.Ms7Mx.E6.ringInstance_k_neg r)
  { K := quadField s
    r := ⟨s, IntermediateField.mem_adjoin_simple_self ℚ s⟩
    hr := Subtype.ext (by
      change s ^ 2 = ((r.k : quadField s) : Qbar)
      rw [hs]; push_cast; rfl)
    hgen := adjoin_gen_eq_top s
    Ψ := toEmptyQ G.toFamily
    S₀ := fun i => pinnedSupport ℓ r.h (placesOf (quadField s) (G.r i))
    hSr := fun i => by
      change G.C.Sr (G.r i) ⊆ _
      rw [hex i]
      exact Set.subset_union_right
    full := fun i =>
      ZInQ.Contrib.OneProof.Ms4Address.hasFullTwoTorsion_pinned hℓ h3ℓ r.h _
    Cc := fun i => (ZInQ.Manuscript.RC.CoefModules.ActualConj.exists
      (ZInQ.Contrib.CloudB3E1RingClass.finrank_quadField_of_neg (D := (r.k : ℚ))
        (by rw [hs])
        (by exact_mod_cast ZInQ.Contrib.OneProof.Ms7Mx.E6.ringInstance_k_neg r))
      (fun κ v w hw => pinnedSupport_stable ℓ r.h (G.r i) κ v w hw)).choose
    sh := fun i => (ZInQ.Contrib.OneProof.Ms4Address.exists_sqrt_pinned (ℓ := ℓ)
      (ZInQ.Contrib.OneProof.Ms7Final.SweepA.ringInstance_h_ne_zero r)
      (placesOf (quadField s) (G.r i))).choose
    hs := fun i => (ZInQ.Contrib.OneProof.Ms4Address.exists_sqrt_pinned (ℓ := ℓ)
      (ZInQ.Contrib.OneProof.Ms7Final.SweepA.ringInstance_h_ne_zero r)
      (placesOf (quadField s) (G.r i))).choose_spec.1
    hs0 := fun i => (ZInQ.Contrib.OneProof.Ms4Address.exists_sqrt_pinned (ℓ := ℓ)
      (ZInQ.Contrib.OneProof.Ms7Final.SweepA.ringInstance_h_ne_zero r)
      (placesOf (quadField s) (G.r i))).choose_spec.2
    ψf := fun i i' => if h : i' = i then h ▸ expU i else 1
    hψf := fun i => by simp
    hψoff := fun i i' h => by simp [h]
    Pk := placesTwoN (quadField s) ℓ
    hPk := rfl }

section Props

variable {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
  (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) {s : Qbar}
  (hs : s ^ 2 = algebraMap ℚ Qbar r.k) {Q : Finset ℕ} {cE : ℕ}
  (G : GenuineFamilyMovingCharacterT (quadField s) ℓ Q cE)
  (hex : ∀ i, G.C.Sr (G.r i) = placesOf (quadField s) (G.r i)) (hℓ : 0 < ℓ)
  (h3ℓ : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
    q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))

/-- **The support text holds**: `S₀(s) = S_{2N} ∪ S_h ∪ S_{r_s}`. PROVED. -/
theorem presOfGT_supportText :
    ZInQ.Contrib.OneProof.Ms3Eq35.RISupportText (presOfGT r hs G hex hℓ h3ℓ) :=
  fun _ => rfl

/-- **The moving primes of the presentation are those of the character.** PROVED. -/
theorem presOfGT_r (i : ℕ) : (presOfGT r hs G hex hℓ h3ℓ).Ψ.r i = G.r i := rfl

/-- **The congruence row** `2^{2i} ∣ r_i − 1` for the presentation's moving primes. PROVED. -/
theorem presOfGT_cong (i : ℕ) : 2 ^ (2 * i) ∣ (presOfGT r hs G hex hℓ h3ℓ).Ψ.r i - 1 := by
  rw [presOfGT_r]
  have h := G.r_cong i
  have h1 : 1 ≤ G.r i := (G.r_prime i).one_le
  have : ((G.r i - 1 : ℕ) : ℤ) = (G.r i : ℤ) - 1 := by push_cast [Nat.cast_sub h1]; ring
  rw [← this] at h
  exact_mod_cast h

/-- **The trace bounds** at the presentation's moving primes. PROVED. -/
theorem presOfGT_trace (i : ℕ) :
    ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE ((presOfGT r hs G hex hℓ h3ℓ).Ψ.r i) :=
  G.r_trace i

end Props

/-- **The single joint witness** (G3 change record, condition 3): one moving character carrying the
trace bounds at `c_E = cEE`, over `K = ℚ(√k)` with its square root of `k`, whose inputs use that
square root (`hsq`, the hypothesis of the moving trace bound), with the exact moving supports. It
feeds the presentation (`presOfGT`), the congruence row and the moving trace bound. Definition
(data). -/
structure JointGT {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) (Q : Finset ℕ)
    (hS : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (hcm : ZInQ.Manuscript.RC.PrintsArith.CMjInteger) (hℓ : 0 < ℓ) where
  /-- the square root of `k` -/
  s : Qbar
  hs : s ^ 2 = algebraMap ℚ Qbar r.k
  /-- the moving character carrying the trace bounds at `c_E = cEE` -/
  G : GenuineFamilyMovingCharacterT (quadField s) ℓ Q
    (ZInQ.Contrib.OneProof.Ms2Calibration.cEE hS hcm hℓ)
  /-- its inputs use the square root `s` -/
  hsqrt : ∀ i, (G.I i).sqrtD = s
  /-- the exact moving supports -/
  hex : ∀ i, G.C.Sr (G.r i) = placesOf (quadField s) (G.r i)

namespace JointGT

variable {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
  {r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W} {Q : Finset ℕ}
  {hS : ZInQ.Manuscript.RC.PrintsArith.SerreThm3} {hcm : ZInQ.Manuscript.RC.PrintsArith.CMjInteger}
  {hℓ : 0 < ℓ}

/-- The presentation of the joint witness. Definition. -/
def P (J : JointGT r Q hS hcm hℓ)
    (h3ℓ : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
    ZInQ.Manuscript.MsEq35.RIPresentation ℓ r.h r.k :=
  presOfGT r J.hs J.G J.hex hℓ h3ℓ

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- The hypothesis `hsq` of the moving trace bound, from the joint witness. PROVED. -/
theorem hsq (J : JointGT r Q hS hcm hℓ) (i : ℕ) :
    (J.G.I i).sqrtD ^ 2 = algebraMap ℚ Qbar r.k := by
  rw [J.hsqrt i, J.hs]

end JointGT

end ZInQKernel.OneProof.R16.BasePres
