import ZInQKernel.Contrib.OneProof.RC.Wiring.InnerLimitFamilyPinBinding
import ZInQKernel.Contrib.OneProof.RC.KSplit.Ap
import ZInQKernel.Contrib.OneProof.MsCalibration.MovingPrime

/-!
# The moving primes with the congruence and the trace bound built in

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-moving-character` (tex 3500–3702).

The manuscript chooses the moving prime `r` by finite Chebotarev in the Frobenius class of one
actual Galois element `σ` (tex 3686–3693): `σ` fixes `F_∞ = K(μ_{2^∞})`, carries the prescribed
radical multipliers (4.4a), and by Serre's open image theorem, the subgroup (4.4c) and the trace
escape (4.4d) it satisfies `v₂(2 ± tr ρ_T(σ)) ≤ c_E` with `c_E = 16 d + 21`. With
`B' ≥ max(B, n)`, `B' > c_E`, the prime `r` satisfies `r ≡ 1 (mod 2^{B'})` and
`v₂(2 ± a_r) ≤ c_E`, `v₂(1 ± a_r + r) ≤ c_E`.

The tree proves this construction as `moving_character_ecurve_genuineS` (from the print
`SerreThm3`, the integrality of CM `j`-invariants `CMjInteger`, and the Frobenius trace identity
`FrobeniusTrace`; the subgroup (4.4c), the trace escape (4.4d) and Chebotarev are proved there).
The family's moving character `GenuineFamilyMovingCharacter.ofInputs` uses it with `B = 0` and
drops the trace bounds. Here the same construction is run with `B = 2i` at stage `i`
(the manuscript's `B' ≥ n = 2i`) and every bound is kept:

* `cEE hS hcm hℓ` (definition): the constant `c_E = 16 d + 21` of the fixed Tate image of
  `E_ℓ`; it depends only on the curve, not on `K`, the stage, or the active list (tex 3509–3511).
* `moving_character_genuine_factoredT` (PROVED): `moving_character_genuine_factored` with the
  congruence `2^B ∣ r − 1` and the four bounds `2^{c_E+1} ∤ 2 ± a_r`, `2^{c_E+1} ∤ 1 ± a_r + r`
  kept (here `a_r` is the coefficient `L(E_ℓ, ·)` at `r`).
* `IsGenuineMovingPrimeT`, `exists_genuineMovingPrimesT` (definition, PROVED): stage-`i` moving
  primes with `2^{2i} ∣ r_i − 1` and the bounds, injective in `i`.
* `GenuineFamilyMovingCharacterT K ℓ Q cE` (structure): the family's moving character with the
  congruence and the four bounds as fields; `GenuineFamilyMovingCharacterT.ofInputs` (definition):
  built from the same inputs as `GenuineFamilyMovingCharacter.ofInputs`, with `c_E = cEE`.
* `GenuineFamilyMovingCharacterT.pres` (PROVED, `Nonempty`): a ring-class presentation datum at
  every moving prime. It comes from the inputs' `frob_kummer` at a Frobenius element fixing `√D`
  (part of `GoodPrime`) and the congruence `2^{2i} ∣ r_i − 1`, which the construction supplies.
  This is not circular: the congruence is chosen by Chebotarev (tex 3686–3689), not read off a
  presentation.
* `aTrace_eq_LFunction` (PROVED): for `r ∤ 6ℓ`, the point count `a_r = r + 1 − #E(𝔽_r)` of the
  calibration is the coefficient `L(E_ℓ, ·)` at `r`.
* `GenuineFamilyMovingCharacterT.movingTraceBound` (PROVED): `MovingTraceBound ℓ (r i) c_E` at
  every stage, given that the primes of `3ℓ` divide `2N`.

Kind: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap)
open ZInQ.Manuscript.RC.TateWiring (GoodPrime FrobeniusTrace)
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Manuscript.RC.GlueSweep.Tate (moving_character_ecurve_genuineS tateImageEcurveS)
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

variable {K : Type} [Field K] [NumberField K]

/-- **The trace constant `c_E = 16 d + 21` of `E_ℓ`** (tex 3509–3511, 3633–3634): `d` is the
level of the congruence subgroup contained in the fixed Tate image (Serre's open image).
Kind: definition. -/
def cEE (hS : SerreThm3) (hcm : CMjInteger) {ℓ : ℕ} (hℓ : 0 < ℓ) : ℕ :=
  ZInQ.Manuscript.RC.Moving.cE (tateImageEcurveS hS hcm hℓ).d

/-- **The four trace bounds at `r`** (tex 3509–3511, 3689–3693): `2^{c_E+1}` divides none of
`2 + a_r`, `2 − a_r`, `1 + a_r + r`, `1 − a_r + r`, with `a_r` the coefficient of `L(E_ℓ, ·)` at
`r`. Kind: definition. -/
def TraceBounds (ℓ cE r : ℕ) : Prop :=
  ¬ (2 : ℤ) ^ (cE + 1) ∣ 2 + (Ecurve ℓ).LFunction r ∧
    ¬ (2 : ℤ) ^ (cE + 1) ∣ 2 - (Ecurve ℓ).LFunction r ∧
    ¬ (2 : ℤ) ^ (cE + 1) ∣ 1 + (Ecurve ℓ).LFunction r + r ∧
    ¬ (2 : ℤ) ^ (cE + 1) ∣ 1 - (Ecurve ℓ).LFunction r + r

section Factored

variable {s : ℕ} {C : RingClassSetup K s} {n ℓ : ℕ}

/-- **The genuine moving character through the ring class field, with the congruence and the
trace bounds kept** (tex 3500–3511, 3662–3693): as `moving_character_genuine_factored`, and in
addition the four bounds `TraceBounds ℓ c_E r` with `c_E = cEE`. Kind: PROVED. -/
theorem moving_character_genuine_factoredT (I : GenuineMovingInputs (Ecurve ℓ) n C)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (P : Set (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ v ∈ P, ∃ j, I.over2N j ∧ (v = C.𝔭 j ∨ v = C.𝔭bar j)) (B : ℕ) (S : Finset ℕ) :
    ∃ r : ℕ, r ∉ S ∧ r.Prime ∧ GoodPrime (Ecurve ℓ) I.sqrtD I.Sexc r ∧
      (2 : ℤ) ^ B ∣ (r : ℤ) - 1 ∧ TraceBounds ℓ (cEE hS hcm hℓ) r ∧
      ∃ ξ₀ : Additive (setupGal C r) →+ ZMod (2 ^ n),
        (∀ y : ZMod (2 ^ n), ∃ σ ∈ TauCeti.inertiaSubgroup ((C.placeR r).adicCompletion K),
          genuinePsi C r n ξ₀ (locMap K (C.Sr r) (C.placeR r) σ) = Multiplicative.ofAdd y) ∧
        (∀ v ∈ P, ∀ σ : Gloc K v, genuinePsi C r n ξ₀ (locMap K (C.Sr r) v σ) = 1) ∧
        (∀ j, I.act j → ∀ φ : Gloc K (C.𝔭 j),
          TauCeti.IsArithFrobeniusLift ((C.𝔭 j).adicCompletion K) φ →
            genuinePsi C r n ξ₀ (locMap K (C.Sr r) (C.𝔭 j) φ) = Multiplicative.ofAdd 1) ∧
        (∀ j, I.act j → ∀ φ : Gloc K (C.𝔭bar j),
          TauCeti.IsArithFrobeniusLift ((C.𝔭bar j).adicCompletion K) φ →
            genuinePsi C r n ξ₀ (locMap K (C.Sr r) (C.𝔭bar j) φ) =
              Multiplicative.ofAdd (-1)) := by
  obtain ⟨r, hrS, hrp, hgood, hr1, ξ0, hin, h2N, hact, hb1, hb2, hb3, hb4, -⟩ :=
    moving_character_ecurve_genuineS hS hcm hℓ hT I.toMovingDataK B S
  have hgood' : GoodPrime (Ecurve ℓ) I.sqrtD I.Sexc r := hgood
  let res := ringClassRes (max r 1) (max_one_ne_zero r) (C.Sr r) (C.hSr r)
  let ξ0' : Additive (setupGal C r) →+ ZMod (2 ^ n) := ξ0
  have hξ : ∀ g, genuinePsi C r n ξ0' g =
      Multiplicative.ofAdd (ξ0' (Additive.ofMul (res g))) := fun _ => rfl
  refine ⟨r, hrS, hrp, hgood', hr1, ⟨hb1, hb2, hb3, hb4⟩, ξ0', ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨z, hz, hzy⟩ := hin y
    obtain ⟨σ, hσ, hσz⟩ := (show Additive.toMul z ∈ inertiaGal (max r 1) (max_one_ne_zero r)
      (C.Sr r) (C.hSr r) (C.placeR r) from hz)
    refine ⟨σ, hσ, ?_⟩
    rw [hξ, ← hzy]
    exact congrArg (fun w => Multiplicative.ofAdd (ξ0' (Additive.ofMul w))) hσz
  · intro v hv σ
    obtain ⟨j, hj, hvj⟩ := hP v hv
    have hz : Additive.ofMul (res (locMap K (C.Sr r) v σ)) ∈
        setupDecomp C r j ⊔ setupDecompBar C r j := by
      rcases hvj with rfl | rfl
      · exact AddSubgroup.mem_sup_left (show Additive.toMul (Additive.ofMul _) ∈ _ from ⟨σ, rfl⟩)
      · exact AddSubgroup.mem_sup_right (show Additive.toMul (Additive.ofMul _) ∈ _ from ⟨σ, rfl⟩)
    rw [hξ]
    change Multiplicative.ofAdd (ξ0 _) = 1
    rw [h2N j hj _ hz]
    rfl
  · intro j hj φ hφ
    have hnm := (I.not_mem hgood' j).1
    have h1 := locGal_frobeniusLift (max r 1) (max_one_ne_zero r) (C.Sr r) (C.hSr r) (C.𝔭 j) hnm
      (primeToIdeal _ _ (C.𝔭 j) hnm) rfl hφ
    rw [hξ]
    congr 1
    have h2 : Additive.ofMul (res (locMap K (C.Sr r) (C.𝔭 j) φ)) = I.toMovingDataK.q r j := by
      change Additive.ofMul (locGal _ _ _ _ (C.𝔭 j) φ) = setupQ C r j
      rw [setupQ_eq hnm, h1]
    rw [h2]
    exact (hact j hj).1
  · intro j hj φ hφ
    have hnm := (I.not_mem hgood' j).2
    have h1 := locGal_frobeniusLift (max r 1) (max_one_ne_zero r) (C.Sr r) (C.hSr r) (C.𝔭bar j)
      hnm (primeToIdeal _ _ (C.𝔭bar j) hnm) rfl hφ
    rw [hξ]
    congr 1
    have h2 : Additive.ofMul (res (locMap K (C.Sr r) (C.𝔭bar j) φ)) =
        I.toMovingDataK.qbar r j := by
      change Additive.ofMul (locGal _ _ _ _ (C.𝔭bar j) φ) = setupQbar C r j
      rw [setupQbar_eq hnm, h1]
    rw [h2]
    exact (hact j hj).2

end Factored

section Primes

variable {s ℓ : ℕ}

/-- **A moving prime at stage `i` with the congruence and the trace bounds** (tex 3500–3511,
3686–3698): `IsGenuineMovingPrime`, together with `2^{2i} ∣ x − 1` and `TraceBounds ℓ c_E x`.
Kind: definition. -/
def IsGenuineMovingPrimeT (C : RingClassSetup K s)
    (I : ∀ i, GenuineMovingInputs (Ecurve ℓ) (2 * i) C) (Q : Finset ℕ) (cE i x : ℕ) : Prop :=
  IsGenuineMovingPrime C I Q i x ∧ (2 : ℤ) ^ (2 * i) ∣ (x : ℤ) - 1 ∧ TraceBounds ℓ cE x

/-- **The moving primes of the family, with the congruence and the trace bounds**
(tex 3686–3698, 4269–4272): at stage `i`, `moving_character_genuine_factoredT` with `B = 2i`
(the manuscript's `B' ≥ n`), the places above `2N` and the avoidance set `T ∪ Q`, chosen
injectively in `i`. Kind: PROVED. -/
theorem exists_genuineMovingPrimesT (C : RingClassSetup K s)
    (I : ∀ i, GenuineMovingInputs (Ecurve ℓ) (2 * i) C)
    (over2N : ∀ i, ∀ v ∈ placesTwoN K ℓ, ∃ j, (I i).over2N j ∧ (v = C.𝔭 j ∨ v = C.𝔭bar j))
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (Q : Finset ℕ) :
    ∃ r : ℕ → ℕ, Function.Injective r ∧
      ∀ i, IsGenuineMovingPrimeT C I Q (cEE hS hcm hℓ) i (r i) := by
  refine exists_injective_choice fun i T => ?_
  obtain ⟨x, hxS, hxp, hgood, hcong, hb, ξ₀, hin, h2N, hact, hbar⟩ :=
    moving_character_genuine_factoredT (I i) hS hcm hℓ hT (placesTwoN K ℓ) (over2N i) (2 * i)
      (T ∪ Q)
  exact ⟨x, fun hxT => hxS (Finset.mem_union_left Q hxT),
    ⟨hxp, fun hxQ => hxS (Finset.mem_union_right T hxQ),
      not_dvd_twoN_of_goodPrime (I i) (over2N i) hgood, hgood, ξ₀, hin, h2N, hact, hbar⟩,
    hcong, hb⟩

end Primes

/-- **The family's moving character carrying the congruence and the trace bounds**
(Proposition `ex:arith-moving-character`, tex 3500–3511): a `GenuineFamilyMovingCharacter`
whose moving primes satisfy `r_i ≡ 1 (mod 2^{2i})` and the four bounds with the constant `c_E`.
Kind: definition (structure). -/
structure GenuineFamilyMovingCharacterT (K : Type) [Field K] [NumberField K] (ℓ : ℕ)
    (Q : Finset ℕ) (cE : ℕ) extends GenuineFamilyMovingCharacter K ℓ Q where
  /-- `r_i ≡ 1 (mod 2^{2i})` (tex 3687–3689, with `B' ≥ n = 2i`) -/
  r_cong : ∀ i, (2 : ℤ) ^ (2 * i) ∣ ((r i : ℕ) : ℤ) - 1
  /-- the trace bounds at `r_i` (tex 3509–3511, 3689–3693) -/
  r_trace : ∀ i, TraceBounds ℓ cE (r i)

namespace GenuineFamilyMovingCharacterT

section OfInputs

variable {s ℓ : ℕ} {Q : Finset ℕ} (C : RingClassSetup K s)
  (I : ∀ i, GenuineMovingInputs (Ecurve ℓ) (2 * i) C) (o : ℕ → Fin s)
  (act_o : ∀ i, ∀ q ∈ Q, (I i).act (o q)) (p_o : ∀ q ∈ Q, C.p (o q) = q)
  (over2N : ∀ i, ∀ v ∈ placesTwoN K ℓ, ∃ j, (I i).over2N j ∧ (v = C.𝔭 j ∨ v = C.𝔭bar j))
  (Sr_finite : ∀ r, (C.Sr r).Finite) (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ)
  (hT : FrobeniusTrace (Ecurve ℓ))

/-- **The family's moving character with the bounds, from the inputs** (tex 3500–3702,
4255–4280): as `GenuineFamilyMovingCharacter.ofInputs`, with the moving primes of
`exists_genuineMovingPrimesT`. Kind: definition. -/
noncomputable def ofInputs : GenuineFamilyMovingCharacterT K ℓ Q (cEE hS hcm hℓ) :=
  have hex := exists_genuineMovingPrimesT C I over2N hS hcm hℓ hT Q
  have hP : ∀ i, IsGenuineMovingPrimeT C I Q (cEE hS hcm hℓ) i (Classical.choose hex i) :=
    (Classical.choose_spec hex).2
  { s := s
    C := C
    I := I
    o := o
    act_o := act_o
    p_o := p_o
    over2N := over2N
    Sr_finite := Sr_finite
    r := Classical.choose hex
    r_prime := fun i => (hP i).1.1
    r_injective := (Classical.choose_spec hex).1
    r_notQ := fun i => (hP i).1.2.1
    r_not_twoN := fun i => (hP i).1.2.2.1
    r_good := fun i => (hP i).1.2.2.2.1
    ξ₀ := fun i => Classical.choose (hP i).1.2.2.2.2
    ψ_open := fun i => genuinePsi_isOpen_ker C _ (2 * i) _
    inertia_onto := fun i => (Classical.choose_spec (hP i).1.2.2.2.2).1
    twoN := fun i => (Classical.choose_spec (hP i).1.2.2.2.2).2.1
    orient_one := fun i q hq =>
      (Classical.choose_spec (hP i).1.2.2.2.2).2.2.1 (o q) (act_o i q hq)
    orientBar_neg := fun i q hq =>
      (Classical.choose_spec (hP i).1.2.2.2.2).2.2.2 (o q) (act_o i q hq)
    r_cong := fun i => (hP i).2.1
    r_trace := fun i => (hP i).2.2 }

/-- The constructed character has the given setup (tex 3530–3533). PROVED. -/
theorem ofInputs_C :
    (ofInputs C I o act_o p_o over2N Sr_finite hS hcm hℓ hT).C = C := rfl

/-- The constructed character has the given stage inputs (tex 3530–3595). PROVED. -/
theorem ofInputs_I :
    (ofInputs C I o act_o p_o over2N Sr_finite hS hcm hℓ hT).I = I := rfl

end OfInputs

variable {ℓ : ℕ} {Q : Finset ℕ} {cE : ℕ}

/-- **A ring-class presentation datum at every moving prime** (tex 3566–3586, 3686–3692): the
moving prime is good for its stage inputs, so it has a Frobenius element fixing `√D`; with
`2^{2i} ∣ r_i − 1` (built into the construction), the inputs' `frob_kummer` gives a datum.
Kind: PROVED. -/
theorem pres (G : GenuineFamilyMovingCharacterT K ℓ Q cE) (i : ℕ) :
    Nonempty ((G.I i).Pl (G.r i)) := by
  have hg := G.r_good i
  obtain ⟨h, hh, hs⟩ := hg.2.2.2.2
  obtain ⟨v, -⟩ := (G.I i).frob_kummer (G.r i) h hg hh hs (G.r_cong i)
  exact ⟨v⟩

/-! ### The point-count trace is the coefficient of the `L`-function -/

/-- **`a_r` of the calibration is the coefficient of `L(E_ℓ, ·)` at `r`** for a prime `r ∤ 6ℓ`
(tex 4069–4071): `aTrace ℓ r = r + 1 − #E(𝔽_r)` and `LFunction_curve_apply_prime`.
Kind: PROVED. -/
theorem aTrace_eq_LFunction {r : ℕ} (hr : r.Prime) (h6 : ¬ (r : ℤ) ∣ 6 * (ℓ : ℤ)) :
    ZInQ.Contrib.OneProof.MsCalibration.aTrace ℓ r = (Ecurve ℓ).LFunction r := by
  have : Fact r.Prime := ⟨hr⟩
  have hL := ZInQ.Manuscript.RC.KSplit.LFunction_curve_apply_prime (ℓ : ℤ) r h6
  have hE : (Ecurve ℓ) = ZInQ.Manuscript.curve (((ℓ : ℤ) : ℚ)) := by
    simp [Ecurve]
  have hC : (ZInQ.Contrib.CloudB3RC53.Calibration.E0Z ℓ 1).map (Int.castRingHom (ZMod r)) =
      ZInQ.Manuscript.PoleRC.curveF (((ℓ : ℤ) : ZMod r)) := by
    ext <;> simp [ZInQ.Contrib.CloudB3RC53.Calibration.E0Z, ZInQ.Manuscript.PoleRC.curveF]
  rw [hE, hL]
  unfold ZInQ.Contrib.OneProof.MsCalibration.aTrace
  rw [hC]

/-- `r_i ∤ 6ℓ` for a moving prime, when the primes of `3ℓ` divide `2N`. PROVED. -/
theorem not_dvd_six_ell (G : GenuineFamilyMovingCharacterT K ℓ Q cE)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)) (i : ℕ) :
    ¬ ((G.r i : ℕ) : ℤ) ∣ 6 * (ℓ : ℤ) := by
  have h := ZInQ.Contrib.OneProof.MsCalibration.not_dvd_six_h_ell G.toGenuineFamilyMovingCharacter
    hN i (h := 1) (by
      intro hd
      have : G.r i ∣ 1 := by exact_mod_cast hd
      exact (G.r_prime i).one_lt.ne' (Nat.dvd_one.mp this))
  simpa using h

/-- **The calibration's trace bound at every moving prime** (tex 3509, 3689):
`MovingTraceBound ℓ (r_i) c_E`, i.e. `2^{c_E+1} ∤ a_{r_i} ∓ 2`. PROVED, from the construction's
bounds and `aTrace_eq_LFunction`. -/
theorem movingTraceBound (G : GenuineFamilyMovingCharacterT K ℓ Q cE)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)) (i : ℕ) :
    ZInQ.Contrib.OneProof.MsCalibration.MovingTraceBound ℓ (G.r i) cE := by
  have ha := aTrace_eq_LFunction (G.r_prime i) (G.not_dvd_six_ell hN i)
  obtain ⟨h1, h2, -, -⟩ := G.r_trace i
  refine ⟨fun hd => h2 ?_, fun hd => h1 ?_⟩
  · rw [ha] at hd
    have := dvd_neg.mpr hd
    rwa [neg_sub] at this
  · rw [ha] at hd
    rwa [add_comm ((Ecurve ℓ).LFunction (G.r i)) 2] at hd

end GenuineFamilyMovingCharacterT

end ZInQ.Contrib.OneProof.Ms2Calibration
