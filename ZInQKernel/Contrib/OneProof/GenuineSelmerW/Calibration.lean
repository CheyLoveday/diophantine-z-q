import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Pin
import ZInQKernel.Contrib.OneProof.GenuineSelmer.Calibration

/-!
# The calibration leaf over the pinned package: the moving prime and `c_E` from the package

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141), the
moving primes of the genuine moving character (tex 3500–3702) and the field `K = ℚ(√k)`
(tex 2720).

The package model `CalibrationModelUTG` lives over `QuadraticField D.kfin` and carries its own
moving prime `rmov` with `amov`, `chimov`, `Bexp`, and its own `cE`. Over the pinned package:

* `CalibrationModelGW pkg B hc vL G₀ cE hF x` (definition, data): a `CalibrationModelUTG` at the
  package's address `x` (`base`), with the pins
  - `hrmov`: the moving prime is `r_i = Ψ.r i` of the family's genuine moving character, for an
    index `i = imov`;
  - `hBexp`: the moving exponent is `v₂(r_i − 1)`, a quantity of `r_i`;
  - `hcE`: the Tate-image constant is the `c_E` shared with the clearing leaf;
* `CalibrationModelGW.moving_pkg` (PROVED): `amov`, `chimov` are the trace and the quadratic sign
  of `E` at `Ψ.r i` (`MovingPrimeData` at the package's prime);
* `normalizeBexp`, `CalibrationModelGW.ofUTG` (definition): the `Bexp` pin
  costs nothing: any model whose moving prime is `Ψ.r i` and whose `c_E` is the shared one gives a
  pinned model;
* `placeBack pin w` (definition): the place of `C.K` below a place `w` of `ℚ(√k)` through the pin;
  `CalibrationModelGW.wmov_mem_Sr`, `CalibrationModelGW.wmov'_mem_Sr` (PROVED): the two moving
  places of the local blocks, transported to the package's field, lie in the family's moving
  support `Ψ.C.Sr (Ψ.r i)`;
* `quad_s_eq` (PROVED): the square root of any `QuadData` on `ℚ(√k)` is `±√k`;
* `CalibrationLeafGW pkg hc cE` (definition) and **`CalibrationLeafGW.toG`**,
  **`CalibrationLeafGW.toH`** (PROVED): the leaf gives `CalibrationLeafG` and the current leaf
  `CalibrationInputsH`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Height (QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (MovingPrimeData)
open ZInQ.Manuscript.RC.Wiring (CalibrationBookProps CalibrationInputsH WData TateCoef)
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer

attribute [local instance] Nat.fact_prime_two

/-! ### Places through the pin -/

/-- **The place of `K` below a place of `L` through a `ℚ`-isomorphism `K ≃ L`**: the preimage of
its ideal under the induced isomorphism of the rings of integers. Definition. -/
def placeBack {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] (pin : K ≃ₐ[ℚ] L)
    (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.asIdeal.comap
    ((RingOfIntegers.mapRingEquiv pin.toRingEquiv : 𝓞 K ≃+* 𝓞 L) : 𝓞 K →+* 𝓞 L)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    apply w.ne_bot
    have hs : Function.Surjective
        ((RingOfIntegers.mapRingEquiv pin.toRingEquiv : 𝓞 K ≃+* 𝓞 L) : 𝓞 K →+* 𝓞 L) :=
      (RingOfIntegers.mapRingEquiv pin.toRingEquiv).surjective
    rw [← Ideal.map_comap_of_surjective _ hs w.asIdeal, h, Ideal.map_bot]

/-- An integer lies below `placeBack pin w` exactly when it lies in `w`. PROVED. -/
theorem intCast_mem_placeBack {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (pin : K ≃ₐ[ℚ] L) (w : HeightOneSpectrum (𝓞 L)) (n : ℤ) :
    ((n : 𝓞 K) ∈ (placeBack pin w).asIdeal) ↔ ((n : 𝓞 L) ∈ w.asIdeal) := by
  change (n : 𝓞 K) ∈ w.asIdeal.comap _ ↔ _
  rw [Ideal.mem_comap, map_intCast]

/-! ### The square root of the field -/

/-- **The square root of any `QuadData` on `ℚ(√k)` is `±√k`.** PROVED. -/
theorem quad_s_eq {k : ℤ} (q : QuadData (QuadraticField k) (k : ℚ)) :
    q.s = sqrtQF k ∨ q.s = -sqrtQF k := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, sqrtQF_sq, q.hsk, map_intCast]

/-! ### Normalizing the moving exponent -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}

/-- `2^{v₂(r − 1)} ∣ r − 1` in `ℤ`, for `r ≥ 1`. PROVED. -/
theorem two_pow_padicVal_dvd {r : ℕ} (hr : 1 ≤ r) :
    (2 : ℤ) ^ padicValNat 2 (r - 1) ∣ (r : ℤ) - 1 := by
  have h := pow_padicValNat_dvd (p := 2) (n := r - 1)
  have hc : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by push_cast [Nat.cast_sub hr]; ring
  rw [← hc]
  exact_mod_cast h

/-- `B ≤ v₂(r − 1)` whenever `2^B ∣ r − 1` and `r ≥ 2`. PROVED. -/
theorem le_padicVal_of_dvd {r B : ℕ} (hr : 2 ≤ r) (h : (2 : ℤ) ^ B ∣ (r : ℤ) - 1) :
    B ≤ padicValNat 2 (r - 1) := by
  have hc : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
  rw [← hc] at h
  have h' : 2 ^ B ∣ r - 1 := by exact_mod_cast h
  exact (padicValNat_dvd_iff_le (by omega)).mp h'

variable {B : CalibrationBookProps} {D : RCData ℓ} {hk : D.kfin < 0} {vL G₀ : ℤ} {Fam : Family}
  {x : Addr Fam.b} {Ψ : ZInQ.Manuscript.RC.Wiring.GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite}
  {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8} {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  {A : AddressPackage C D Fam x Ψ U hU h28 hI}

/-- **The model with the moving exponent `v₂(r − 1)`** (tex 3987–4141): `Bexp` enters only through
`2^{B} ∣ r − 1` and `c_E + 1 ≤ B`, and `v₂(r − 1)` is the largest such `B`. Definition. -/
def normalizeBexp (M : CalibrationModelUTG B D hk vL G₀ A) :
    CalibrationModelUTG B D hk vL G₀ A :=
  { M with
    Bexp := padicValNat 2 (M.rmov - 1)
    hrmov := two_pow_padicVal_dvd M.moving.hprime.one_lt.le
    hcB := M.hcB.trans (le_padicVal_of_dvd M.moving.hprime.two_le M.hrmov) }

theorem normalizeBexp_rmov (M : CalibrationModelUTG B D hk vL G₀ A) :
    (normalizeBexp M).rmov = M.rmov := rfl

theorem normalizeBexp_cE (M : CalibrationModelUTG B D hk vL G₀ A) :
    (normalizeBexp M).cE = M.cE := rfl

theorem normalizeBexp_Bexp (M : CalibrationModelUTG B D hk vL G₀ A) :
    (normalizeBexp M).Bexp = padicValNat 2 (M.rmov - 1) := rfl

/-! ### The model over the pinned package -/

variable {W : WData ℓ}

/-- **The calibration model over the pinned package** (tex 3987–4141, 3500–3702): the package
model at the address `x` with the moving prime of the family's genuine moving character, the
moving exponent `v₂(r_i − 1)` and the shared `c_E`. Kind: definition (data). -/
structure CalibrationModelGW (pkg : GenuineSelmerPackageK W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL G₀ : ℤ) (cE : ℕ) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) : Type 1 where
  /-- the package model at the address -/
  base : CalibrationModelUTG B W.toRCData hc.neg vL G₀ (pkg.toGenuineSelmerPackage.at_ hF x)
  /-- the index of the moving prime -/
  imov : ℕ
  /-- the moving prime is `r_i` of the family's genuine moving character (tex 3500–3702) -/
  hrmov : base.rmov = (pkg.fam Co Ce F hF).Ψ.r imov
  /-- the moving exponent is `v₂(r_i − 1)` -/
  hBexp : base.Bexp = padicValNat 2 ((pkg.fam Co Ce F hF).Ψ.r imov - 1)
  /-- the Tate-image constant is the shared `c_E` -/
  hcE : base.cE = cE

namespace CalibrationModelGW

variable {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps} {hc : CompanionFacts W.toRCData}
  {vL G₀ : ℤ} {cE : ℕ} {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F}
  {x : Addr F.b}

/-- **`amov`, `chimov` are the trace and the sign of `E` at the package's moving prime**
(tex 3987–4141). PROVED. -/
theorem moving_pkg (M : CalibrationModelGW pkg B hc vL G₀ cE hF x) :
    MovingPrimeData ℓ (F.h x) ((pkg.fam Co Ce F hF).Ψ.r M.imov) M.base.amov M.base.chimov :=
  M.hrmov ▸ M.base.moving

/-- **A model whose moving prime is `Ψ.r i` and whose `c_E` is the shared one is a pinned model**
(the `Bexp` pin costs nothing). Definition. -/
def ofUTG (M : CalibrationModelUTG B W.toRCData hc.neg vL G₀ (pkg.toGenuineSelmerPackage.at_ hF x))
    (i : ℕ) (hr : M.rmov = (pkg.fam Co Ce F hF).Ψ.r i) (hcE : M.cE = cE) :
    CalibrationModelGW pkg B hc vL G₀ cE hF x where
  base := normalizeBexp M
  imov := i
  hrmov := hr
  hBexp := by rw [normalizeBexp_Bexp, hr]
  hcE := hcE

/-- **The first moving place, transported to the package's field, lies in the moving support
`Ψ.C.Sr (Ψ.r i)`** (tex 2729–2731, 3500–3702). PROVED. -/
theorem wmov_mem_Sr (M : CalibrationModelGW pkg B hc vL G₀ cE hF x) :
    placeBack pkg.pin M.base.blocks.wmov.1 ∈
      (pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r M.imov) := by
  rw [(pkg.fam Co Ce F hF).hex M.imov]
  simp only [ZInQ.Manuscript.RC.Wiring.placesOf, Set.mem_ofPred_eq]
  rw [intCast_mem_placeBack, ← M.hrmov, Int.cast_natCast]
  exact M.base.blocks.hwmov

/-- **The second moving place, transported to the package's field, lies in the moving support.**
PROVED. -/
theorem wmov'_mem_Sr (M : CalibrationModelGW pkg B hc vL G₀ cE hF x) :
    placeBack pkg.pin M.base.blocks.wmov'.1 ∈
      (pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r M.imov) := by
  rw [(pkg.fam Co Ce F hF).hex M.imov]
  simp only [ZInQ.Manuscript.RC.Wiring.placesOf, Set.mem_ofPred_eq]
  rw [intCast_mem_placeBack, ← M.hrmov, Int.cast_natCast]
  exact M.base.blocks.hwmov'

end CalibrationModelGW

/-- **The calibration leaf over the pinned package** (tex 3987–4141): with the companion facts
`hc` and the constant `c_E` given, the primes of `3ℓ` dividing `2N`, the book statements and, at
every address of a final family with `ord L(E^{(h_x)}) = 1` and `ord L(E^{(h_x k)}) = 0`, a pinned
model. Kind: definition. -/
def CalibrationLeafGW (pkg : GenuineSelmerPackageK W) (hc : CompanionFacts W.toRCData)
    (cE : ℕ) : Prop :=
  (∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)) ∧
    ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
      ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
        AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0 →
          Nonempty (CalibrationModelGW pkg B hc vL G₀ cE hF x)

/-- **The leaf gives the package leaf** `CalibrationLeafG` (tex 3987–4141). Kind: PROVED. -/
theorem CalibrationLeafGW.toG {pkg : GenuineSelmerPackageK W} {hc : CompanionFacts W.toRCData}
    {cE : ℕ} (h : CalibrationLeafGW pkg hc cE) : CalibrationLeafG pkg.toGenuineSelmerPackage := by
  obtain ⟨hN, B, vL, G₀, hvL, H⟩ := h
  exact ⟨hc, hN, B, vL, G₀, hvL, fun Co Ce F hF x h1 h0 => (H Co Ce F hF x h1 h0).map (·.base)⟩

/-- **The leaf gives the current leaf** `CalibrationInputsH` (tex 3987–4141). Kind: PROVED. -/
theorem CalibrationLeafGW.toH {pkg : GenuineSelmerPackageK W} {hc : CompanionFacts W.toRCData}
    {cE : ℕ} (h : CalibrationLeafGW pkg hc cE) : CalibrationInputsH W.toRCData :=
  h.toG.toH

end ZInQ.Contrib.OneProof.GenuineSelmerW
