import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Cal
import ZInQKernel.Contrib.OneProof.Ms7E5.Glue.Split
import ZInQKernel.Contrib.OneProof.Ms7E5.Glue.Local

/-!
# The glue of the calibration inputs: places, local side conditions, Frobenius, Tate model

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141;
hypothesis "every prime dividing `h` split in `K`", tex 3988–3990), its proof (tex 4029–4034,
4062–4080), the moving character (tex 3500–3512: the moving primes `r` are split in `K`), and
Definition `ex:arith-coordinate` (tex 3877–3892).

The per-address calibration inputs `Ms6AddressInputs` carry the split places `pl`, the local side
conditions `hgood`, `hgood'`, `hgooda`, `hval`, the Frobenius conditions `hσ`, `hσ'`, the Tate-model
identification `hId` and the presentation `hpres`. Here:

* **`glPlaces`** (definition): the places, built from the split criterion (`SplitPlaces.ofJacobi`)
  for the moving prime `r` and for every prime `p ∣ h_x` (each `p ∈ Q` has `(k/p) = 1` by the
  admissibility of the family);
* **`GlueInputs`** (structure): the remaining finer inputs — `hS2N` (the primes of `2N` lie in
  `S`; PROVED in the tree at the final data), `hsplit` (the moving prime is split: `(k/r) = 1`,
  tex 3502–3509), `frob` (the PRINT leaf `FrobeniusLiftPrint`, UNREAD) and `hId` (the GLUE
  statement `TateModelIdentification` at the support of the address, unchanged);
* **`GlueFields`** (structure) and **`glueFields`** (definition, every field PROVED from the
  inputs): exactly the fields `pl`, `hgood`, `hgood'`, `hσ`, `hσ'`, `hgooda`, `hval`, `hId`,
  `hpres` of `Ms6AddressInputs`, with `hpres` passed through at the built places.

Kinds: definitions and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.Glue

open NumberField IsDedekindDomain Matrix
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.MsCalibration
open ZInQ.Contrib.OneProof.Ms3Calibration
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

variable {ℓ : ℕ} {W : WData ℓ}

/-- The square root `√k` in `K = ℚ(√k)`. -/
def sqrtQF (k : ℤ) : QuadraticField k :=
  IntermediateField.AdjoinSimple.gen ℚ (ZInQ.Manuscript.RC53Assist.QuadraticDescent.sqrtK k)

theorem sqrtQF_sq (k : ℤ) : sqrtQF k ^ 2 = (k : QuadraticField k) := by
  apply Subtype.ext
  simp [sqrtQF, sqrtK_sq_alg]

/-! ### The primes of `h_x` -/

/-- **A prime dividing `h_x` is a prime of the family** (tex 2678–2680). PROVED. -/
theorem mem_Q_of_prime_dvd {S : Finset ℕ} {k : ℤ} {F : Family} (hF : F.Admissible S k)
    (x : Addr F.b) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ F.h x) : p ∈ F.Q := by
  unfold Family.h at hd
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp hp) _).mp hd
  have hdq' : (p : ℤ) ∣ qstar q := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdq
  unfold qstar at hdq'
  have hpq : (p : ℤ) ∣ (q : ℤ) := ((isUnit_neg_one.pow _).dvd_mul_left).mp hdq'
  have : p ∣ q := by exact_mod_cast hpq
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hF q hq).1).mp this]

/-- **`h_x = q*_p · m` with `p ∤ m`** for a prime `p ∣ h_x` (the exponents `λ_q(x)` are `0` or
`1` and the primes of the family are distinct). PROVED. -/
theorem fam_h_eq_qstar_mul {S : Finset ℕ} {k : ℤ} {F : Family} (hF : F.Admissible S k)
    (x : Addr F.b) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ F.h x) :
    ∃ m : ℤ, F.h x = qstar p * m ∧ ¬ (p : ℤ) ∣ m := by
  have hpQ := mem_Q_of_prime_dvd hF x hp hd
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  set m := ∏ q ∈ F.Q.erase p, qstar q ^ ((F.lam q) x).val with hm
  have hsplit : F.h x = qstar p ^ ((F.lam p) x).val * m := by
    unfold Family.h
    rw [hm]
    exact (Finset.mul_prod_erase F.Q (fun q => qstar q ^ ((F.lam q) x).val) hpQ).symm
  have hnd : ¬ (p : ℤ) ∣ m := by
    intro h
    obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hpi _).mp h
    have hdq' : (p : ℤ) ∣ qstar q := hpi.dvd_of_dvd_pow hdq
    unfold qstar at hdq'
    have hpq : (p : ℤ) ∣ (q : ℤ) := ((isUnit_neg_one.pow _).dvd_mul_left).mp hdq'
    have hpq' : p ∣ q := by exact_mod_cast hpq
    have hqQ := Finset.mem_of_mem_erase hq
    exact (Finset.ne_of_mem_erase hq) ((Nat.prime_dvd_prime_iff_eq hp (hF q hqQ).1).mp hpq').symm
  have hval : ((F.lam p) x).val = 1 := by
    have hlt : ((F.lam p) x).val < 2 := ZMod.val_lt _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
    · have h0' : ((F.lam p) x).val = 0 := by omega
      rw [hsplit, h0', pow_zero, one_mul] at hd
      exact absurd hd hnd
    · exact h1
  exact ⟨m, by rw [hsplit, hval, pow_one], hnd⟩

/-- `ω(h) = |{p ∣ h}|`. PROVED. -/
theorem omega_eq_card (h : ℤ) : omega h = h.natAbs.primeFactors.card := by
  rw [omega, ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
  rfl

/-- Two primes in one place are equal. PROVED. -/
theorem prime_eq_of_mem {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpv : (p : 𝓞 K) ∈ v.asIdeal)
    (hqv : (q : 𝓞 K) ∈ v.asIdeal) : p = q := by
  have h := (intCast_mem_iff_dvd v hp hpv (q : ℤ)).mp (by rw [Int.cast_natCast]; exact hqv)
  have : p ∣ q := by exact_mod_cast h
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp this

/-! ### The split places -/

/-- The enumeration of the primes of `h` by `Fin ω(h)`. Definition. -/
def eOmega (h : ℤ) : Fin (omega h) ≃ h.natAbs.primeFactors :=
  (h.natAbs.primeFactors.equivFinOfCardEq (omega_eq_card h).symm).symm

theorem prime_eOmega (h : ℤ) (i : Fin (omega h)) : ((eOmega h i : ℕ)).Prime :=
  Nat.prime_of_mem_primeFactors (eOmega h i).2

theorem dvd_eOmega (h : ℤ) (i : Fin (omega h)) : ((eOmega h i : ℕ) : ℤ) ∣ h :=
  Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors (eOmega h i).2)

variable {Co Ce : ℤ} {F : Family}

/-- A prime of `h_x` lies in the family. PROVED. -/
theorem eOmega_mem_Q (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (i : Fin (omega (F.h x))) : ((eOmega (F.h x) i : ℕ)) ∈ F.Q :=
  mem_Q_of_prime_dvd hF.1 x (prime_eOmega _ i) (dvd_eOmega _ i)

/-- **The split places above a prime of `h_x`** (each prime of the family has `(k/p) = 1`, so it
splits in `K`; tex 3988–3990). Definition. -/
def actSplit (hc : CompanionFacts W.toRCData) (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (x : Addr F.b) (i : Fin (omega (F.h x))) :
    SplitPlaces (QuadraticField W.toRCData.kfin) (eOmega (F.h x) i : ℕ) :=
  SplitPlaces.ofJacobi (finrank_quadraticField hc.neg) (sqrtQF_sq _) (not_sq_of_neg hc.neg)
    (prime_eOmega _ i) (hF.1 _ (eOmega_mem_Q hF x i)).2.1 (hF.1 _ (eOmega_mem_Q hF x i)).2.2.2.1

/-- The active place indexed by `(j, i) ∈ Fin 2 × Fin ω(h_x)`: the first or second place above
the `i`-th prime of `h_x`. Definition. -/
def actPlace' (hc : CompanionFacts W.toRCData) (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (x : Addr F.b) (ji : Fin 2 × Fin (omega (F.h x))) :
    HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)) :=
  if ji.1 = 0 then (actSplit hc hF x ji.2).v else (actSplit hc hF x ji.2).w

theorem actPlace'_mem (hc : CompanionFacts W.toRCData) (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (x : Addr F.b) (ji : Fin 2 × Fin (omega (F.h x))) :
    ((eOmega (F.h x) ji.2 : ℕ) : 𝓞 (QuadraticField W.toRCData.kfin)) ∈
      (actPlace' hc hF x ji).asIdeal := by
  unfold actPlace'
  split_ifs
  · exact (actSplit hc hF x ji.2).hv
  · exact (actSplit hc hF x ji.2).hw

theorem actPlace'_injective (hc : CompanionFacts W.toRCData)
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) :
    Function.Injective (actPlace' hc hF x) := by
  rintro ⟨j, i⟩ ⟨j', i'⟩ h
  have hii : i = i' := by
    apply (eOmega (F.h x)).injective
    apply Subtype.ext
    have h1 := actPlace'_mem hc hF x (j, i)
    have h2 := actPlace'_mem hc hF x (j', i')
    rw [← h] at h2
    exact prime_eq_of_mem _ (prime_eOmega _ i) (prime_eOmega _ i') h1 h2
  subst hii
  have hne := (actSplit hc hF x i).hne
  fin_cases j <;> fin_cases j' <;> simp_all [actPlace']

/-- The active places, enumerated by `Fin (2ω(h_x))`. Definition. -/
def actPlace (hc : CompanionFacts W.toRCData) (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (x : Addr F.b) (a : Fin (2 * omega (F.h x))) :
    HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)) :=
  actPlace' hc hF x (finProdFinEquiv.symm a)

/-- **The places of the local blocks** (tex 4062–4078): the two split places above the moving
prime `r` (split in `K`: `(k/r) = 1`) and the two split places above each prime of `h_x`.
Definition (every field PROVED). -/
def glPlaces (hc : CompanionFacts W.toRCData) (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (x : Addr F.b) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hj : jacobiSym W.toRCData.kfin r = 1) :
    Ms3Places (QuadraticField W.toRCData.kfin) (F.h x) r (omega (F.h x)) where
  wmov := (SplitPlaces.ofJacobi (finrank_quadraticField hc.neg) (sqrtQF_sq _)
    (not_sq_of_neg hc.neg) hr hr2 hj).v
  wmov' := (SplitPlaces.ofJacobi (finrank_quadraticField hc.neg) (sqrtQF_sq _)
    (not_sq_of_neg hc.neg) hr hr2 hj).w
  hwmov := (SplitPlaces.ofJacobi (finrank_quadraticField hc.neg) (sqrtQF_sq _)
    (not_sq_of_neg hc.neg) hr hr2 hj).hv
  hwmov' := (SplitPlaces.ofJacobi (finrank_quadraticField hc.neg) (sqrtQF_sq _)
    (not_sq_of_neg hc.neg) hr hr2 hj).hw
  hwne := (SplitPlaces.ofJacobi (finrank_quadraticField hc.neg) (sqrtQF_sq _)
    (not_sq_of_neg hc.neg) hr hr2 hj).hne
  act := actPlace hc hF x
  hact_inj := (actPlace'_injective hc hF x).comp finProdFinEquiv.symm.injective
  hact_above := fun a => ⟨_, prime_eOmega _ _, dvd_eOmega _ _,
    actPlace'_mem hc hF x (finProdFinEquiv.symm a)⟩

/-! ### `v(h) = 1` at the active places -/

/-- **`v(h_x) = 1` at a place above a prime `p ∣ h_x` with `p ∉ v²`** (tex 4029–4034: `h_x` is
squarefree and `p` is unramified in `K`). PROVED. -/
theorem val_h_eq_one {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {S : Finset ℕ} {k : ℤ} (hF : F.Admissible S k) (x : Addr F.b) {p : ℕ} (hp : p.Prime)
    (hd : (p : ℤ) ∣ F.h x) (hpv : (p : 𝓞 K) ∈ v.asIdeal) (hsq : (p : 𝓞 K) ∉ v.asIdeal ^ 2) :
    ∃ hO : 𝓞 K, algebraMap (𝓞 K) K hO = ((F.h x : ℤ) : K) ∧ hO ∈ v.asIdeal ∧
      hO ∉ v.asIdeal ^ 2 := by
  obtain ⟨m, hm, hnd⟩ := fam_h_eq_qstar_mul hF x hp hd
  refine ⟨((F.h x : ℤ) : 𝓞 K), map_intCast _ _, (intCast_mem_iff_dvd v hp hpv _).mpr hd, ?_⟩
  intro hmem
  rw [hm, Int.cast_mul] at hmem
  have hmv : ((m : ℤ) : 𝓞 K) ∉ v.asIdeal := fun h => hnd ((intCast_mem_iff_dvd v hp hpv m).mp h)
  obtain ⟨y, i, hi, hyi⟩ := v.isMaximal.exists_inv hmv
  have hqv : ((qstar p : ℤ) : 𝓞 K) ∈ v.asIdeal := by
    unfold qstar
    push_cast
    exact v.asIdeal.mul_mem_left _ hpv
  have hq2 : ((qstar p : ℤ) : 𝓞 K) ∈ v.asIdeal ^ 2 := by
    have e : ((qstar p : ℤ) : 𝓞 K) =
        y * (((qstar p : ℤ) : 𝓞 K) * ((m : ℤ) : 𝓞 K)) + ((qstar p : ℤ) : 𝓞 K) * i := by
      linear_combination (-((qstar p : ℤ) : 𝓞 K)) * hyi
    rw [e]
    refine (v.asIdeal ^ 2).add_mem ((v.asIdeal ^ 2).mul_mem_left _ hmem) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul hqv hi
  apply hsq
  unfold qstar at hq2
  push_cast at hq2
  have e : (p : 𝓞 K) = (-1) ^ ((p - 1) / 2) * ((-1) ^ ((p - 1) / 2) * (p : 𝓞 K)) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [e]
  exact (v.asIdeal ^ 2).mul_mem_left _ hq2

/-- An integer not divisible by a prime `r ∈ v` lies outside `v`. PROVED. -/
theorem intCast_not_mem_of_not_dvd {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {r : ℕ} (hr : r.Prime) (hrv : (r : 𝓞 K) ∈ v.asIdeal) {n : ℤ}
    (hn : ¬ (r : ℤ) ∣ n) : ((n : ℤ) : 𝓞 K) ∉ v.asIdeal :=
  fun h => hn ((intCast_mem_iff_dvd v hr hrv n).mp h)

theorem actPlace'_sq (hc : CompanionFacts W.toRCData) (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (x : Addr F.b) (ji : Fin 2 × Fin (omega (F.h x))) :
    ((eOmega (F.h x) ji.2 : ℕ) : 𝓞 (QuadraticField W.toRCData.kfin)) ∉
      (actPlace' hc hF x ji).asIdeal ^ 2 := by
  unfold actPlace'
  split_ifs
  · exact (actSplit hc hF x ji.2).hsqv
  · exact (actSplit hc hF x ji.2).hsqw

/-- A prime of `h_x` does not divide `6ℓ` (it is odd and outside `S ⊇ {p ∣ 2N} ⊇ {p ∣ 3ℓ}`).
PROVED. -/
theorem not_dvd_six_ell (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (i : Fin (omega (F.h x))) : ¬ ((eOmega (F.h x) i : ℕ) : ℤ) ∣ 6 * 1 * ℓ := by
  set p := (eOmega (F.h x) i : ℕ)
  have hp : p.Prime := prime_eOmega _ i
  have hA := hF.1 p (eOmega_mem_Q hF x i)
  intro h
  have h' : p ∣ 2 * (3 * ℓ) := by
    have : ((p : ℕ) : ℤ) ∣ ((2 * (3 * ℓ) : ℕ) : ℤ) := by push_cast; convert h using 1; ring
    exact_mod_cast this
  rcases (Nat.Prime.dvd_mul hp).mp h' with h2 | h3
  · exact hA.2.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  · exact hA.2.2.1 (hS2N p hp (hN p hp h3))

/-! ### The adapter -/

open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (GoodReductionV IsArithFrobenius)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (CentralQuotientPresentation)
open ZInQ.Manuscript.RC.KummerMaps (localTwist)
open ZInQ.Contrib.RC53Assist.Calibration (MovingPrimeData)

/-- The moving prime is odd. PROVED. -/
theorem rMov_ne_two {hZ : ℤ} {r : ℕ} {a χ : ℤ} (M : MovingPrimeData ℓ hZ r a χ) : r ≠ 2 := by
  rintro rfl
  exact M.hgood ⟨3 * hZ * ℓ, by push_cast; ring⟩

section Adapter

variable [(Ecurve ℓ).IsElliptic]

/-- The moving prime `r = r_{c_E + 1}` of the family character. Definition. -/
abbrev rMov (pkg : GenuineSelmerPackageE W) (cE : ℕ) (hF : W.toRCData.FinalFamilyAt Co Ce F) : ℕ :=
  (pkg.fam Co Ce F hF).Ψ.r (cE + 1)

/-- The moving prime data at `imov = c_E + 1` (`movingFields_pkg`). PROVED. -/
theorem movData {pkg : GenuineSelmerPackageE W} {cE : ℕ}
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundE pkg cE) (hPr : PackagePresentationsE pkg)
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) :
    MovingPrimeData ℓ (F.h x) (rMov pkg cE hF) (aTrace ℓ (rMov pkg cE hF))
      (chiSign (rMov pkg cE hF) ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1)) (F.h x)) :=
  (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1) (by omega)
    (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).1

/-- **The finer inputs of the glue** at an address. Kind: definition (Prop). -/
structure GlueInputs (pkg : GenuineSelmerPackageE W) (cE : ℕ)
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) : Prop where
  /-- the primes of `2N` lie in `S` (PROVED in the tree at the final data) -/
  hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S
  /-- the moving prime is split in `K`: `(k/r) = 1` (tex 3502–3509) -/
  hsplit : jacobiSym W.toRCData.kfin (rMov pkg cE hF) = 1
  /-- the PRINT leaf (UNREAD): lifts of the arithmetic Frobenius are arithmetic Frobenius -/
  frob : FrobeniusLiftPrint
  /-- the GLUE statement: the Tate-model identification over the support of the address -/
  hId : TateModelIdentification (Ecurve ℓ) (QuadraticField W.toRCData.kfin)
    (kummerSupport (QuadraticField W.toRCData.kfin) (F.h x) ℓ (rMov pkg cE hF))
    ((Ecurve ℓ).baseChange (QuadraticField W.toRCData.kfin)) (fullTorsion_kummerSupport ℓ)

/-- **The places of the local blocks at an address** (`glPlaces` at the moving prime).
Definition. -/
def addrPlaces {pkg : GenuineSelmerPackageE W} (hc : CompanionFacts W.toRCData) {cE : ℕ}
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundE pkg cE) (hPr : PackagePresentationsE pkg)
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) (G : GlueInputs pkg cE hF x) :
    Ms3Places (QuadraticField W.toRCData.kfin) (F.h x) (rMov pkg cE hF) (omega (F.h x)) :=
  glPlaces hc hF x (movData hN hT hPr hF x).hprime (rMov_ne_two (movData hN hT hPr hF x)) G.hsplit

/-- **The glue fields of `Ms6AddressInputs`**: exactly its fields `pl`, `hgood`, `hgood'`, `hσ`,
`hσ'`, `hgooda`, `hval`, `hId`, `hpres`, with the same types. Kind: definition (data). -/
structure GlueFields (pkg : GenuineSelmerPackageE W) (cE : ℕ)
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (DW : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x)))
      ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x))) (PowerSeries ℚ_[2])) : Type where
  /-- the places of the local blocks -/
  pl : Ms3Places (QuadraticField W.toRCData.kfin) (F.h x) ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
    (omega (F.h x))
  /-- good reduction of the local twist at the first moving place -/
  hgood : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    GoodReductionV (localTwist P.W ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) P.wmov.1)
  /-- good reduction of the local twist at the second moving place -/
  hgood' : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    GoodReductionV (localTwist P.W ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) P.wmov'.1)
  /-- the first Frobenius lift is an arithmetic Frobenius -/
  hσ : IsArithFrobenius (frobLift _ (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov.1) ((pkg.fam
      Co Ce F hF).Ψ.r (cE + 1))
  /-- the second Frobenius lift is an arithmetic Frobenius -/
  hσ' : IsArithFrobenius (frobLift _ (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov'.1)
      ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
  /-- good reduction at the active places -/
  hgooda : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ a, GoodReductionV (P.W.baseChange ((P.act a).1.adicCompletion (QuadraticField
        W.toRCData.kfin)))
  /-- `v(h) = 1` at the active places -/
  hval : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ a, ∃ hO : 𝓞 (QuadraticField W.toRCData.kfin),
    algebraMap (𝓞 (QuadraticField W.toRCData.kfin)) (QuadraticField W.toRCData.kfin) hO =
      ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) ∧ hO ∈ (P.act a).1.asIdeal ∧
      hO ∉ (P.act a).1.asIdeal ^ 2
  /-- the Tate-model identification -/
  hId : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    TateModelIdentification (Ecurve ℓ) (QuadraticField W.toRCData.kfin) P.S P.W P.hFull
  /-- `D_W(0)` presents the sum of the genuine local degree-two groups -/
  hpres : CentralQuotientPresentation (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)) DW

/-- **The adapter** (tex 3987–4141, 4029–4034, 4062–4080): the glue fields of `Ms6AddressInputs`
from the finer inputs `GlueInputs` and the presentation `hpres` at the built places. Every field
PROVED: `pl := addrPlaces …`; `hgood`, `hgood'` from `r ∤ 6hℓ`; `hσ`, `hσ'` from
`FrobeniusLiftPrint` and the residue cardinality `r` of the split places; `hgooda` from
`p ∤ 6ℓ`; `hval` from `h_x = q*_p · m`, `p ∤ m`, `p ∉ v²`; `hId := G.hId`. Definition. -/
def glueFields {pkg : GenuineSelmerPackageE W} (hc : CompanionFacts W.toRCData) {cE : ℕ}
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundE pkg cE) (hPr : PackagePresentationsE pkg)
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) (G : GlueInputs pkg cE hF x)
    (DW : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x)))
      ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x))) (PowerSeries ℚ_[2]))
    (hpres : CentralQuotientPresentation
      ((addrPlaces hc hN hT hPr hF x G).toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)) DW) :
    GlueFields pkg cE hF x DW where
  pl := addrPlaces hc hN hT hPr hF x G
  hgood := goodReductionV_localTwist ℓ (F.h x) _
    (intCast_not_mem_of_not_dvd _ (movData hN hT hPr hF x).hprime
      (addrPlaces hc hN hT hPr hF x G).hwmov (movData hN hT hPr hF x).hgood)
  hgood' := goodReductionV_localTwist ℓ (F.h x) _
    (intCast_not_mem_of_not_dvd _ (movData hN hT hPr hF x).hprime
      (addrPlaces hc hN hT hPr hF x G).hwmov' (movData hN hT hPr hF x).hgood)
  hσ := frobLift_isArithFrobenius G.frob _ (SplitPlaces.ofJacobi (finrank_quadraticField hc.neg)
    (sqrtQF_sq _) (not_sq_of_neg hc.neg) (movData hN hT hPr hF x).hprime
    (rMov_ne_two (movData hN hT hPr hF x)) G.hsplit).hcv
  hσ' := frobLift_isArithFrobenius G.frob _ (SplitPlaces.ofJacobi (finrank_quadraticField hc.neg)
    (sqrtQF_sq _) (not_sq_of_neg hc.neg) (movData hN hT hPr hF x).hprime
    (rMov_ne_two (movData hN hT hPr hF x)) G.hsplit).hcw
  hgooda := fun a => goodReductionV_baseChange ℓ _
    (intCast_not_mem_of_not_dvd _ (prime_eOmega _ _) (actPlace'_mem hc hF x (finProdFinEquiv.symm a))
      (not_dvd_six_ell hF x hN G.hS2N _))
  hval := fun a => val_h_eq_one _ hF.1 x (prime_eOmega _ _) (dvd_eOmega _ _)
    (actPlace'_mem hc hF x (finProdFinEquiv.symm a)) (actPlace'_sq hc hF x (finProdFinEquiv.symm a))
  hId := G.hId
  hpres := hpres

end Adapter

end ZInQ.Contrib.OneProof.Ms7E5.Glue
