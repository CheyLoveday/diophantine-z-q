import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.RelaxedLoc
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Gz34Instance_Curve

/-!
# (c) The relaxed universal disjunct is inhabited (guard-level non-vacuity)

At every final family, from the package's presentation inputs `I` (any address), the headline's
`StageSupport W` (the `pre` leaf's `stage_support`) and the conductor support `hS0`: the relaxed
universal presentation `relaxedUnivPresOf I`, square roots of the `q*` in `K_{S₀ s}`, and
`Loc2NHypR` at every stage (every `h_x` is a local square above `2N`: `prepared (F.h x)` from
`FinalFamilyAt`, main's `squareAt_of_stageSupport`, Hensel in `𝒪_v`).

* `h2N_of_stageSupport` (PROVED): every `h_x` is a square in `K_v` for `v` above `2N`;
* `relaxedUniv_data` (PROVED): `U`, `sq`, `hsq`, `hsq0`, `hloc`;
* **`exists_relaxedUnivSource_min`** (PROVED): a source meeting `E3Gap_relaxedUnivSource`
  (checkpoint (c-min); the retained set `G` is empty here).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

variable {ℓ : ℕ}

/-- **Every `h_x` is a square in `K_v` above `2N`** (tex 3433–3437, 2404–2410). PROVED from the
headline's `StageSupport W`, `FinalFamilyAt` and the conductor support `hS0`. -/
theorem h2N_of_stageSupport {W : WData ℓ} (hW : StageSupport W)
    (hS0 : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ S0 ℓ)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∈ placesTwoN K ℓ) (x : Addr F.b) :
    IsSquare (algebraMap K (v.adicCompletion K) ((F.h x : ℤ) : K)) := by
  have hn : 2 * CST.newformLevel (Ecurve ℓ) ≠ 0 := by
    intro h0
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes ((S0 ℓ).sup id + 1)
    have hmem := hS0 p hp (by rw [h0]; exact dvd_zero p)
    have := Finset.le_sup (f := id) hmem
    simp only [id] at this
    omega
  have hv' : (((2 * CST.newformLevel (Ecurve ℓ) : ℕ)) : 𝓞 K) ∈ v.asIdeal := hv
  obtain ⟨p, hp, hpd, hpv⟩ := exists_prime_mem v _ hn hv'
  by_cases hx : x = 0
  · subst hx
    have h1 : F.h 0 = 1 := by
      simp [Family.h]
    rw [h1]
    exact ⟨1, by simp⟩
  · have hprep := (hF.2 x hx).1
    have hsq := ZInQ.Manuscript.RC.GenusData.squareAt_of_stageSupport hW hS0 (F.h x) hprep p hp hpd
    exact isSquare_of_exists_sq v (exists_sq_of_squareAt v hp (by exact_mod_cast hpv) hsq)

section Source

variable [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {W : WData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  (I : PresentationInputs (D := W.toRCData) (x := x) G)

/-- The square roots of the `q*` at the stage `i`. -/
def sqR (i : ℕ) (q : F.Q) : KS C.K ((relaxedUnivPresOf I).S₀ i) :=
  have : NumberField C.K := C.numberField
  Classical.choose (exists_sqrt_qstar (ℓ := ℓ) (G.toFamily.Sr i) q.2 (I.hF q q.2).1.ne_zero)

theorem sqR_spec (i : ℕ) (q : F.Q) :
    sqR I i q ^ 2 = algebraMap C.K (KS C.K ((relaxedUnivPresOf I).S₀ i)) ((qstar (q : ℕ) : ℤ) : C.K) ∧
      sqR I i q ≠ 0 :=
  have : NumberField C.K := C.numberField
  Classical.choose_spec (exists_sqrt_qstar (ℓ := ℓ) (G.toFamily.Sr i) q.2 (I.hF q q.2).1.ne_zero)

/-- **`Loc2NHypR` at every stage for the relaxed presentation from the genuine data.** PROVED. -/
theorem loc2NHypR_relaxedUnivPresOf (hW : StageSupport W)
    (hS0 : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ S0 ℓ)
    {Co Ce : ℤ} (hF : W.toRCData.FinalFamilyAt Co Ce F) (i : ℕ) :
    (relaxedUnivPresOf I).Loc2NHypR i ((relaxedUnivPresOf I).famCharR i (sqR I i)
      (fun q => (sqR_spec I i q).1) (fun q => (sqR_spec I i q).2)) :=
  have : NumberField C.K := C.numberField
  loc2NHypR_of_isSquare (relaxedUnivPresOf I) i (sqR I i) (fun q => (sqR_spec I i q).1)
    (fun q => (sqR_spec I i q).2) (fun v hv x' => h2N_of_stageSupport hW hS0 hF v hv x')

include I in
/-- **(c-min) The relaxed universal disjunct is inhabited** at every final family (here with an
empty retained set). PROVED. -/
theorem exists_relaxedUnivSource_min (hW : StageSupport W)
    (hS0 : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ S0 ℓ)
    {Co Ce : ℤ} (hF : W.toRCData.FinalFamilyAt Co Ce F) (N : Type) [Fintype N] [DecidableEq N] :
    ∃ src : ZInQ.Contrib.OneProof.Ms7E3.HomotopyFamilySource F.b N,
      E3Gap_relaxedUnivSource C W.toRCData F G.toFamily src := by
  let U := relaxedUnivPresOf I
  let X := fun i => U.famCxR i (sqR I i) (fun q => (sqR_spec I i q).1)
    (fun q => (sqR_spec I i q).2) (loc2NHypR_relaxedUnivPresOf I hW hS0 hF i)
  refine ⟨⟨X, ∅, 0, 0, 0, fun _ h => h.elim, fun _ => 0, fun _ => map_zero _, fun _ => 0,
    fun _ => LinearMap.zero_comp _⟩, U, sqR I, fun i q => (sqR_spec I i q).1,
    fun i q => (sqR_spec I i q).2, loc2NHypR_relaxedUnivPresOf I hW hS0 hF, fun _ => rfl⟩

include I in
/-- **(c-min) from the headline's own inputs**: the conductor support `hS0` is main's
`Gz34Instance.curve_level_supportNB` (from the counted `PrintsNB`, `ModularNewformOdd` and
`Adm ℓ`). PROVED. -/
theorem exists_relaxedUnivSource_min_of_prints (hP : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hadm : Adm ℓ)
    (hW : StageSupport W) {Co Ce : ℤ} (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (N : Type) [Fintype N] [DecidableEq N] :
    ∃ src : ZInQ.Contrib.OneProof.Ms7E3.HomotopyFamilySource F.b N,
      E3Gap_relaxedUnivSource C W.toRCData F G.toFamily src :=
  exists_relaxedUnivSource_min I hW
    (ZInQ.Manuscript.RC.Gz34Instance.curve_level_supportNB hP hM hadm) hF N

end Source

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
