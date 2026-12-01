import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.Frobenius

/-!
# Assembling the local-block model from its places, its presentations and the central split

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4066–4080).

`GenuineLocalBlockModel` has three kinds of fields: the places and coefficients (`S` … `hact_above`),
the block fields (`Fr` … `hFrZ`, file `CentralSplit`) and the presentations of the genuine local
quotients (`presMov`, `presMov'`, `presAct`). Here:

* `LocalPlaces K E₀ h r ω` (definition, data): the places-and-coefficients fields;
* `LocalPresentations P χ FrZ` (definition, data): the presentation fields over the places `P`,
  for the integral Frobenius `FrZ`;
* `GenuineLocalBlockModel.ofParts` (definition): the model from the three parts, and
  `ofParts_FrZ` (PROVED): its integral Frobenius is the given `FrZ`;
* **`genuineBlocks`** (definition, from the print `FrobeniusTateCharPolyPrint`): with
  `FrZ = localTateMatrix E w_mov φ` for a Frobenius lift `φ` at the first moving place, the model
  from the places, the presentations for that `FrZ` and the central quotient length;
  **`genuineBlocks_hFrGal`** (PROVED): the leaf's tie `hFrGal` with `P = 1`;
  **`genuineBlocks_hFrGal'`** (PROVED from the gap `SecondPlaceFrobeniusConj`): the second tie.

Kinds: definitions and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Blocks

open NumberField IsDedekindDomain Matrix ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.RC53Assist.Calibration
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-- **The places and coefficients of the local-block model** (the fields `S` … `hact_above` of
`GenuineLocalBlockModel`). Definition (data). -/
structure LocalPlaces (K : Type) [Field K] [NumberField K] (E₀ : WeierstrassCurve ℚ) (hZ : ℤ)
    (rmov : ℕ) (ω : ℕ) : Type 1 where
  /-- the finite set of places of the Selmer complexes -/
  S : Set (HeightOneSpectrum (𝓞 K))
  /-- the curve `E` over `K` -/
  W : WeierstrassCurve K
  [ellW : W.IsElliptic]
  /-- it is the base change of the fixed curve -/
  hW : W = E₀.baseChange K
  /-- a square root of `h` in `K_S` -/
  s : KS K S
  /-- `s² = h` -/
  hs : s ^ 2 = algebraMap K (KS K S) (hZ : K)
  /-- `s ≠ 0` -/
  hs0 : s ≠ 0
  /-- `E[2^i] ⊂ E(K_S)` at every precision -/
  hFull : ∀ i : ℕ, FullTorsion K S W (2 ^ i)
  /-- the first place above the moving prime -/
  wmov : Places K S
  /-- the second place above the moving prime -/
  wmov' : Places K S
  /-- the places above the active primes -/
  act : Fin (2 * ω) → Places K S
  /-- the first place lies above the moving prime -/
  hwmov : (rmov : 𝓞 K) ∈ wmov.1.asIdeal
  /-- the second place lies above the moving prime -/
  hwmov' : (rmov : 𝓞 K) ∈ wmov'.1.asIdeal
  /-- the two places above the split moving prime are distinct -/
  hwne : wmov ≠ wmov'
  /-- the active places are distinct -/
  hact_inj : Function.Injective act
  /-- every active place lies above a prime dividing `h` -/
  hact_above : ∀ a, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ hZ ∧ (p : 𝓞 K) ∈ (act a).1.asIdeal

attribute [instance] LocalPlaces.ellW

/-- **The presentations of the genuine central local quotients** over the places `P`, for the
integral Frobenius `FrZ` (the fields `presMov`, `presMov'`, `presAct`). Definition (data). -/
structure LocalPresentations {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ}
    {hZ : ℤ} {rmov : ℕ} {ω : ℕ} (P : LocalPlaces K E₀ hZ rmov ω) (chimov : ℤ)
    (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]) where
  /-- the central moving block presents the quotient at the first place above `r` -/
  presMov : ∀ i : ℕ, PresentsLocalQuotient P.W i (centralChar i P.s P.hs P.hs0) P.wmov P.s P.hs
    P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov.1)
    (chimov • FrZ - (rmov : ℤ_[2]) • 1)
  /-- the central moving block presents the quotient at the second place above `r` -/
  presMov' : ∀ i : ℕ, PresentsLocalQuotient P.W i (centralChar i P.s P.hs P.hs0) P.wmov' P.s P.hs
    P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov'.1)
    (chimov • FrZ - (rmov : ℤ_[2]) • 1)
  /-- the minimal model `2 · 1₂` presents the quotient at every active place -/
  presAct : ∀ (i : ℕ) (a : Fin (2 * ω)), PresentsLocalQuotient P.W i
    (centralChar i P.s P.hs P.hs0) (P.act a) P.s P.hs P.hs0 (P.hFull i)
    (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 (P.act a).1)
    ((2 : ℤ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]))

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ} {κ : Type}
  [Fintype κ] [DecidableEq κ] {DW : Matrix κ κ (PowerSeries ℚ_[2])} {rmov : ℕ} {amov chimov : ℤ}
  {ω : ℕ}

/-- **The local-block model from its three parts.** Definition. -/
def GenuineLocalBlockModel.ofParts (P : LocalPlaces K E₀ hZ rmov ω)
    {FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]} (Sp : CentralBlockSplit DW rmov amov chimov ω FrZ)
    (Pr : LocalPresentations P chimov FrZ) :
    GenuineLocalBlockModel K E₀ hZ DW rmov amov chimov ω where
  S := P.S
  W := P.W
  hW := P.hW
  s := P.s
  hs := P.hs
  hs0 := P.hs0
  hFull := P.hFull
  wmov := P.wmov
  wmov' := P.wmov'
  act := P.act
  hwmov := P.hwmov
  hwmov' := P.hwmov'
  hwne := P.hwne
  hact_inj := P.hact_inj
  hact_above := P.hact_above
  Fr := Sp.Fr
  hFtr := Sp.hFtr
  hFdet := Sp.hFdet
  PW := Sp.PW
  QW := Sp.QW
  eW := Sp.eW
  zmov := Sp.zmov
  zmov' := Sp.zmov'
  Bact := Sp.Bact
  hDW := Sp.hDW
  hPW := Sp.hPW
  hQW := Sp.hQW
  hzmov := Sp.hzmov
  hzmov' := Sp.hzmov'
  hact := Sp.hact
  FrZ := FrZ
  hFrZ := Sp.hFrZ
  presMov := Pr.presMov
  presMov' := Pr.presMov'
  presAct := Pr.presAct

/-- The assembled model's integral Frobenius and places are the given ones. PROVED. -/
theorem GenuineLocalBlockModel.ofParts_FrZ (P : LocalPlaces K E₀ hZ rmov ω)
    {FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2]} (Sp : CentralBlockSplit DW rmov amov chimov ω FrZ)
    (Pr : LocalPresentations P chimov FrZ) :
    (GenuineLocalBlockModel.ofParts P Sp Pr).FrZ = FrZ ∧
      (GenuineLocalBlockModel.ofParts P Sp Pr).wmov = P.wmov ∧
      (GenuineLocalBlockModel.ofParts P Sp Pr).wmov' = P.wmov' ∧
      (GenuineLocalBlockModel.ofParts P Sp Pr).S = P.S :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The genuine local-block model** (tex 4066–4080): `FrZ` is the Tate-module Frobenius of a
Frobenius lift at the first moving place, the block fields come from the central quotient length
(`genuineCentralBlockSplit`), the places and presentations are given. Definition (from the print
`FrobeniusTateCharPolyPrint`). -/
def genuineBlocks (hP : FrobeniusTateCharPolyPrint) {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω) (M : MovingPrimeData ℓ hZ rmov amov chimov)
    (φ : Gloc K P.wmov.1) (hres : Nat.card (𝓞 K ⧸ P.wmov.1.asIdeal) = rmov)
    (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1)) (hχ : chimov = 1 ∨ chimov = -1)
    (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (hlen : v2 (central DW.det) =
      ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
        WithTop ℤ))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ)) :
    GenuineLocalBlockModel K (Ecurve ℓ) hZ DW rmov amov chimov ω :=
  GenuineLocalBlockModel.ofParts P
    (genuineCentralBlockSplit hP M P.wmov φ P.hwmov hres hφ hχ hN eW hlen) Pr

/-- **The leaf's tie `hFrGal` for the genuine model**, with `P = 1`. PROVED. -/
theorem genuineBlocks_hFrGal (hP : FrobeniusTateCharPolyPrint) {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω) (M : MovingPrimeData ℓ hZ rmov amov chimov)
    (φ : Gloc K P.wmov.1) (hres : Nat.card (𝓞 K ⧸ P.wmov.1.asIdeal) = rmov)
    (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1)) (hχ : chimov = 1 ∨ chimov = -1)
    (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (hlen : v2 (central DW.det) =
      ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
        WithTop ℤ))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ)) :
    ∃ Q : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
      (genuineBlocks hP P M φ hres hφ hχ hN eW hlen Pr).FrZ =
        (Q : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
          localTateMatrix (Ecurve ℓ) (genuineBlocks hP P M φ hres hφ hχ hN eW hlen Pr).wmov φ *
          ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
  hFrGal_genuine P.wmov φ

/-- **The leaf's second tie `hFrGal'` for the genuine model**, from the conjugacy gap. PROVED. -/
theorem genuineBlocks_hFrGal' (hP : FrobeniusTateCharPolyPrint) {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (hC : SecondPlaceFrobeniusConj ℓ)
    (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω) (M : MovingPrimeData ℓ hZ rmov amov chimov)
    (φ : Gloc K P.wmov.1) (hres : Nat.card (𝓞 K ⧸ P.wmov.1.asIdeal) = rmov)
    (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1)) (hχ : chimov = 1 ∨ chimov = -1)
    (hN : (rmov : ℤ) + 1 - chimov * amov ≠ 0) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (hlen : v2 (central DW.det) =
      ((2 * ((padicValInt 2 ((rmov : ℤ) + 1 - chimov * amov) : ℕ) : ℤ) + 4 * (ω : ℤ) : ℤ) :
        WithTop ℤ))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ))
    (φ' : Gloc K P.wmov'.1) (hres' : Nat.card (𝓞 K ⧸ P.wmov'.1.asIdeal) = rmov)
    (hφ' : urRes K P.wmov'.1 φ' = frobElt (eUr K P.wmov'.1)) :
    ∃ Q : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
      (genuineBlocks hP P M φ hres hφ hχ hN eW hlen Pr).FrZ =
        (Q : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
          localTateMatrix (Ecurve ℓ) (genuineBlocks hP P M φ hres hφ hχ hN eW hlen Pr).wmov' φ' *
          ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
  hFrGal'_of_conj hC M P.wmov P.wmov' φ φ' P.hwmov P.hwmov' hres hres' hφ hφ'

end ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
