import ZInQKernel.Contrib.OneProof.GaloisPRKummer
import ZInQKernel.Contrib.OneProof.RC.Even.AppEFamSEqK16S
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV1
import ZInQKernel.Contrib.OneProof.K16EllDet

/-! # The rows replacing the six-term hypothesis `hSixW`

Each definition below is one cited statement (a row) of the split of the headline binder
`hSixW : ∀ fam x, CorankZero … → EllSixTermHypW …`; the constructor
`ellSixTermHypW_of_rows` (in `GaloisSixTermRowsBuild`) assembles the old structure from them.

* `GlobalFinite415`: finiteness of `H^q(G_S, A)` for finite `A` of `2`-power order, `2 ∈ S`
  (Milne, ADT I Cor. 4.15, p. 62; NSW (8.3.20)(i)).
* `LocalTate718W`: finiteness of local cohomology and vanishing in degree `3` at the finite
  places of `S` (NSW (7.1.8)(i) and (iii)).
* `ADTI33Row`: Milne, ADT I Lemma 3.3, p. 41, at every prime (as printed).
* `WeilAVRow ℓ`: for each family (with `E_ℓ` of good reduction outside `S`), Weil pairings `e_n` on
  `E_ℓ[2ⁿ](K_S)` with the level compatibility
  `2 • e_{n+1}(a, a') = e_n(2a, 2a')` (Milne, AV Lemma 16.1, p. 131) and skew-symmetry
  (Milne, AV Ex. 16.3, referring to Mumford, *Abelian Varieties*, §24, p. 237, read over `ℂ` and
  transported to `ℚ̄` by base change; AV Prop. 16.6, p. 134, for the rest). Here `towerU` is multiplication by `2` (`coe_towerU_apply`).
* `NSWDualityRow S`: one existential over the invariant maps, with Tate local duality in degrees two
  and one at every finite `v ∈ S` (NSW (7.2.6), p. 380), at the real place (NSW (7.2.17), p. 390),
  the Poitou–Tate statements (NSW (8.6.10), p. 489), perfectness of the explicit Sha pairing
  (NSW p. 487 with (8.6.8) and (8.6.7)), and injectivity of the invariant maps. All are read
  against NSW's invariant maps, through `ι : Ext²(G_v, μS) = H²(k_v, μ_{2^∞}) =
  lim→ₘ H²(k_v, μ_{2^m})` (NSW (1.5.1), p. 45) `↪ H²(k_v, k̄_v^×)` (Kummer sequence and Hilbert 90,
  NSW (6.2.1), p. 344, as after (6.3.5), p. 351), then `inv_v` (NSW (7.1.4), p. 375); at the real
  place, NSW (7.2.17), p. 390.
* `PRKummerRow`: Poonen–Rains, Prop. 4.11 (`PRKummerAt`), at every place of `S` and every level, in
  the setting of their §4: `S` contains `2`, the real place (always among the places of
  `gsDataS`), and every prime of bad reduction of `E` (`GoodRedOutside S E`).
-/

universe w

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre Abelian ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.TopDegreeDescent

attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic
  ZInQ.Manuscript.RC.Even.Assembled.ellE_isElliptic_fam

/-- Global finiteness (Milne, ADT I Cor. 4.15). -/
def GlobalFinite415 : Prop :=
  ∀ S : Finset ℕ, 2 ∈ S → (∀ p ∈ S, p.Prime) → (gsDataS S (invv₀ S) (invR₀ S)).FiniteCohGS

/-- Local finiteness and top-degree vanishing at the finite places (NSW (7.1.8)(i), (iii)). -/
def LocalTate718W [HasDerivedCategory.{w} AddCommGrpCat.{0}] : Prop :=
  ∀ S : Finset ℕ, (gsDataS S (invv₀ S) (invR₀ S)).FiniteCohLocal ∧
    ∀ v : placesS S, TopDegreeVanishing (GvS S v)

/-- Milne, ADT I Lemma 3.3, p. 41, as printed, at every prime. -/
def ADTI33Row : Prop := ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ)

/-- **Weil pairings on `E_ℓ`** with level compatibility and skew-symmetry (Milne AV §16), at a prime
set outside which `E_ℓ` has good reduction. -/
def WeilAVRow (ℓ : ℕ) [NeZero ℓ] (N : ℕ) : Prop :=
  ∀ fam : BinaryFamily N, GoodRedOutside (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) →
    ∃ e : ∀ n, WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n,
      WeilLevelCompat _ _ e ∧ ∀ n (a b : (towerA (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n).obj.V),
        (e n).1 a b = -(e n).1 b a

/-- **The NSW duality row** at the prime set `S`. The conjunct names `PoitouTate410b` and
`PoitouTate410b_one` are historical (Milne ADT I.4.10); the prints are NSW: (7.2.6), p. 380 (local
duality at the finite places), (7.2.17), p. 390 (the real place), (8.6.10), p. 489 (Poitou–Tate),
p. 487 with (8.6.8) and (8.6.7) (the explicit Sha pairing). The explicit pairing (`GSData.val`)
uses NSW's first expression on p. 487, `Σ_v inv_v(y′_v ∪ x_v − z_v)`; the alternative expression
printed on the same page carries a sign error and is not used. -/
def NSWDualityRow (S : Finset ℕ) : Prop :=
  ∃ (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂),
    (∀ v, (gsDataS S invv invR).LocalDualityH2 v) ∧ (gsDataS S invv invR).PoitouTate410b ∧
      (∀ v, (gsDataS S invv invR).LocalDualityH1 v) ∧ (gsDataS S invv invR).LocalDualityH1R ∧
      (gsDataS S invv invR).PoitouTate410b_one ∧ (gsDataS S invv invR).ShaPairingPerfect ∧
      (∀ v, Function.Injective (invv v)) ∧ Function.Injective invR

/-- **The NSW duality row** at every admissible prime set. -/
def NSWDualityRowAll : Prop :=
  ∀ S : Finset ℕ, 2 ∈ S → (∀ p ∈ S, p.Prime) → NSWDualityRow S

/-- **Poonen–Rains, Prop. 4.11**, for the constituents `E_ℓ^{(h)}` at `S = famS N fam x`. -/
def PRKummerRow (ℓ : ℕ) [NeZero ℓ] {N : ℕ} (hN : EllPinnedN ℓ N) : Prop :=
  ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
    PRKummerAt (ExpStar.famS N fam x) (ellE ℓ (fam.h x)) (two_mem_ellS hN.ne_zero _ _)

end ZInQ.Contrib.GaloisPT
