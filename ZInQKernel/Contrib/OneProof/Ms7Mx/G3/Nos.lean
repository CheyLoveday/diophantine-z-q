import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.LevelGuard
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.Sqrt

/-!
# The torsion input `NOSInertiaTwoPower`, from the division-point leaf for every tower

Manuscript `diophantine_zq.tex`, tex 4774–4777 (an inertia element at a moving prime acts trivially
on `T₂E`, the moving primes being prime to `2N`), and the unramified conditions at the good places
(tex 3470–3498, 5315–5318).

`Ms7E6.NOSInertiaTwoPower ℓ` asks: for every number field `K`, support `S`, prime `p ∤ 2N` and
place `v` of `K` above `p`, every element of the inertia subgroup of `G_{K_v}` fixes `E_ℓ(K_S)[2ⁿ]`
through the localization `G_{K_v} → G_{K,S}`. It is derived here from a statement about the
division points at the good places of odd residue characteristic, the print Milne, *Abelian
Varieties* (1986), Cor. 20.8, pp. 147–148, read for every division tower.

* `DivTowersUnramifiedAt W q`, `DivTowersUnramifiedGoodOdd W` (hypothesis predicates): at a good
  place of odd residue characteristic, every `σ ∈ G_{K_q}` with trivial unramified image fixes every
  point of every compatible tower of `2`-power division points of every local point.
* `divTowerUnramifiedGoodOdd_of_divTowers` (PROVED): this implies the chosen-tower form
  `Ms7Mx.E4.DivTowerUnramifiedGoodOdd`, since the chosen tower is a compatible tower.
* Caveat on the chosen-tower form: it does not reach the `2ⁿ`-torsion. At the local point `0` the
  chosen tower `divTower … 0` is one sequence of chosen halves (`Classical.choose`), and a given
  point of order `2ⁿ` need not lie on it. The form for every tower reaches it: every point `t` with
  `2ⁿ t = 0` lies on some tower of `0` (`exists_isDivTower_zero`).
* `halfTower`, `two_smul_halfTower`, `exists_isDivTower_zero` (definition, PROVED);
* `resUr_eq_one_of_mem_inertiaSubgroup` (PROVED): an inertia element has trivial image in
  `Gal(K_v^{ur}/K_v)`;
* `torsAlg_fixed_of_divTowers` (PROVED from the leaf): inertia fixes `E(K̄_v)[2ⁿ]`;
* `goodOddAt_of_not_dvd` (PROVED): at an admissible `ℓ`, a place above a prime `p ∤ 2N` is a good
  place of odd residue characteristic of `E_ℓ / K` (the model `E_ℓ` has discriminant `2304 ℓ⁶`,
  and the primes of `3ℓ` divide `N` by `Ms7E1.LevelSupport3`);
* **`nosInertiaTwoPower_of_divTowers`** (PROVED from the leaf): `NOSInertiaTwoPower ℓ` at an
  admissible `ℓ`, through the equivariant injection `E(K_S)[2ⁿ] → E(K̄_v)[2ⁿ]`
  (`KummerMaps.compTors_smul`, `KummerMaps.compTors_injective`).

The level is used by name only.

Kinds: definitions and PROVED; two hypothesis predicates (`DivTowersUnramifiedAt`,
`DivTowersUnramifiedGoodOdd`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
  ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC53Assist.CentralKummer (IsDivTower divTower isDivTower_divTower)
open ZInQ.Contrib.CloudB3RC53 (Ecurve Adm)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (GoodOddAt DivTowerUnramifiedAt DivTowerUnramifiedGoodOdd
  h3_of_levelSupport3)

/-! ### The leaf for every tower -/

section Leaf

variable {K : Type} [Field K] [NumberField K]

open scoped Classical in
/-- Hypothesis predicate (Milne, *Abelian Varieties* (1986), Cor. 20.8, pp. 147–148: the
`n`-division points of a rational point generate an étale extension over a normal base on which the
abelian scheme exists and `n` is invertible; tex 3471–3487, 5315–5318). **At `q`, inertia fixes
every `2`-power division tower of every local point**: every `σ ∈ G_{K_q}` with trivial unramified
image fixes every point of every compatible tower `R` of `2`-power division points (`R 0 = Q`,
`2 R (n + 1) = R n`) of every local point `Q`. -/
def DivTowersUnramifiedAt (W : WeierstrassCurve K) [W.IsElliptic] (q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  ∀ (Q : (W.baseChange (q.adicCompletion K)).toAffine.Point) (σ : Gloc K q),
    resUr K q σ = 1 →
      ∀ R : ℕ → PtAlg (q.adicCompletion K) (W.baseChange (q.adicCompletion K)),
        IsDivTower (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) Q R →
          ∀ n, σ • R n = R n

/-- Hypothesis predicate (Milne, *Abelian Varieties* (1986), Cor. 20.8, pp. 147–148; co-citation
Poonen–Rains, JAMS 2012, §4.2). **The division-point leaf for every tower**: at every good place
of odd residue characteristic, inertia fixes every `2`-power division tower of every local
point. -/
def DivTowersUnramifiedGoodOdd (W : WeierstrassCurve K) [W.IsElliptic] : Prop :=
  ∀ q, GoodOddAt W q → DivTowersUnramifiedAt W q

/-- **The chosen-tower form from the form for every tower.** PROVED. -/
theorem divTowerUnramifiedAt_of_divTowers (W : WeierstrassCurve K) [W.IsElliptic]
    (q : HeightOneSpectrum (𝓞 K)) (h : DivTowersUnramifiedAt W q) : DivTowerUnramifiedAt W q := by
  classical
  intro Q σ hσ n
  exact h Q σ hσ _ (isDivTower_divTower _ _ Q) n

/-- **The chosen-tower leaf from the leaf for every tower.** PROVED. -/
theorem divTowerUnramifiedGoodOdd_of_divTowers (W : WeierstrassCurve K) [W.IsElliptic]
    (h : DivTowersUnramifiedGoodOdd W) : DivTowerUnramifiedGoodOdd W :=
  fun q hq => divTowerUnramifiedAt_of_divTowers W q (h q hq)

end Leaf

/-! ### Towers of `0` through the `2`-power torsion -/

section Towers

variable {F : Type} [Field F] [CharZero F] {B : WeierstrassCurve F} [B.IsElliptic]

/-- A chosen sequence of successive halves of a point of `B(F̄)` (`B(F̄)` is divisible): `H 0 = t`
and `H (j + 1)` is a chosen half of `H j`. Definition (a choice). -/
def halfTower (t : PtAlg F B) (j : ℕ) : PtAlg F B :=
  Nat.rec (motive := fun _ => PtAlg F B) t
    (fun _ x => Classical.choose (exists_nsmul_eq (F := F) (B := B) 2 x)) j

/-- `2 H (j + 1) = H j` for the chosen halves. PROVED. -/
theorem two_smul_halfTower (t : PtAlg F B) (j : ℕ) :
    2 • halfTower t (j + 1) = halfTower t j :=
  Classical.choose_spec (exists_nsmul_eq (F := F) (B := B) 2 (halfTower t j))

/-- **Every point killed by `2ⁿ` lies on a division tower of `0`**: the tower
`R k = 2^{n - k} H (k - n)`, with `H` the chosen halves of `t`, satisfies `R 0 = 0`,
`2 R (k + 1) = R k` and `R n = t`. PROVED. -/
theorem exists_isDivTower_zero [DecidableEq F] {n : ℕ} {t : PtAlg F B}
    (ht : (2 ^ n : ℕ) • t = 0) : ∃ R : ℕ → PtAlg F B, IsDivTower F B 0 R ∧ R n = t := by
  refine ⟨fun k => (2 ^ (n - k) : ℕ) • halfTower t (k - n), ⟨?_, fun k => ?_⟩, ?_⟩
  · show (2 ^ (n - 0) : ℕ) • halfTower t (0 - n) = ZInQ.Manuscript.RC.CoefModules.basePt F B 0
    rw [Nat.sub_zero, Nat.zero_sub, map_zero]
    exact ht
  · show 2 • ((2 ^ (n - (k + 1)) : ℕ) • halfTower t (k + 1 - n)) =
      (2 ^ (n - k) : ℕ) • halfTower t (k - n)
    rcases Nat.lt_or_ge k n with hk | hk
    · rw [show k + 1 - n = 0 by omega, show k - n = 0 by omega,
        show n - k = n - (k + 1) + 1 by omega, pow_succ, mul_nsmul]
    · rw [show n - (k + 1) = 0 by omega, show n - k = 0 by omega,
        show k + 1 - n = k - n + 1 by omega, pow_zero, one_nsmul, one_nsmul]
      exact two_smul_halfTower t (k - n)
  · show (2 ^ (n - n) : ℕ) • halfTower t (n - n) = t
    rw [Nat.sub_self, pow_zero, one_nsmul]
    rfl

end Towers

/-! ### Inertia and the local torsion -/

section Local

variable {K : Type} [Field K] [NumberField K]

/-- **An inertia element has trivial unramified image**: an element of the inertia subgroup of
`G_{K_v}` fixes `K_v^{ur}`, so its restriction to `K_v^{ur}` is trivial. PROVED. -/
theorem resUr_eq_one_of_mem_inertiaSubgroup {v : HeightOneSpectrum (𝓞 K)} {σ : Gloc K v}
    (hσ : σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion K)) : resUr K v σ = 1 :=
  AlgEquiv.ext fun x => Subtype.ext ((AlgEquiv.restrictNormal_commutes σ _ x).trans
    ((TauCeti.mem_inertiaSubgroup_iff.1 hσ) x x.2))

/-- **Inertia fixes `E(K̄_v)[2ⁿ]`**, from the leaf at `v` (every point of order dividing `2ⁿ`
lies on a division tower of `0`). PROVED from the leaf. -/
theorem torsAlg_fixed_of_divTowers (W : WeierstrassCurve K) [W.IsElliptic]
    {v : HeightOneSpectrum (𝓞 K)} (h : DivTowersUnramifiedAt W v) {σ : Gloc K v}
    (hσ : resUr K v σ = 1) (n : ℕ)
    (t : TorsAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K)) (2 ^ n)) :
    σ • t = t := by
  classical
  obtain ⟨R, hR, hRn⟩ := exists_isDivTower_zero (AddSubgroup.torsionBy.nsmul_iff.1 t.2)
  apply Subtype.ext
  rw [coe_smul_torsAlg, ← hRn]
  exact h 0 σ hσ R hR n

/-- **A place above a prime `p ∤ 2N` is a good place of odd residue characteristic** of
`E_ℓ / K`, at an admissible `ℓ`: `p` is odd, and `p ∤ 3ℓ` because the primes of `3ℓ` divide `N`
(`Ms7E1.LevelSupport3`); the model `E_ℓ` has good reduction at the places prime to `6ℓ`
(`ChainActual.hasGoodReductionAt_of_not_mem`). PROVED. -/
theorem goodOddAt_of_not_dvd (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) {ℓ : ℕ}
    (hadm : Adm ℓ) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ 2 * newformLevel (Ecurve ℓ))
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ placesOf K (p : ℤ)) :
    GoodOddAt ((Ecurve ℓ).baseChange K) v := by
  have hv' : ((p : ℤ) : 𝓞 K) ∈ v.asIdeal := hv
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 : ¬ (p : ℤ) ∣ ((2 : ℕ) : ℤ) := fun hd =>
    hpN (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.1 hd) _)
  have hp3 : ¬ (p : ℤ) ∣ ((3 * ℓ : ℕ) : ℤ) := fun hd =>
    hpN (h3_of_levelSupport3 hls hadm p hp (Int.natCast_dvd_natCast.1 hd))
  have h2 : (((2 : ℕ) : ℤ) : 𝓞 K) ∉ v.asIdeal :=
    not_mem_of_isCoprime v ((hpZ.irreducible.coprime_iff_not_dvd).2 hp2) hv'
  have h3 : (((3 * ℓ : ℕ) : ℤ) : 𝓞 K) ∉ v.asIdeal :=
    not_mem_of_isCoprime v ((hpZ.irreducible.coprime_iff_not_dvd).2 hp3) hv'
  have h2' : (2 : 𝓞 K) ∉ v.asIdeal := by exact_mod_cast h2
  have h3' : ((3 * ℓ : ℕ) : 𝓞 K) ∉ v.asIdeal := by exact_mod_cast h3
  exact ⟨h2', ZInQ.Contrib.CloudB3E2.ChainActual.hasGoodReductionAt_of_not_mem ℓ v h2' h3'⟩

end Local

/-! ### The consumed statement -/

/-- **`NOSInertiaTwoPower ℓ` from the leaf** (tex 4774–4777), at an admissible `ℓ`: an inertia
element at a place `v` above `p ∤ 2N` has trivial unramified image, `v` is a good place of odd
residue characteristic, so by the leaf it fixes `E(K̄_v)[2ⁿ]`; the comparison
`E(K_S)[2ⁿ] → E(K̄_v)[2ⁿ]` along the embedding behind the localization is injective and
equivariant. PROVED from the leaf. -/
theorem nosInertiaTwoPower_of_divTowers {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ)
    (hleaf : ∀ (K : Type) [Field K] [NumberField K],
      DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K)) :
    ZInQ.Contrib.OneProof.Ms7E6.NOSInertiaTwoPower ℓ := by
  intro K _ _ S p hp hpN v hv σ hσ n T
  apply compTors_injective ((Ecurve ℓ).baseChange K) (2 ^ n) v
  rw [compTors_smul]
  exact torsAlg_fixed_of_divTowers _ (hleaf K v (goodOddAt_of_not_dvd hls hadm hp hpN hv))
    (resUr_eq_one_of_mem_inertiaSubgroup hσ) n _

end ZInQ.Contrib.OneProof.Ms7Mx.G3
