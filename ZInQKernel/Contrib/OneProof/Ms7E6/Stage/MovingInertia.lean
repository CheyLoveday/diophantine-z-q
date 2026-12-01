import ZInQKernel.Contrib.OneProof.Ms7E6.Stage.StageH0

/-!
# The moving-prime scalar from inertia at the moving prime

Manuscript `diophantine_zq.tex`: tex 2724–2737 (`M_i = (T₂E ⊗ A_i)(χ_h Ψ_i)`, `Ψ_i = (1 + t)^{ξ_i}`
ramified at the moving prime `r_i`), tex 4260–4262 (the moving character is surjective on
inertia at `r_i`), tex 4269–4270 (each moving prime is chosen outside the old support, which
contains the primes of `h`), tex 4774–4777 (moving-prime inertia has scalar difference `t`).

Take `σ` in the inertia group at the chosen place above the moving prime `r_s` with
`ψ_s(σ) = 1` (the presentation's `inertia_onto`). Then `σ` acts on `M_s` as `1 + t`:

* on `E[2^s]` trivially: `E` has good reduction at `r_s ∤ 2N` (Néron–Ogg–Shafarevich);
* on `√h` trivially: `K(√h)/K` is unramified at the places above `r_s ∤ 2h`;
* through `Ψ_s` as `(1 + t)^{ψ_s(σ)} = 1 + t`.

Inputs, each an exact statement:
* `NOSInertiaTwoPower ℓ` (printed: Néron–Ogg–Shafarevich, Silverman AEC VII.7.1, with the
  identification of `newformLevel` with the conductor, Carayol 1986; UNREAD): inertia at a place
  above a prime `p ∤ 2N` acts trivially on the `2`-power torsion of `E` over `K_S`;
* `SqrtInertiaFixed` (printed: a square root of an integer `h` generates an extension unramified
  at the places above `p ∤ 2h`, e.g. Neukirch, Algebraic Number Theory, I.8 and II.10; UNREAD):
  inertia at such a place fixes the square root;
* `MovingPrimeOffH P s` (manuscript, tex 4269–4270): the moving prime `r_s` does not divide `h`;
  on `U`-many stages it is PROVED (`movingPrimeOffH_eventually`: the moving primes are injective
  in the stage and `h ≠ 0`), so the adapters do not ask for it.

PROVED:
* `riPresentation_h_ne_zero`, **`movingPrimeOffH_eventually`**;
* `baseChangeAct_eq_self`, `mcoef_smul_scalar`, **`riM_smul_of_inertia`**: the action of the
  inertia element on `M_s`, from the three facts at `σ`;
* **`movingScalarAt_of_prints`**: `MovingScalarAt P s` from the three inputs and the
  presentation's `inertia_onto`, `r_prime`, `r_not_twoN`, `placeR_over`, `hψf`;
* **`stageH0SplitT_riCx_of_prints`**: `StageH0SplitT (riCx P s)` from the same inputs.

Kinds: definitions (statements) and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open ZInQ.Manuscript.MsEq35 ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef tA)
open ZInQ.Manuscript.RC.Limits (stageEquiv stageEquiv_mk)
open ZInQ.Contrib.OneProof.Ms3Eq35 (StageH0SplitT tS)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.CloudB3RC53.Duality (baseChangeAct baseChangeAct_tmul)
open NumberField IsDedekindDomain TensorProduct
open scoped PowerSeries.WithPiTopology

/-- **Néron–Ogg–Shafarevich for the `2`-power torsion** (printed: Silverman, AEC VII.7.1, good
reduction at `p ∤ N`, `N = newformLevel E` the conductor by Carayol 1986; UNREAD): for the
elliptic curve `E = E_ℓ`, every
number field `K`, support `S`, prime `p ∤ 2N` and place `v` of `K` above `p`, the inertia group
at `v` acts trivially on the `2^n`-torsion of `E` over `K_S`. Kind: definition (a statement;
printed input). -/
def NOSInertiaTwoPower (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (p : ℕ), p.Prime →
    ¬ p ∣ 2 * newformLevel (Ecurve ℓ) → ∀ v ∈ placesOf K (p : ℤ),
    ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion K),
    ∀ (n : ℕ) (T : TorsS K S ((Ecurve ℓ).baseChange K) ((2 ^ n : ℕ) : ℤ)), locMap K S v σ • T = T

/-- **Square roots of integers are unramified away from `2h`** (printed: e.g. Neukirch, Algebraic
Number Theory, I.8 and II.10; UNREAD): for every number field `K`, support `S`, `x ∈ K_S` with
`x² = h ∈ ℤ`, prime `p ∤ 2h` and place `v` of `K` above `p`, the inertia group at `v` fixes `x`.
Kind: definition (a statement; printed input). -/
def SqrtInertiaFixed : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (x : KS K S)
    (h : ℤ), x ^ 2 = algebraMap K (KS K S) (h : K) → ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 2 * h →
    ∀ v ∈ placesOf K (p : ℤ), ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion K),
    galS K S (locMap K S v σ) x = x

/-- The base change of an action that is trivial on `T` is trivial on `R ⊗ T`. Kind: PROVED. -/
theorem baseChangeAct_eq_self {Γ : Type} [Group Γ] (R : Type) [CommRing R] (T : Type)
    [AddCommGroup T] [DistribMulAction Γ T] (g : Γ) (hg : ∀ t : T, g • t = t)
    (x : R ⊗[ℤ] T) : baseChangeAct R T g x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r t => rw [baseChangeAct_tmul, hg]
  | add x y hx hy => rw [map_add, hx, hy]

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h k : ℤ} (P : RIPresentation ℓ h k)

/-- **The moving prime avoids `h`** (manuscript, tex 4269–4270: each moving prime is chosen
outside the old support). Kind: definition (a statement; manuscript input). -/
def MovingPrimeOffH (s : ℕ) : Prop :=
  ¬ ((P.Ψ.r s : ℕ) : ℤ) ∣ h

omit [(Ecurve ℓ).IsElliptic] in
/-- An element acting trivially on `E[2^s]` with character value `1 + t` acts on `M_s` as
`1 + t`. Kind: PROVED. -/
theorem mcoef_smul_scalar (s : ℕ) (g : GKS P.K (P.S₀ s))
    (hT : ∀ T : TorsS P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) ((2 ^ s : ℕ) : ℤ), g • T = T)
    (hα : ((P.alphaF s s g : (Acoef s)ˣ) : Acoef s) = 1 + tA s)
    (x : Mcoef P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) s (P.alphaF s s)) :
    g • x = (1 + tS s) • x := by
  rw [CoefMod.smul_def, CoefMod.act_apply]
  erw [baseChangeAct_eq_self _ _ _ hT x]
  rw [hα]
  change _ = stageEquiv s (1 + tS s) • x
  rw [map_add, map_one, stageEquiv_mk, ZInQ.Manuscript.RC.Wiring.stageMap_X]
  rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- **The inertia element acts on `M_s` as `1 + t`** (tex 2724–2737, 4774–4777): if it fixes
`E[2^s]` and `√h`, and `ψ_s` takes the value `1` on it. Kind: PROVED. -/
theorem riM_smul_of_inertia (s : ℕ) (σ : Gloc P.K (P.Ψ.placeR s))
    (hT : ∀ T : TorsS P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) ((2 ^ s : ℕ) : ℤ),
      locMap P.K (P.S₀ s) (P.Ψ.placeR s) σ • T = T)
    (hq : galS P.K (P.S₀ s) (locMap P.K (P.S₀ s) (P.Ψ.placeR s) σ) (P.sh s) = P.sh s)
    (hψ : P.Ψ.ψ s (locMap P.K (P.Ψ.Sr s) (P.Ψ.placeR s) σ) = Multiplicative.ofAdd 1)
    (m : riM P s s) :
    (locMap P.K (P.S₀ s) (P.Ψ.placeR s) σ) • m = (1 + tS s) • m := by
  cases s with
  | zero =>
    have : Subsingleton (riM P 0 0) := Module.subsingleton (StageRing 0) _
    exact Subsingleton.elim _ _
  | succ n =>
  have hξ : P.ξ (n + 1) (locMap P.K (P.S₀ (n + 1)) (P.Ψ.placeR (n + 1)) σ) =
      Multiplicative.ofAdd 1 := by
    change P.Ψ.ψ (n + 1) (inflMap P.K (P.hSr (n + 1)) (locMap P.K (P.S₀ (n + 1)) _ σ)) = _
    rw [locMap_compat]
    exact hψ
  have hα : ((P.alphaF (n + 1) (n + 1) (locMap P.K (P.S₀ (n + 1)) (P.Ψ.placeR (n + 1)) σ) :
      (Acoef (n + 1))ˣ) : Acoef (n + 1)) = 1 + tA (n + 1) := by
    change (((intUnitsTo (Acoef (n + 1))) (quadChar (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1))
      (locMap P.K (P.S₀ (n + 1)) (P.Ψ.placeR (n + 1)) σ)) *
      (P.ψf (n + 1) (n + 1)) (P.ξ (n + 1) (locMap P.K (P.S₀ (n + 1)) (P.Ψ.placeR (n + 1)) σ)) :
        (Acoef (n + 1))ˣ) : Acoef (n + 1)) = _
    have hq' : quadChar (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1))
        (locMap P.K (P.S₀ (n + 1)) (P.Ψ.placeR (n + 1)) σ) = 1 := by
      simp only [quadChar, MonoidHom.coe_mk, OneHom.coe_mk, hq, ↓reduceIte]
    have hfact : Fact (1 < 2 ^ (2 * (n + 1))) := ⟨Nat.one_lt_pow (by omega) (by norm_num)⟩
    rw [hq', map_one, one_mul, hξ, P.hψf]
    change ((onePlusT (n + 1) ^ (Multiplicative.toAdd
      (Multiplicative.ofAdd (1 : ZMod (2 ^ (2 * (n + 1)))))).val : (Acoef (n + 1))ˣ) :
        Acoef (n + 1)) = _
    rw [toAdd_ofAdd, ZMod.val_one, pow_one, coe_onePlusT]
  have hT' : ∀ T : TorsS P.K (P.S₀ (n + 1)) ((Ecurve ℓ).baseChange P.K)
      ((2 ^ (n + 1) : ℕ) : ℤ), inflMap P.K (subset_refl (P.S₀ (n + 1)))
        (locMap P.K (P.S₀ (n + 1)) (P.Ψ.placeR (n + 1)) σ) • T = T := by
    rw [locMap_compat]; exact hT
  rw [← locMap_compat P.K (subset_refl (P.S₀ (n + 1)))] at hα
  exact mcoef_smul_scalar P (n + 1) _ hT' hα m

omit [(Ecurve ℓ).IsElliptic] in
/-- A prime `r ∤ 2N` that does not divide `h` does not divide `2h`. Kind: PROVED. -/
theorem not_dvd_two_mul_h (s : ℕ) (hr : MovingPrimeOffH P s) :
    ¬ ((P.Ψ.r s : ℕ) : ℤ) ∣ 2 * h := by
  intro hd
  have hp : Prime ((P.Ψ.r s : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp (P.Ψ.r_prime s)
  rcases hp.dvd_or_dvd hd with h2 | hh
  · have h2' : P.Ψ.r s ∣ 2 := by exact_mod_cast h2
    exact P.Ψ.r_not_twoN s (dvd_mul_of_dvd_left h2' _)
  · exact hr hh

omit [(Ecurve ℓ).IsElliptic] in
include P in
/-- **`h ≠ 0` for every presentation**: `√h ≠ 0` (`hs0`) and `(√h)² = h`. Kind: PROVED. -/
theorem riPresentation_h_ne_zero : h ≠ 0 := by
  rintro rfl
  have e := P.hs 0
  rw [Int.cast_zero, map_zero] at e
  exact P.hs0 0 ((pow_eq_zero_iff two_ne_zero).mp e)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The moving prime avoids `h` at all but finitely many stages**: the moving primes are
injective in the stage (`r_injective`) and `h ≠ 0` has finitely many divisors; hence at
`U`-many stages for a non-principal `U`. So the manuscript choice of tex 4269–4270 is not needed
as an input on `U`-many stages. Kind: PROVED. -/
theorem movingPrimeOffH_eventually (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    ∀ᶠ s in (U : Filter ℕ), MovingPrimeOffH P s := by
  have hh : h ≠ 0 := riPresentation_h_ne_zero P
  have hfin : {s | ((P.Ψ.r s : ℕ) : ℤ) ∣ h}.Finite := by
    refine ((Nat.divisors h.natAbs).finite_toSet.preimage P.Ψ.r_injective.injOn).subset ?_
    intro s hs
    simp only [Set.mem_preimage, Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.natCast_dvd.mp hs, Int.natAbs_ne_zero.mpr hh⟩
  exact hU (Filter.eventually_cofinite.2 (by simpa [MovingPrimeOffH] using hfin))

/-- **The moving-prime scalar from the printed facts** (tex 2724–2737, 4260–4262, 4269–4270,
4774–4777): an inertia element at the moving place with `ψ_s = 1` acts on `M_s` as `1 + t`.
Kind: PROVED. -/
theorem movingScalarAt_of_prints (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed) (s : ℕ)
    (hr : MovingPrimeOffH P s) : MovingScalarAt P s := by
  obtain ⟨σ, hσI, hσ⟩ := P.Ψ.inertia_onto s 1
  refine ⟨locMap P.K (P.S₀ s) (P.Ψ.placeR s) σ, riM_smul_of_inertia P s σ ?_ ?_ hσ⟩
  · exact hN P.K (P.S₀ s) (P.Ψ.r s) (P.Ψ.r_prime s) (P.Ψ.r_not_twoN s) _ (P.Ψ.placeR_over s)
      σ hσI s
  · exact hQ P.K (P.S₀ s) (P.sh s) h (P.hs s) (P.Ψ.r s) (P.Ψ.r_prime s)
      (not_dvd_two_mul_h P s hr) _ (P.Ψ.placeR_over s) σ hσI

/-- **`StageH0SplitT (riCx P s)` from the printed facts** (tex 4774–4777). Kind: PROVED. -/
theorem stageH0SplitT_riCx_of_prints (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed)
    (s : ℕ) (hr : MovingPrimeOffH P s) : StageH0SplitT (riCx P s) :=
  stageH0SplitT_riCx P s (movingScalarAt_of_prints P hN hQ s hr)

end ZInQ.Contrib.OneProof.Ms7E6
