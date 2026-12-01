import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Bridge
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Source
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Sieve
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Blocks
import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Gaps

/-!
# The even source `g` as a form of `Wt32`

Manuscript tex 7792–7800 (Proposition `ex:app-even-phase`): "there is an algebraic holomorphic
cuspidal form of weight `3/2`, normalized by `a(D₀) = 1`, with the scalar characters `ψ, η` …
It has the prescribed coefficient support", and tex 9473–9478: "The coefficients of `g` vanish at
all indices not prime to `S` … imposed by an exact zero-or-retain Fourier sieve".

The tree's even source `G : GenuineEvenSource` carries the form `G.P.g` with
`IsHalfIntegralWeightCuspForm 3 G.P.N G.P.ψ G.P.g` (multiplier `θ(γz)/θ(z)`, level `G.P.N`,
`4 ∣ G.P.N`, its primes in `S`) and `hiwCoeff G.P.g 1 ≠ 0`. The coefficients the constituent
models read are `evenCoeff G n = [evenUnitSieve S n] a(n)/a(1)`.

PROVED here (from the printed theta law `ThetaMultiplierLaw`): `G.P.g` is a form of `Wt32` with
character `G.P.ψ` (`Source.lean`: quotient law → explicit law, evenness, cusp bound,
`q`-expansion), and the sieved normalized series `∑ evenCoeff G n qⁿ` is a form of `Wt32` at level
`G.P.N m²`, `m = 8 ∏_{q ∈ S} q`, with the same character (`Wt32.sieve`: the sieve condition is
stable under unit squares). Bundled as `EvenSourceWt32 G`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Manifold
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource)
open ZInQ.Manuscript.RC.PrintsAnalytic (IsHalfIntegralWeightCuspForm hiwCoeff)
open ZInQ.Manuscript.RC.KSplitSeed (evenCoeff evenUnitSieve)

/-- The cusp function of the zero function vanishes, so its `q`-expansion is zero. -/
theorem hiwCoeff_zero (n : ℕ) : hiwCoeff (fun _ : ℍ => (0 : ℂ)) n = 0 := by
  have hc : cuspFunction 1 (fun _ : ℍ => (0 : ℂ)) = 0 := by
    funext q
    unfold cuspFunction Function.Periodic.cuspFunction
    by_cases hq : q = 0
    · subst hq
      simp only [Function.update_self]
      apply Filter.Tendsto.limUnder_eq
      have : ((fun _ : ℍ => (0 : ℂ)) ∘ ofComplex) ∘ Function.Periodic.invQParam 1 =
          fun _ => (0 : ℂ) := rfl
      rw [this]
      exact tendsto_const_nhds
    · simp [Function.update_of_ne hq]
  unfold hiwCoeff qExpansion
  rw [hc]
  simp

/-- **A tree form of weight `3/2` is a form of `Wt32`** (from the printed theta law). -/
theorem exists_wt32_of_hiw (hθ : ThetaMultiplierLaw) {N₀ : ℕ} {ψ : DirichletCharacter ℂ N₀}
    {g : ℍ → ℂ} (hg : IsHalfIntegralWeightCuspForm 3 N₀ ψ g) (hne : ∃ z, g z ≠ 0) (N' : ℕ)
    (h : N₀ = 4 * N') :
    ∃ f : Wt32 N' (DirichletCharacter.changeLevel (h ▸ dvd_refl N₀) ψ), f.toFun = g := by
  subst h
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := UpperHalfPlane.mdifferentiable_iff.mpr hg.1
  have hdiv : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 (4 * N') → ∀ z : ℍ,
      g (γ • z) = ψ (γ 1 1 : ZMod (4 * N')) * (thetaH (γ • z) / thetaH z) ^ 3 * g z :=
    fun γ hγ z => hg.2.1 γ hγ z
  rw [DirichletCharacter.changeLevel_self]
  refine ⟨⟨g, hmd, transform_of_div hθ hmd hdiv, cusp_of_tendsto ?_,
    even_of_div hmd hdiv hne⟩, rfl⟩
  intro α
  have := hg.2.2 α
  convert this using 3
  norm_num [autDen]


/-- `((x mod c) mod b) mod a = x mod a` for `a ∣ b`. -/
theorem cast_cast_of_dvd {a b c : ℕ} [NeZero b] [NeZero c] (hab : a ∣ b) (x : ZMod c) :
    (((x.cast : ZMod b)).cast : ZMod a) = (x.cast : ZMod a) := by
  rw [ZMod.cast_eq_val (x.cast : ZMod b), val_cast_mod, ZMod.cast_eq_val x,
    ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ hab

/-- The sieve modulus `8 ∏_{q ∈ S} q`. -/
def sieveMod (S : Finset ℕ) : ℕ := 8 * ∏ q ∈ S, q

theorem sieveMod_ne_zero {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) : sieveMod S ≠ 0 := by
  unfold sieveMod
  refine Nat.mul_ne_zero (by norm_num) ?_
  rw [Finset.prod_ne_zero_iff]
  exact fun q hq => (hS q hq).ne_zero

theorem dvd_sieveMod {S : Finset ℕ} {q : ℕ} (hq : q ∈ S) : q ∣ sieveMod S :=
  Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hq) 8

theorem eight_dvd_sieveMod (S : Finset ℕ) : 8 ∣ sieveMod S := dvd_mul_right 8 _

theorem evenUnitSieve_mod {S : Finset ℕ} (n : ℕ) :
    evenUnitSieve S (n % sieveMod S) ↔ evenUnitSieve S n := by
  unfold evenUnitSieve
  have h1 : ∀ q ∈ S, (q ∣ n % sieveMod S ↔ q ∣ n) := fun q hq =>
    Nat.dvd_mod_iff (dvd_sieveMod hq)
  have h2 : n % sieveMod S % 8 = n % 8 := Nat.mod_mod_of_dvd _ (eight_dvd_sieveMod S)
  have h3 : ∀ q ∈ S, (((n % sieveMod S : ℕ) : ZMod q) = (n : ZMod q)) := fun q hq =>
    (ZMod.natCast_eq_natCast_iff' _ _ q).2 (Nat.mod_mod_of_dvd _ (dvd_sieveMod hq))
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun q hq => by rw [← h1 q hq]; exact ha q hq, fun q hq => ?_⟩
    obtain ⟨hb1, hb2⟩ := hb q hq
    exact ⟨fun h => by rw [← h2]; exact hb1 h, fun h => by rw [← h3 q hq]; exact hb2 h⟩
  · rintro ⟨ha, hb⟩
    refine ⟨fun q hq => by rw [h1 q hq]; exact ha q hq, fun q hq => ?_⟩
    obtain ⟨hb1, hb2⟩ := hb q hq
    exact ⟨fun h => by rw [h2]; exact hb1 h, fun h => by rw [h3 q hq]; exact hb2 h⟩

theorem evenUnitSieve_mul_sq {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (a e : ℕ)
    (he : ∀ q ∈ S, ¬ q ∣ e) (he2 : Odd e) :
    evenUnitSieve S (a * e ^ 2) ↔ evenUnitSieve S a := by
  unfold evenUnitSieve
  have h1 : ∀ q ∈ S, (q ∣ a * e ^ 2 ↔ q ∣ a) := fun q hq => by
    constructor
    · intro h
      rcases (hS q hq).dvd_mul.1 h with h | h
      · exact h
      · exact absurd ((hS q hq).dvd_of_dvd_pow h) (he q hq)
    · intro h; exact Dvd.dvd.mul_right h _
  have h2 : a * e ^ 2 % 8 = a % 8 := by
    obtain ⟨k, rfl⟩ := he2
    have : (2 * k + 1) ^ 2 = 8 * (k * (k + 1) / 2) + 1 := by
      have hk : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      obtain ⟨j, hj⟩ := hk
      rw [hj, Nat.mul_div_cancel_left j (by norm_num : 0 < 2)]
      nlinarith [hj]
    rw [this, show a * (8 * (k * (k + 1) / 2) + 1) = 8 * (a * (k * (k + 1) / 2)) + a by ring]
    exact Nat.mul_add_mod _ _ _
  have h3 : ∀ q ∈ S, q ≠ 2 → (IsSquare (((a * e ^ 2 : ℕ)) : ZMod q) ↔ IsSquare (a : ZMod q)) := by
    intro q hq _
    have : Fact q.Prime := ⟨hS q hq⟩
    have hne : (e : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact he q hq
    push_cast
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r / e, ?_⟩
      field_simp
      linear_combination hr
    · rintro ⟨r, hr⟩
      exact ⟨r * e, by rw [hr]; ring⟩
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun q hq => by rw [← h1 q hq]; exact ha q hq, fun q hq => ?_⟩
    obtain ⟨hb1, hb2⟩ := hb q hq
    exact ⟨fun h => by rw [← h2]; exact hb1 h, fun h => (h3 q hq h).1 (hb2 h)⟩
  · rintro ⟨ha, hb⟩
    refine ⟨fun q hq => by rw [h1 q hq]; exact ha q hq, fun q hq => ?_⟩
    obtain ⟨hb1, hb2⟩ := hb q hq
    exact ⟨fun h => by rw [h2]; exact hb1 h, fun h => (h3 q hq h).2 (hb2 h)⟩

open Classical in
/-- The sieve `evenUnitSieve S` as a function of the residue modulo `8 ∏_{q ∈ S} q`. -/
def sieveFn (S : Finset ℕ) : ZMod (sieveMod S) → ℂ :=
  fun v => if evenUnitSieve S v.val then 1 else 0

open Classical in
theorem sieveFn_natCast {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (n : ℕ) :
    sieveFn S (n : ZMod (sieveMod S)) = if evenUnitSieve S n then 1 else 0 := by
  have : NeZero (sieveMod S) := ⟨sieveMod_ne_zero hS⟩
  unfold sieveFn
  rw [ZMod.val_natCast]
  by_cases h : evenUnitSieve S n
  · rw [ite_eq_left_iff.2 (fun h' => absurd ((evenUnitSieve_mod n).2 h) h'),
      ite_eq_left_iff.2 (fun h' => absurd h h')]
  · rw [ite_eq_right_iff.2 (fun h' => absurd ((evenUnitSieve_mod n).1 h') h),
      ite_eq_right_iff.2 (fun h' => absurd h' h)]

theorem sieveFn_sq {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (v : ZMod (sieveMod S))
    (d : (ZMod (sieveMod S))ˣ) : sieveFn S (v * (d : ZMod (sieveMod S)) ^ 2) = sieveFn S v := by
  have : NeZero (sieveMod S) := ⟨sieveMod_ne_zero hS⟩
  have hd : Nat.Coprime (d : ZMod (sieveMod S)).val (sieveMod S) :=
    (ZMod.isUnit_iff_coprime _ _).1 (by simp)
  have e1 : v * (d : ZMod (sieveMod S)) ^ 2 =
      ((v.val * (d : ZMod (sieveMod S)).val ^ 2 : ℕ) : ZMod (sieveMod S)) := by
    push_cast; simp [ZMod.natCast_val, ZMod.cast_id]
  rw [e1, sieveFn_natCast hS]
  conv_rhs => rw [← ZMod.natCast_zmod_val v, sieveFn_natCast hS]
  rw [evenUnitSieve_mul_sq hS]
  · intro q hq hqd
    have := Nat.Coprime.coprime_dvd_right (dvd_sieveMod hq) hd
    exact (hS q hq).one_lt.ne' (Nat.Coprime.eq_one_of_dvd this.symm hqd)
  · have h2 : Nat.Coprime (d : ZMod (sieveMod S)).val 2 :=
      Nat.Coprime.coprime_dvd_right (dvd_trans (by norm_num) (eight_dvd_sieveMod S)) hd
    exact Nat.Coprime.odd_of_right h2

section Bundle

variable {ℓ : ℕ}
  {C : ZInQ.Manuscript.RC.Even.CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
  {k : ℤ} {hk : k < 0} {S : Finset ℕ}

/-- **The even source as a form of `Wt32`**: the series `∑ evenCoeff G n qⁿ` is a form of weight
`3/2` on `Γ₀(4N)`, the primes of `4N` lie in `S`, and its character is `G.P.ψ` on the units. -/
structure EvenSourceWt32 (G : GenuineEvenSource C hk S) where
  N : ℕ
  ne : NeZero N
  ψ : DirichletCharacter ℂ (4 * N)
  f : Wt32 N ψ
  hq : HasQSeries f.toFun (evenCoeff G)
  hPN : G.P.N ∣ 4 * N
  levelS : ∀ q, q.Prime → q ∣ 4 * N → q ∈ S
  char : ∀ u : (ZMod (4 * N))ˣ, ψ u = G.P.ψ ((u : ZMod (4 * N)).cast)

theorem two_mem_S (G : GenuineEvenSource C hk S) : 2 ∈ S :=
  G.P.hNS 2 Nat.prime_two (dvd_trans (by norm_num) G.P.hN)

theorem source_ne_zero (G : GenuineEvenSource C hk S) : ∃ z, G.P.g z ≠ 0 := by
  by_contra h
  push Not at h
  have hg : G.P.g = fun _ => 0 := funext h
  have := G.P.ha₀
  rw [hg, hiwCoeff_zero] at this
  exact this rfl

/-- **The even source is a form of `Wt32`** (PROVED from the printed theta law). -/
theorem nonempty_evenSourceWt32 (hθ : ThetaMultiplierLaw) (G : GenuineEvenSource C hk S) :
    Nonempty (EvenSourceWt32 G) := by
  have hS : ∀ q ∈ S, q.Prime := G.P.hS₀
  have h4 := G.P.hN
  set N' := G.P.N / 4 with hN'
  have hNeq : G.P.N = 4 * N' := (Nat.mul_div_cancel' h4).symm
  have hN0 : G.P.N ≠ 0 := by
    intro h0
    have hfac := G.P.hNS 5 (by norm_num) (by rw [h0]; exact dvd_zero 5)
    have hfac' := G.P.hNS 7 (by norm_num) (by rw [h0]; exact dvd_zero 7)
    -- the level is a positive multiple of four whose primes lie in `S`; `S` is finite, and
    -- every prime divides `0`, so `S` would contain every prime
    obtain ⟨q, hqS, hq⟩ := Nat.exists_infinite_primes (S.sup id + 1)
    have hqmem := G.P.hNS q hq (by rw [h0]; exact dvd_zero q)
    have hle : q ≤ S.sup id := Finset.le_sup (f := id) hqmem
    omega
  have : NeZero N' := ⟨by omega⟩
  obtain ⟨g₀, hg₀⟩ := exists_wt32_of_hiw hθ G.P.hg.1 (source_ne_zero G) N' hNeq
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G.P.g := hg₀ ▸ g₀.holo
  have hper : ∀ z : ℍ, G.P.g ((1 : ℝ) +ᵥ z) = G.P.g z := by
    intro z
    rw [← hg₀]
    exact g₀.periodic z _ 1 (by simp [add_comm])
  have hbd : IsBoundedAtImInfty G.P.g := by
    obtain ⟨c, A, hcA⟩ := g₀.cusp 1
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨c, A, fun z hz => ?_⟩
    have := hcA z hz
    simp only [one_smul, autDen] at this
    rw [← hg₀]
    simpa using this
  have hq₀ : HasQSeries g₀.toFun (hiwCoeff G.P.g) := by
    rw [hg₀]; exact hasQSeries_qExpansion hmd hper hbd
  have : NeZero (sieveMod S) := ⟨sieveMod_ne_zero hS⟩
  let f₁ := g₀.sieve (sieveMod S) (sieveFn S) (sieveFn_sq hS)
  let f := f₁.smul (hiwCoeff G.P.g 1)⁻¹
  have : NeZero (N' * sieveMod S ^ 2) := ⟨Nat.mul_ne_zero (NeZero.ne N') (by simp [NeZero.ne])⟩
  refine ⟨⟨N' * sieveMod S ^ 2, inferInstance, _, f, ?_, ?_, ?_, ?_⟩⟩
  · have h1 := (hq₀.sieveOp (sieveMod S) (sieveFn S)).smul (hiwCoeff G.P.g 1)⁻¹
    have e2 : evenCoeff G =
        (hiwCoeff G.P.g 1)⁻¹ • fun n : ℕ =>
          sieveFn S (n : ZMod (sieveMod S)) * hiwCoeff G.P.g n := by
      funext n
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold evenCoeff
      rw [sieveFn_natCast hS]
      split_ifs <;> simp [div_eq_inv_mul]
    rw [e2]
    exact h1
  · rw [hNeq]; exact Nat.mul_dvd_mul_left 4 (dvd_mul_right _ _)
  · intro q hq hqd
    rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
        (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by norm_num; exact h))
      rw [this]; exact two_mem_S G
    · rcases (Nat.Prime.dvd_mul hq).1 h with h' | h'
      · exact G.P.hNS q hq (by rw [hNeq]; exact Dvd.dvd.mul_left h' 4)
      · have h'' := hq.dvd_of_dvd_pow h'
        unfold sieveMod at h''
        rcases (Nat.Prime.dvd_mul hq).1 h'' with h3 | h3
        · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
            (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 by norm_num; exact h3))
          rw [this]; exact two_mem_S G
        · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
          rw [(Nat.prime_dvd_prime_iff_eq hq (hS r hr)).1 hqr]; exact hr
  · intro u
    have hu : IsUnit ((u : ZMod (4 * (N' * sieveMod S ^ 2))).cast : ZMod (4 * N')) :=
      (Units.map (ZMod.castHom (lvl_sq N' (sieveMod S)) (ZMod (4 * N'))).toMonoidHom u).isUnit
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ← hu.unit_spec,
      DirichletCharacter.changeLevel_eq_cast_of_dvd, hu.unit_spec]
    exact congrArg G.P.ψ (cast_cast_of_dvd (hNeq ▸ dvd_refl _) _)

end Bundle

end ZInQ.Contrib.OneProof.Ms3HalfWeight
