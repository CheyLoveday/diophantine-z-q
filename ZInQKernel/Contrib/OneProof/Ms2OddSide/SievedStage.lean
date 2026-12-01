import ZInQKernel.Contrib.OneProof.Ms2OddSide.Consumers

/-!
# The finite stage, its integral lift and the theta side with the prepared-filter factor

Manuscript `diophantine_zq.tex`, the finite Schwartz function (tex 8563–8566: "Additional fixed
unit-squareclass conditions multiply them by locally constant characteristic functions"),
(O.6) (tex 9094–9098: "An added finite coprimality or unit-squareclass sieve is realized by the
corresponding local characteristic function for `Q_B'`; the same modularity proof applies. At
primes outside the enlarged support the three indices `p²n, n, n/p²` have the same
retain-or-zero status").

A characteristic function `g` of the norm, invariant under multiplication by `p²` at every
prime `p` outside the enlarged support, is put into every layer of the stage:

* `sieveStage` (definition): the geometric theta stage with Schwartz function `f · 1_{g ∘ Nrd}`
  (`f_conj` from `Nrd(u x u⁻¹) = Nrd x`); `thetaCoeff_sieveStage` (PROVED);
* `sieveFrame` (definition): a `p`-frame with its vector sets restricted to the indices passing
  `g`; `sieveFrame_theta`, `sieveFrame_nbrSum` (PROVED);
* `sieveAppStage` (definition): the finite-precision stage with theta series
  `1_g(k) θ_z(k)`, good primes outside the enlarged support, and the sieved frames; its
  Hecke, adjointness, scaling and neighbour identities are those of the stage (PROVED);
* `sieveLift` (definition): the integral lift with the sieved geometric stage;
  `sieveLift_H`, `sieveAppStage_aθ` (PROVED);
* `sieveThetaSide` (definition): the theta side with the sieved stages, when every admissible
  row passes the sieve (the coefficient congruence on the admissible rows is that of the theta
  side).

The norm sieve of the manuscript is `normSieve m Sunit k := ∃ n, k = m n ∧ n is a unit square at
every prime of Sunit`; `normSieve_sq_mul_iff` (PROVED) is the invariance at primes `p ∤ m`
outside `Sunit`.
-/

noncomputable section

open scoped Classical

namespace ZInQ.Manuscript.RC.Ms2OddSide

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Visibility

/-! ## The geometric stage -/

section Geometric

variable {O : Type*} [CommRing O] {a b : ℚ}

/-- **The geometric theta stage with the factor `1_{g ∘ Nrd}`** (definition). -/
def sieveStage (St : ThetaStage O a b) (g : ℚ → Prop) : ThetaStage O a b where
  X := St.X
  fintypeX := St.fintypeX
  G := St.G
  card_G_dvd := St.card_G_dvd
  f := fun z x => if g (nrd x) then St.f z x else 0
  f_conj := fun z u hu x => by
    rw [nrd_conj, St.f_conj z u hu x]
  χN := St.χN
  P := St.P
  finite_supp := fun z n => (St.finite_supp z n).subset (by
    rintro x ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun h => h3 ?_⟩
    simp only [h, ite_self])

/-- The sum over a norm sphere of the sieved function (PROVED). -/
theorem finsum_sieve (St : ThetaStage O a b) (g : ℚ → Prop) (z : St.X) (n : ℚ) :
    (∑ᶠ (x : QuaternionAlgebra ℚ a 0 b) (_ : x ∈ {x | x.re = 0 ∧ nrd x = n}),
      (if g (nrd x) then St.f z x else 0)) =
      if g n then ∑ᶠ (x : QuaternionAlgebra ℚ a 0 b) (_ : x ∈ {x | x.re = 0 ∧ nrd x = n}),
        St.f z x else 0 := by
  by_cases hg : g n
  · simp only [hg, ↓reduceIte]
    refine finsum_mem_congr rfl fun x hx => ?_
    have hx2 : nrd x = n := hx.2
    simp only [hx2, hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hx2 : nrd x = n := hx.2
    simp only [hx2, hg, ↓reduceIte]

/-- **The theta coefficients of the sieved stage** (PROVED). -/
theorem thetaCoeff_sieveStage (St : ThetaStage O a b) (g : ℚ → Prop) (n : ℚ) :
    thetaCoeff (sieveStage St g) n = if g n then thetaCoeff St n else 0 :=
  thetaCoeff_mul_indicator St g n

end Geometric

/-! ## The `p`-frames -/

section Frame

variable {p : ℕ} {R : Type*} [CommRing R]

/-- **A `p`-frame restricted to the indices passing `g`** (definition). -/
def sieveFrame (Φ : AppF.PFrame p R) (g : ℕ → Prop) (hp : 0 < p)
    (hg : ∀ k, g (p ^ 2 * k) ↔ g k) : AppF.PFrame p R where
  V := Φ.V
  deq := Φ.deq
  vecs := fun k => if g k then Φ.vecs k else ∅
  coord := Φ.coord
  F := Φ.F
  scale := Φ.scale
  coord_det := fun k x hx => by
    by_cases h : g k
    · simp only [h, ↓reduceIte] at hx
      exact Φ.coord_det k x hx
    · simp only [h, ↓reduceIte, Finset.notMem_empty] at hx
  scale_mem := fun k x hx => by
    by_cases h : g k
    · simp only [h, ↓reduceIte] at hx
      simp only [(hg k).mpr h, ↓reduceIte]
      exact Φ.scale_mem k x hx
    · simp only [h, ↓reduceIte, Finset.notMem_empty] at hx
  div_mem := fun k y hy hd => by
    by_cases h : g k
    · simp only [h, ↓reduceIte] at hy
      obtain ⟨h1, x, hx, hxy⟩ := Φ.div_mem k y hy hd
      refine ⟨h1, x, ?_, hxy⟩
      obtain ⟨c, rfl⟩ := h1
      have hc : g c := (hg c).mp h
      have e : p ^ 2 * c / p ^ 2 = c := Nat.mul_div_cancel_left _ (pow_pos hp 2)
      rw [e] at hx ⊢
      simp only [hc, ↓reduceIte]
      exact hx
    · simp only [h, ↓reduceIte, Finset.notMem_empty] at hy
  scale_inj := Φ.scale_inj
  coord_scale := Φ.coord_scale

theorem sieveFrame_theta (Φ : AppF.PFrame p R) (g : ℕ → Prop) (hp : 0 < p)
    (hg : ∀ k, g (p ^ 2 * k) ↔ g k) (k : ℕ) :
    (sieveFrame Φ g hp hg).theta k = if g k then Φ.theta k else 0 := by
  by_cases h : g k
  · simp only [AppF.PFrame.theta, sieveFrame, h, ↓reduceIte]
  · simp only [AppF.PFrame.theta, sieveFrame, h, ↓reduceIte, Finset.sum_empty]

theorem sieveFrame_nbrSum (Φ : AppF.PFrame p R) (g : ℕ → Prop) (hp : 0 < p)
    (hg : ∀ k, g (p ^ 2 * k) ↔ g k) (L : Option (ZMod p)) (n : ℕ) :
    (sieveFrame Φ g hp hg).nbrSum L n = if g n then Φ.nbrSum L n else 0 := by
  by_cases h : g n
  · have h' : g (p ^ 2 * n) := (hg n).mpr h
    simp only [AppF.PFrame.nbrSum, sieveFrame, h', h, ↓reduceIte]
    rfl
  · have h' : ¬ g (p ^ 2 * n) := fun h' => h ((hg n).mp h')
    simp only [AppF.PFrame.nbrSum, sieveFrame, h', h, ↓reduceIte, Finset.filter_empty,
      Finset.sum_empty]

end Frame

/-! ## The finite-precision stage -/

section AppStage

variable {R : Type*} [CommRing R]

/-- **The finite-precision stage with the factor `1_g`** (definition): the theta series
`1_g(k) θ_z(k)`, the good primes outside `bad`, and the sieved frames. -/
def sieveAppStage (S : AppF.ThetaStage R) (bad : ℕ → Prop) (g : ℕ → Prop)
    (hg : ∀ p, S.Good p → ¬ bad p → ∀ k, g (p ^ 2 * k) ↔ g k) : AppF.ThetaStage R where
  ℓ₀ := S.ℓ₀
  qa := S.qa
  qb := S.qb
  ram := S.ram
  X := S.X
  fin := S.fin
  w := S.w
  w_pos := S.w_pos
  w_dvd := S.w_dvd
  P := S.P
  χN := S.χN
  θ := fun z k => if g k then S.θ z k else 0
  m := S.m
  Good := fun p => S.Good p ∧ ¬ bad p
  good_prime := fun p hp => S.good_prime p hp.1
  good_ne_two := fun p hp => S.good_ne_two p hp.1
  good_m := fun p hp => S.good_m p hp.1
  ap := S.ap
  s := S.s
  sinv := S.sinv
  s_unit := fun p hp => S.s_unit p hp.1
  η := S.η
  η_mul := S.η_mul
  η_one := S.η_one
  η_good := fun p hp => S.η_good p hp.1
  nb := S.nb
  hecke := fun p hp z => S.hecke p hp.1 z
  adjoint := fun p hp i j => S.adjoint p hp.1 i j
  frame := fun p hp z => sieveFrame (S.frame p hp.1 z) g (S.good_prime p hp.1).pos
    (hg p hp.1 hp.2)
  frame_theta := fun p hp z k => by
    rw [sieveFrame_theta, ← S.frame_theta p hp.1 z k]
  frame_scale := fun p hp z x => S.frame_scale p hp.1 z x
  frame_nbr := fun p hp z L n => by
    rw [sieveFrame_nbrSum]
    by_cases h : g n
    · simp only [h, ↓reduceIte]
      exact S.frame_nbr p hp.1 z L n
    · simp only [h, ↓reduceIte, mul_zero]
  theta_zero := fun z => by
    by_cases h : g 0
    · simp only [h, ↓reduceIte]
      exact S.theta_zero z
    · simp only [h, ↓reduceIte]

theorem sieveAppStage_H (S : AppF.ThetaStage R) (bad g : ℕ → Prop)
    (hg : ∀ p, S.Good p → ¬ bad p → ∀ k, g (p ^ 2 * k) ↔ g k) (k : ℕ) :
    (sieveAppStage S bad g hg).H k = if g k then S.H k else 0 := by
  by_cases h : g k
  · simp only [AppF.ThetaStage.H, sieveAppStage, h, ↓reduceIte]
    rfl
  · simp only [AppF.ThetaStage.H, sieveAppStage, h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- The coefficients of the sieved finite stage (PROVED). -/
theorem sieveAppStage_aθ (S : AppF.ThetaStage R) (bad g : ℕ → Prop)
    (hg : ∀ p, S.Good p → ¬ bad p → ∀ k, g (p ^ 2 * k) ↔ g k) (n : ℕ) :
    (sieveAppStage S bad g hg).aθ n = if g (S.m * n) then S.aθ n else 0 :=
  sieveAppStage_H S bad g hg _

end AppStage

/-! ## The integral lift -/

section Lift

variable {O : Type} [CommRing O] {M : ℕ}

/-- The norm sieve read on rational norms (definition). -/
def ratSieve (g : ℕ → Prop) (q : ℚ) : Prop := ∃ k : ℕ, (k : ℚ) = q ∧ g k

theorem ratSieve_natCast (g : ℕ → Prop) (k : ℕ) : ratSieve g (k : ℚ) ↔ g k := by
  constructor
  · rintro ⟨j, hj, hg⟩
    rw [Nat.cast_inj.mp hj] at hg
    exact hg
  · exact fun h => ⟨k, rfl, h⟩

/-- **The integral lift with the factor** (definition): the geometric stage `sieveStage`. -/
def sieveLift {S : AppF.ThetaStage (Odd.StageRing O M)} (E : ThetaCoeff.Lift S)
    (bad g : ℕ → Prop) (hg : ∀ p, S.Good p → ¬ bad p → ∀ k, g (p ^ 2 * k) ↔ g k) :
    ThetaCoeff.Lift (sieveAppStage S bad g hg) where
  geom := sieveStage E.geom (ratSieve g)
  classes := E.classes
  mass := E.mass
  P := E.P
  normChar := E.normChar
  localSum := fun z n => by
    change ThetaCoeff.stageReduction O M (∑ᶠ (x : QuaternionAlgebra ℚ S.qa 0 S.qb)
        (_ : x ∈ {x | x.re = 0 ∧ nrd x = (n : ℚ)}),
        (if ratSieve g (nrd x) then E.geom.f z x else 0)) =
      if g n then S.θ (E.classes z) n else 0
    rw [finsum_sieve E.geom (ratSieve g) z (n : ℚ)]
    by_cases h : g n
    · simp only [(ratSieve_natCast g n).mpr h, h, ↓reduceIte]
      exact E.localSum z n
    · simp only [mt (ratSieve_natCast g n).mp h, h, ↓reduceIte, map_zero]
  η := E.η
  phase := E.phase
  parity := E.parity

/-- **The theta coefficients of the sieved lift** (PROVED). -/
theorem sieveLift_H {S : AppF.ThetaStage (Odd.StageRing O M)} (E : ThetaCoeff.Lift S)
    (bad g : ℕ → Prop) (hg : ∀ p, S.Good p → ¬ bad p → ∀ k, g (p ^ 2 * k) ↔ g k) (k : ℕ) :
    (sieveLift E bad g hg).H k = if g k then E.H k else 0 := by
  unfold ThetaCoeff.Lift.H
  change thetaCoeff (sieveStage E.geom (ratSieve g)) (k : ℚ) = _
  rw [thetaCoeff_sieveStage]
  by_cases h : g k
  · simp only [(ratSieve_natCast g k).mpr h, h, ↓reduceIte]
  · simp only [mt (ratSieve_natCast g k).mp h, h, ↓reduceIte]

theorem sieveLift_aθ {S : AppF.ThetaStage (Odd.StageRing O M)} (E : ThetaCoeff.Lift S)
    (bad g : ℕ → Prop) (hg : ∀ p, S.Good p → ¬ bad p → ∀ k, g (p ^ 2 * k) ↔ g k) (n : ℕ) :
    (sieveLift E bad g hg).aθ n = if g (S.m * n) then E.aθ n else 0 :=
  sieveLift_H E bad g hg _

theorem sieveLift_η {S : AppF.ThetaStage (Odd.StageRing O M)} (E : ThetaCoeff.Lift S)
    (bad g : ℕ → Prop) (hg : ∀ p, S.Good p → ¬ bad p → ∀ k, g (p ^ 2 * k) ↔ g k) :
    (sieveLift E bad g hg).η = E.η := rfl

end Lift

/-! ## The theta side -/

section Side

variable {ℓ : ℕ} {D : RCData ℓ} {O : Type*} [CommRing O]

/-- **The theta side with the sieved stages** (definition), when every admissible row passes
the sieve at the norm `-h_* D`. -/
def sieveThetaSide (T : ThetaSide D O) (g : ℕ → ℚ → Prop)
    (hg : ∀ θ Dd, D.admissible θ Dd → g θ (((-D.hstar * Dd : ℤ)) : ℚ)) : ThetaSide D O where
  aq := T.aq
  bq := T.bq
  S := fun θ => sieveStage (T.S θ) (g θ)
  ζ := T.ζ
  phase_unit := T.phase_unit
  coeff := fun θ Dd hD => by
    rw [thetaCoeff_sieveStage]
    simp only [hg θ Dd hD, ↓reduceIte]
    exact T.coeff θ Dd hD
  ring_two := T.ring_two

theorem sieveThetaSide_coeff (T : ThetaSide D O) (g : ℕ → ℚ → Prop)
    (hg : ∀ θ Dd, D.admissible θ Dd → g θ (((-D.hstar * Dd : ℤ)) : ℚ)) (θ : ℕ) (x : ℚ) :
    thetaCoeff ((sieveThetaSide T g hg).S θ) x = if g θ x then thetaCoeff (T.S θ) x else 0 :=
  thetaCoeff_sieveStage _ _ x

end Side

/-! ## The norm sieve of the prepared unit-squareclass filter -/

/-- **The unit-squareclass norm sieve** (definition): the norm is `m n` with `n` a unit square at
every prime of `Sunit`. -/
def normSieve (m : ℕ) (Sunit : Finset ℕ) (k : ℕ) : Prop :=
  ∃ n : ℕ, k = m * n ∧ PrepSieve Sunit ∅ n

/-- **The norm sieve is invariant under `p²` at primes `p ∤ m` outside `Sunit`** (PROVED). -/
theorem normSieve_sq_mul_iff {m : ℕ} {Sunit : Finset ℕ} (hU : ∀ q ∈ Sunit, q.Prime) {p : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) (hpU : p ∉ Sunit) (k : ℕ) :
    normSieve m Sunit (p ^ 2 * k) ↔ normSieve m Sunit k := by
  have hsq := prepSieve_sq_mul_iff (S := ∅) hU (by simp) hp hpU (by simp)
  have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
  constructor
  · rintro ⟨n, hn, hs⟩
    have hcop : Nat.Coprime (p ^ 2) m :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
    have hd : p ^ 2 ∣ m * n := ⟨k, hn.symm⟩
    obtain ⟨c, rfl⟩ := hcop.dvd_of_dvd_mul_left hd
    refine ⟨c, ?_, (hsq c).mp hs⟩
    have : p ^ 2 * k = p ^ 2 * (m * c) := by rw [hn]; ring
    exact Nat.eq_of_mul_eq_mul_left hp2 this
  · rintro ⟨n, rfl, hs⟩
    exact ⟨p ^ 2 * n, by ring, (hsq n).mpr hs⟩

/-- At a nonzero `m`, `m n` passes the norm sieve iff `n` passes the unit-squareclass sieve
(PROVED). -/
theorem normSieve_mul_iff {m : ℕ} (hm : 0 < m) (Sunit : Finset ℕ) (n : ℕ) :
    normSieve m Sunit (m * n) ↔ PrepSieve Sunit ∅ n := by
  constructor
  · rintro ⟨j, hj, hs⟩
    rw [Nat.eq_of_mul_eq_mul_left hm hj]
    exact hs
  · exact fun h => ⟨n, rfl, h⟩

end ZInQ.Manuscript.RC.Ms2OddSide
