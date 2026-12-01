import ZInQKernel.Contrib.OneProof.Ms4Address.Places

/-!
# The pinned support of the staged presentation

Manuscript `diophantine_zq.tex`, Section `sec:arithmetic` (tex 2720–2741: `M_i = (T₂E ⊗ A_i)
(χ_h Ψ_i)`, `χ_h` the quadratic character of `h = h_x`), the support comparisons (tex 3455–3498),
Lemma `ex:limits-residual-bound` (tex 4489–4490: `S₀` is the set of places above `2N`, the moving
prime and the derivative primes) and the full rational two-torsion (tex 2836–2838).

The support at the stage `s` is `S₀(s) = {v | 2N} ∪ {v | h_x} ∪ Sr(s)`, with `Sr(s)` the moving
support of the family's character at the stage. The text's list (tex 4489–4490) names the places
above `2N`, the moving prime and the derivative primes. It omits the places above `h_x`; the
character `χ_{h_x}` is ramified there, and the classes of the stage need them (the field `hdS0`
of `E2ChainInputsS` asks the primes with `λ_q(x) = 1` to lie in the support). The common
coordinate (tex 4142–4194) uses no derivative prime: derivative primes enter only the derivative
switch (Lemma `ex:limits-derivative-switch`).

* `pinnedSupport` (definition);
* `pinnedSupport_conj` (PROVED): it is stable under every automorphism of `K`, when the moving
  support is;
* `mem_pinnedSupport_of_two`, `mem_pinnedSupport_of_sixEll` (PROVED): it contains the places
  above `2` and, when the primes of `3ℓ` divide `2N`, the places above `6ℓ`;
* `hasFullTwoTorsion_pinned` (PROVED from `pkg2_full`): `E[2^∞]` is rational over `K_{S₀(s)}`
  (Néron–Ogg–Shafarevich, as in the tree);
* `goodReduction_off_pinned` (PROVED): `E` has good reduction outside `S₀(s)`;
* `exists_sqrt_pinned` (PROVED from `exists_sqrt_mem_KS`): `√h_x ∈ K_{S₀(s)}`.

Kinds: definition and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Address

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)

variable {K : Type} [Field K] [NumberField K]

/-- **The pinned support**: the places above `2N`, the places above `h` and a moving support `Sr`
(tex 2720–2741, 3455–3463, 4489–4490). Definition. -/
def pinnedSupport (ℓ : ℕ) (h : ℤ) (Sr : Set (HeightOneSpectrum (𝓞 K))) :
    Set (HeightOneSpectrum (𝓞 K)) :=
  placesTwoN K ℓ ∪ placesOf K h ∪ Sr

omit [NumberField K] in
/-- **The pinned support is stable under every automorphism**, when the moving support is.
PROVED. -/
theorem pinnedSupport_conj {ℓ : ℕ} {h : ℤ} {Sr : Set (HeightOneSpectrum (𝓞 K))}
    (hSr : ∀ (κ : K ≃+* K) (v w : HeightOneSpectrum (𝓞 K)),
      w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal → (v ∈ Sr ↔ w ∈ Sr))
    (κ : K ≃+* K) (v w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    v ∈ pinnedSupport ℓ h Sr ↔ w ∈ pinnedSupport ℓ h Sr := by
  unfold pinnedSupport
  simp only [Set.mem_union]
  rw [placesTwoN_conj_iff ℓ κ v w hw, placesOf_conj_iff κ h v w hw, hSr κ v w hw]

omit [NumberField K] in
/-- **The places above an integer are stable**, as a moving support. PROVED. -/
theorem placesOf_conj (n : ℤ) (κ : K ≃+* K) (v w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    v ∈ placesOf K n ↔ w ∈ placesOf K n :=
  placesOf_conj_iff κ n v w hw

omit [NumberField K] in
/-- **The pinned support contains the places above `2`** (tex 2729–2741). PROVED. -/
theorem mem_pinnedSupport_of_two {ℓ : ℕ} {h : ℤ} {Sr : Set (HeightOneSpectrum (𝓞 K))}
    (v : HeightOneSpectrum (𝓞 K)) (hv : (2 : 𝓞 K) ∈ v.asIdeal) : v ∈ pinnedSupport ℓ h Sr := by
  refine Or.inl (Or.inl ?_)
  change (((2 * newformLevel (Ecurve ℓ) : ℕ)) : 𝓞 K) ∈ v.asIdeal
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact v.asIdeal.mul_mem_right _ hv

omit [NumberField K] in
/-- **The places above `6ℓ` lie above `2N`** when the primes of `3ℓ` divide `2N` (tex 2729–2741).
PROVED. -/
theorem mem_placesTwoN_of_sixEll {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (v : HeightOneSpectrum (𝓞 K)) (hv : ((6 * ℓ : ℕ) : 𝓞 K) ∈ v.asIdeal) :
    v ∈ placesTwoN K ℓ := by
  obtain ⟨p, hp, hpd, hpv⟩ :=
    ZInQ.Contrib.CloudB3E1RingClass.exists_prime_dvd_of_mem v (by positivity) hv
  have hp2N : p ∣ 2 * newformLevel (Ecurve ℓ) := by
    have h6 : 6 * ℓ = 2 * (3 * ℓ) := by ring
    rw [h6] at hpd
    rcases (Nat.Prime.dvd_mul hp).mp hpd with h2 | h3
    · exact h2.trans (dvd_mul_right 2 _)
    · exact hN p hp h3
  obtain ⟨m, hm⟩ := hp2N
  change (((2 * newformLevel (Ecurve ℓ) : ℕ)) : 𝓞 K) ∈ v.asIdeal
  rw [hm, Nat.cast_mul]
  exact v.asIdeal.mul_mem_right _ hpv

/-- **`E[2^∞]` is rational over `K_{S₀(s)}`** (GLUE in the tree: Néron–Ogg–Shafarevich, through
`pkg2_full`; tex 2836–2838), when the primes of `3ℓ` divide `2N`. PROVED. -/
theorem hasFullTwoTorsion_pinned {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (hℓ : 0 < ℓ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (h : ℤ) (Sr : Set (HeightOneSpectrum (𝓞 K))) :
    HasFullTwoTorsion K (pinnedSupport ℓ h Sr) ((Ecurve ℓ).baseChange K) :=
  ZInQ.Contrib.OneProof.Ms2Final.pkg2_full _
    (fun v hv => Or.inl (Or.inl (mem_placesTwoN_of_sixEll hℓ hN v hv)))

/-- **`E` has good reduction outside `S₀(s)`** (tex 2729–2741), when the primes of `3ℓ` divide
`2N`. PROVED. -/
theorem goodReduction_off_pinned {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    {h : ℤ} {Sr : Set (HeightOneSpectrum (𝓞 K))} (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ pinnedSupport ℓ h Sr) :
    ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt ((Ecurve ℓ).baseChange K) v := by
  have h6 : ((6 * ℓ : ℕ) : 𝓞 K) ∉ v.asIdeal :=
    fun h6 => hv (Or.inl (Or.inl (mem_placesTwoN_of_sixEll hℓ hN v h6)))
  rw [ZInQ.Contrib.OneProof.Ms2Final.pkg2_baseChange_eq]
  refine ZInQ.Manuscript.RC.DivisionPoints.hasGoodReductionAt_curveEll v ?_
    (fun h2 => h6 ?_) (fun h3 => h6 ?_)
  · have hl : ((ℓ : ℕ) : 𝓞 K) ∉ v.asIdeal := fun hl => h6 (by
      rw [Nat.cast_mul]; exact Ideal.mul_mem_left _ _ hl)
    exact_mod_cast ZInQ.Manuscript.RC.DivisionPoints.valuation_natCast_eq_one v hl
  · have : ((6 * ℓ : ℕ) : 𝓞 K) = 2 * ((3 * ℓ : ℕ) : 𝓞 K) := by push_cast; ring
    rw [this]; exact Ideal.mul_mem_right _ _ h2
  · have : ((6 * ℓ : ℕ) : 𝓞 K) = 3 * ((2 * ℓ : ℕ) : 𝓞 K) := by push_cast; ring
    rw [this]; exact Ideal.mul_mem_right _ _ h3

/-- **`√h ∈ K_{S₀(s)}`** (tex 2726): `h` is a unit outside the places above `h`, so its square
class lies in the `S₀(s)`-Selmer group, and the support contains the places above `2`
(`exists_sqrt_mem_KS`). PROVED. -/
theorem exists_sqrt_pinned {ℓ : ℕ} {h : ℤ} (h0 : h ≠ 0) (Sr : Set (HeightOneSpectrum (𝓞 K))) :
    ∃ sh : KS K (pinnedSupport ℓ h Sr),
      sh ^ 2 = algebraMap K (KS K (pinnedSupport ℓ h Sr)) ((h : ℤ) : K) ∧ sh ≠ 0 := by
  have hK0 : ((h : ℤ) : K) ≠ 0 := by exact_mod_cast h0
  obtain ⟨sh, hsh, hsh0⟩ := exists_sqrt_mem_KS K (pinnedSupport ℓ h Sr)
    (fun v hv => mem_pinnedSupport_of_two v hv) (Units.mk0 _ hK0) (by
      intro v hv
      have hvh : ((h : ℤ) : 𝓞 K) ∉ v.asIdeal := fun hh => hv (Or.inl (Or.inr hh))
      have hval : v.valuation K (((h : ℤ) : 𝓞 K) : K) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hvh
      have h1 : v.valuationOfNeZero (Units.mk0 ((h : ℤ) : K) hK0) = 1 := by
        have := HeightOneSpectrum.valuationOfNeZero_eq v (Units.mk0 ((h : ℤ) : K) hK0)
        have hcast : ((((h : ℤ) : 𝓞 K)) : K) = ((h : ℤ) : K) := rfl
        rw [hcast] at hval
        rw [Units.val_mk0, hval] at this
        exact WithZero.coe_inj.mp (by simpa using this)
      refine (HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff v 2 _).mpr ?_
      rw [h1]
      simp)
  exact ⟨sh, hsh, hsh0⟩

end ZInQ.Contrib.OneProof.Ms4Address
