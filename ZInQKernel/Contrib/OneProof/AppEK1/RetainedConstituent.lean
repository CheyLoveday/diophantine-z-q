import ZInQKernel.Contrib.OneProof.AppEK1.RetainedE1

/-!
# (E.1) for the retained class (App. E, (K1) step 14)

At a constituent `x` of a family, with `d = |h(x)|` and level `n = k + 2`, put
`y_{n,i} = Φ^{χ_x}(Shapiro(z_{d2^n}))`: the (K10) map at the primitive level `d·2^n`, weighted by
the full constituent character `χ_x = χ_{h(x)}` and pushed to `Γ_n`; it is the coefficient form of
the unnormalized corestriction `cor_{ℚ(ζ_{d2^n})/ℚ}(z_{d2^n} ⊗ e_χ)` of (K8). Then (`k1_e1`)

```text
eval_x(Z'_F)_{n,i} = (∏_{q ∈ unused} E_q(χ_x)) · y_{n,i},
```

where the Euler factors are Kato's `P_q(q⁻¹σ_q⁻¹)` at the primes `q ∣ F`, `q ∤ h(x)`
(`omitted_sdiff_eq_unused`), acting through the weighted map `[s] ↦ χ_x(s)[s̄]` (K9). This is the
manuscript's identity (E.1) at finite level `(n, i)`: an identity of the given classes, with the
same smoothing integers on both sides, no group-order denominator and no comparison with another
zeta class.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open scoped TensorProduct

attribute [local instance] levTop continuousSMul_lev

section Constituent

variable {E : WeierstrassCurve ℚ} {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

instance oddConductor_neZero : NeZero (oddConductor fam x) :=
  ⟨Int.natAbs_ne_zero.mpr (fam.sqfree x).ne_zero⟩

/-- The primitive level `d·2^n`, `d = |h(x)|`. -/
abbrev primLevel (n : ℕ) : ℕ := oddConductor fam x * 2 ^ n

theorem primLevel_primes (n : ℕ) :
    ∀ p : ℕ, p.Prime → p ∣ primLevel fam x n → p ∣ 2 * N * supportProduct fam :=
  fun _ hp hpm => primes_dvd_of_familyIndex fam (oddConductor_dvd_supportProduct fam x) hp hpm

include hN in
theorem primLevel_places (n : ℕ) : PlacesOver (familyPlaces fam) (primLevel fam x n) :=
  mem_familyPlaces_of_primes fam hN (primLevel_primes fam x n)

theorem primLevel_dvd (n : ℕ) : primLevel fam x n ∣ famLevel fam n :=
  Nat.mul_dvd_mul_right (oddConductor_dvd_supportProduct fam x) _

/-- The full constituent character `χ_{h(x)}` read on `(ℤ/d2^n)ˣ`, `n ≥ 2` (its conductor divides
`4|h(x)|`). -/
def primChar {n : ℕ} (hn : 2 ≤ n) : (ZMod (primLevel fam x n))ˣ →* ℤˣ :=
  factorCyc (hasRootsOfUnity_of_primes (primLevel_places fam hN x n))
    (cycS_surjective (primLevel_places fam hN x n) _) (famChar fam hN x) (by
      have hdvd : 4 * (fam.h x).natAbs ∣ primLevel fam x n := by
        rw [mul_comm 4]
        refine Nat.mul_dvd_mul dvd_rfl ?_
        have := pow_dvd_pow 2 hn
        simpa using this
      exact ker_cycS_le_ker_quadChar _ (famH_ne_zero fam x) hdvd _
        (sqrtS_sq _ (famConductor_places fam hN x)) (sqrtS_ne_zero _ _))

theorem primChar_cycS {n : ℕ} (hn : 2 ≤ n) (σ : GKS ℚ (familyPlaces fam)) :
    primChar fam hN x hn (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x n)) σ) =
      famChar fam hN x σ :=
  factorCyc_apply _ _ _ _ σ

/-- The weighted map `[s] ↦ χ_x(s)[s̄]`, `ℤ[(ℤ/d2^n)ˣ] → ℤ[Γ_n]` (K10 at the constituent). -/
abbrev primWeight (k : ℕ) :
    MonoidAlgebra ℤ (ZMod (primLevel fam x (k + 2)))ˣ →ₐ[ℤ] MonoidAlgebra ℤ (GammaLevel (k + 2)) :=
  weightedMap (barMap (oddConductor fam x) (k + 2)) (primChar fam hN x (Nat.le_add_left 2 k))

/-- The constituent action `g ↦ χ_x(g)[κ_n g]⁻¹` on `ℤ[Γ_n]`. -/
abbrev primAction (k : ℕ) : GKS ℚ (familyPlaces fam) →* (MonoidAlgebra ℤ (GammaLevel (k + 2)))ˣ :=
  mapAction (primWeight fam hN x k).toRingHom
    (inverseDeck (R := ℤ) (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2)))))

/-- Both actions are `g ↦ χ_x(g⁻¹)[κ_n g]⁻¹`. -/
theorem primAction_apply (k : ℕ) (g : GKS ℚ (familyPlaces fam)) :
    ((primAction fam hN x k g : (MonoidAlgebra ℤ (GammaLevel (k + 2)))ˣ) :
        MonoidAlgebra ℤ (GammaLevel (k + 2))) =
      MonoidAlgebra.single
        (kappaLevel (hasRootsOfUnity_of_primes (twoPow_places fam hN (k + 2))) g)⁻¹
        (famChar fam hN x g⁻¹ : ℤ) := by
  change primWeight fam hN x k (MonoidAlgebra.single _ 1) = _
  rw [weightedMap_single, one_mul, MonoidHom.inv_apply, ← map_inv, primChar_cycS,
    kappaLevel_eq (F := oddConductor fam x) _ (hasRootsOfUnity_of_primes
      (primLevel_places fam hN x (k + 2)))]
  rfl

theorem evalRing_famAction (k : ℕ) (g : GKS ℚ (familyPlaces fam)) :
    (evalRing fam x).toRingHom ((famAction fam hN k g :
        (MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam))ˣ) :
          MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam)) =
      ((primAction fam hN x k g : (MonoidAlgebra ℤ (GammaLevel (k + 2)))ˣ) :
        MonoidAlgebra ℤ (GammaLevel (k + 2))) := by
  rw [primAction_apply]
  change ((evalRing fam x).comp (familyCoefMapS fam hN (Nat.le_add_left 2 k)))
    (MonoidAlgebra.single _ 1) = _
  rw [e2, weightedMap_single, one_mul, MonoidHom.inv_apply, ← map_inv, famCharBar_cycS,
    kappaLevel_eq (F := supportProduct fam) _ (famRoots fam hN (k + 2))]
  rfl

theorem primAction_trivial (k : ℕ) :
    ∀ u ∈ (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2)))).ker,
      primAction fam hN x k u = 1 :=
  fun _ hu => mapAction_inverseDeck_of_mem _ _ (MonoidHom.mem_ker.mp hu)

variable (E) in
/-- The constituent module `ℤ[Γ_n](χ_x κ⁻¹) ⊗ E[2^i]`. -/
abbrev PrimMod (k i : ℕ) : Type :=
  CoefMod (MonoidAlgebra ℤ (GammaLevel (k + 2))) (primAction fam hN x k)
    (Lev ℚ (familyPlaces fam) E i)

variable (E) in
/-- **Evaluation at `x`**, `H¹(G_{ℚ,S}, M_{n,i}) → H¹(G_{ℚ,S}, ℤ[Γ_n](χ_xκ⁻¹) ⊗ E[2^i])`. -/
abbrev evalH1 (k i : ℕ) :
    contCohomology ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i) 1 ⟶
      contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x k i) 1 :=
  contCohomologyMap (ContinuousMonoidHom.id _)
    (coefChange (evalRing fam x).toRingHom (famAction fam hN k) (primAction fam hN x k))
    continuous_of_discreteTopology
    (idCompat (coefChange_smul _ _ _ (evalRing_famAction fam hN x k))) 1

variable (E) in
/-- **The primitive class** `y_{n,i}`: (K10) at the primitive level `d·2^n` with the constituent
weight, applied to Kato's class `z_{d2^n}` (omitted support `prime(2·d2^n·N)`, the retained
`c = d_s`). -/
def yLev (P : KatoRetainedPrint E N) (e k i : ℕ) :
    contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x k i) 1 :=
  (cyclotomicK10MapS (primLevel_places fam hN x (k + 2)) E i (primWeight fam hN x k).toRingHom).hom
    (P.z (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e) (primLevel fam x (k + 2))
      (primLevel_places fam hN x (k + 2)) (omitted N (primLevel fam x (k + 2))) i)

variable (E) in
/-- The action of `r ∈ ℤ₂[(ℤ/d2^n)ˣ]` through the weighted map (K9): `[s]` acts by
multiplication by `χ_x(s)[s̄]`, coefficients represented modulo `2^i`. -/
def weightedAct (k i : ℕ) (r : MonoidAlgebra ℤ_[2] (ZMod (primLevel fam x (k + 2)))ˣ)
    (y : contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x k i) 1) :
    contCohomology ℤ (GKS ℚ (familyPlaces fam)) (PrimMod E fam hN x k i) 1 :=
  r.coeff.sum fun s a => padicRep i a •
    (contCohomologyMap (ContinuousMonoidHom.id _)
      (coefMul (T := Lev ℚ (familyPlaces fam) E i) (primAction fam hN x k)
        (primWeight fam hN x k (MonoidAlgebra.single s 1)))
      continuous_of_discreteTopology (idCompat (coefMul_smul _ _)) 1).hom y

include hN in
/-- Replacing the odd conductor by the whole support adds exactly the unused primes to the
omitted support. -/
theorem omitted_sdiff_eq_unused (n : ℕ) :
    omitted N (famLevel fam n) \ omitted N (primLevel fam x n) =
      unusedPrimes fam.support (fam.h x) := by
  have hF := supportProduct_ne_zero fam
  have hd : oddConductor fam x ≠ 0 := NeZero.ne _
  have hfix := Finset.disjoint_left.mp (unused_disjoint_fixed fam x)
  have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN
  have hFl : 2 * famLevel fam n * N ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hF (pow_ne_zero n two_ne_zero))) hN
  have hdl : 2 * primLevel fam x n * N ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hd (pow_ne_zero n two_ne_zero))) hN
  -- a prime divides `2 · m 2^n · N` iff it divides `m` or `2N`
  have key : ∀ {m q : ℕ}, q.Prime → (q ∣ 2 * (m * 2 ^ n) * N ↔ q ∣ m ∨ q ∣ 2 * N) := by
    intro m q hq
    constructor
    · intro h
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hq).mp h with h' | h'
        · exact Or.inr (dvd_mul_of_dvd_left h' _)
        · rcases (Nat.Prime.dvd_mul hq).mp h' with h'' | h''
          · exact Or.inl h''
          · exact Or.inr (dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h'') _)
      · exact Or.inr (dvd_mul_of_dvd_right h _)
    · rintro (h | h)
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _) _
      · rcases (Nat.Prime.dvd_mul hq).mp h with h' | h'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _
        · exact dvd_mul_of_dvd_right h' _
  ext q
  rw [Finset.mem_sdiff, omitted, omitted, Nat.mem_primeFactors, Nat.mem_primeFactors]
  simp only [unusedPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hq, hqd, -⟩, hnd⟩
    have hnd' : ¬ (q ∣ oddConductor fam x ∨ q ∣ 2 * N) := fun h => hnd ⟨hq, (key hq).mpr h, hdl⟩
    rcases (key hq).mp hqd with hqF | hq2N
    · have hqs : q ∈ fam.support := by
        rw [← primeFactors_supportProduct]
        exact Nat.mem_primeFactors.mpr ⟨hq, hqF, hF⟩
      exact ⟨hqs, fun hqh => hnd' (Or.inl (Int.natCast_dvd.mp hqh))⟩
    · exact absurd (Or.inr hq2N) hnd'
  · rintro ⟨hqs, hqh⟩
    have hq := prime_of_mem_support hqs
    have hqF : q ∣ supportProduct fam := by
      rw [← primeFactors_supportProduct] at hqs
      exact Nat.dvd_of_mem_primeFactors hqs
    have hq2N : q ∉ (2 * N).primeFactors :=
      hfix (Finset.mem_filter.mpr ⟨hqs, hqh⟩)
    refine ⟨⟨hq, (key hq).mpr (Or.inl hqF), hFl⟩, fun ⟨_, hqd, _⟩ => ?_⟩
    rcases (key hq).mp hqd with h | h
    · exact hqh (Int.natCast_dvd.mpr h)
    · exact hq2N (Nat.mem_primeFactors.mpr ⟨hq, h, h2N⟩)

/-! ### (E.1) -/

/-- The inverse of the constituent action at `g` is the weighted image of the deck class. -/
theorem primAction_inv_val (k : ℕ) (g : GKS ℚ (familyPlaces fam)) :
    (((primAction fam hN x k g)⁻¹ : (MonoidAlgebra ℤ (GammaLevel (k + 2)))ˣ) :
        MonoidAlgebra ℤ (GammaLevel (k + 2))) =
      primWeight fam hN x k (MonoidAlgebra.single
        (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2))) g) 1) := by
  rw [← map_inv]
  change primWeight fam hN x k (MonoidAlgebra.single _ 1) = _
  rw [MonoidHom.inv_apply, map_inv, inv_inv]

variable (E) in
/-- The twisted corestriction at the primitive level. -/
abbrev primUnitH1 (k i : ℕ) :=
  contCohomologyMap
    (ContinuousMonoidHom.id (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2)))).ker)
    (unitCoef (Lev ℚ (familyPlaces fam) E i)
      (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2)))).ker (primAction fam hN x k))
    continuous_of_discreteTopology (unitCoef_compat (primAction_trivial fam hN x k)) 1

/-- The normalized transversal of the primitive cyclotomic subgroup. -/
abbrev primTransversal (k : ℕ) :=
  (RightTransversal.ofFiniteIndex
    (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2)))).ker).normalize

theorem primIsOpen (k : ℕ) :
    IsOpen (((cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2)))).ker :
      Subgroup (GKS ℚ (familyPlaces fam))) : Set (GKS ℚ (familyPlaces fam))) :=
  IsOpenKer.isOpen_ker (α := cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2))))

/-- The primitive class as a twisted corestriction. -/
theorem yLev_eq_cor (P : KatoRetainedPrint E N) (e k i : ℕ) :
    yLev E fam hN x P e k i =
      ((primTransversal fam hN x k).corCohomology (k := ℤ) (M := PrimMod E fam hN x k i)
        (primIsOpen fam hN x k) 1).hom
        ((primUnitH1 E fam hN x k i).hom
          (P.z (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e) (primLevel fam x (k + 2))
            (primLevel_places fam hN x (k + 2)) (omitted N (primLevel fam x (k + 2))) i)) := by
  have h := k10Map_coefChange_eq_cor (Lev ℚ (familyPlaces fam) E i) (primIsOpen fam hN x k)
    (cycS_surjective (primLevel_places fam hN x (k + 2)) _) rfl
    (primWeight fam hN x k).toRingHom (RingHom.id _) (primAction fam hN x k)
    (fun _ => rfl) (primAction_trivial fam hN x k) (primTransversal fam hN x k)
    (P.z (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e) (primLevel fam x (k + 2))
      (primLevel_places fam hN x (k + 2)) (omitted N (primLevel fam x (k + 2))) i)
  refine Eq.trans ?_ h
  have hid := cohMap_congr (G := GKS ℚ (familyPlaces fam))
    (coefChange_id (T := Lev ℚ (familyPlaces fam) E i) (primAction fam hN x k))
    (idCompat (coefChange_smul _ _ _ (fun _ => rfl))) (fun _ _ => rfl) 1
  rw [hid, cohMap_id]
  rfl

/-- **Deck translates under the primitive twisted corestriction** (manuscript paragraph 4:
`cor((g z) ⊗ e_χ) = χ(g)⁻¹ g cor(z ⊗ e_χ)`): the class of `deck(s) w` is the weighted image
`χ_x(s)[s̄]` acting on the class of `w`. -/
theorem cor_unitDeck (k i : ℕ) (s : (ZMod (primLevel fam x (k + 2)))ˣ)
    (w : subgroupH1 (cycSub (primLevel_places fam hN x (k + 2))) (Lev ℚ (familyPlaces fam) E i)) :
    ((primTransversal fam hN x k).corCohomology (k := ℤ) (M := PrimMod E fam hN x k i)
        (primIsOpen fam hN x k) 1).hom
        ((primUnitH1 E fam hN x k i).hom ((unitDeck (primLevel_places fam hN x (k + 2)) E i s).hom w)) =
      (contCohomologyMap (ContinuousMonoidHom.id _)
        (coefMul (T := Lev ℚ (familyPlaces fam) E i) (primAction fam hN x k)
          (primWeight fam hN x k (MonoidAlgebra.single s 1)))
        continuous_of_discreteTopology (idCompat (coefMul_smul _ _)) 1).hom
        (((primTransversal fam hN x k).corCohomology (k := ℤ) (M := PrimMod E fam hN x k i)
          (primIsOpen fam hN x k) 1).hom ((primUnitH1 E fam hN x k i).hom w)) := by
  obtain ⟨g, rfl⟩ := cycS_surjective (primLevel_places fam hN x (k + 2))
    (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2))) s
  have hq : (galQuotEquiv (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2)))
      (cycS_surjective (primLevel_places fam hN x (k + 2)) _)).symm
        (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2))) g) =
      (g : GKS ℚ (familyPlaces fam) ⧸ (cycS (hasRootsOfUnity_of_primes
        (primLevel_places fam hN x (k + 2)))).ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  have hdeck : unitDeck (primLevel_places fam hN x (k + 2)) E i
      (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2))) g) =
      deckH1 (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2)))).ker g := by
    rw [unitDeck, hq, deckH1Quot_mk]
  rw [hdeck]
  refine (cor_unitCoef_deckH1 (M := Lev ℚ (familyPlaces fam) E i) (primAction fam hN x k) _
    (primIsOpen fam hN x k) (primAction_trivial fam hN x k) (primTransversal fam hN x k) g w).trans ?_
  exact congrArg (fun φ => ModuleCat.Hom.hom φ _)
    (cohMap_congr (G := GKS ℚ (familyPlaces fam))
      (congrArg (coefMul (T := Lev ℚ (familyPlaces fam) E i) (primAction fam hN x k))
        (primAction_inv_val fam hN x k g)) _ _ 1)

variable {e : ℕ}

/-- **(E.1) for the retained class, at finite level `(n, i)`, `n = k + 2`** ((K1) step 14;
manuscript (E.1), tex 7085–7093): evaluating `Z'_F` at the constituent `x` gives Kato's Euler
factors at the primes of `prime(2·F2^n·N) \ prime(2·d2^n·N)` (the unused primes,
`omitted_sdiff_eq_unused`), weighted by the full constituent character, acting on the primitive
class `y_{n,i}`. -/
theorem k1_e1 (P : KatoRetainedPrint E N) (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) (k i : ℕ) :
    (evalH1 E fam hN x k i).hom (ZFlev E fam hN P e k i) =
      weightedAct E fam hN x k i
        (katoEulerProduct E (primLevel fam x (k + 2)) (omitted N (primLevel fam x (k + 2)))
          (omitted N (famLevel fam (k + 2))))
        (yLev E fam hN x P e k i) := by
  have hm := primLevel_dvd fam x (k + 2)
  have hle : (cycS (famRoots fam hN (k + 2))).ker ≤
      (cycS (hasRootsOfUnity_of_primes (primLevel_places fam hN x (k + 2)))).ker :=
    ker_cycS_le hm _ _
  have hUF : IsOpen (((cycS (famRoots fam hN (k + 2))).ker : Subgroup (GKS ℚ (familyPlaces fam))) :
      Set (GKS ℚ (familyPlaces fam))) := IsOpenKer.isOpen_ker (α := cycS (famRoots fam hN (k + 2)))
  have hβ := primAction_trivial fam hN x k
  set zF := zLev E fam hN P e (k + 2) i
  set zd := P.z (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e) (primLevel fam x (k + 2))
    (primLevel_places fam hN x (k + 2)) (omitted N (primLevel fam x (k + 2))) i
  have h1 := k10Map_coefChange_eq_cor (Lev ℚ (familyPlaces fam) E i) hUF
    (cycS_surjective (famLevel_places fam hN (k + 2)) _) rfl
    (familyCoefMapS fam hN (Nat.le_add_left 2 k)).toRingHom (evalRing fam x).toRingHom
    (primAction fam hN x k) (evalRing_famAction fam hN x k) (fun u hu => hβ u (hle hu))
    (famTransversal fam hN k) zF
  have h2 := cor_unitCoef_nested (M := Lev ℚ (familyPlaces fam) E i) (primAction fam hN x k) hle
    (primIsOpen fam hN x k) hUF hβ (RightTransversal.ofFiniteIndex _) (primTransversal fam hN x k)
    (famTransversal fam hN k) zF
  have hsub : omitted N (primLevel fam x (k + 2)) ⊆ omitted N (famLevel fam (k + 2)) :=
    Nat.primeFactors_mono (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left 2 hm) N)
      (mul_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne _)) hN)
  have h3 := P.norm (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e)
    (primLevel fam x (k + 2)) (famLevel fam (k + 2)) (primLevel_places fam hN x (k + 2))
    (famLevel_places fam hN (k + 2)) hm _ _ hsub
    (admissible_family fam hN he hv (primLevel_primes fam x (k + 2)))
    (admissible_family fam hN he hv (famLevel_primes fam (k + 2))) i
    (RightTransversal.ofFiniteIndex _)
  have h4 := yLev_eq_cor fam hN x P e k i
  refine h1.trans (h2.trans ((congrArg (fun w =>
    ((primTransversal fam hN x k).corCohomology (k := ℤ) (M := PrimMod E fam hN x k i)
      (primIsOpen fam hN x k) 1).hom ((primUnitH1 E fam hN x k i).hom w)) h3).trans ?_))
  rw [h4, padicGroupAct, weightedAct, map_finsuppSum]
  erw [map_finsuppSum]
  refine Finsupp.sum_congr fun s _ => ?_
  rw [map_nsmul]
  erw [map_nsmul]
  exact congrArg (padicRep i _ • ·) (cor_unitDeck fam hN x k i s zd)

/-- **(E.1) with the unused primes**: the product is over the primes `q ∣ F` with `q ∤ h(x)`, the
Euler factors being Kato's `P_q(q⁻¹σ_q⁻¹)` at the arithmetic Frobenius of the primitive level. -/
theorem k1_e1_unused (P : KatoRetainedPrint E N) (he : 1 ≤ e) (hv : N.factorization 2 ≤ e)
    (k i : ℕ) :
    (evalH1 E fam hN x k i).hom (ZFlev E fam hN P e k i) =
      weightedAct E fam hN x k i
        (∏ q ∈ unusedPrimes fam.support (fam.h x),
          eulerFactor (katoP E q) (invNat ℤ_[2] q) (frobUnit (primLevel fam x (k + 2)) q))
        (yLev E fam hN x P e k i) := by
  rw [k1_e1 fam hN x P he hv k i, katoEulerProduct, omitted_sdiff_eq_unused fam hN x (k + 2)]

/-- (E.1) read on the retained class `Z'_F` itself. -/
theorem k1_e1_ZF' (P : KatoRetainedPrint E N) (he : 1 ≤ e) (hv : N.factorization 2 ≤ e)
    (k i : ℕ) :
    (evalH1 E fam hN x k i).hom ((ZF' E fam hN P he hv).1 k i) =
      weightedAct E fam hN x k i
        (∏ q ∈ unusedPrimes fam.support (fam.h x),
          eulerFactor (katoP E q) (invNat ℤ_[2] q) (frobUnit (primLevel fam x (k + 2)) q))
        (yLev E fam hN x P e k i) :=
  k1_e1_unused fam hN x P he hv k i

end Constituent

end ZInQ.Manuscript.AppEK1
