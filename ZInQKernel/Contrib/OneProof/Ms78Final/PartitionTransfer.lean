import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_WNAt_Source

/-!
# The partition certificate of the final support gives the one of the fixed support

Manuscript `diophantine_zq.tex`: (3.5) on the intrinsic filter at the fixed support
(tex 2441–2447), proved from (5.5) and (4.6) without reading partitionability (tex 2453–2456,
5200–5201); the reading (F.1) and the source table (tex 10079–10093, 10131–10139); the coefficient
rules and the realization dictionary (tex 2102–2149, 9955–9974).

Let `W` be a datum whose partition predicate is the partition certificate at its own support
`W.S`, and `W'` a datum with a smaller support `W'.S ⊆ W.S` and the same central values (the
intrinsic datum). A fixed-support source family on `W'` with its rules gives:

* `centralSymbol_transfer`: a central unit of the filter of `W.S` of a type `τ'` is a central unit
  of the filter of `W'.S` of the projected type, when the projected type is not trivial;
* `partitionable_transfer`: for `d` prime to `W.S` whose class at `W'.S` is not trivial, the
  certificate of `W` at `d` gives the certificate of `W'` at `d`;
* `eq35Target_transfer`: for the intrinsic datum, `Eq35Target W' → Eq35Target W`.

The proof of the first point: the filter of `W.S` of `τ'` lies in the filter of `W'.S` of the
projected type `τ`, so its least value is at least the least value at `W'.S`. A unit at `W'.S` of
type `τ` exists (the attained minimum of the source) and has a prime factor (`τ` is not
trivial); its typed graph is realized again by primes prime to `W.S` with total class `τ'`
(CRT and Dirichlet), and the reading does not depend on the realization, so this realization is a
unit at `W'.S` lying in the filter of `W.S`. Hence the two least values agree.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms78Final.PartitionTransfer

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.AuxInputs ZInQ.Manuscript.RC.Symbols
open ZInQ.Manuscript.RC.MsSourceTable ZInQ.Manuscript.RC.EvenUpperCubes
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms7E7
open Finset

/-! ## Types at two supports -/

section Types

/-- The conductor grows with the support (PROVED). -/
theorem conductor_dvd {S S' : Finset ℕ} (h : S ⊆ S') :
    AuxInputs.conductor S ∣ AuxInputs.conductor S' := by
  unfold AuxInputs.conductor
  exact mul_dvd_mul_left 8 (prod_dvd_prod_of_subset _ _ _ (erase_subset_erase 2 h))

/-- A good prime of the larger support is good for the smaller one (PROVED). -/
theorem good_of_good {S S' : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS' : ∀ p ∈ S', p.Prime)
    (h : S ⊆ S') {p : ℕ} (hp : (evenTypes S' hS').Good p) : (evenTypes S hS).Good p :=
  ⟨hp.1, (Nat.Coprime.coprime_dvd_right (conductor_dvd h) hp.2 :
    Nat.Coprime p (AuxInputs.conductor S))⟩

/-- The type at the smaller support is the projection of the type at the larger one (PROVED). -/
theorem typ_proj {S S' : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS' : ∀ p ∈ S', p.Prime)
    (h : S ⊆ S') {p : ℕ} (hp : Nat.Coprime p (AuxInputs.conductor S')) :
    sqProj (conductor_dvd h) ((evenTypes S' hS').typ p) = (evenTypes S hS).typ p :=
  sqProj_sqClassOf (conductor_dvd h) (isUnit_natCast_of_coprime hp)

/-- The sign coordinate commutes with the projection (PROVED). -/
theorem evenSign_proj {S S' : Finset ℕ} (h : S ⊆ S') (x : SqClass (AuxInputs.conductor S')) :
    evenSign S (sqProj (conductor_dvd h) x) = evenSign S' x :=
  signChar_sqProj (conductor_dvd h) ((show (4 : ℕ) ∣ 8 by decide).trans (eight_dvd_conductor S)) x

end Types

/-! ## Realizations with a prescribed class at the larger support -/

/-- **Steered realization** (PROVED; CRT and Dirichlet through `exists_real`): a compatible typed
graph at the smaller support with a vertex is realized by primes good at the larger support whose
types there add up to any class over its total. -/
theorem exists_steered_real {S S' : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS' : ∀ p ∈ S', p.Prime)
    (h : S ⊆ S') {Γ : Config (SqClass (AuxInputs.conductor S))} (hΓ : Γ.Compatible (evenSign S))
    (hne : Γ.V.Nonempty) (τ' : SqClass (AuxInputs.conductor S'))
    (hτ : sqProj (conductor_dvd h) τ' = Γ.total) :
    ∃ g : ℕ → ℕ, IsReal (evenTypes S hS) Γ g ∧ (∀ v ∈ Γ.V, (evenTypes S' hS').Good (g v)) ∧
      ∑ v ∈ Γ.V, (evenTypes S' hS').typ (g v) = τ' := by
  classical
  have : NeZero (AuxInputs.conductor S') := ⟨(conductor_pos hS').ne'⟩
  have hsurj := sqProj_surjective (conductor_dvd h)
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨lift, hlift⟩ : ∃ lift : SqClass (AuxInputs.conductor S) →
      SqClass (AuxInputs.conductor S'), ∀ x, sqProj (conductor_dvd h) (lift x) = x :=
    ⟨Function.surjInv hsurj, Function.surjInv_eq hsurj⟩
  -- the correction has trivial projection; squareclasses have exponent two
  have hκ : sqProj (conductor_dvd h) (τ' + ∑ u ∈ Γ.V, lift (Γ.t u)) = 0 := by
    rw [map_add, map_sum, hτ]
    simp only [hlift]
    exact sqClass_add_self _
  obtain ⟨ty, hty, hsum⟩ : ∃ ty : ℕ → SqClass (AuxInputs.conductor S'),
      (∀ v, sqProj (conductor_dvd h) (ty v) = Γ.t v) ∧ ∑ v ∈ Γ.V, ty v = τ' := by
    refine ⟨fun v => lift (Γ.t v) + if v = v₀ then τ' + ∑ u ∈ Γ.V, lift (Γ.t u) else 0,
      fun v => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [map_add, hlift, hκ]
        exact add_zero (Γ.t v)
      · exact (congrArg (sqProj (conductor_dvd h)) (add_zero (lift (Γ.t v)))).trans (hlift _)
    · rw [sum_add_distrib, sum_ite_eq' Γ.V v₀ (fun _ => τ' + ∑ u ∈ Γ.V, lift (Γ.t u))]
      simp only [hv₀, ↓reduceIte]
      have e : ∑ x ∈ Γ.V, lift (Γ.t x) + (τ' + ∑ x ∈ Γ.V, lift (Γ.t x)) =
          τ' + (∑ x ∈ Γ.V, lift (Γ.t x) + ∑ x ∈ Γ.V, lift (Γ.t x)) := by abel
      rw [e, sqClass_add_self]
      exact add_zero τ'
  have hΓ' : (⟨Γ.V, ty, Γ.z⟩ : Config (SqClass (AuxInputs.conductor S'))).Compatible
      (evenSign S') := by
    intro v hv w hw hvw
    have hc := hΓ v hv w hw hvw
    show Γ.z v w + Γ.z w v = evenSign S' (ty v) * evenSign S' (ty w)
    rw [← evenSign_proj h (ty v), ← evenSign_proj h (ty w), hty v, hty w]
    exact hc
  obtain ⟨g, hg⟩ := exists_real (evenTypes S' hS') hΓ'
  refine ⟨g, ⟨hg.1, fun v hv => ⟨good_of_good hS hS' h (hg.2.1 v hv).1, ?_⟩, hg.2.2⟩,
    fun v hv => (hg.2.1 v hv).1, ?_⟩
  · have ht : (evenTypes S' hS').typ (g v) = ty v := (hg.2.1 v hv).2
    rw [← typ_proj hS hS' h (hg.2.1 v hv).1.2, ht]
    exact hty v
  · rw [← hsum]
    exact sum_congr rfl fun v hv => (hg.2.1 v hv).2

/-! ## Central units at two supports -/

/-- The unit condition (F.1) unfolded (PROVED). -/
theorem centralSymbol_eq_one_iff {ℓ : ℕ} (W : WData ℓ) (τ : SqClass (AuxInputs.conductor W.S))
    (D : ℕ) :
    centralSymbol W τ D = 1 ↔
      evenFilter W.S τ D ∧ W.Lstar (-(D : ℤ)) ≠ 0 ∧ IsCentralMinimizer W τ D := by
  classical
  unfold centralSymbol
  split_ifs with hc
  · exact ⟨fun _ => hc, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0 zero_ne_one, fun h' => absurd h' hc⟩

section Transfer

variable {ℓ : ℕ} {W W' : WData ℓ} (hS' : SupportSpec W') (hSW : SupportSpec W)
  (hsub : W'.S ⊆ W.S) (hL : W'.Lstar = W.Lstar)
  {C : Even.CentralNormalization (Ecurve ℓ)} (hCW : C.Lstar = W'.Lstar)
  (Q : SourceFamily W' C) (hQ : SourceRules hS' Q)

include hS' hSW hL hCW hQ in
/-- **Central units transfer** (PROVED): a central unit of the filter of `W.S` of type `τ'` is a
central unit of the filter of `W'.S` of the projected type, when that type is not trivial. -/
theorem centralSymbol_transfer (τ' : SqClass (AuxInputs.conductor W.S)) (D' : ℕ)
    (hτ : sqProj (conductor_dvd hsub) τ' ≠ 0) (hD' : centralSymbol W τ' D' = 1) :
    centralSymbol W' (sqProj (conductor_dvd hsub) τ') D' = 1 := by
  classical
  have hSu : ∀ p ∈ W'.S, p.Prime := hS'.1
  obtain ⟨hfilt', hL', hmin'⟩ := (centralSymbol_eq_one_iff W τ' D').1 hD'
  have hL'' : W'.Lstar (-(D' : ℤ)) ≠ 0 := by rw [hL]; exact hL'
  have hcop' : D'.Coprime (AuxInputs.conductor W.S) := hfilt'.2.2.1
  have hcop : D'.Coprime (AuxInputs.conductor W'.S) :=
    Nat.Coprime.coprime_dvd_right (conductor_dvd hsub) hcop'
  have hfilt : evenFilter W'.S (sqProj (conductor_dvd hsub) τ') D' := by
    refine ⟨hfilt'.1, hfilt'.2.1, hcop, ?_⟩
    rw [← hfilt'.2.2.2, sqProj_sqClassOf _ (isUnit_natCast_of_coprime hcop')]
  have hRef : HasReference W' (sqProj (conductor_dvd hsub) τ') := ⟨D', hfilt, hL''⟩
  -- a unit of the fixed filter: the attained minimum of the source
  obtain ⟨Da, hDa, hra, hva⟩ := (Q _ hRef).attained
  have hua := (source_unit_iff_central hCW (Q _ hRef) hDa).1 ⟨hra, by linarith⟩
  have hcsa : centralSymbol W' (sqProj (conductor_dvd hsub) τ') Da = 1 :=
    (centralSymbol_eq_one_iff _ _ _).2 ⟨hDa, hua.1, hua.2⟩
  have hDa1 : 1 < Da := by
    rcases Nat.lt_or_ge 1 Da with hlt | hle
    · exact hlt
    · exfalso
      have h0 : Da = 1 := by have := hDa.1; omega
      apply hτ
      rw [← hDa.2.2.2, h0, Nat.cast_one]
      exact sqClassOf_one
  have hV : Da.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hDa1
  have hgood := good_primeFactors hSu hDa.2.2.1
  have hreal :
      IsReal (evenTypes W'.S hSu) (primeConfig Da.primeFactors (evenTypes W'.S hSu).typ) id :=
    ⟨Set.injOn_id _, fun v hv => ⟨hgood v hv, rfl⟩, fun _ _ _ _ _ => rfl⟩
  have htot : (primeConfig Da.primeFactors (evenTypes W'.S hSu).typ).total =
      sqProj (conductor_dvd hsub) τ' := by
    rw [total_of_good_primes hSu _ hgood, Nat.prod_primeFactors_of_squarefree hDa.2.1]
    exact hDa.2.2.2
  -- the same typed graph, realized by primes prime to `W.S` with total class `τ'`
  obtain ⟨g, hgS, hgood', hgsum⟩ := exists_steered_real hSu hSW.1 hsub
    (compatible_of_real _ hreal) hV τ' htot.symm
  have hrd : (Q _ hRef).reading = centralReading W' (sqProj (conductor_dvd hsub) τ') :=
    source_reading_eq_central hCW (Q _ hRef)
  have hfix : FixedUFactorization (evenTypes W'.S hSu)
      (centralReading W' (sqProj (conductor_dvd hsub) τ')) Da.primeFactors.card :=
    hrd ▸ (hQ _ hRef).1 Da.primeFactors.card
  have h1 := symb_eq (evenTypes W'.S hSu) _ hfix (compatible_of_real _ hreal) le_rfl hreal
  have h2 := symb_eq (evenTypes W'.S hSu) _ hfix (compatible_of_real _ hreal) le_rfl hgS
  have hid : centralReading W' (sqProj (conductor_dvd hsub) τ')
      (Da.primeFactors.image id) = 1 := by
    show centralSymbol W' (sqProj (conductor_dvd hsub) τ') (∏ p ∈ Da.primeFactors.image id, p) = 1
    rw [image_id, Nat.prod_primeFactors_of_squarefree hDa.2.1]
    exact hcsa
  have hr : centralSymbol W' (sqProj (conductor_dvd hsub) τ')
      (∏ p ∈ Da.primeFactors.image g, p) = 1 := h2.symm.trans (h1.trans hid)
  have hDb : centralSymbol W' (sqProj (conductor_dvd hsub) τ')
      (∏ v ∈ Da.primeFactors, g v) = 1 := by
    rwa [prod_image (s := Da.primeFactors) hgS.1] at hr
  obtain ⟨hfb, hLb, hminb⟩ := (centralSymbol_eq_one_iff _ _ _).1 hDb
  have hcopb : (∏ v ∈ Da.primeFactors, g v).Coprime (AuxInputs.conductor W.S) :=
    Nat.Coprime.prod_left fun v hv => (hgood' v hv).2
  have hclsb : sqClassOf (AuxInputs.conductor W.S) ((∏ v ∈ Da.primeFactors, g v : ℕ) : ℤ) =
      τ' := by
    rw [Nat.cast_prod, ← hgsum]
    exact sqClassOf_prod _ _ fun v hv => isUnit_natCast_of_coprime (hgood' v hv).2
  have hfiltb : evenFilter W.S τ' (∏ v ∈ Da.primeFactors, g v) :=
    ⟨hfb.1, hfb.2.1, hcopb, hclsb⟩
  have hle := hmin' _ hfiltb (by rw [← hL]; exact hLb)
  rw [← hL] at hle
  exact (centralSymbol_eq_one_iff _ _ _).2
    ⟨hfilt, hL'', fun D'' hD'' hL3 => le_trans hle (hminb D'' hD'' hL3)⟩

include hS' hSW hsub hL hCW hQ in
/-- **The certificate transfers** (PROVED): for `d` prime to `W.S` whose class at `W'.S` is not
trivial, the partition certificate of `W` at `d` gives the one of `W'` at `d`. -/
theorem partitionable_transfer
    (hpart : W.Partitionable = partitionCertificate W hSW (sourceTable W hSW))
    (d : ℤ) (hτ : sqClassOf (AuxInputs.conductor W'.S) ((d.natAbs : ℕ) : ℤ) ≠ 0)
    (h : W.Partitionable d) : partitionCertificate W' hS' (sourceTable W' hS') d := by
  classical
  have hSu : ∀ p ∈ W'.S, p.Prime := hS'.1
  rw [hpart] at h
  obtain ⟨hneg, hsf, hcopS, hne, F, hF, hsym⟩ := h
  refine ⟨hneg, hsf, fun p hp => hcopS p (hsub hp), hne, F, hF, ?_⟩
  -- the prime vertices are good at the larger support
  have hVgood : ∀ u ∈ d.natAbs.primeFactors, (evenTypes W.S hSW.1).Good u := by
    intro u hu
    have hup : u.Prime := Nat.prime_of_mem_primeFactors hu
    refine ⟨hup, (coprime_conductor hSW.1 hSW.2.1 u).2 fun p hp hpu => ?_⟩
    have hpe : p = u := (Nat.prime_dvd_prime_iff_eq (hSW.1 p hp) hup).1 hpu
    subst hpe
    exact hcopS p hp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hu))
  have htyp : ∀ u ∈ d.natAbs.primeFactors,
      sqProj (conductor_dvd hsub) ((evenTypes W.S hSW.1).typ u) = (evenTypes W'.S hSu).typ u :=
    fun u hu => typ_proj hSu hSW.1 hsub (hVgood u hu).2
  have hct : ∀ r, ((primeConfig d.natAbs.primeFactors (evenTypes W'.S hSu).typ).contractBy F).t r =
      sqProj (conductor_dvd hsub)
        (((primeConfig d.natAbs.primeFactors (evenTypes W.S hSW.1).typ).contractBy F).t r) := by
    intro r
    simp only [Config.contractBy, primeConfig, map_sum]
    exact sum_congr rfl fun u hu => (htyp u (mem_filter.1 hu).1).symm
  have htot : (primeConfig d.natAbs.primeFactors (evenTypes W'.S hSu).typ).total =
      sqProj (conductor_dvd hsub)
        (primeConfig d.natAbs.primeFactors (evenTypes W.S hSW.1).typ).total := by
    simp only [Config.total, primeConfig, map_sum]
    exact sum_congr rfl fun u hu => (htyp u hu).symm
  have hτΓ : sqProj (conductor_dvd hsub)
      (primeConfig d.natAbs.primeFactors (evenTypes W.S hSW.1).typ).total ≠ 0 := by
    rw [← htot, total_of_good_primes hSu _ fun u hu => good_of_good hSu hSW.1 hsub (hVgood u hu),
      Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.2 hsf)]
    exact hτ
  -- the realization of the contracted graph read by the final table
  have hsym' : symb (evenTypes W.S hSW.1)
      (centralReading W (primeConfig d.natAbs.primeFactors (evenTypes W.S hSW.1).typ).total)
      ((primeConfig d.natAbs.primeFactors (evenTypes W.S hSW.1).typ).contractBy F) = 1 := hsym
  unfold symb at hsym'
  split_ifs at hsym' with hex
  swap
  · exact absurd hsym' zero_ne_one
  have hf' := hex.choose_spec
  have hD' : centralSymbol W
      (primeConfig d.natAbs.primeFactors (evenTypes W.S hSW.1).typ).total
      (∏ p ∈ ((primeConfig d.natAbs.primeFactors (evenTypes W.S hSW.1).typ).contractBy F).V.image
        hex.choose, p) = 1 := hsym'
  have hunit := centralSymbol_transfer hS' hSW hsub hL hCW Q hQ _ _ hτΓ hD'
  -- the same realization realizes the contracted graph at the smaller support
  have hf : IsReal (evenTypes W'.S hSu)
      ((primeConfig d.natAbs.primeFactors (evenTypes W'.S hSu).typ).contractBy F) hex.choose := by
    refine ⟨hf'.1, fun v hv => ⟨good_of_good hSu hSW.1 hsub (hf'.2.1 v hv).1, ?_⟩, hf'.2.2⟩
    rw [hct v, ← (hf'.2.1 v hv).2]
    exact (typ_proj hSu hSW.1 hsub (hf'.2.1 v hv).1.2).symm
  obtain ⟨hfu, hLu, -⟩ := (centralSymbol_eq_one_iff _ _ _).1 hunit
  have hRef : HasReference W' (sqProj (conductor_dvd hsub)
      (primeConfig d.natAbs.primeFactors (evenTypes W.S hSW.1).typ).total) := ⟨_, hfu, hLu⟩
  have hrd := source_reading_eq_central hCW (Q _ hRef)
  have hfix : FixedUFactorization (evenTypes W'.S hSu)
      (centralReading W' (sqProj (conductor_dvd hsub)
        (primeConfig d.natAbs.primeFactors (evenTypes W.S hSW.1).typ).total))
      ((primeConfig d.natAbs.primeFactors (evenTypes W'.S hSu).typ).contractBy F).V.card :=
    hrd ▸ (hQ _ hRef).1 _
  show symb (evenTypes W'.S hSu)
      (centralReading W' (primeConfig d.natAbs.primeFactors (evenTypes W'.S hSu).typ).total)
      ((primeConfig d.natAbs.primeFactors (evenTypes W'.S hSu).typ).contractBy F) = 1
  rw [htot]
  exact (symb_eq (evenTypes W'.S hSu) _ hfix (compatible_of_real _ hf) le_rfl hf).trans hunit

end Transfer

/-! ## Nontrivial classes of the companions -/

/-- A `p`-adic square of an integer is a square modulo `p` (PROVED). -/
theorem isSquare_zmod_of_padic {p : ℕ} [Fact p.Prime] {n : ℤ}
    (h : IsSquare (((n : ℚ)) : ℚ_[p])) : IsSquare ((n : ZMod p)) := by
  obtain ⟨y, hy⟩ := h
  rw [Rat.cast_intCast] at hy
  have hy1 : ‖y‖ ≤ 1 := by
    have h2 : ‖y‖ * ‖y‖ ≤ 1 := by
      rw [← norm_mul, ← hy]
      exact Padic.norm_int_le_one n
    nlinarith [norm_nonneg y]
  let z : ℤ_[p] := ⟨y, hy1⟩
  have hz : (n : ℤ_[p]) = z * z := Subtype.ext (by
    rw [PadicInt.coe_mul, PadicInt.coe_intCast]
    exact hy)
  refine ⟨PadicInt.toZMod z, ?_⟩
  rw [← map_mul, ← hz, map_intCast]

/-- Squares modulo `3` (PROVED, by decision). -/
theorem zmod_three_sq (r : ZMod 3) : r * r = 0 ∨ r * r = 1 := by
  revert r
  decide

/-- Modulo `3`, minus a product of two nonzero squares is not a square (PROVED). -/
theorem zmod_three_neg_mul_not_square {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsa : IsSquare a) (hsb : IsSquare b) : ¬ IsSquare (-(a * b)) := by
  obtain ⟨r, rfl⟩ := hsa
  obtain ⟨s, rfl⟩ := hsb
  rintro ⟨t, ht⟩
  have h1 : r * r = 1 := (zmod_three_sq r).resolve_left ha
  have h2 : s * s = 1 := (zmod_three_sq s).resolve_left hb
  rw [h1, h2, mul_one] at ht
  have h3 : (-1 : ZMod 3) ≠ 0 ∧ (-1 : ZMod 3) ≠ 1 := by decide
  rcases zmod_three_sq t with h4 | h4
  · exact h3.1 (ht.trans h4)
  · exact h3.2 (ht.trans h4)

/-- **The class of `|h k|` at a support containing `3` is not trivial** when `h > 0`, `k < 0`
and both are `3`-adic squares prime to `3` (PROVED): modulo `3`, `|h k| = -h k` is `-1`. -/
theorem sqClassOf_natAbs_ne_zero {S : Finset ℕ} (h3 : 3 ∈ S) {h k : ℤ} (h0 : 0 < h)
    (hk0 : k < 0) (hh : Nonvanishing.IsSquareAt 3 (h : ℚ)) (hh3 : ¬ ((3 : ℕ) : ℤ) ∣ h)
    (hk : Nonvanishing.IsSquareAt 3 (k : ℚ)) (hk3 : ¬ ((3 : ℕ) : ℤ) ∣ k)
    (hcop : ((h * k).natAbs).Coprime (AuxInputs.conductor S)) :
    sqClassOf (AuxInputs.conductor S) (((h * k).natAbs : ℕ) : ℤ) ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3d : 3 ∣ AuxInputs.conductor S := by
    unfold AuxInputs.conductor
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun q : ℕ => q) (mem_erase.2 ⟨by decide, h3⟩)) 8
  intro hz
  have hunit := isUnit_natCast_of_coprime hcop
  have hunit3 := isUnit_natCast_of_coprime (Nat.Coprime.coprime_dvd_right h3d hcop)
  have hz3 := congrArg (sqProj h3d) hz
  rw [sqProj_sqClassOf h3d hunit, map_zero, sqClassOf_eq_zero_iff hunit3,
    Int.ofNat_natAbs_of_nonpos (mul_neg_of_pos_of_neg h0 hk0).le] at hz3
  have hsh := isSquare_zmod_of_padic (hh this)
  have hsk := isSquare_zmod_of_padic (hk this)
  have hnh : (h : ZMod 3) ≠ 0 := fun h' =>
    hh3 ((ZMod.intCast_zmod_eq_zero_iff_dvd h 3).1 h')
  have hnk : (k : ZMod 3) ≠ 0 := fun h' =>
    hk3 ((ZMod.intCast_zmod_eq_zero_iff_dvd k 3).1 h')
  rw [Int.cast_neg, Int.cast_mul] at hz3
  exact zmod_three_neg_mul_not_square hnh hnk hsh hsk hz3

/-! ## (3.5) at the final datum from (3.5) on the intrinsic filter -/

/-- **(3.5) transfers from the intrinsic datum to the final datum** (PROVED): if the final
datum's partition predicate is its own certificate, its prepared indices are prepared at the
fixed support and prime to its support, and a source family with its rules lives on the fixed
support, then `Eq35Target` of the intrinsic datum gives `Eq35Target` of the final datum. -/
theorem eq35Target_transfer {ℓ : ℕ} {W : WData ℓ} {Su : Finset ℕ}
    (hS : SupportSpec (Ms3OddAppF.intrinsicData W Su)) (hSW : SupportSpec W) (hsub : Su ⊆ W.S)
    (hpart : pre2Gap_partition W hSW) {C : Even.CentralNormalization (Ecurve ℓ)}
    (hCW : C.Lstar = W.Lstar) (Q : SourceFamily (Ms3OddAppF.intrinsicData W Su) C)
    (hQ : SourceRules hS Q)
    (hprep : ∀ h, W.prepared h → Stages.positivePrepared Su h ∧ ∀ p ∈ W.S, ¬ (p : ℤ) ∣ h) :
    Eq35Target (intrinsicDataE7 W Su hS) → Eq35Target W := by
  intro H A
  obtain ⟨CR, hCR⟩ := H A
  refine ⟨CR, fun h k' hp hAR hR hω => hCR h k' (hprep h hp).1 hAR ?_ hω⟩
  obtain ⟨hpp, hph⟩ := hprep h hp
  obtain ⟨hk0, hk8, hfund, hsq, hst, hpk, hcen⟩ := hR
  have hSu : ∀ p ∈ Su, p.Prime := hS.1
  have h3 : 3 ∈ Su := hS.2.2.1
  have hd : ∀ p ∈ W.S, ¬ (p : ℤ) ∣ h * k' := by
    intro p hp hdvd
    rcases (Nat.prime_iff_prime_int.1 (hSW.1 p hp)).dvd_or_dvd hdvd with h1 | h1
    · exact hph p hp h1
    · exact (hsq p (mem_union_left _ hp)).2 h1
  have hcop : ((h * k').natAbs).Coprime (AuxInputs.conductor Su) :=
    (coprime_conductor hSu hS.2.1 _).2 fun p hp hpd => hd p (hsub hp) (Int.natCast_dvd.2 hpd)
  have hτ := sqClassOf_natAbs_ne_zero h3 hpp.1 hk0 (hpp.2.2 3 h3).2 (hpp.2.2 3 h3).1
    (hsq 3 (mem_union_left _ (hsub h3))).1 (hsq 3 (mem_union_left _ (hsub h3))).2 hcop
  exact ⟨hk0, hk8, hfund, fun p hp => hsq p (union_subset_union hsub (Subset.refl _) hp), hst,
    partitionable_transfer hS hSW hsub rfl hCW Q hQ hpart (h * k') hτ hpk, hcen⟩

end ZInQ.Contrib.OneProof.Ms78Final.PartitionTransfer
