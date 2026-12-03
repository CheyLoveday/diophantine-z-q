import ZInQKernel.Contrib.OneProof.Ms78Final.PartitionTransfer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.All

/-!
# Edition R copy of the partition transfer over the restated central normalization

Generated from `Ms78Final.PartitionTransfer` with edition C's renamer: its three declarations that read
the central normalization (`centralSymbol_transfer`, `partitionable_transfer`, `eq35Target_transfer`),
over `Even.CentralNormalizationNC` and edition C's copies of the source family and its rules, each renamed
with the suffix `NC`; every other line verbatim. The helpers that do not read the normalization are used
from `Ms78Final.PartitionTransfer`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms78Final.PartitionTransfer

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.AuxInputs ZInQ.Manuscript.RC.Symbols
open ZInQ.Manuscript.RC.MsSourceTable ZInQ.Manuscript.RC.EvenUpperCubes
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms7E7
open Finset

section Transfer

variable {ℓ : ℕ} {W W' : WData ℓ} (hS' : SupportSpec W') (hSW : SupportSpec W)
  (hsub : W'.S ⊆ W.S) (hL : W'.Lstar = W.Lstar)
  {C : Even.CentralNormalizationNC (Ecurve ℓ)} (hCW : C.Lstar = W'.Lstar)
  (Q : SourceFamilyNC W' C) (hQ : SourceRulesNC hS' Q)

include hS' hSW hL hCW hQ in
/-- **Central units transfer** (PROVED): a central unit of the filter of `W.S` of type `τ'` is a
central unit of the filter of `W'.S` of the projected type, when that type is not trivial. -/
theorem centralSymbol_transferNC (τ' : SqClass (AuxInputs.conductor W.S)) (D' : ℕ)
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
  have hua := (source_unit_iff_centralNC hCW (Q _ hRef) hDa).1 ⟨hra, by linarith⟩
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
    source_reading_eq_centralNC hCW (Q _ hRef)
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
theorem partitionable_transferNC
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
  have hunit := centralSymbol_transferNC hS' hSW hsub hL hCW Q hQ _ _ hτΓ hD'
  -- the same realization realizes the contracted graph at the smaller support
  have hf : IsReal (evenTypes W'.S hSu)
      ((primeConfig d.natAbs.primeFactors (evenTypes W'.S hSu).typ).contractBy F) hex.choose := by
    refine ⟨hf'.1, fun v hv => ⟨good_of_good hSu hSW.1 hsub (hf'.2.1 v hv).1, ?_⟩, hf'.2.2⟩
    rw [hct v, ← (hf'.2.1 v hv).2]
    exact (typ_proj hSu hSW.1 hsub (hf'.2.1 v hv).1.2).symm
  obtain ⟨hfu, hLu, -⟩ := (centralSymbol_eq_one_iff _ _ _).1 hunit
  have hRef : HasReference W' (sqProj (conductor_dvd hsub)
      (primeConfig d.natAbs.primeFactors (evenTypes W.S hSW.1).typ).total) := ⟨_, hfu, hLu⟩
  have hrd := source_reading_eq_centralNC hCW (Q _ hRef)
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

/-! ## (3.5) at the final datum from (3.5) on the intrinsic filter -/

/-- **(3.5) transfers from the intrinsic datum to the final datum** (PROVED): if the final
datum's partition predicate is its own certificate, its prepared indices are prepared at the
fixed support and prime to its support, and a source family with its rules lives on the fixed
support, then `Eq35Target` of the intrinsic datum gives `Eq35Target` of the final datum. -/
theorem eq35Target_transferNC {ℓ : ℕ} {W : WData ℓ} {Su : Finset ℕ}
    (hS : SupportSpec (Ms3OddAppF.intrinsicData W Su)) (hSW : SupportSpec W) (hsub : Su ⊆ W.S)
    (hpart : pre2Gap_partition W hSW) {C : Even.CentralNormalizationNC (Ecurve ℓ)}
    (hCW : C.Lstar = W.Lstar) (Q : SourceFamilyNC (Ms3OddAppF.intrinsicData W Su) C)
    (hQ : SourceRulesNC hS Q)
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
    partitionable_transferNC hS hSW hsub rfl hCW Q hQ hpart (h * k') hτ hpk, hcen⟩

end ZInQ.Contrib.OneProof.Ms78Final.PartitionTransfer
