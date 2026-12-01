import ZInQKernel.Contrib.OneProof.GaloisExplicitH3
import ZInQKernel.Contrib.OneProof.GaloisConcreteGS
import ZInQKernel.Contrib.OneProof.GaloisCentralEll
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCoeffZ
import ZInQKernel.Contrib.OneProof.RC.Even.AppEFamSEqK16S

/-! # Injectivity of restriction to the real place in degree three

For `S ∋ 2`, `NSW8610iiZ S` (Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, (8.6.10)(ii):
restriction `H^i(G_S, M) → H^i(G_ℝ, M)` is bijective for `i ≥ 3` and finite `M` with primes in `S`)
gives the explicit statement `GSData.H3RealInjective` for `gsDataS S invv invR`: a continuous
inhomogeneous `3`-cocycle of `G_S` with values in a finite `2`-primary discrete module whose
restriction to the real decomposition group is an explicit coboundary is itself an explicit
coboundary (`h3RealInjective_of_nsw8610iiZ`). The comparison of explicit `3`-cocycles with
continuous cohomology is `GaloisExplicitH3` (`classMap3`, `classMap3_eq_zero_iff`,
`map_classMap3_eq`).

`hH3_of_hNSWZ` is the form consumed by the six-term witness: from `NSW8610iiZ` at the sets
`k16S (ellFamilyM ℓ fam)`, through `famS_eq_k16S`, at every set `famS N fam x`.
-/

open CategoryTheory TauCeti TauCeti.ContCohomology ZInQ.Contrib.GaloisPT

namespace ZInQ.Contrib.GaloisPT.ExplicitH3

/-- In a finite additive group killed by `2 ^ k`, every prime dividing the order is `2`. -/
theorem eq_two_of_prime_dvd_card {V : Type} [AddCommGroup V] [Finite V] {k : ℕ}
    (hk : ∀ x : V, 2 ^ k • x = 0) {p : ℕ} (hp : p.Prime) (hpd : p ∣ Nat.card V) : p = 2 := by
  have : Fintype V := Fintype.ofFinite V
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card] at hpd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpd
  have h := addOrderOf_dvd_of_nsmul_eq_zero (hk x)
  rw [hx] at h
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)

/-- `G_S` is locally compact (compact Hausdorff). -/
theorem locallyCompactSpace_GS_of_t2 (S : Finset ℕ) : LocallyCompactSpace (GS S) := by
  have : T2Space (GS S) := inferInstance
  have : R1Space (GS S) := T2Space.r1Space
  have : WeaklyLocallyCompactSpace (GS S) :=
    ⟨fun _ => ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

/-- The real decomposition group is locally compact (finite Hausdorff). -/
theorem locallyCompactSpace_HrealS_of_t2 (S : Finset ℕ) : LocallyCompactSpace ↥(HrealS S) := by
  have : T2Space ↥(HrealS S) := inferInstance
  have : R1Space ↥(HrealS S) := T2Space.r1Space
  have : WeaklyLocallyCompactSpace ↥(HrealS S) :=
    ⟨fun _ => ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

/-- **`H3RealInjective` from NSW (8.6.10)(ii).** -/
theorem h3RealInjective_of_nsw8610iiZ {S : Finset ℕ} (h2 : 2 ∈ S)
    (hN : ZInQ.Manuscript.RC.Even.AppE.NSW8610iiZ S)
    (invv : (v : placesS S) →
      Abelian.Ext (HochschildSerre.trivialZDisc (GvS S v))
        ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Abelian.Ext (HochschildSerre.trivialZDisc ↥(HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂) :
    (gsDataS S invv invR).H3RealInjective := by
  show ∀ (M : HochschildSerre.DiscMod (GS S)), TopDegreeDescent.IsFinTwo M →
    ∀ c ∈ Cup.Z3 (GS S) (DiscMod.tauV M),
      ExplicitSha.res3 (subgroupIncl (HrealS S)) c ∈
        Cup.B3 ↥(HrealS S) (DiscMod.tauV ((pullbackDisc (subgroupIncl (HrealS S))).obj M)) →
      c ∈ Cup.B3 (GS S) (DiscMod.tauV M)
  intro M hM c hc hres
  have := locallyCompactSpace_GS_of_t2 S
  have := locallyCompactSpace_HrealS_of_t2 S
  have hfin : Finite (DiscMod.tauV M) := hM.1
  obtain ⟨k, hk⟩ := hM.2
  have hpr : ∀ p ∈ (Nat.card (DiscMod.tauV M)).primeFactors, p ∈ S := by
    intro p hp
    rw [eq_two_of_prime_dvd_card (V := DiscMod.tauV M) hk (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
    exact h2
  have hinj := (hN h2 (DiscMod.tauV M) hpr 3 le_rfl).1
  let z : Cup.Z3 (GS S) (DiscMod.tauV M) := ⟨c, hc⟩
  -- the restriction is the pair `(subgroup inclusion, identity)`
  have hpair : ofDiscreteModulePair
      ((ZInQ.Manuscript.RC.Even.AppE.subgroupInclusion (HrealS S) : ↥(HrealS S) →* GS S))
      (AddMonoidHom.id (DiscMod.tauV M)).toIntLinearMap (fun _ _ ↦ rfl) =
      𝟙 (TopRep.res ((ZInQ.Manuscript.RC.Even.AppE.subgroupInclusion (HrealS S) :
        ↥(HrealS S) →* GS S)) (ofDiscreteModule ℤ (GS S) (DiscMod.tauV M))) :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  have hres' : (fun q : ↥(HrealS S) × ↥(HrealS S) × ↥(HrealS S) =>
      (AddMonoidHom.id (DiscMod.tauV M)) (z.val
        ((ZInQ.Manuscript.RC.Even.AppE.subgroupInclusion (HrealS S)) q.1,
          (ZInQ.Manuscript.RC.Even.AppE.subgroupInclusion (HrealS S)) q.2.1,
          (ZInQ.Manuscript.RC.Even.AppE.subgroupInclusion (HrealS S)) q.2.2))) ∈
      Cup.B3 ↥(HrealS S) (DiscMod.tauV M) := hres
  have hzero : ZInQ.Manuscript.RC.Even.AppE.resCohomology
      (ofDiscreteModule ℤ (GS S) (DiscMod.tauV M)) (HrealS S) 3 (classMap3 (GS S)
        (DiscMod.tauV M) z) = 0 := by
    change (_root_.ContinuousCohomology.map
      (ZInQ.Manuscript.RC.Even.AppE.subgroupInclusion (HrealS S)) (𝟙 _) 3)
        (classMap3 (GS S) (DiscMod.tauV M) z) = 0
    rw [← hpair]
    exact (map_classMap3_eq (GS S) (DiscMod.tauV M) ↥(HrealS S) (DiscMod.tauV M)
      (ZInQ.Manuscript.RC.Even.AppE.subgroupInclusion (HrealS S))
      (AddMonoidHom.id (DiscMod.tauV M)) (fun _ _ ↦ rfl) z).trans
      ((classMap3_eq_zero_iff _ _ _).mpr hres')
  have hz : classMap3 (GS S) (DiscMod.tauV M) z = 0 :=
    hinj (hzero.trans (map_zero _).symm)
  exact (classMap3_eq_zero_iff (GS S) (DiscMod.tauV M) z).mp hz

/-- **The six-term witness field `hH3`** at every set `famS N fam x`, from `NSW8610iiZ` at the
sets `k16S (ellFamilyM ℓ fam)`. -/
theorem hH3_of_hNSWZ {ℓ N : ℕ} (hNp : ZInQ.Manuscript.RC.Even.EllPinnedN ℓ N)
    (hNS : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hℓ : ℓ ≠ 0)
    (hNSWZ : ∀ fam : ZInQ.Manuscript.RC.Even.BinaryFamily N,
      ZInQ.Manuscript.RC.Even.AppE.NSW8610iiZ
        (ZInQ.Contrib.MilneII29Printed.k16S (ZInQ.Manuscript.RC.Even.ellFamilyM ℓ fam)))
    (fam : ZInQ.Manuscript.RC.Even.BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (invv : (v : placesS (ZInQ.Manuscript.RC.Even.ExpStar.famS N fam x)) →
      Abelian.Ext
        (HochschildSerre.trivialZDisc (GvS (ZInQ.Manuscript.RC.Even.ExpStar.famS N fam x) v))
        ((pullbackDisc (φvS (ZInQ.Manuscript.RC.Even.ExpStar.famS N fam x) v)).obj
          (μS (ZInQ.Manuscript.RC.Even.ExpStar.famS N fam x))) 2 →+ Λ₂)
    (invR : Abelian.Ext
      (HochschildSerre.trivialZDisc ↥(HrealS (ZInQ.Manuscript.RC.Even.ExpStar.famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS (ZInQ.Manuscript.RC.Even.ExpStar.famS N fam x)))).obj
        (μS (ZInQ.Manuscript.RC.Even.ExpStar.famS N fam x))) 2 →+ Λ₂) :
    (gsDataS (ZInQ.Manuscript.RC.Even.ExpStar.famS N fam x) invv invR).H3RealInjective := by
  have h2 : 2 ∈ ZInQ.Manuscript.RC.Even.ExpStar.famS N fam x :=
    Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 N,
      mul_ne_zero two_ne_zero hNp.ne_zero⟩)
  have hN : ZInQ.Manuscript.RC.Even.AppE.NSW8610iiZ
      (ZInQ.Manuscript.RC.Even.ExpStar.famS N fam x) := by
    rw [ZInQ.Manuscript.RC.Even.AssembledV2.famS_eq_k16S hNp hNS hℓ fam x]
    exact hNSWZ fam
  exact h3RealInjective_of_nsw8610iiZ h2 hN invv invR

end ZInQ.Contrib.GaloisPT.ExplicitH3
