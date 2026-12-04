import ZInQKernel.Contrib.OneProof.Ms4Address.Presentation
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

/-!
# (c) The relaxed universal presentation from the genuine data

From the presentation inputs `I` of the package's genuine moving character `G` (any address), the
relaxed universal presentation `RelaxedUnivPres C D F G.toFamily` of SV1-U2: the support is the
pinned support of `h_Q = ∏_{q ∈ Q} q` (the places above `2N`, every graph place, the moving
places); the graph places are the family's orientations `𝔭` and their conjugates `𝔭̄` above each
graph prime (`relaxedUnivPresOf`, definition; its fields PROVED from `I`, as in main's
`stagedPresentationOf`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}

/-- The product of the graph primes. -/
def hQ (F : Family) : ℤ := ∏ q ∈ F.Q, (q : ℤ)

/-- A prime place contains the product of the graph primes iff it contains one of them. PROVED. -/
theorem mem_placesOf_hQ (v : HeightOneSpectrum (𝓞 C.K)) :
    v ∈ placesOf C.K (hQ F) ↔ v ∈ ⋃ q ∈ F.Q, placesOf C.K (q : ℤ) := by
  simp only [placesOf, hQ, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [Int.cast_prod]
  exact v.isPrime.prod_mem_iff

/-- **The relaxed support is the pinned support of `h_Q`.** PROVED. -/
theorem pinnedSupport_hQ (Sr : Set (HeightOneSpectrum (𝓞 C.K))) :
    pinnedSupport ℓ (hQ F) Sr = placesTwoN C.K ℓ ∪ (⋃ q ∈ F.Q, placesOf C.K (q : ℤ)) ∪ Sr := by
  ext v
  simp only [pinnedSupport, Set.mem_union]
  rw [mem_placesOf_hQ]

section Graph

variable (G : GenuineFamilyMovingCharacter C.K ℓ F.Q)

/-- **The graph places**: the orientation `𝔭` and its conjugate `𝔭̄` above each graph prime. -/
def graphPlace (j : F.Q × Bool) : HeightOneSpectrum (𝓞 C.K) :=
  cond j.2 (G.C.𝔭bar (G.o j.1)) (G.C.𝔭 (G.o j.1))

/-- A graph place lies above its prime. PROVED. -/
theorem graphPlace_mem (j : F.Q × Bool) : (((j.1 : ℕ) : ℤ) : 𝓞 C.K) ∈ (graphPlace G j).asIdeal := by
  obtain ⟨h1, h2⟩ := mem_of_mul_eq (orient_mul G j.1.2)
  rcases j with ⟨q, b⟩
  cases b
  · exact h1
  · exact h2

variable {G}

/-- **The graph places are distinct.** PROVED. -/
theorem graphPlace_injective (I : PresentationInputs (D := D) (x := x) G) :
    Function.Injective (graphPlace G) := by
  rintro ⟨p, b⟩ ⟨p', b'⟩ hpp
  have hv := graphPlace_mem G (p, b)
  have hv' := graphPlace_mem G (p', b')
  rw [← hpp] at hv'
  have heq : (p : ℕ) = p' := prime_eq_of_mem (I.hF _ p.2).1 (I.hF _ p'.2).1 hv hv'
  have hpe : p = p' := Subtype.ext heq
  subst hpe
  refine Prod.ext rfl ?_
  cases b <;> cases b'
  · rfl
  · exact absurd hpp (orient_ne G p.2)
  · exact absurd hpp.symm (orient_ne G p.2)
  · rfl

/-- **The graph places are exactly the places above the graph primes.** PROVED. -/
theorem graphPlace_range :
    Set.range (graphPlace G) = ⋃ q ∈ F.Q, placesOf C.K (q : ℤ) := by
  ext v
  simp only [Set.mem_range, Set.mem_iUnion, exists_prop, placesOf, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.1, j.1.2, graphPlace_mem G j⟩
  · rintro ⟨q, hq, hv⟩
    have hmul := orient_mul G hq
    have hle : (G.C.𝔭 (G.o q)).asIdeal * (G.C.𝔭bar (G.o q)).asIdeal ≤ v.asIdeal := by
      rw [hmul, Ideal.span_le, Set.singleton_subset_iff]
      exact hv
    rcases v.isPrime.mul_le.mp hle with h | h
    · refine ⟨(⟨q, hq⟩, false), ?_⟩
      exact HeightOneSpectrum.ext ((G.C.𝔭 (G.o q)).isMaximal.eq_of_le v.isPrime.ne_top h)
    · refine ⟨(⟨q, hq⟩, true), ?_⟩
      exact HeightOneSpectrum.ext ((G.C.𝔭bar (G.o q)).isMaximal.eq_of_le v.isPrime.ne_top h)

/-- **The graph places are not above `2N`.** PROVED. -/
theorem graphPlace_not_mem_twoN (I : PresentationInputs (D := D) (x := x) G) (j : F.Q × Bool) :
    graphPlace G j ∉ placesTwoN C.K ℓ := by
  have hqp : (j.1 : ℕ).Prime := (I.hF _ j.1.2).1
  intro h2N
  have h2N' : ((((2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) : ℕ) : ℤ)) : 𝓞 C.K) ∈
      (graphPlace G j).asIdeal := by
    rw [Int.cast_natCast]; exact h2N
  refine not_mem_of_not_dvd hqp (graphPlace_mem G j) ?_ h2N'
  intro hd
  exact (I.hF _ j.1.2).2.2.1 (I.hS2N _ hqp (Int.natCast_dvd_natCast.mp hd))

end Graph

/-- **The relaxed universal presentation from the genuine data** (tex 3433–3436, 2720–2741). -/
def relaxedUnivPresOf [(Ecurve ℓ).IsElliptic] {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : PresentationInputs (D := D) (x := x) G) : RelaxedUnivPres C D F G.toFamily where
  r := I.r
  hr := I.hr
  hgen := I.hgen
  hprime := fun q hq => ⟨(I.hF q hq).1, (I.hF q hq).2.1⟩
  split := fun q hq => by
    refine ⟨fun hd => (I.hF q hq).2.2.1 (I.hkS q (I.hF q hq).1 hd), ?_⟩
    have : Fact q.Prime := ⟨(I.hF q hq).1⟩
    exact ZMod.isSquare_of_jacobiSym_eq_one (I.hF q hq).2.2.2.1
  S₀ := fun s => pinnedSupport ℓ (hQ F) (G.toFamily.Sr s)
  hS₀ := fun s => pinnedSupport_hQ _
  full := fun _ => hasFullTwoTorsion_pinned I.hℓ I.hN _ _
  Cc := fun s => haveI := I.htc
    Classical.choose (ActualConj.exists I.h2 (pinnedSupport_conj (I.Sr_conj s)))
  ψf := movingPart
  hψf := movingPart_self
  hψoff := movingPart_off
  Pk := placesTwoN C.K ℓ
  hPk := rfl
  ι := F.Q
  pl := graphPlace G
  hpl := graphPlace_injective I
  hrange := graphPlace_range
  hplPk := graphPlace_not_mem_twoN I

/-! ### The square roots of the `q*` -/

/-- `q* ∈ v` gives `h_Q ∈ v` (for `q ∈ Q`). PROVED. -/
theorem placesOf_qstar_subset {q : ℕ} (hq : q ∈ F.Q) :
    placesOf C.K (qstar q) ⊆ placesOf C.K (hQ F) := by
  intro v hv
  rw [mem_placesOf_hQ]
  simp only [Set.mem_iUnion, exists_prop, placesOf, Set.mem_ofPred_eq] at hv ⊢
  refine ⟨q, hq, ?_⟩
  have hqs : ((qstar q : ℤ) : 𝓞 C.K) = (-1 : 𝓞 C.K) ^ ((q - 1) / 2) * (q : 𝓞 C.K) := by
    simp [qstar]
  have hsign : ((-1 : 𝓞 C.K) ^ ((q - 1) / 2)) * ((-1 : 𝓞 C.K) ^ ((q - 1) / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have := v.asIdeal.mul_mem_left ((-1 : 𝓞 C.K) ^ ((q - 1) / 2)) hv
  rw [hqs, ← mul_assoc, hsign, one_mul] at this
  exact_mod_cast this

/-- **A square root of `q*` in `K_{S₀ s}`.** PROVED. -/
theorem exists_sqrt_qstar (Sr : Set (HeightOneSpectrum (𝓞 C.K))) {q : ℕ} (hq : q ∈ F.Q)
    (hq0 : q ≠ 0) :
    ∃ y : KS C.K (pinnedSupport ℓ (hQ F) Sr),
      y ^ 2 = algebraMap C.K (KS C.K (pinnedSupport ℓ (hQ F) Sr)) ((qstar q : ℤ) : C.K) ∧ y ≠ 0 := by
  have hne : (qstar q : ℤ) ≠ 0 := by
    simp only [qstar]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hq0)
  obtain ⟨sh, hsh, hsh0⟩ := exists_sqrt_pinned (ℓ := ℓ) hne Sr
  have hsub : pinnedSupport ℓ (qstar q) Sr ⊆ pinnedSupport ℓ (hQ F) Sr := by
    intro v hv
    rcases hv with (h2 | hh) | hr
    · exact Or.inl (Or.inl h2)
    · exact Or.inl (Or.inr (placesOf_qstar_subset hq hh))
    · exact Or.inr hr
  refine ⟨⟨sh.1, ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside_mono C.K hsub sh.2⟩,
    ?_, ?_⟩
  · apply Subtype.ext
    have := congrArg Subtype.val hsh
    simpa using this
  · intro h
    apply hsh0
    apply Subtype.ext
    have := congrArg Subtype.val h
    simpa using this

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
