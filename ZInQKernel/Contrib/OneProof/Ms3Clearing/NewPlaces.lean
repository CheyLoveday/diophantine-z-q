import ZInQKernel.Contrib.OneProof.Ms2Final.W8AppE

/-!
# The new places of the clearing, from the package's genuine moving character

Manuscript `diophantine_zq.tex`: Lemma `ex:limits-fixed-field-budget` (tex 5208–5500; "At
augmentation all graph primes are unramified", tex 5212, 5231; the two conjugate graph places
above each `q ∈ Q` with Frobenius scalars `1+t` and `(1+t)⁻¹`, tex 5456–5459), the moving
character applied to an orientation above every `q ∈ Q` (tex 2731–2737) and Proposition
`ex:arith-moving-character` (tex 3500–3515).

The enlarged support is `S' = S ∪ graphPlaces Ψ` with `Ψ` the family's genuine moving character,
so the new places are the graph places outside the old support `S`. The graph places above
`q ∈ Q` are the orientation `𝔭 (o q)` (where the moving character takes value `1` at every
arithmetic Frobenius lift, field `orient_one`) and its conjugate `𝔭bar (o q)` (value `-1`, field
`orientBar_neg`).

* **`ms3_𝔭_ne_𝔭bar`** (PROVED): the two places above `q ∈ Q` are distinct. This is derived from
  the moving character: at stage `i = 1` it takes value `1` at a Frobenius lift at the orientation
  and `-1` at the conjugate, and `1 ≠ -1` in `ZMod 4`. A Frobenius lift exists
  (`TauCeti.exists_isArithFrobeniusLift`).
* **`ms3Fintype`, `ms3DecEq`** (definitions): the new places are finite (the graph places are);
  equality is classical. They are the instance arguments of `W8aStageRest` at
  `S' = S ∪ graphPlaces Ψ` (declare them `attribute [local instance]` at a consumer).
* **`ms3_below`, `ms3_lies`** (definition, PROVED): the prime of `Q` below a new place; it lies in
  the place (`𝔭 * 𝔭bar = (q)`, field `𝔭_mul`, with `p (o q) = q`, field `p_o`). It is the unique
  such prime of `Q` (two distinct rational primes generate the unit ideal).
* **`ms3_pos`, `ms3_hpos`, `ms3_hconj`** (definition, PROVED): `true` at the orientation,
  `false` at the conjugate.
* **`ms3_two`** (PROVED): exactly two new places above each `q ∈ Q`, under
  `Disjoint S (graphPlaces Ψ)`.
* **`ms3_disjoint_of_two`** (PROVED): conversely, any `below` with the fields `lies` and `two`
  forces `Disjoint S (graphPlaces Ψ)`; so this hypothesis is the exact condition.
* **`ms3_φ`, `ms3_hφ`** (definition, PROVED): an arithmetic Frobenius lift at each new place,
  chosen from the proved existence theorem.
* **`Ms3NewPlaces`**, **`ms3_newPlaces`** (definition): the fields `hS`, `hS'`, `below`, `lies`,
  `two`, `pos`, `hpos`, `φ`, `hφ`, `hconj` of `W8aStageRest`, at the package, for every old
  support disjoint from the graph places.
* **`Ms3NewPlaces.toStageRest`** (definition): fit check, the bundle with the remaining fields
  gives `W8aStageRest`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Clearing

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Wiring (GenuineFamilyMovingCharacter)
open ZInQ.Manuscript.RC.SelmerComplex (Gloc NewPlaces)
open ZInQ.Contrib.OneProof.GenuineSelmer (graphPlaces)

section Generic

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}

/-- The rational prime `q ∈ Q` lies in the orientation `𝔭 (o q)` (`𝔭 * 𝔭bar = (q)`).
Kind: PROVED. -/
theorem ms3_cast_mem_𝔭 (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {q : ℕ} (hq : q ∈ Q) :
    (((q : ℕ) : ℤ) : 𝓞 K) ∈ (Ψ.C.𝔭 (Ψ.o q)).asIdeal := by
  have h : (((Ψ.C.p (Ψ.o q) : ℕ) : ℤ) : 𝓞 K) ∈
      (Ψ.C.𝔭 (Ψ.o q)).asIdeal * (Ψ.C.𝔭bar (Ψ.o q)).asIdeal := by
    rw [Ψ.C.𝔭_mul]
    exact Ideal.mem_span_singleton_self _
  rw [Ψ.p_o q hq] at h
  exact Ideal.mul_le_left h

/-- The rational prime `q ∈ Q` lies in the conjugate `𝔭bar (o q)`. Kind: PROVED. -/
theorem ms3_cast_mem_𝔭bar (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {q : ℕ} (hq : q ∈ Q) :
    (((q : ℕ) : ℤ) : 𝓞 K) ∈ (Ψ.C.𝔭bar (Ψ.o q)).asIdeal := by
  have h : (((Ψ.C.p (Ψ.o q) : ℕ) : ℤ) : 𝓞 K) ∈
      (Ψ.C.𝔭 (Ψ.o q)).asIdeal * (Ψ.C.𝔭bar (Ψ.o q)).asIdeal := by
    rw [Ψ.C.𝔭_mul]
    exact Ideal.mem_span_singleton_self _
  rw [Ψ.p_o q hq] at h
  exact Ideal.mul_le_right h

/-- Every `q ∈ Q` is prime (`p (o q) = q` and `p` takes prime values). Kind: PROVED. -/
theorem ms3_prime (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {q : ℕ} (hq : q ∈ Q) : q.Prime :=
  Ψ.p_o q hq ▸ Ψ.C.p_prime (Ψ.o q)

omit [NumberField K] in
/-- A height-one prime contains at most one rational prime. Kind: PROVED. -/
theorem ms3_prime_eq_of_mem (v : HeightOneSpectrum (𝓞 K)) {q q' : ℕ} (hq : q.Prime)
    (hq' : q'.Prime) (h : (((q : ℕ) : ℤ) : 𝓞 K) ∈ v.asIdeal)
    (h' : (((q' : ℕ) : ℤ) : 𝓞 K) ∈ v.asIdeal) : q = q' := by
  by_contra hne
  obtain ⟨a, b, hab⟩ : IsCoprime (q : ℤ) (q' : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hq').mpr hne)
  have hmem := v.asIdeal.add_mem (v.asIdeal.mul_mem_left (a : 𝓞 K) h)
    (v.asIdeal.mul_mem_left (b : 𝓞 K) h')
  have e : (a : 𝓞 K) * (((q : ℕ) : ℤ) : 𝓞 K) + (b : 𝓞 K) * (((q' : ℕ) : ℤ) : 𝓞 K) = 1 := by
    have := congrArg (fun z : ℤ => (z : 𝓞 K)) hab
    push_cast at this ⊢
    exact this
  rw [e] at hmem
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hmem)

/-- A graph place lies above at most one prime of `Q`. Kind: PROVED. -/
theorem ms3_graph_eq (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {v : HeightOneSpectrum (𝓞 K)}
    {q q' : ℕ} (hq : q ∈ Q) (hq' : q' ∈ Q)
    (hv : v = Ψ.C.𝔭 (Ψ.o q) ∨ v = Ψ.C.𝔭bar (Ψ.o q))
    (hv' : v = Ψ.C.𝔭 (Ψ.o q') ∨ v = Ψ.C.𝔭bar (Ψ.o q')) : q = q' := by
  have h : (((q : ℕ) : ℤ) : 𝓞 K) ∈ v.asIdeal := by
    rcases hv with rfl | rfl
    · exact ms3_cast_mem_𝔭 Ψ hq
    · exact ms3_cast_mem_𝔭bar Ψ hq
  have h' : (((q' : ℕ) : ℤ) : 𝓞 K) ∈ v.asIdeal := by
    rcases hv' with rfl | rfl
    · exact ms3_cast_mem_𝔭 Ψ hq'
    · exact ms3_cast_mem_𝔭bar Ψ hq'
  exact ms3_prime_eq_of_mem v (ms3_prime Ψ hq) (ms3_prime Ψ hq') h h'

/-- **The two graph places above `q ∈ Q` are distinct** (tex 2731–2737, 3500–3515, 5456–5459):
the moving character takes value `1` at a Frobenius lift at the orientation (`orient_one`) and
`-1` at the conjugate (`orientBar_neg`); at stage `i = 1` the values lie in `ZMod 4`, where
`1 ≠ -1`. Kind: PROVED. -/
theorem ms3_𝔭_ne_𝔭bar (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {q : ℕ} (hq : q ∈ Q) :
    Ψ.C.𝔭 (Ψ.o q) ≠ Ψ.C.𝔭bar (Ψ.o q) := by
  intro h
  obtain ⟨φ, hφ⟩ := TauCeti.exists_isArithFrobeniusLift ((Ψ.C.𝔭 (Ψ.o q)).adicCompletion K)
  have h1 := Ψ.orient_one 1 q hq φ hφ
  have h2 := Ψ.orientBar_neg 1 q hq
  rw [← h] at h2
  have h4 : (1 : ZMod (2 ^ (2 * 1))) = -1 :=
    Multiplicative.ofAdd.injective (h1.symm.trans (h2 φ hφ))
  exact absurd h4 (by decide)

/-- The graph places are finite. Kind: PROVED. -/
theorem ms3_graphPlaces_finite (Ψ : GenuineFamilyMovingCharacter K ℓ Q) :
    (graphPlaces Ψ).Finite := by
  have hsub : graphPlaces Ψ ⊆ ⋃ q ∈ (Q : Set ℕ),
      ({Ψ.C.𝔭 (Ψ.o q), Ψ.C.𝔭bar (Ψ.o q)} : Set (HeightOneSpectrum (𝓞 K))) := by
    rintro v ⟨q, hq, hv⟩
    refine Set.mem_biUnion (x := q) hq ?_
    rcases hv with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  exact (Q.finite_toSet.biUnion fun q _ => Set.toFinite _).subset hsub

/-- A new place of `S ⊆ S ∪ graphPlaces Ψ` is a graph place outside `S`. Kind: PROVED. -/
theorem ms3_newPlaces_mem (Ψ : GenuineFamilyMovingCharacter K ℓ Q)
    (S : Set (HeightOneSpectrum (𝓞 K))) (v : NewPlaces K S (S ∪ graphPlaces Ψ)) :
    v.1 ∈ graphPlaces Ψ ∧ v.1 ∉ S :=
  ⟨v.2.1.resolve_left v.2.2, v.2.2⟩

/-- **The new places are finite.** Kind: definition. -/
@[instance_reducible] def ms3Fintype (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (S : Set (HeightOneSpectrum (𝓞 K))) :
    Fintype (NewPlaces K S (S ∪ graphPlaces Ψ)) :=
  ((ms3_graphPlaces_finite Ψ).subset fun _ hv => hv.1.resolve_left hv.2).fintype

/-- Equality of new places (classical). Kind: definition. -/
@[instance_reducible] def ms3DecEq (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (S : Set (HeightOneSpectrum (𝓞 K))) :
    DecidableEq (NewPlaces K S (S ∪ graphPlaces Ψ)) :=
  Classical.decEq _

/-- **The prime of `Q` below a new place** (tex 5456–5459): a `q ∈ Q` with the place equal to
`𝔭 (o q)` or `𝔭bar (o q)`; it is unique (`ms3_below_eq`). Kind: definition. -/
def ms3_below (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (S : Set (HeightOneSpectrum (𝓞 K)))
    (v : NewPlaces K S (S ∪ graphPlaces Ψ)) : Q :=
  ⟨Classical.choose (ms3_newPlaces_mem Ψ S v).1,
    (Classical.choose_spec (ms3_newPlaces_mem Ψ S v).1).1⟩

/-- A new place is the orientation or its conjugate above the prime below it. Kind: PROVED. -/
theorem ms3_below_spec (Ψ : GenuineFamilyMovingCharacter K ℓ Q)
    (S : Set (HeightOneSpectrum (𝓞 K))) (v : NewPlaces K S (S ∪ graphPlaces Ψ)) :
    v.1 = Ψ.C.𝔭 (Ψ.o (ms3_below Ψ S v)) ∨ v.1 = Ψ.C.𝔭bar (Ψ.o (ms3_below Ψ S v)) :=
  (Classical.choose_spec (ms3_newPlaces_mem Ψ S v).1).2

/-- The prime below is the unique prime of `Q` with the place above it. Kind: PROVED. -/
theorem ms3_below_eq (Ψ : GenuineFamilyMovingCharacter K ℓ Q)
    (S : Set (HeightOneSpectrum (𝓞 K))) (v : NewPlaces K S (S ∪ graphPlaces Ψ)) {q : ℕ}
    (hq : q ∈ Q) (hv : v.1 = Ψ.C.𝔭 (Ψ.o q) ∨ v.1 = Ψ.C.𝔭bar (Ψ.o q)) :
    (ms3_below Ψ S v : ℕ) = q :=
  ms3_graph_eq Ψ (ms3_below Ψ S v).2 hq (ms3_below_spec Ψ S v) hv

/-- **The new place lies over the prime below it** (field `lies`). Kind: PROVED. -/
theorem ms3_lies (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (S : Set (HeightOneSpectrum (𝓞 K)))
    (v : NewPlaces K S (S ∪ graphPlaces Ψ)) :
    (((ms3_below Ψ S v : ℕ) : ℤ) : 𝓞 K) ∈ v.1.asIdeal := by
  rcases ms3_below_spec Ψ S v with h | h
  · rw [h]; exact ms3_cast_mem_𝔭 Ψ (ms3_below Ψ S v).2
  · rw [h]; exact ms3_cast_mem_𝔭bar Ψ (ms3_below Ψ S v).2

/-- **Orientation (`true`) or conjugate (`false`)** (field `pos`): `true` exactly at the
orientation `𝔭 (o q)` chosen by the moving character, the place of Frobenius scalar `1+t`
(tex 5239–5240, 5456–5459). Kind: definition. -/
def ms3_pos (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (S : Set (HeightOneSpectrum (𝓞 K)))
    (v : NewPlaces K S (S ∪ graphPlaces Ψ)) : Bool :=
  @decide (v.1 = Ψ.C.𝔭 (Ψ.o (ms3_below Ψ S v))) (Classical.propDecidable _)

/-- **Each new place is the orientation or its conjugate above its prime** (field `hpos`).
Kind: PROVED. -/
theorem ms3_hpos (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (S : Set (HeightOneSpectrum (𝓞 K)))
    (v : NewPlaces K S (S ∪ graphPlaces Ψ)) :
    v.1 = if ms3_pos Ψ S v then Ψ.C.𝔭 (Ψ.o (ms3_below Ψ S v))
      else Ψ.C.𝔭bar (Ψ.o (ms3_below Ψ S v)) := by
  cases hd : ms3_pos Ψ S v
  · show v.1 = Ψ.C.𝔭bar (Ψ.o (ms3_below Ψ S v))
    have h : ¬ v.1 = Ψ.C.𝔭 (Ψ.o (ms3_below Ψ S v)) :=
      @of_decide_eq_false _ (Classical.propDecidable _) hd
    exact (ms3_below_spec Ψ S v).resolve_left h
  · show v.1 = Ψ.C.𝔭 (Ψ.o (ms3_below Ψ S v))
    exact @of_decide_eq_true _ (Classical.propDecidable _) hd

/-- **The two new places above one prime are `w` and `w̄`** (field `hconj`). Kind: PROVED. -/
theorem ms3_hconj (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (S : Set (HeightOneSpectrum (𝓞 K)))
    (v w : NewPlaces K S (S ∪ graphPlaces Ψ)) (hb : ms3_below Ψ S v = ms3_below Ψ S w)
    (hne : v ≠ w) : ms3_pos Ψ S w = !ms3_pos Ψ S v := by
  cases hv' : ms3_pos Ψ S v <;> cases hw' : ms3_pos Ψ S w
  · exfalso; apply hne; apply Subtype.ext
    rw [ms3_hpos Ψ S v, ms3_hpos Ψ S w, hb, hv', hw']
  · rfl
  · rfl
  · exfalso; apply hne; apply Subtype.ext
    rw [ms3_hpos Ψ S v, ms3_hpos Ψ S w, hb, hv', hw']

/-- The orientation or the conjugate above `q ∈ Q`, as a new place when the graph places avoid
`S`. Kind: definition. -/
def ms3_place (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : Disjoint S (graphPlaces Ψ)) (q : Q) (b : Bool) : NewPlaces K S (S ∪ graphPlaces Ψ) :=
  ⟨if b then Ψ.C.𝔭 (Ψ.o q) else Ψ.C.𝔭bar (Ψ.o q), by
    have hG : (if b then Ψ.C.𝔭 (Ψ.o q) else Ψ.C.𝔭bar (Ψ.o q)) ∈ graphPlaces Ψ :=
      ⟨q, q.2, by cases b <;> simp⟩
    exact ⟨Or.inr hG, Set.disjoint_right.mp hS hG⟩⟩

/-- **Exactly two new places above each prime of the family** (field `two`; tex 5456–5459:
the two conjugate graph places), when the graph places avoid the old support. Kind: PROVED. -/
theorem ms3_two (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : Disjoint S (graphPlaces Ψ)) (q : Q) :
    @Fintype.card {v : NewPlaces K S (S ∪ graphPlaces Ψ) // ms3_below Ψ S v = q}
      (@Subtype.fintype _ _ (fun _ => inferInstance) (ms3Fintype Ψ S)) = 2 := by
  let _ := ms3Fintype Ψ S
  let f : Bool → {v : NewPlaces K S (S ∪ graphPlaces Ψ) // ms3_below Ψ S v = q} := fun b =>
    ⟨ms3_place Ψ hS q b, Subtype.ext (ms3_below_eq Ψ S _ q.2 (by
      cases b
      · exact Or.inr rfl
      · exact Or.inl rfl))⟩
  have hinj : Function.Injective f := by
    intro b b' hbb
    have h := congrArg (fun x => x.1.1) hbb
    have hne := ms3_𝔭_ne_𝔭bar Ψ q.2
    cases b <;> cases b'
    · rfl
    · exact absurd h.symm (by simpa [f, ms3_place] using hne)
    · exact absurd h (by simpa [f, ms3_place] using hne)
    · rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    have hs := ms3_below_spec Ψ S w
    rw [hw] at hs
    rcases hs with h | h
    · exact ⟨true, Subtype.ext (Subtype.ext (by simp [f, ms3_place, h]))⟩
    · exact ⟨false, Subtype.ext (Subtype.ext (by simp [f, ms3_place, h]))⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm.trans Fintype.card_bool

/-- **The disjointness hypothesis is necessary**: any assignment `below` of a prime of `Q` to
each new place with the fields `lies` and `two` forces the graph places to avoid `S` (else the
fibre above some `q` would miss one of its two places). Kind: PROVED. -/
theorem ms3_disjoint_of_two (Ψ : GenuineFamilyMovingCharacter K ℓ Q)
    (S : Set (HeightOneSpectrum (𝓞 K))) [Fintype (NewPlaces K S (S ∪ graphPlaces Ψ))]
    (below : NewPlaces K S (S ∪ graphPlaces Ψ) → Q)
    (lies : ∀ v : NewPlaces K S (S ∪ graphPlaces Ψ),
      (((below v : ℕ) : ℤ) : 𝓞 K) ∈ v.1.asIdeal)
    (two : ∀ q : Q, Fintype.card {v : NewPlaces K S (S ∪ graphPlaces Ψ) // below v = q} = 2) :
    Disjoint S (graphPlaces Ψ) := by
  classical
  rw [Set.disjoint_right]
  rintro x ⟨q, hq, hx⟩ hxS
  -- every new place above `q` is the orientation or the conjugate above `q`
  have hfib : ∀ w : {v : NewPlaces K S (S ∪ graphPlaces Ψ) // below v = ⟨q, hq⟩},
      w.1.1 = Ψ.C.𝔭 (Ψ.o q) ∨ w.1.1 = Ψ.C.𝔭bar (Ψ.o q) := by
    intro w
    obtain ⟨q', hq', hw'⟩ := (ms3_newPlaces_mem Ψ S w.1).1
    have hl := lies w.1
    rw [w.2] at hl
    have hlq' : (((q' : ℕ) : ℤ) : 𝓞 K) ∈ w.1.1.asIdeal := by
      rcases hw' with h | h
      · rw [h]; exact ms3_cast_mem_𝔭 Ψ hq'
      · rw [h]; exact ms3_cast_mem_𝔭bar Ψ hq'
    have he : q = q' := ms3_prime_eq_of_mem w.1.1 (ms3_prime Ψ hq) (ms3_prime Ψ hq') hl hlq'
    subst he
    exact hw'
  let g : {v : NewPlaces K S (S ∪ graphPlaces Ψ) // below v = ⟨q, hq⟩} → Bool :=
    fun w => decide (w.1.1 = Ψ.C.𝔭 (Ψ.o q))
  have hinj : Function.Injective g := by
    intro w w' hww
    apply Subtype.ext; apply Subtype.ext
    by_cases h : w.1.1 = Ψ.C.𝔭 (Ψ.o q)
    · have h' : w'.1.1 = Ψ.C.𝔭 (Ψ.o q) := by
        have : g w' = true := hww ▸ (decide_eq_true h)
        exact of_decide_eq_true this
      rw [h, h']
    · have h' : ¬ w'.1.1 = Ψ.C.𝔭 (Ψ.o q) := by
        have : g w' = false := hww ▸ (decide_eq_false h)
        exact of_decide_eq_false this
      rw [(hfib w).resolve_left h, (hfib w').resolve_left h']
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by rw [two, Fintype.card_bool]⟩
  obtain ⟨w, hw⟩ := hbij.2 (decide (x = Ψ.C.𝔭 (Ψ.o q)))
  have hwx : w.1.1 = x := by
    by_cases h : x = Ψ.C.𝔭 (Ψ.o q)
    · have : g w = true := hw.trans (decide_eq_true h)
      rw [of_decide_eq_true this, h]
    · have h1 : g w = false := hw.trans (decide_eq_false h)
      have h2 : ¬ w.1.1 = Ψ.C.𝔭 (Ψ.o q) := of_decide_eq_false h1
      rw [(hfib w).resolve_left h2, hx.resolve_left h]
  exact (ms3_newPlaces_mem Ψ S w.1).2 (hwx ▸ hxS)

/-- **An arithmetic Frobenius lift at each new place** (field `φ`), chosen from the proved
existence theorem `TauCeti.exists_isArithFrobeniusLift`. Kind: definition. -/
def ms3_φ (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (S : Set (HeightOneSpectrum (𝓞 K)))
    (v : NewPlaces K S (S ∪ graphPlaces Ψ)) : Gloc K v.1 :=
  Classical.choose (TauCeti.exists_isArithFrobeniusLift (v.1.adicCompletion K))

/-- **It is a Frobenius lift** (field `hφ`). Kind: PROVED. -/
theorem ms3_hφ (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (S : Set (HeightOneSpectrum (𝓞 K)))
    (v : NewPlaces K S (S ∪ graphPlaces Ψ)) :
    TauCeti.IsArithFrobeniusLift (v.1.adicCompletion K) (ms3_φ Ψ S v) :=
  Classical.choose_spec (TauCeti.exists_isArithFrobeniusLift (v.1.adicCompletion K))

end Generic

/-! ## At the package -/

section Package

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.SelmerComplex (Gloc locMap NewPlaces Places)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer
  ZInQ.Contrib.OneProof.GenuineSelmerB ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFamilySelmer ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Contrib.OneProof.Ms2Retained (RetainedFamilySource)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (KummerRepair ρQ)
open ZInQ.Contrib.OneProof.Ms2Final (W8aStageRest)

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}

attribute [local instance] ms3Fintype ms3DecEq

/-- **The new-place fields of the clearing** (tex 5208–5500, 5456–5459, 2731–2737): the fields
`hS`, `hS'`, `below`, `lies`, `two`, `pos`, `hpos`, `φ`, `hφ`, `hconj` of `W8aStageRest`, with the
same types. Kind: definition (data). -/
structure Ms3NewPlaces (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (S S' : Set (HeightOneSpectrum (𝓞 pkg.C.K))) [Fintype (NewPlaces pkg.C.K S S')]
    [DecidableEq (NewPlaces pkg.C.K S S')] : Type where
  hS : S ⊆ S'
  hS' : S' = S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ
  below : NewPlaces pkg.C.K S S' → F.Q
  lies : ∀ v : NewPlaces pkg.C.K S S', (((below v : ℕ) : ℤ) : 𝓞 pkg.C.K) ∈ v.1.asIdeal
  two : ∀ q : F.Q, Fintype.card {v : NewPlaces pkg.C.K S S' // below v = q} = 2
  pos : NewPlaces pkg.C.K S S' → Bool
  hpos : ∀ v : NewPlaces pkg.C.K S S',
    v.1 = if pos v then (pkg.fam Co Ce F hF).Ψ.C.𝔭 ((pkg.fam Co Ce F hF).Ψ.o (below v))
      else (pkg.fam Co Ce F hF).Ψ.C.𝔭bar ((pkg.fam Co Ce F hF).Ψ.o (below v))
  φ : ∀ v : NewPlaces pkg.C.K S S', Gloc pkg.C.K v.1
  hφ : ∀ v : NewPlaces pkg.C.K S S',
    TauCeti.IsArithFrobeniusLift (v.1.adicCompletion pkg.C.K) (φ v)
  hconj : ∀ v w : NewPlaces pkg.C.K S S', below v = below w → v ≠ w → pos w = !pos v

/-- **The new-place fields from the package's genuine moving character**, for every old support
`S` avoided by the graph places, with `S' = S ∪ graphPlaces Ψ`, the finiteness `ms3Fintype` and
the classical equality `ms3DecEq`. The hypothesis is exactly necessary (`ms3_disjoint_of_two`).
Kind: definition. -/
def ms3_newPlaces (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (hdisj : Disjoint S (graphPlaces (pkg.fam Co Ce F hF).Ψ)) :
    Ms3NewPlaces pkg hF S (S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ) where
  hS := Set.subset_union_left
  hS' := rfl
  below := ms3_below (pkg.fam Co Ce F hF).Ψ S
  lies := ms3_lies (pkg.fam Co Ce F hF).Ψ S
  two := ms3_two (pkg.fam Co Ce F hF).Ψ hdisj
  pos := ms3_pos (pkg.fam Co Ce F hF).Ψ S
  hpos := ms3_hpos (pkg.fam Co Ce F hF).Ψ S
  φ := ms3_φ (pkg.fam Co Ce F hF).Ψ S
  hφ := ms3_hφ (pkg.fam Co Ce F hF).Ψ S
  hconj := ms3_hconj (pkg.fam Co Ce F hF).Ψ S

/-- **Fit check**: the new-place fields with the remaining fields of `W8aStageRest` give
`W8aStageRest`. Kind: definition. -/
def Ms3NewPlaces.toStageRest {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
    {S S' : Set (HeightOneSpectrum (𝓞 pkg.C.K))} [Fintype (NewPlaces pkg.C.K S S')]
    [DecidableEq (NewPlaces pkg.C.K S S')]
    {src : RetainedFamilySource F.b (NewPlaces pkg.C.K S S')}
    (N : Ms3NewPlaces pkg hF S S')
    (core : FullCore (NewPlaces pkg.C.K S S') F.b dK hK cE tK)
    (fin : FinComparisons pkg.C.K N.hS core)
    (hqq : ∀ v, fin.qq v = (N.below v : ℕ))
    (hU : ((pkg.fam Co Ce F hF).U : Filter ℕ) ≤ Filter.cofinite)
    (hC : core.C = src.models.limit (ulimGA (pkg.fam Co Ce F hF).U hU))
    (full : ∀ i, HasFullTwoTorsion pkg.C.K
      ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) ((Ecurve ℓ).baseChange pkg.C.K))
    (eι : core.ιn ≃ Fin 2)
    (hmodel : ∀ v : NewPlaces pkg.C.K S S', (core.A v).submatrix eι.symm eι.symm =
      ulimMat (pkg.fam Co Ce F hF).U (fun i =>
        ((uLam ^ (if N.pos v then (1 : ℤ) else -1) : Lamˣ) : Lam) •
        ((1 : Matrix (Fin 2) (Fin 2) Lam) +
        (2 : Lam) • @stageErr pkg.C.K _ _ ((Ecurve ℓ).baseChange pkg.C.K) _ _ (full i)
          (locMap pkg.C.K ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) v.1
            (N.φ v))
          (@fix2_ecurve ℓ _ pkg.C.K _ _ _ (full i) _)) -
        ((fin.qq v : ℕ) : Lam) • 1))
    (hdq : ∀ v : NewPlaces pkg.C.K S S', core.dq v = 2)
    (hv : ∀ v : NewPlaces pkg.C.K S S',
      core.v v = uLam ^ ((if N.pos v then (1 : ℤ) else -1) - 1))
    (Sk : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (hFull : ∀ n : ℕ, FullTorsion pkg.C.K Sk (curveOver ℓ pkg.C.K) (2 ^ n))
    (T0 : ℕ → Matrix (Fin core.oldC.m0 ⊕ Unit ⊕ Fin core.oldC.m1) (Fin core.oldC.m0) ℤ_[2])
    (T1 : ℕ → Matrix (Fin core.oldC.m1 ⊕ Unit ⊕ Fin core.oldC.m2)
      (Fin core.oldC.m0 ⊕ Unit ⊕ Fin core.oldC.m1) ℤ_[2])
    (T2 : ℕ → Matrix (Fin core.oldC.m2) (Fin core.oldC.m1 ⊕ Unit ⊕ Fin core.oldC.m2) ℤ_[2])
    (rep : haveI := isElliptic_curveOver hE pkg.C.K
      KummerRepair (oldFibre core) (pkg.fam Co Ce F hF).U T0 T1 T2 Sk (curveOver ℓ pkg.C.K) hFull)
    (hC0 : (oldFibre core).d0 =
      (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T0).map ρQ)
    (hC1 : (oldFibre core).d1 =
      (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T1).map ρQ)
    (hC2 : (oldFibre core).d2 =
      (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T2).map ρQ)
    (urel : Addr F.b → FractionRing OO)
    (hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep W.toRCData F e g →
      ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F (vqG ℓ F)) * urel x)
    (hspec : ∀ x : Addr F.b, evK (sgnChar x) core.toIdentification.B.Δ ≠ 0 →
      urel x = specCoord src.models (pkg.fam Co Ce F hF).U hU x) :
    W8aStageRest pkg hF dK hK cE tK S S' src where
  hS := N.hS
  core := core
  hS' := N.hS'
  below := N.below
  lies := N.lies
  two := N.two
  fin := fin
  hqq := hqq
  hU := hU
  hC := hC
  pos := N.pos
  hpos := N.hpos
  φ := N.φ
  hφ := N.hφ
  full := full
  eι := eι
  hmodel := hmodel
  hdq := hdq
  hv := hv
  hconj := N.hconj
  Sk := Sk
  hFull := hFull
  T0 := T0
  T1 := T1
  T2 := T2
  rep := rep
  hC0 := hC0
  hC1 := hC1
  hC2 := hC2
  urel := urel
  hη := hη
  hspec := hspec

end Package

end ZInQ.Contrib.OneProof.Ms3Clearing
