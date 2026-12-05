import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.LocalTame
import ZInQKernel.Contrib.OneProof.RC.Local.TamePlaceBridge

/-!
# Local Galois facts for the tame contractions

Inputs for `frobContraction` and `inertiaContraction` (`LocalTame.lean`) at a finite place `w ∤ 2`
of a number field `K`, with `G = Gloc K w` and an Iwasawa triple `(φ, σ, P)` at `w`
(`IsIwasawaTriple`).

* (G2) `iwasawa_closure_frob_sup_inertia`: `⟨φ, I_w⟩` is dense in `G`;
  `iwasawa_inertia_le_closure`: `I_w ≤ closure ⟨P, σ⟩`.
* (G1) `ev1_eq_zero_on_proP`, `iwasawa_ev1_eq_zero_on_wild`: a continuous `1`-cocycle with
  values in a discrete module killed by `2 ^ n`, on which `P` acts trivially, vanishes on `P`
  (coefficients in any commutative ring).
* (G3) `iwasawa_tame_odd`: a character `G → ℤ/2^m` with open kernel that sends some inertia
  element to `1` sends `σ` to an odd class; `iwasawa_sign_tame`: a sign character with open kernel
  that is `-1` somewhere on inertia is `-1` at `σ`.

Kinds: every theorem is PROVED.

Provenance: written by sub-lane LG of lane a3-i; folded into S2-OP with its names moved to the
sub-namespace `SPW.OP` (rename only).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

open TauCeti ValuativeRel NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Local
open ZInQ.Contrib.OneProof.Ms7Mx.SPW.A3i

/-! ### Abstract pro-`p` facts -/

section Abstract

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- A continuous homomorphism to a discrete group has open kernel. -/
theorem isOpen_ker_of_continuous {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    (ψ : G →* H) (hψ : Continuous ψ) : IsOpen (ψ.ker : Set G) :=
  (isOpen_discrete ({1} : Set H)).preimage hψ

omit [IsTopologicalGroup G] in
/-- A homomorphism with open kernel to a group of exponent dividing `N` is trivial on a pro-`p`
subgroup, `p` prime to `N`. -/
theorem map_eq_one_of_proP {H : Type} [Group H] (ψ : G →* H) (hψ : IsOpen (ψ.ker : Set G))
    {P : Subgroup G} {p N : ℕ} (hP : IsProP p P) (hpN : p.Coprime N)
    (hN : ∀ h : H, h ^ N = 1) : ∀ g ∈ P, ψ g = 1 := by
  let f : P →* H := ψ.comp P.subtype
  have hker : IsOpen (f.ker : Set P) := hψ.preimage continuous_subtype_val
  have hR : IsPGroup p f.range := hP.isPGroup_range f hker
  intro g hg
  let y : f.range := ⟨f ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩
  have hyN : y ^ N = 1 := Subtype.ext (hN _)
  have hy : y = 1 := (hR.powEquiv hpN).injective (hyN.trans (one_pow N).symm)
  exact congrArg Subtype.val hy

/-- If `I ≤ closure ⟨P, σ⟩` with `P` pro-`p`, a homomorphism with open kernel to a group of
exponent dividing `N` (`p` prime to `N`) maps `I` into `⟨ψ σ⟩`. -/
theorem map_mem_zpowers_of_proP {H : Type} [Group H] (ψ : G →* H)
    (hψ : IsOpen (ψ.ker : Set G)) {P I : Subgroup G} {σ : G} {p N : ℕ} (hP : IsProP p P)
    (hpN : p.Coprime N) (hN : ∀ h : H, h ^ N = 1)
    (hI : I ≤ (P ⊔ Subgroup.zpowers σ).topologicalClosure) :
    ∀ g ∈ I, ψ g ∈ Subgroup.zpowers (ψ σ) := by
  let Z : Subgroup G := (Subgroup.zpowers (ψ σ)).comap ψ
  have hkZ : ψ.ker ≤ Z := fun g hg => by
    rw [MonoidHom.mem_ker] at hg
    rw [Subgroup.mem_comap, hg]
    exact one_mem _
  have hZ : IsClosed (Z : Set G) := Subgroup.isClosed_of_isOpen Z (Subgroup.isOpen_mono hkZ hψ)
  have hle : P ⊔ Subgroup.zpowers σ ≤ Z := sup_le
    (fun g hg => hkZ (MonoidHom.mem_ker.mpr (map_eq_one_of_proP ψ hψ hP hpN hN g hg)))
    (Subgroup.zpowers_le.mpr (Subgroup.mem_comap.mpr (Subgroup.mem_zpowers (ψ σ))))
  exact fun g hg => (hI.trans (Subgroup.topologicalClosure_minimal _ hle hZ)) hg

/-! ### (G1) Cocycles vanish on a pro-`p` subgroup -/

variable {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction G M] [SMulCommClass G k M] [TopologicalSpace M] [ContinuousAdd M]
  [ContinuousConstSMul k M] [ContinuousSMul G M] [DiscreteTopology M]

/-- **A continuous `1`-cocycle vanishes on a pro-`p` subgroup** acting trivially on discrete
coefficients killed by `n` prime to `p` (any commutative coefficient ring). -/
theorem ev1_eq_zero_on_proP (P : Subgroup G) {p n : ℕ} (hP : IsProP p P) (hpn : p.Coprime n)
    (hPM : ∀ g ∈ P, ∀ m : M, g • m = m) (hnM : ∀ m : M, n • m = 0) :
    ∀ f : (cx k G M).X 1, (cx k G M).d 1 2 rfl f = 0 → ∀ g ∈ P, ev1 f g = 0 := by
  intro f hf
  let F : P →* Multiplicative M :=
    { toFun := fun g => Multiplicative.ofAdd (ev1 f (g : G))
      map_one' := by
        change Multiplicative.ofAdd (ev1 f 1) = 1
        rw [ev1_one f hf]
        rfl
      map_mul' := by
        intro g h
        change Multiplicative.ofAdd (ev1 f (g.1 * h.1)) = _
        rw [ev1_mul f hf, hPM g.1 g.2]
        rfl }
  have hc : Continuous (fun g : G => ev1 f g) :=
    ((show contCochain k G M 1 from f).2 : Continuous _).comp
      (continuous_pi fun _ => continuous_id)
  have hker : IsOpen (F.ker : Set P) :=
    (isOpen_discrete ({0} : Set M)).preimage (hc.comp continuous_subtype_val)
  have hR : IsPGroup p F.range := hP.isPGroup_range F hker
  intro g hg
  let y : F.range := ⟨F ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩
  have hyn : y ^ n = 1 := by
    apply Subtype.ext
    change Multiplicative.ofAdd (n • ev1 f g) = 1
    rw [hnM]
    rfl
  have hy : y = 1 := (hR.powEquiv hpn).injective (hyn.trans (one_pow n).symm)
  exact congrArg (fun a : F.range => Multiplicative.toAdd (a : Multiplicative M)) hy

end Abstract

/-! ### The place `w ∤ 2` -/

section Place

variable {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)}
  {φ σ : Gloc K w} {P : Subgroup (Gloc K w)}

/-- The residue characteristic at `w ∤ 2` is prime to every power of `2`. -/
theorem coprime_ringChar_two_pow (h2 : (2 : 𝓞 K) ∉ w.asIdeal) (n : ℕ) :
    (ringChar 𝓀[w.adicCompletion K]).Coprime (2 ^ n) := by
  let _ := Fintype.ofFinite 𝓀[w.adicCompletion K]
  obtain ⟨_, hp, _⟩ := FiniteField.card 𝓀[w.adicCompletion K] (ringChar 𝓀[w.adicCompletion K])
  exact Nat.Coprime.pow_right n
    ((Nat.coprime_primes hp Nat.prime_two).mpr (ringChar_residueField_ne_two h2))

/-- **(G2) `⟨φ, I_w⟩` is dense** in `G_{K_w}` for the Frobenius lift of an Iwasawa triple. -/
theorem iwasawa_closure_frob_sup_inertia (hT : IsIwasawaTriple K w φ σ P) :
    (Subgroup.zpowers φ ⊔ inertiaSubgroup (w.adicCompletion K)).topologicalClosure = ⊤ :=
  hT.frob.topologicalClosure_zpowers_sup_inertiaSubgroup

/-- **(G2) `I_w ≤ closure ⟨P, σ⟩`** for an Iwasawa triple. -/
theorem iwasawa_inertia_le_closure (hT : IsIwasawaTriple K w φ σ P) :
    inertiaSubgroup (w.adicCompletion K) ≤ (P ⊔ Subgroup.zpowers σ).topologicalClosure := by
  rw [sup_comm, hT.closure_eq]

/-- The tame relation of an Iwasawa triple, with `q` the residue cardinality, and `q` odd. -/
theorem iwasawa_rel_odd (hT : IsIwasawaTriple K w φ σ P) (h2 : (2 : 𝓞 K) ∉ w.asIdeal) :
    φ * σ * φ⁻¹ = σ ^ Nat.card 𝓀[w.adicCompletion K] ∧ Odd (Nat.card 𝓀[w.adicCompletion K]) :=
  ⟨hT.rel, odd_natCard_residueField h2⟩

variable {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (Gloc K w) M] [SMulCommClass (Gloc K w) k M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul (Gloc K w) M] [DiscreteTopology M]

/-- **(G1) Wild inertia kills cocycles**: if `P` acts trivially on a discrete module killed by
`2 ^ n`, every continuous `1`-cocycle vanishes on `P`. This is the hypothesis `hP` of
`frobContraction` / `inertiaContraction`. -/
theorem iwasawa_ev1_eq_zero_on_wild (hT : IsIwasawaTriple K w φ σ P)
    (h2 : (2 : 𝓞 K) ∉ w.asIdeal) (hPM : ∀ g ∈ P, ∀ m : M, g • m = m) (n : ℕ)
    (hnM : ∀ m : M, (2 ^ n) • m = 0) :
    ∀ f : (cx k (Gloc K w) M).X 1, (cx k (Gloc K w) M).d 1 2 rfl f = 0 →
      ∀ g ∈ P, ev1 f g = 0 :=
  ev1_eq_zero_on_proP P hT.proP (coprime_ringChar_two_pow h2 n) hPM hnM

/-- A homomorphism with open kernel to a group of exponent dividing `2 ^ n` maps inertia into
`⟨ψ σ⟩`. -/
theorem iwasawa_map_inertia_mem_zpowers {H : Type} [Group H] (hT : IsIwasawaTriple K w φ σ P)
    (h2 : (2 : 𝓞 K) ∉ w.asIdeal) (ψ : Gloc K w →* H) (hψ : IsOpen (ψ.ker : Set (Gloc K w)))
    (n : ℕ) (hN : ∀ h : H, h ^ (2 ^ n) = 1) :
    ∀ g ∈ inertiaSubgroup (w.adicCompletion K), ψ g ∈ Subgroup.zpowers (ψ σ) :=
  map_mem_zpowers_of_proP ψ hψ hT.proP (coprime_ringChar_two_pow h2 n) hN
    (iwasawa_inertia_le_closure hT)

/-- **(G3) At a moving place**: if `ψ : G → ℤ/2^m` has open kernel and sends some inertia
element to `1`, then `ψ σ` is odd. -/
theorem iwasawa_tame_odd (hT : IsIwasawaTriple K w φ σ P) (h2 : (2 : 𝓞 K) ∉ w.asIdeal)
    {m : ℕ} (hm : 1 ≤ m) (ψ : Gloc K w →* Multiplicative (ZMod (2 ^ m)))
    (hψ : IsOpen (ψ.ker : Set (Gloc K w))) {σ' : Gloc K w}
    (hσ' : σ' ∈ inertiaSubgroup (w.adicCompletion K)) (h1 : ψ σ' = Multiplicative.ofAdd 1) :
    Odd (Multiplicative.toAdd (ψ σ)).val := by
  have hN : ∀ h : Multiplicative (ZMod (2 ^ m)), h ^ (2 ^ m) = 1 := fun h => by
    rw [← ofAdd_toAdd h, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  obtain ⟨j, hj⟩ :=
    Subgroup.mem_zpowers_iff.mp (iwasawa_map_inertia_mem_zpowers hT h2 ψ hψ m hN σ' hσ')
  rw [h1] at hj
  have hj' : j • Multiplicative.toAdd (ψ σ) = 1 := by
    have e := congrArg Multiplicative.toAdd hj
    rwa [toAdd_zpow, toAdd_ofAdd] at e
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have hc := congrArg (ZMod.castHom hdvd (ZMod 2)) hj'
  rw [map_zsmul, map_one, ZMod.castHom_apply, ZMod.cast_eq_val] at hc
  by_contra hodd
  obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hodd
  have h0 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [hr, Nat.cast_add, h0, smul_zero] at hc
  exact zero_ne_one hc

/-- **(G3)**, as oddness in `ZMod (2 ^ m)`. -/
theorem iwasawa_tame_odd' (hT : IsIwasawaTriple K w φ σ P) (h2 : (2 : 𝓞 K) ∉ w.asIdeal)
    {m : ℕ} (hm : 1 ≤ m) (ψ : Gloc K w →* Multiplicative (ZMod (2 ^ m)))
    (hψ : IsOpen (ψ.ker : Set (Gloc K w))) {σ' : Gloc K w}
    (hσ' : σ' ∈ inertiaSubgroup (w.adicCompletion K)) (h1 : ψ σ' = Multiplicative.ofAdd 1) :
    Odd (Multiplicative.toAdd (ψ σ)) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  have h := (iwasawa_tame_odd hT h2 hm ψ hψ hσ' h1).natCast (R := ZMod (2 ^ m))
  rwa [ZMod.natCast_zmod_val] at h

/-- **(G3) Sign characters**: a character `χ : G → ℤˣ` with open kernel that is `-1` at some
inertia element is `-1` at `σ`. -/
theorem iwasawa_sign_tame (hT : IsIwasawaTriple K w φ σ P) (h2 : (2 : 𝓞 K) ∉ w.asIdeal)
    (χ : Gloc K w →* ℤˣ) (hχ : IsOpen (χ.ker : Set (Gloc K w))) {σ₀ : Gloc K w}
    (hσ₀ : σ₀ ∈ inertiaSubgroup (w.adicCompletion K)) (h1 : χ σ₀ = -1) : χ σ = -1 := by
  have hmem := iwasawa_map_inertia_mem_zpowers hT h2 χ hχ 1
    (fun u => by simp) σ₀ hσ₀
  rcases Int.units_eq_one_or (χ σ) with h | h
  · rw [h, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot, h1] at hmem
    exact absurd hmem (by decide)
  · exact h

end Place

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP
