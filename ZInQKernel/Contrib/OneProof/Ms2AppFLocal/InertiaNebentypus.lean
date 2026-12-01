import ZInQKernel.Contrib.OneProof.MsAppFLocal.Source
import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeBLine

/-!
# The nebentypus of a tested source on inertia

Manuscript `diophantine_zq.tex`, tex 9754–9757 and 9810–9811: for a source of a tested row
whose level the tested prime `q` divides, the `q`-part of the nebentypus is the primitive
quadratic character. Read through the mod-`N` cyclotomic character on an inertia element above
`q` that moves `√q*`, the nebentypus takes the value `−1` (`quadOnInertia_of_tested`).

Proof: with `L = q · M'` the moving level (`q ∤ M'`), an inertia element `σ` above `q` acts
trivially on `μ_{M'}` (`cycChar_eq_one_of_mem_inertia`), so the exponent `n` of `σ` on `μ_L`
is a unit modulo `L` with `n ≡ 1 (mod M')`. Its reduction modulo the level `N ∣ L` is the
cyclotomic character mod `N` (`cycChar_cast_of_dvd`), and its residue modulo `q` is the
exponent on a primitive `q`-th root, whose quadratic character is the sign of `σ` on `√q*`
(Gauss sums, tex 9810–9811). The value of the nebentypus at such an `n` is the quadratic
residue symbol of `n` modulo `q`.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Ms2AppFLocal
open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff Matrix
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC.AppFRealization ZInQ.Manuscript.RC.MsAppFLocal
open ZInQ.Manuscript.RC.PrintsArith

/-! ### The cyclotomic character: reduction and inertia -/

/-- For `d ∣ m`, an absolute Galois element acts on the `d`-th roots of unity through the
exponent of its mod-`m` cyclotomic character. -/
theorem cycChar_spec_of_dvd {m : ℕ} [NeZero m] {d : ℕ} (hd : d ∣ m) (σ : GalQ) (ζ : Qbar)
    (hζ : ζ ^ d = 1) : σ ζ = ζ ^ ((cycChar m σ : (ZMod m)ˣ) : ZMod m).val := by
  apply cycChar_spec m σ ζ
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul, hζ, one_pow]

/-- **Compatibility of the cyclotomic characters with reduction**: for `d ∣ m`, the mod-`m`
cyclotomic character reduces to the mod-`d` one. -/
theorem cycChar_cast_of_dvd {m d : ℕ} [NeZero m] [NeZero d] (hd : d ∣ m) (σ : GalQ) :
    ((((cycChar m σ : (ZMod m)ˣ) : ZMod m)).cast : ZMod d) =
      ((cycChar d σ : (ZMod d)ˣ) : ZMod d) := by
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar d
  set c := ((cycChar m σ : (ZMod m)ˣ) : ZMod m) with hc
  set c' := ((cycChar d σ : (ZMod d)ˣ) : ZMod d) with hc'
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have h1 := cycChar_spec_of_dvd hd σ η hη.pow_eq_one
  have h2 := cycChar_spec d σ η hη.pow_eq_one
  have h3 : η ^ (c.val % d) = η ^ c'.val := by
    rw [← pow_eq_pow_mod _ hη.pow_eq_one, ← h1, h2]
  have h4 : c.val % d = c'.val := hη.pow_inj (Nat.mod_lt _ hd0) (ZMod.val_lt c') h3
  rw [ZMod.cast_eq_val, ← ZMod.natCast_zmod_val c', ← h4, ZMod.natCast_mod]

/-- **Inertia above `q` acts trivially on the roots of unity of order prime to `q`**: for `σ` in
the inertia group of `Q ∣ q` and an arithmetic Frobenius `φ` at `Q`, `σφ` is again an arithmetic
Frobenius at `Q`, so both act on `μ_m` by `q` when `q ∤ m`. -/
theorem cycChar_eq_one_of_mem_inertia {m q : ℕ} [NeZero m] (hq : q.Prime) (hqm : q.Coprime m)
    {Q : Ideal Zbar} (hQ : Q.IsMaximal) (hqQ : ((q : ℤ) : Zbar) ∈ Q) {σ : GalQ}
    (hσ : σ ∈ Q.inertia GalQ) : cycChar m σ = 1 := by
  obtain ⟨φ, hφ⟩ := exists_isArithFrobAt hQ hq hqQ
  have hσφ : IsArithFrobAt ℤ (σ * φ) Q := by
    intro x
    have h1 := (Ideal.mem_inertia.mp hσ) (φ • x)
    have h2 : φ • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q := hφ x
    have h := Q.add_mem h1 h2
    have e : σ • φ • x - φ • x + (φ • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ)) =
        (σ * φ) • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) := by
      rw [mul_smul]; abel
    rw [e] at h
    exact h
  have h1 := cycChar_of_isFrobAt m hq hqm ⟨Q, hQ, hqQ, hσφ⟩
  have h2 := cycChar_of_isFrobAt m hq hqm ⟨Q, hQ, hqQ, hφ⟩
  have e : cycChar m σ * cycChar m φ = cycChar m φ := by
    rw [← map_mul]
    exact Units.ext (by rw [h1, h2])
  exact mul_eq_right.mp e

section Row
variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSource W C τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel P b)
  (evenBlockSeries P hS i b)}
variable [NeZero (movingLevel P U)]

/-- **The nebentypus of a tested source is the quadratic character on inertia** (tex 9754–9757,
9810–9811). -/
theorem quadOnInertia_of_tested (hU : ∀ q ∈ U, (evenTypes W.S hS.1).Good q)
    (hB : IsMovingCharacter P U (A none).χ)
    (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter P i j.val (A (some j)).χ)
    {q : ℕ} (hq : q ∈ U) [Fact q.Prime] (s : RowSources A) (hs : q ∣ s.val.level) :
    letI : NeZero s.val.level := ⟨s.val.level_ne⟩
    EvenDensity.BridgeB.QuadOnInertia s.val.newform q := by
  have : NeZero s.val.level := ⟨s.val.level_ne⟩
  intro Q hQ hqQ σ hσ hbit
  have hp : q.Prime := Fact.out
  obtain ⟨hsplit, hcop⟩ := moving_split hU hq (P := P) (hS := hS)
  set L := movingLevel P U with hL
  set M' := movingLevel P (U.erase q) with hM'
  have : NeZero M' := ⟨fun h => NeZero.ne L (by rw [hsplit, h, mul_zero])⟩
  have : NeZero q := ⟨hp.ne_zero⟩
  set n := ((cycChar L σ : (ZMod L)ˣ) : ZMod L).val with hn_def
  have hn : n.Coprime L := ZMod.val_coe_unit_coprime _
  have hM'L : M' ∣ L := hsplit ▸ dvd_mul_left _ _
  have hqL : q ∣ L := hsplit ▸ dvd_mul_right _ _
  have hNL : s.val.level ∣ L := cuspSource_dvd _ s
  have hcast : ∀ (d : ℕ) [NeZero d], d ∣ L →
      (n : ZMod d) = ((cycChar d σ : (ZMod d)ˣ) : ZMod d) := by
    intro d _ hd
    rw [← cycChar_cast_of_dvd hd σ, ZMod.cast_eq_val]
  have hnM : n ≡ 1 [MOD M'] := by
    rw [← ZMod.natCast_eq_natCast_iff, hcast M' hM'L,
      cycChar_eq_one_of_mem_inertia hp hcop hQ hqQ hσ, Units.val_one, Nat.cast_one]
  have hcyc : cycChar s.val.level σ = ZMod.unitOfCoprime n (hn.of_dvd_right hNL) :=
    Units.ext (by rw [ZMod.coe_unitOfCoprime, hcast _ hNL])
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar q
  have hnq : n.Coprime q := hn.of_dvd_right hqL
  have hz : σ ζ = ζ ^ ((ZMod.unitOfCoprime n hnq : (ZMod q)ˣ) : ZMod q).val := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, ← pow_eq_pow_mod _ hζ.pow_eq_one]
    exact cycChar_spec_of_dvd hqL σ ζ hζ.pow_eq_one
  have hquad := quadraticChar_of_cyclotomic_action (hU q hq).ne_two σ hζ _ hz
  have hne : bitChar q σ ≠ 1 := by rw [hbit]; decide
  rw [ZMod.coe_unitOfCoprime, ite_eq_right hne] at hquad
  have hval := source_char_quadratic hU hB hJ hq s hs hn hnM
  rw [hquad] at hval
  rw [hcyc]
  exact hval.trans (by simp)
end Row
end ZInQ.Manuscript.RC.Ms2AppFLocal
