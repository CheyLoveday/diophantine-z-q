import ZInQKernel.Contrib.OneProof.Ms2Constituents.Decompose
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.CrossChar

/-!
# The global family of weight-two eigen-constituents and its independence

Lane N4-EVEN. The constituents of all the forms `θ B_U`, `θ Θ_J` (all levels, all characters)
form ONE family, indexed by level-free data without repetition:

* `CuspDatum`: a newform `f` of level `M` (with its own character) and a degeneracy `d ≥ 1`,
  sequence `n ↦ a_{n/d}(f)`;
* `EisDatum`: primitive characters `ψ` mod `u`, `φ` mod `v`, not both trivial, of even product,
  and `t ≥ 1`, sequence `n ↦ σ^{ψ,φ}(n/t)`;
* `TrivDatum`: `t > 1`, sequence `σ(n) − t σ(n/t)`.

PROVED (from `AtkinLehnerLiBasis`, `EisensteinBasisWt2` and the transformation laws only):

* `GDatum.loc`: at every level `L` divisible by the datum's level and the induced character,
  the datum is an index of the Atkin–Lehner–Li or Eisenstein basis, with the same sequence;
  `GDatum.forget` recovers the datum;
* `linearIndependent_global`: the positive parts of all the sequences are linearly independent
  over `ℂ` (common level = product of the levels; `crossChar` separates the characters; the
  leaves give independence at one level and character).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.Global

open ZInQ.Contrib.G9.PkgI4 HeckeRing.GL2 UpperHalfPlane CongruenceSubgroup ModularForm
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA (degen)
open ZInQ.Manuscript.RC.Ms2Constituents

/-! ## The data -/

/-- A newform of level `M` with a degeneracy `d ≥ 1`. -/
structure CuspDatum where
  M : ℕ
  [neM : NeZero M]
  f : Newform M 2
  d : ℕ
  hd : 0 < d

attribute [instance] CuspDatum.neM

/-- A pair of primitive characters (not both trivial, of even product) with a degeneracy. -/
structure EisDatum where
  u : ℕ
  v : ℕ
  t : ℕ
  ψ : DirichletCharacter ℂ u
  φ : DirichletCharacter ℂ v
  primψ : ψ.IsPrimitive
  primφ : φ.IsPrimitive
  hu : u ≠ 0
  hv : v ≠ 0
  ht : 0 < t
  parity : ψ (-1) * φ (-1) = 1
  nontrivial : ¬ (u = 1 ∧ v = 1)

/-- The parameter `t > 1` of `E_2 − t E_2(t ·)`. -/
structure TrivDatum where
  t : ℕ
  ht : 1 < t

/-- The global constituent data. -/
abbrev GDatum := CuspDatum ⊕ (EisDatum ⊕ TrivDatum)

namespace GDatum

/-- The coefficient sequence of a datum. -/
def seq : GDatum → ℕ → ℂ
  | .inl k => degen (coeff (k.f.toCuspForm : CF k.M 2)) k.d
  | .inr (.inl e) => degen (sigmaPsiPhi e.ψ e.φ) e.t
  | .inr (.inr t) => trivialEisSeq t.t

/-- The level of a datum. -/
def level : GDatum → ℕ
  | .inl k => k.M * k.d
  | .inr (.inl e) => e.t * e.u * e.v
  | .inr (.inr t) => t.t

theorem level_ne_zero : ∀ k : GDatum, k.level ≠ 0
  | .inl k => mul_ne_zero (NeZero.ne _) k.hd.ne'
  | .inr (.inl e) => mul_ne_zero (mul_ne_zero e.ht.ne' e.hu) e.hv
  | .inr (.inr t) => (lt_trans zero_lt_one t.ht).ne'

theorem dvd_of_level_dvd_cusp {k : CuspDatum} {L : ℕ} (h : GDatum.level (.inl k) ∣ L) :
    k.M ∣ L := dvd_trans (dvd_mul_right _ _) h

theorem dvd_of_level_dvd_u {e : EisDatum} {L : ℕ} (h : GDatum.level (.inr (.inl e)) ∣ L) :
    e.u ∣ L := dvd_trans (Dvd.intro_left _ rfl) (dvd_trans (dvd_mul_right _ _) h)

theorem dvd_of_level_dvd_v {e : EisDatum} {L : ℕ} (h : GDatum.level (.inr (.inl e)) ∣ L) :
    e.v ∣ L := dvd_trans (Dvd.intro_left _ rfl) h

/-- The character of a datum at a level `L` divisible by its level. -/
def charAt : (k : GDatum) → (L : ℕ) → k.level ∣ L → DirichletCharacter ℂ L
  | .inl k, _, h => DirichletCharacter.changeLevel (dvd_of_level_dvd_cusp h) (MulChar.ofUnitHom k.f.χ)
  | .inr (.inl e), _, h => DirichletCharacter.changeLevel (dvd_of_level_dvd_u h) e.ψ *
      DirichletCharacter.changeLevel (dvd_of_level_dvd_v h) e.φ
  | .inr (.inr _), _, _ => 1

/-- The datum as an index of the basis at level `L` and character `χ` (given the character). -/
def loc : (k : GDatum) → (L : ℕ) → [NeZero L] → (h : k.level ∣ L) → (χ : DirichletCharacter ℂ L) →
    k.charAt L h = χ → ALLIndex L χ ⊕ EisKey L χ
  | .inl k, L, _, h, χ, hχ => .inl
      { M := k.M
        hM := dvd_of_level_dvd_cusp h
        f := k.f
        induces := fun u => by
          rw [← hχ]
          change _ = DirichletCharacter.changeLevel _ (MulChar.ofUnitHom k.f.χ) (u : ZMod L)
          rw [← MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_toUnitHom,
            MonoidHom.comp_apply, MulChar.coe_toUnitHom, MulChar.ofUnitHom_coe]
        d := k.d
        hd := Nat.dvd_div_of_mul_dvd (by simpa [level, mul_comm] using h) }
  | .inr (.inl e), L, _, h, χ, hχ => .inr (.inl
      { u := e.u, v := e.v, t := e.t, ψ := e.ψ, φ := e.φ, primψ := e.primψ, primφ := e.primφ
        hu := dvd_of_level_dvd_u h, hv := dvd_of_level_dvd_v h, ht := e.ht, hdiv := h
        parity := e.parity, char := hχ, nontrivial := e.nontrivial })
  | .inr (.inr t), L, _, h, χ, hχ => .inr (.inr ⟨t.t, t.ht, h, hχ.symm⟩)

/-- The datum of a basis index. -/
def forget {L : ℕ} [NeZero L] {χ : DirichletCharacter ℂ L} : ALLIndex L χ ⊕ EisKey L χ → GDatum
  | .inl i => .inl
      { M := i.M, f := i.f, d := i.d
        hd := Nat.pos_of_dvd_of_pos i.hd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero
          (NeZero.ne L)) i.hM) (Nat.pos_of_ne_zero (NeZero.ne _))) }
  | .inr (.inl i) => .inr (.inl
      { u := i.u, v := i.v, t := i.t, ψ := i.ψ, φ := i.φ, primψ := i.primψ, primφ := i.primφ
        hu := fun h => NeZero.ne L (Nat.eq_zero_of_zero_dvd (h ▸ i.hu))
        hv := fun h => NeZero.ne L (Nat.eq_zero_of_zero_dvd (h ▸ i.hv))
        ht := i.ht, parity := i.parity, nontrivial := i.nontrivial })
  | .inr (.inr t) => .inr (.inr ⟨t.1, t.2.1⟩)

theorem forget_loc (k : GDatum) (L : ℕ) [NeZero L] (h : k.level ∣ L) (χ : DirichletCharacter ℂ L)
    (hχ : k.charAt L h = χ) : forget (k.loc L h χ hχ) = k := by
  rcases k with k | e | t <;> rfl

/-- The basis family at level `L`, character `χ`. -/
abbrev basisFam {L : ℕ} [NeZero L] (χ : DirichletCharacter ℂ L) :
    ALLIndex L χ ⊕ EisKey L χ → ({n : ℕ // n ≠ 0} → ℂ) :=
  Sum.elim (fun i : ALLIndex L χ => pos i.seq) (eisFamily (N := L) (χ := χ))

theorem basisFam_loc (k : GDatum) (L : ℕ) [NeZero L] (h : k.level ∣ L)
    (χ : DirichletCharacter ℂ L) (hχ : k.charAt L h = χ) :
    basisFam χ (k.loc L h χ hχ) = pos k.seq := by
  rcases k with k | e | t <;> rfl

theorem basisFam_eq_forget {L : ℕ} [NeZero L] {χ : DirichletCharacter ℂ L}
    (x : ALLIndex L χ ⊕ EisKey L χ) : basisFam χ x = pos (forget x).seq := by
  rcases x with i | i | t <;> rfl

end GDatum

open GDatum

/-! ## Realizations by forms -/

/-- **Each basis element is realized by a function with a `q`-expansion transforming with its
character** (PROVED from the first clauses of the leaves). -/
theorem exists_realization (h : ModularGaloisLeaves) {L : ℕ} [NeZero L]
    (χ : DirichletCharacter ℂ L) (x : ALLIndex L χ ⊕ EisKey L χ) :
    ∃ (F : ℍ → ℂ) (a : ℕ → ℂ),
      (∀ γ ∈ Gamma0 L, ∀ z, F (γ • z) = χ ((γ 1 1 : ℤ) : ZMod L) * cd γ z ^ 2 * F z) ∧
      (∀ z, HasSum (fun m => a m * qz z ^ m) (F z)) ∧
      ∀ n : {n : ℕ // n ≠ 0}, a n = basisFam χ x n := by
  rcases x with i | k
  · obtain ⟨g, hg, hcoeff⟩ := (h.newformBasis L χ).1 i
    refine ⟨g, coeff g, hasCharWt2_cusp χ hg, fun z => ?_, fun n => ?_⟩
    · exact ModularForm.hasSum_qExpansion (f := g) one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map L) z
    · change coeff g n = pos i.seq n
      rw [hcoeff]; rfl
  · obtain ⟨F, hF, hcoeff⟩ := (h.eisensteinBasis L χ).1 k
    refine ⟨F, fourierCoeff F, hF, fun z => ?_, fun n => ?_⟩
    · exact ModularForm.hasSum_qExpansion (f := F) one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map L) z
    · change pos (fourierCoeff F) n = eisFamily k n
      rw [hcoeff]

/-! ## Independence -/

theorem indep_of_fibres {D : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V] (v : D → V)
    (h : ∀ s : Finset D, ∃ (Y : Type) (_ : DecidableEq Y) (key : D → Y),
      (∀ g : D → ℂ, (∑ i ∈ s, g i • v i = 0) → ∀ y, ∑ i ∈ s with key i = y, g i • v i = 0) ∧
      ∀ y, LinearIndependent ℂ (fun i : (s.filter (key · = y)) => v i)) :
    LinearIndependent ℂ v := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨Y, _, key, hfib, hind⟩ := h s
  have h1 := hfib g hg (key i)
  have hl := hind (key i)
  rw [Fintype.linearIndependent_iff] at hl
  have h' : ∑ j : (s.filter (key · = key i)), g j • v j = 0 := by
    rw [Finset.sum_coe_sort (s.filter (key · = key i)) (fun j => g j • v j)]; exact h1
  exact hl (fun j => g j) h' ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩

/-- **The global family is linearly independent at the positive indices** (PROVED from the
leaves `AtkinLehnerLiBasis` and `EisensteinBasisWt2` and the transformation laws). -/
theorem linearIndependent_global (h : ModularGaloisLeaves) :
    LinearIndependent ℂ (fun k : GDatum => pos k.seq) := by
  refine indep_of_fibres _ fun s => ?_
  set L := ∏ k ∈ s, k.level with hL
  have hL0 : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => level_ne_zero k
  have : NeZero L := ⟨hL0⟩
  have hdvd : ∀ k ∈ s, k.level ∣ L := fun k hk => Finset.dvd_prod_of_mem _ hk
  have : ∀ k : GDatum, Decidable (k.level ∣ L) := fun _ => Classical.dec _
  let key : GDatum → DirichletCharacter ℂ L := fun k =>
    if hk : k.level ∣ L then k.charAt L hk else 1
  have hkey : ∀ k (hk : k.level ∣ L), key k = k.charAt L hk := fun k hk => by
    simp only [key, hk, ↓reduceDIte]
  refine ⟨DirichletCharacter ℂ L, inferInstance, key, fun g hg ψ => ?_, fun ψ => ?_⟩
  · -- the relation splits along the characters
    have hreal : ∀ k ∈ s, ∃ (F : ℍ → ℂ) (a : ℕ → ℂ),
        (∀ γ ∈ Gamma0 L, ∀ z, F (γ • z) = key k ((γ 1 1 : ℤ) : ZMod L) * cd γ z ^ 2 * F z) ∧
        (∀ z, HasSum (fun m => a m * qz z ^ m) (F z)) ∧
        ∀ n : {n : ℕ // n ≠ 0}, a n = pos k.seq n := by
      intro k hk
      obtain ⟨F, a, h1, h2, h3⟩ := exists_realization h (key k)
        (k.loc L (hdvd k hk) (key k) (hkey k (hdvd k hk)).symm)
      exact ⟨F, a, h1, h2, fun n => by rw [h3, basisFam_loc]⟩
    choose! F a hF ha hpos using hreal
    have hcs := crossChar s key (fun k z => g k * F k z) (fun k m => g k * a k m)
      (fun k hk γ hγ z => by rw [hF k hk γ hγ z]; ring)
      (fun k hk z => by simpa [mul_assoc] using (ha k hk z).mul_left (g k))
      (fun m hm => by
        have := congrFun hg ⟨m, hm⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        rw [← this]
        exact Finset.sum_congr rfl fun k hk => by rw [hpos k hk ⟨m, hm⟩])
      ψ
    have hcoef : ∀ m, ∑ k ∈ s with key k = ψ, g k * a k m = 0 := by
      refine coeff_eq_zero_of_hasSum_zero L (fun z => ?_)
      have := hasSum_sum (s := s.filter (key · = ψ)) fun k hk =>
        (ha k (Finset.mem_filter.mp hk).1 z).mul_left (g k)
      rw [hcs z] at this
      simpa [Finset.sum_mul, mul_assoc] using this
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hcoef n]
    exact Finset.sum_congr rfl fun k hk => by rw [hpos k (Finset.mem_filter.mp hk).1 n]
  · -- within one character the family is a part of the basis
    let ι : (s.filter (key · = ψ)) → ALLIndex L ψ ⊕ EisKey L ψ := fun k =>
      k.1.loc L (hdvd k.1 (Finset.mem_filter.mp k.2).1) ψ
        ((hkey k.1 _).symm.trans (Finset.mem_filter.mp k.2).2)
    have hinj : Function.Injective ι := by
      intro x y hxy
      apply Subtype.ext
      have := congrArg GDatum.forget hxy
      simpa [ι, forget_loc] using this
    have hli := (h.linearIndependent_constituents ψ).comp ι hinj
    convert hli using 1
    funext k
    simp only [Function.comp_apply, ι]
    exact (basisFam_loc k.1 L _ ψ _).symm

end ZInQ.Manuscript.RC.Ms2Constituents.Global
