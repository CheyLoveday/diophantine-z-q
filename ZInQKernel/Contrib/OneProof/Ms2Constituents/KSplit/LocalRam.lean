import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.LocalArith

/-!
# Lane N4-KSPLIT: the local structure of the constituents at the fresh prime

Manuscript `diophantine_zq.tex`, App F (tex 9754–9873) for `U = {p}`. All results PROVED:

* `forget_level_dvd`, `old_of_decOne`: the constituents of `θ Θ₁` (level `4N₁` prime to `p`) have
  conductor and degeneracy prime to `p` (tex 9757–9760);
* `chiB_quad`: the character `ψ₀ κ` of `θ B` and `θ Θ_{p}` is the quadratic character `(·/p)` on
  the units congruent to one away from `p`;
* `ram_of_ctx` (following lane N4-EVEN): every constituent of `θ B` or `θ Θ_{p}` has `p ∣ cond`,
  `p ∤ deg`, and its representation has the ramified eigenline at `p` with eigenvalue `λ_p` (the
  joint Carayol leaf for newforms; the character pair, in the standard or the swapped basis, for
  `E_2^{ψ,φ,t}`; `E_2 − t E_2(t ·)` does not occur since `ψ₀ κ` is nontrivial).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open Finset AppE EvenReading AddressGenuine Wiring PrintsAnalytic PrintsArith O12Local
open O12Eisenstein ZInQ.Manuscript.RC.Even _root_.ZInQ.Manuscript.RC.KSplit KSplitSeed
open KsplitHpacket
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open Matrix

/-! ## Levels -/

theorem forget_level_dvd {L : ℕ} [NeZero L] {χ : DirichletCharacter ℂ L}
    (x : ALLIndex L χ ⊕ EisKey L χ) : GDatum.level (GDatum.forget x) ∣ L := by
  rcases x with i | i | t
  · change i.M * i.d ∣ L
    have h1 : i.M * i.d ∣ i.M * (L / i.M) := Nat.mul_dvd_mul_left _ i.hd
    rwa [Nat.mul_div_cancel' i.hM] at h1
  · exact i.hdiv
  · exact t.2.2.1

theorem cond_dvd_level : ∀ k : GDatum, GDatum.cond k ∣ GDatum.level k
  | .inl k => dvd_mul_right _ _
  | .inr (.inl e) => by
    change e.u * e.v ∣ e.t * e.u * e.v
    rw [mul_assoc]; exact dvd_mul_left _ _
  | .inr (.inr _) => one_dvd _

theorem deg_dvd_level : ∀ k : GDatum, GDatum.deg k ∣ GDatum.level k
  | .inl k => dvd_mul_left _ _
  | .inr (.inl e) => by
    change e.t ∣ e.t * e.u * e.v
    rw [mul_assoc]; exact dvd_mul_right _ _
  | .inr (.inr _) => dvd_rfl

/-- The constituents of a form of level prime to `p` are old at `p` (PROVED). -/
theorem old_of_level {L : ℕ} [NeZero L] {χ : DirichletCharacter ℂ L}
    (x : ALLIndex L χ ⊕ EisKey L χ) {p : ℕ} (hpL : ¬ p ∣ L) :
    ¬ p ∣ GDatum.cond (GDatum.forget x) ∧ ¬ p ∣ GDatum.deg (GDatum.forget x) :=
  ⟨fun hd => hpL (dvd_trans hd (dvd_trans (cond_dvd_level _) (forget_level_dvd x))),
    fun hd => hpL (dvd_trans hd (dvd_trans (deg_dvd_level _) (forget_level_dvd x)))⟩

/-! ## The ramified constituents -/

section Ram

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSource C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ}
variable (Hd : HalfIntegralBlocks G D.m₂ p)

include Hd in
theorem p_ne_two (hp : p.Prime) : p ≠ 2 := by
  rintro rfl
  exact Hd.p_sq (by rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; exact dvd_mul_right 4 _)

theorem dvd_div_p {a : ℕ} (hp : p.Prime) (ha : a ∣ 4 * Hd.N) (hpa : ¬ p ∣ a) :
    a ∣ 4 * Hd.N / p := by
  refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa)) ?_
  rw [Nat.mul_div_cancel' Hd.p_dvd]; exact ha

/-- **The character of `θ B` and `θ Θ_{p}` is quadratic at `p`** (PROVED). -/
theorem chiB_quad (hp : p.Prime) (u : (ZMod (4 * Hd.N))ˣ)
    (hu : ((u : ZMod (4 * Hd.N)).cast : ZMod (4 * Hd.N / p)) = 1) :
    chiB D G Hd u = (jacobiSym ((u : ZMod (4 * Hd.N)).val : ℤ) p : ℂ) := by
  have hd := dvd_div_p D G Hd hp Hd.hN₁ Hd.p_N₁
  have h1 : ((u : ZMod (4 * Hd.N)).cast : ZMod (4 * Hd.N₁)) = 1 := by
    rw [← cast_cast_of_dvd hd (Nat.div_dvd_of_dvd Hd.p_dvd), hu]
    exact map_one (ZMod.castHom hd (ZMod (4 * Hd.N₁)))
  rw [chiB, MulChar.coeToFun_mul, Pi.mul_apply, Hd.κ_quad u hu, HalfIntegralBlocks.ψ₁,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, h1, map_one, one_mul]

theorem dG_apply {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (g : GalQ) :
    ((dirichletGalois (χ.ringHomComp ofC) g : CoefCˣ) : CoefC) =
      ofC (χ (cycChar m g : ZMod m)) := by
  rw [dirichletGalois_apply, MulChar.ringHomComp_apply]

/-- **The ramified constituents at a prime `p ∥ N` of a form with quadratic character at `p`**
(PROVED; following lane N4-EVEN). -/
theorem ram_of_ctx_gen (hp : p.Prime) (hp2 : p ≠ 2) {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (x : ALLIndex N ψ ⊕ EisKey N ψ) (hpN : p ∣ N) (hpN2 : ¬ p ^ 2 ∣ N)
    (hquad : ∀ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 →
      ψ u = (jacobiSym ((u : ZMod N).val : ℤ) p : ℂ)) :
    (p ∣ GDatum.cond (GDatum.forget x) ∧ ¬ p ∣ GDatum.deg (GDatum.forget x)) ∧
      ZInQ.Manuscript.RC.EvenDensity.BridgeB.LineLocal
        (constituentOf h hI D.T₂ (GDatum.forget x)).ρ p
        (ofC (lamQ p (GDatum.forget x))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨w0, hw0c, hw0j⟩ := exists_unit_jacobi_neg (N := N) hp hp2 hpN hpN2
  have hψw0 : ψ (w0 : ZMod N) = -1 := by rw [hquad w0 hw0c, hw0j]; simp
  have hcast1 : ∀ {a : ℕ}, a ∣ N / p → (((w0 : ZMod N)).cast : ZMod a) = 1 := by
    intro a ha
    rw [← cast_cast_of_dvd ha (Nat.div_dvd_of_dvd hpN), hw0c]
    exact map_one (ZMod.castHom ha (ZMod a))
  have hdvdNp : ∀ {a : ℕ}, a ∣ N → ¬ p ∣ a → a ∣ N / p := by
    intro a ha hpa
    refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa)) ?_
    rw [Nat.mul_div_cancel' hpN]; exact ha
  have hψ : ∀ Q : Ideal Zbar, Q.IsMaximal → ((p : ℤ) : Zbar) ∈ Q → ∀ τ ∈ Q.inertia GalQ,
      bitChar p τ = Multiplicative.ofAdd 1 → ψ (cycChar N τ : ZMod N) = -1 := by
    intro Q hQ hpQ τ hτ hfl
    rw [char_cycChar_inertia ψ hp hpN hpN2 hquad hQ hpQ hτ,
      (bitChar_iff_jacobi hp hp2 hQ hpQ hτ).mp hfl]
    simp
  have hlvl := forget_level_dvd x
  have hspec := constituentOf_local h hI D.T₂ (GDatum.forget x)
  rcases x with i | i | t
  · -- cuspidal
    have : NeZero (i.M) := i.neM
    have hQuad : ZInQ.Manuscript.RC.EvenDensity.BridgeB.QuadOnInertia i.f p := by
      intro Q hQ hpQ τ hτ hfl
      rw [← unitsMap_cycChar i.hM τ, i.induces (cycChar N τ)]
      exact hψ Q hQ hpQ τ hτ hfl
    have hpM : p ∣ i.M := by
      by_contra hpM
      have h1 := i.induces w0
      have hone : ZMod.unitsMap i.hM w0 = 1 := by
        apply Units.ext
        rw [ZMod.unitsMap_def]
        exact hcast1 (hdvdNp i.hM hpM)
      rw [hone, map_one, Units.val_one, hψw0] at h1
      norm_num at h1
    have hpM2 : ¬ p ^ 2 ∣ i.M := fun h2 => hpN2 (dvd_trans h2 i.hM)
    have hlvl' : i.M * i.d ∣ N := hlvl
    have hpd : ¬ p ∣ i.d := by
      intro hd
      have h2 : p ^ 2 ∣ i.M * i.d := by rw [pow_two]; exact Nat.mul_dvd_mul hpM hd
      exact hpN2 (dvd_trans h2 hlvl')
    refine ⟨⟨hpM, hpd⟩, ?_⟩
    have : NeZero (i.M / p) :=
      ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hpM) hp.pos).ne'⟩
    have hram : ∃ u : (ZMod i.M)ˣ, ((u : ZMod i.M).cast : ZMod (i.M / p)) = 1 ∧ i.f.χ u ≠ 1 := by
      refine ⟨ZMod.unitsMap i.hM w0, ?_, fun h1 => ?_⟩
      · have hd : i.M / p ∣ N / p := Nat.div_dvd_div hpM i.hM
        rw [ZMod.unitsMap_def]
        change ((ZMod.castHom i.hM (ZMod i.M) (w0 : ZMod N)).cast : ZMod (i.M / p)) = 1
        rw [ZMod.castHom_apply, cast_cast_of_dvd (Nat.div_dvd_of_dvd hpM) i.hM]
        exact hcast1 hd
      · have h2 := i.induces w0
        rw [h1, Units.val_one, hψw0] at h2
        norm_num at h2
    exact hspec.2 p hp hp2 hpM hpM2 hram hQuad
  · -- Eisenstein
    have hu0 : i.u ≠ 0 := fun h0 => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h0 ▸ i.hu))
    have hv0 : i.v ≠ 0 := fun h0 => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h0 ▸ i.hv))
    have : NeZero i.u := ⟨hu0⟩
    have : NeZero i.v := ⟨hv0⟩
    have hval : ∀ τ : GalQ, ψ (cycChar N τ : ZMod N) =
        i.ψ (cycChar i.u τ : ZMod i.u) * i.φ (cycChar i.v τ : ZMod i.v) := by
      intro τ
      have hχ := congrArg (fun φ : DirichletCharacter ℂ N => φ (cycChar N τ : ZMod N)) i.char
      simp only [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd] at hχ
      rw [← hχ, cycChar_cast i.hu, cycChar_cast i.hv]
    have huv : p ∣ i.u * i.v := by
      by_contra huv
      have hu' : ¬ p ∣ i.u := fun hd => huv (dvd_mul_of_dvd_left hd _)
      have hv' : ¬ p ∣ i.v := fun hd => huv (dvd_mul_of_dvd_right hd _)
      have hχ := congrArg (fun φ : DirichletCharacter ℂ N => φ (w0 : ZMod N)) i.char
      simp only [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd] at hχ
      rw [hcast1 (hdvdNp i.hu hu'), hcast1 (hdvdNp i.hv hv'), hψw0] at hχ
      simp at hχ
      norm_num at hχ
    have hpt : ¬ p ∣ i.t := by
      intro hd
      have h2 : p ^ 2 ∣ i.t * i.u * i.v := by
        rw [pow_two, mul_assoc]; exact Nat.mul_dvd_mul hd huv
      exact hpN2 (dvd_trans h2 i.hdiv)
    refine ⟨⟨huv, hpt⟩, ?_⟩
    have hρ := hspec.2
    intro Q hQ hpQ τ hτ hfl φF hφF
    have hFrob : IsFrobAt φF p := ⟨Q, hQ, hpQ, hφF⟩
    have htau : i.ψ (cycChar i.u τ : ZMod i.u) * i.φ (cycChar i.v τ : ZMod i.v) = -1 := by
      rw [← hval]; exact hψ Q hQ hpQ τ hτ hfl
    have heps : (weightTwist (jZ hI) τ : CoefC) = 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [weightTwist_eq_cycAdic, cycAdic_of_mem_inertia hQ hp hp2 hpQ hτ, Units.val_one,
        map_one]
    have hwF : (weightTwist (jZ hI) φF : CoefC) = p := weightTwist_frobAt hI hp hp2 hFrob
    rw [hρ]
    have huvd : i.u * i.v ∣ N := dvd_trans ⟨i.t, by ring⟩ i.hdiv
    rcases (Nat.Prime.dvd_mul hp).mp huv with hpu | hpv
    · -- the first character is ramified: the swapped basis
      have hpv : ¬ p ∣ i.v := by
        intro hd
        have h2 : p ^ 2 ∣ i.u * i.v := by rw [pow_two]; exact Nat.mul_dvd_mul hpu hd
        exact hpN2 (dvd_trans h2 huvd)
      have hcv : p.Coprime i.v := (Nat.Prime.coprime_iff_not_dvd hp).2 hpv
      have hφ1 : i.φ (cycChar i.v τ : ZMod i.v) = 1 := by
        rw [cycChar_of_mem_inertia i.v hQ hp hcv hpQ hτ]; simp
      have hψm : i.ψ (cycChar i.u τ : ZMod i.u) = -1 := by
        rw [hφ1, mul_one] at htau; exact htau
      have hψp : i.ψ (p : ZMod i.u) = 0 := MulChar.map_nonunit _ fun hu => by
        rw [ZMod.isUnit_iff_coprime] at hu
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hu hpu)
      refine ⟨swapGL CoefC, ((dirichletGalois (i.ψ.ringHomComp ofC) φF : CoefCˣ) : CoefC), ?_, ?_⟩
      · rw [swap_conj _ _ _ (diagRep_mat _ _ _), MonoidHom.mul_apply, Units.val_mul, dG_apply,
          dG_apply, hψm, hφ1, heps]
        simp only [mul_one]
        rfl
      · rw [swap_conj _ _ _ (diagRep_mat _ _ _), MonoidHom.mul_apply, Units.val_mul,
          dirichletGalois_frob _ hp hcv hFrob, hwF, MulChar.ringHomComp_apply]
        have hl : ofC (lamQ p (GDatum.forget (Sum.inr (Sum.inl i) : ALLIndex N ψ ⊕ EisKey N ψ))) =
            ofC (i.φ (p : ZMod i.v)) * p := by
          show i.ψ (p : ZMod i.u) + p * i.φ (p : ZMod i.v) = i.φ (p : ZMod i.v) * p
          rw [hψp]; ring
        rw [hl]
    · -- the second character is ramified: the standard basis
      have hpu : ¬ p ∣ i.u := by
        intro hd
        have h2 : p ^ 2 ∣ i.u * i.v := by rw [pow_two]; exact Nat.mul_dvd_mul hd hpv
        exact hpN2 (dvd_trans h2 huvd)
      have hcu : p.Coprime i.u := (Nat.Prime.coprime_iff_not_dvd hp).2 hpu
      have hψ1 : i.ψ (cycChar i.u τ : ZMod i.u) = 1 := by
        rw [cycChar_of_mem_inertia i.u hQ hp hcu hpQ hτ]; simp
      have hφm : i.φ (cycChar i.v τ : ZMod i.v) = -1 := by
        rw [hψ1, one_mul] at htau; exact htau
      have hφp : i.φ (p : ZMod i.v) = 0 := MulChar.map_nonunit _ fun hv => by
        rw [ZMod.isUnit_iff_coprime] at hv
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hv hpv)
      refine ⟨1, (((dirichletGalois (i.φ.ringHomComp ofC) * weightTwist (jZ hI)) φF : CoefCˣ) :
        CoefC), ?_, ?_⟩
      · rw [one_conj, diagRep_mat, MonoidHom.mul_apply, Units.val_mul, dG_apply, dG_apply, hψ1,
          hφm, heps]
        simp only [mul_one]
        rfl
      · rw [one_conj, diagRep_mat, dirichletGalois_frob _ hp hcu hFrob, MulChar.ringHomComp_apply]
        have hl : ofC (lamQ p (GDatum.forget (Sum.inr (Sum.inl i) : ALLIndex N ψ ⊕ EisKey N ψ))) =
            ofC (i.ψ (p : ZMod i.u)) := by
          show i.ψ (p : ZMod i.u) + p * i.φ (p : ZMod i.v) = i.ψ (p : ZMod i.u)
          rw [hφp]; ring
        rw [hl]
  · -- `E_2 − t E_2(t ·)`: the character is trivial, which is excluded
    exfalso
    rw [t.2.2.2, MulChar.one_apply_coe] at hψw0
    norm_num at hψw0

/-- **The ramified constituents at the fresh prime** (PROVED). -/
theorem ram_of_ctx (hp : p.Prime) (x : ALLIndex (4 * Hd.N) (chiB D G Hd) ⊕
    EisKey (4 * Hd.N) (chiB D G Hd)) :
    (p ∣ GDatum.cond (GDatum.forget x) ∧ ¬ p ∣ GDatum.deg (GDatum.forget x)) ∧
      ZInQ.Manuscript.RC.EvenDensity.BridgeB.LineLocal
        (constituentOf h hI D.T₂ (GDatum.forget x)).ρ p
        (ofC (lamQ p (GDatum.forget x))) :=
  ram_of_ctx_gen D h hI hp (p_ne_two D G Hd hp) x Hd.p_dvd Hd.p_sq (chiB_quad D G Hd hp)

end Ram

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
