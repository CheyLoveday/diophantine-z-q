import ZInQKernel.Contrib.OneProof.MsEvenModel.Core

/-!
# The even constituent model: the data of `PreCore`

Manuscript `diophantine_zq.tex`, App F (tex 9638–9668, 9705–9750). This file assembles
`EvenDensity.PreCore` from an eigen-constituent system with per-set integral diamond-closed
generators (`MsEvenModel.preCore`), and proves the field `fields`: the finite field `E_U` is the
fixed field of `N_U`, which is open because each `Λ_W`, `W ⊆ U`, is finite over the compact ring
`R_W` and the scalar trace is continuous (tex 9663–9668), hence closed, and which contains every
inertia group at a good prime outside `U` because the constituents of `F_W` are unramified there
(tex 9524–9550); infinite Galois theory gives `E_U` with fixing group `N_U`. All results PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel

open ZInQ.Manuscript AddressGenuine TraceLimits
open ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}

namespace EigenSystem

variable {T : TypeData L ε} {K : Type} [Field K] [TopologicalSpace K] {X : EigenSystem T K}
variable {O : Type} [CommRing O] [Algebra O K]
variable {R : Finset ℕ → Subring O} {sU : Finset ℕ → Finset X.I}
variable {gens : Finset ℕ → Set (X.I → K)} {vF : Finset ℕ → X.I → K}

/-- The integral expansion on `Λ`. -/
def expandL (inj : Function.Injective (algebraMap O K))
    (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U) :
    lat R gens →ₗ[O] (Pos → O) :=
  let e := LinearEquiv.ofInjective (Algebra.linearMap O K) inj
  { toFun := fun v n => e.symm ⟨X.coefKL v n, lat_le_integralC hg v.2 n⟩
    map_add' := fun v w => by
      funext n
      rw [Pi.add_apply, ← map_add]
      congr 1
      apply Subtype.ext
      change X.coefKL ((v : X.I → K) + w) n = X.coefKL (v : X.I → K) n + X.coefKL (w : X.I → K) n
      rw [map_add, Pi.add_apply]
    map_smul' := fun c v => by
      funext n
      rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
      congr 1
      apply Subtype.ext
      change X.coefKL (c • (v : X.I → K)) n = c • X.coefKL (v : X.I → K) n
      rw [show c • (v : X.I → K) = (algebraMap O K c) • (v : X.I → K) from
        (algebraMap_smul K c _).symm, map_smul, Pi.smul_apply, smul_eq_mul, Algebra.smul_def] }

theorem expandL_spec (inj : Function.Injective (algebraMap O K))
    (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U) (v : lat R gens) (n : Pos) :
    algebraMap O K (expandL inj hg v n) = X.coefKL v n := by
  let e := LinearEquiv.ofInjective (Algebra.linearMap O K) inj
  exact congrArg Subtype.val (e.apply_symm_apply ⟨X.coefKL v n, lat_le_integralC hg v.2 n⟩)

/-- The forms `F_U` in `Λ`. -/
def formL (hvF : ∀ U, GoodSet T U → vF U ∈ gens U) (U : Finset ℕ) : lat R gens :=
  ⟨X.formAt vF U, latU_sub_lat U (formAt_mem hvF U)⟩

variable [IsTopologicalRing K] [T2Space K] [TopologicalSpace O] [ContinuousSMul O K]

/-- **The finite field `E_U`** (PROVED; tex 9663–9668, 9524–9550): for a good set `U`, the
subgroup `N_U` is open (each `Λ_W`, `W ⊆ U`, is finite over the compact ring `R_W` and the trace is
continuous), and it contains the inertia groups at the good primes outside `U`; its fixed field is
finite over `ℚ` with fixing group `N_U`. -/
theorem fields_of {chiType : GalQ →* Multiplicative L} (hchi : OpenTypeKernel chiType)
    (htyp : IsTypeChar T chiType) (m : Ideal O) (hR : LocalRings R)
    (hfin : ∀ U, Finite (R U ⧸ m.comap (R U).subtype))
    (inj : Function.Injective (algebraMap O K))
    (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U)
    (hvF : ∀ U, GoodSet T U → vF U ∈ gens U) (U : Finset ℕ) (hU : GoodSet T U) :
    ∃ E : IntermediateField ℚ Qbar, FiniteDimensional ℚ E ∧
      E.fixingSubgroup ≤ consN chiType (redTrace m (expandL inj hg) X.ρ (lat_stable_t hR inj hg)
        (formL hvF)) U ∧
      ∀ q : ℕ, T.Good q → q ∉ U → ∀ Q : Ideal Zbar, Q.IsMaximal →
        ((q : ℤ) : Zbar) ∈ Q → Q.inertia GalQ ≤ E.fixingSubgroup := by
  classical
  set N := consN chiType (redTrace m (expandL inj hg) X.ρ (lat_stable_t hR inj hg) (formL hvF)) U
    with hN
  -- the type and bit kernel
  let H := (chiType.prod (MonoidHom.pi fun s : U => bitChar s)).ker
  have hH : IsOpen (H : Set GalQ) := by
    obtain ⟨E₀, hE₀, h₀⟩ := hchi
    obtain ⟨E₁, hE₁, h₁⟩ := exists_fixingSubgroup_le_ker_bitChar U
    apply (subgroup_isOpen_iff H).2
    refine ⟨E₀ ⊔ E₁, inferInstance, fun σ hσ => MonoidHom.mem_ker.2 ?_⟩
    exact Prod.ext (h₀ _ (IntermediateField.fixingSubgroup_antitone le_sup_left hσ))
      (funext fun s => h₁ _ (IntermediateField.fixingSubgroup_antitone le_sup_right hσ) s s.2)
  -- the trace maps into the finite modules `Λ_W`
  let red := redExpOf m (expandL inj hg)
  let trace (W : Finset ℕ) (g : GalQ) : latU R gens W :=
    ⟨tV X.ρ g (X.formAt vF W), latU_stable_t hR inj hg W g _ (formAt_mem hvF W)⟩
  let incl (W : Finset ℕ) (x : latU R gens W) : lat R gens := ⟨x, latU_sub_lat W x.2⟩
  have hred (W : Finset ℕ) (g : GalQ) :
      red (incl W (trace W g)) =
        redTrace m (expandL inj hg) X.ρ (lat_stable_t hR inj hg) (formL hvF) g W := rfl
  let P (W : Finset ℕ) : Submodule (R W) (latU R gens W) :=
    { carrier := {x | red (incl W x) = 0}
      add_mem' := fun {x y} hx hy => by
        change red (incl W (x + y)) = 0
        have : incl W (x + y) = incl W x + incl W y := rfl
        rw [this, map_add, show red (incl W x) = 0 from hx, show red (incl W y) = 0 from hy,
          add_zero]
      zero_mem' := by
        change red (incl W 0) = 0
        have : incl W 0 = 0 := rfl
        rw [this, map_zero]
      smul_mem' := fun c x hx => by
        change red (incl W (c • x)) = 0
        have : incl W (c • x) = (c : O) • incl W x := by
          apply Subtype.ext
          rfl
        rw [this, map_smul, show red (incl W x) = 0 from hx, smul_zero] }
  have hP (W : Finset ℕ) : IsOpen (P W : Set (latU R gens W)) := by
    have := hR.compact W
    have := hR.noetherian W
    have := hfin W
    have hle : ((m.comap (R W).subtype) • (⊤ : Submodule (R W) (latU R gens W))) ≤ P W := by
      refine Submodule.smul_le.mpr fun r hr x _ => ?_
      change red (incl W (r • x)) = 0
      have : incl W (r • x) = (r : O) • incl W x := by
        apply Subtype.ext
        rfl
      rw [this, map_smul]
      funext n
      rw [Pi.smul_apply, Pi.zero_apply]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (red (incl W x) n)
      rw [← hy, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact m.mul_mem_right y hr
    exact AddSubgroup.isOpen_mono
      (H₁ := ((m.comap (R W).subtype) • (⊤ : Submodule (R W) (latU R gens W))).toAddSubgroup)
      (H₂ := (P W).toAddSubgroup) hle
      (residual_isOpen (latU R gens W)
        (heckeMod_fg (injU inj W) (gensAt_generators hg W)) _)
  have hcont (W : Finset ℕ) : Continuous (trace W) :=
    ((continuousOperators_of_matrix (Λ := latU R gens W) X.cont).trace
      ⟨_, formAt_mem hvF W⟩).subtype_mk _
  have hper (W : Finset ℕ) : IsOpen {n : GalQ | ∀ g, trace W (g * n) - trace W g ∈ P W} :=
    isOpen_rightPeriods (trace W) (hcont W) (P W).toAddSubgroup (hP W)
  let S0 : Set GalQ := (H : Set GalQ) ∩ ⋂ W : U.powerset,
    {n : GalQ | ∀ g, trace W (g * n) - trace W g ∈ P W}
  have hS0 : IsOpen S0 := hH.inter (isOpen_iInter_of_finite fun W : U.powerset => hper W)
  have h1 : (1 : GalQ) ∈ S0 := ⟨H.one_mem, Set.mem_iInter.2 fun W g => by simp⟩
  have hsub : S0 ⊆ N := by
    rintro n ⟨hn, hp⟩
    have e := MonoidHom.mem_ker.1 hn
    refine ⟨congrArg Prod.fst e, fun s hs => congrFun (congrArg Prod.snd e) ⟨s, hs⟩,
      fun g W hW => ?_⟩
    have e' : trace W (g * n) - trace W g ∈ P W :=
      Set.mem_iInter.1 hp ⟨W, Finset.mem_powerset.2 hW⟩ g
    change red (incl W (trace W (g * n) - trace W g)) = 0 at e'
    have hsplit : incl W (trace W (g * n) - trace W g) =
        incl W (trace W (g * n)) - incl W (trace W g) := rfl
    rw [hsplit, map_sub, sub_eq_zero] at e'
    rw [← hred, ← hred, e']
  have hopen : IsOpen (N : Set GalQ) :=
    Subgroup.isOpen_of_mem_nhds N (mem_nhds_iff.2 ⟨S0, hsub, hS0, h1⟩)
  have hclosed : IsClosed (N : Set GalQ) := Subgroup.isClosed_of_isOpen N hopen
  -- inertia at good primes outside `U`
  have hin : ∀ q : ℕ, T.Good q → q ∉ U → ∀ Q : Ideal Zbar, Q.IsMaximal →
      ((q : ℤ) : Zbar) ∈ Q → Q.inertia GalQ ≤ N := by
    intro q hq hqU Q hQ hqQ σ hσ
    obtain ⟨hc, hb⟩ := chars_eq_one_of_mem_inertia T htyp hU hq hqU hQ hqQ hσ
    refine ⟨hc, hb, fun g W hW => ?_⟩
    rw [← hred, ← hred]
    congr 2
    apply Subtype.ext
    funext i
    change tV X.ρ (g * σ) (X.formAt vF W) i = tV X.ρ g (X.formAt vF W) i
    by_cases h0 : X.formAt vF W i = 0
    · simp [tV_apply, h0]
    · have hql : q ∉ X.level i := fun hm =>
        hqU (hW (not_not.mp fun hn =>
          not_mem_level (gensAt_generators hg W).level (formAt_supp hg hvF W) hq hn h0 hm))
      rw [tV_apply, tV_apply, map_mul, X.unram i q hq hql Q hQ hqQ σ hσ, mul_one]
  -- the fixed field
  let Nc : ClosedSubgroup GalQ := ⟨N, hclosed⟩
  have hfix : (IntermediateField.fixedField (Nc : Subgroup GalQ)).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField Nc
  refine ⟨IntermediateField.fixedField (Nc : Subgroup GalQ), ?_, hfix.le, ?_⟩
  · refine (InfiniteGalois.isOpen_iff_finite _).mp ?_
    change IsOpen (((IntermediateField.fixedField (Nc : Subgroup GalQ)).fixingSubgroup :
      Subgroup GalQ) : Set GalQ)
    rw [hfix]
    exact hopen
  · intro q hq hqU Q hQ hqQ
    rw [hfix]
    exact hin q hq hqU Q hQ hqQ

/-- **The constituent data with finite fields** (PROVED, definition; the `PreCore` of the
eigen-constituent system). Readings at coefficient one through the decoding `decode`. -/
abbrev preCore (B : ℕ) {chiType : GalQ →* Multiplicative L} (hchi : OpenTypeKernel chiType)
    (htyp : IsTypeChar T chiType) (m : Ideal O) (h2 : (2 : O) ∈ m) (hR : LocalRings R)
    (hfin : ∀ U, Finite (R U ⧸ m.comap (R U).subtype))
    (inj : Function.Injective (algebraMap O K))
    (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U)
    (hvF : ∀ U, GoodSet T U → vF U ∈ gens U) (decode : (O ⧸ m) →+ ZMod 2) :
    PreCore T B chiType where
  I := X.I
  K := K
  O := O
  m := m
  two_mem := h2
  ρ := X.ρ
  Λ := lat R gens
  stable_t := lat_stable_t hR inj hg
  stable_d := lat_stable_d hR inj hg
  C := Pos
  coefK := X.coefKL
  expand := expandL inj hg
  expand_spec := expandL_spec inj hg
  F := formL hvF
  read := fun _ => decode.comp (Pi.evalAddMonoidHom (fun _ : Pos => O ⧸ m) ⟨1, one_ne_zero⟩)
  frob := frobOf
  frob_spec := fun _ hq => frobOf_spec hq.1
  fields := fun U hU _ => fields_of hchi htyp m hR hfin inj hg hvF U hU

end EigenSystem

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
