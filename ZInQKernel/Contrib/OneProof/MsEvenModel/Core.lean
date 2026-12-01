import ZInQKernel.Contrib.OneProof.MsEvenModel.Topology

/-!
# The even constituent model: assembling the integral module over all tested sets

Manuscript `diophantine_zq.tex`, App F (tex 9638–9668). The manuscript works "for a fixed stage
and `U`" with "a finite complete coefficient-field extension containing all constituents" (tex
9649–9651). The constituent model of `EvenDensity.PreCore` is one object for all tested sets, so
it is assembled here from per-set data: for every good set `U`, a finite set `sU U` of
constituents, a compact Noetherian coefficient subring `R U` of the global coefficient ring `O`,
and diamond-closed `R U`-integral generators. The integral module is the `O`-span `Λ` of the
per-set Hecke modules `Λ_U` (`lat`), stable under every scalar trace and determinant; the ambient
Fourier expansion `coefKL` is a linear extension of the expansion of finitely supported vectors,
and only the latter values are used (`coefKL_supp`). All results PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel

open ZInQ.Manuscript AddressGenuine TraceLimits
open ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}

/-- A chosen Frobenius element at every prime (the identity at non-primes). -/
def frobOf (q : ℕ) : GalQ := by
  classical
  exact if h : ∃ σ, IsFrobAt σ q then h.choose else 1

theorem frobOf_spec {q : ℕ} (hq : q.Prime) : IsFrobAt (frobOf q) q := by
  classical
  have h : ∃ σ, IsFrobAt σ q := by
    obtain ⟨Q, hQ, hqQ⟩ := exists_isMaximal_of_prime hq
    obtain ⟨σ, hσ⟩ := exists_isArithFrobAt hQ hq hqQ
    exact ⟨σ, Q, hQ, hqQ, hσ⟩
  unfold frobOf
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- **The coefficient-one decoding** `𝔽 → 𝔽₂` of a residue field of characteristic two: an additive
map that is the identity on the prime field (PROVED: a linear functional over `𝔽₂` not vanishing
at `1`). -/
theorem exists_decode {O : Type} [CommRing O] (m : Ideal O) (hm : m.IsMaximal) (h2 : (2 : O) ∈ m) :
    ∃ d : (O ⧸ m) →+ ZMod 2, d 1 = 1 := by
  let _ : Field (O ⧸ m) := Ideal.Quotient.field m
  have _ : CharP (O ⧸ m) 2 := by
    refine (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr ?_
    have : ((2 : ℕ) : O ⧸ m) = Ideal.Quotient.mk m 2 := by
      rw [map_ofNat]
      rfl
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact h2
  let _ : Algebra (ZMod 2) (O ⧸ m) := ZMod.algebra _ 2
  have hne : (1 : O ⧸ m) ≠ 0 := one_ne_zero
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (ZMod 2) (O ⧸ m), φ 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (1 : O ⧸ m)).mp h)
  refine ⟨φ.toAddMonoidHom, ?_⟩
  change φ 1 = 1
  revert hφ
  generalize φ 1 = x
  fin_cases x
  · exact fun h => (h rfl).elim
  · exact fun _ => rfl

namespace EigenSystem

variable {T : TypeData L ε} {K : Type} [Field K] [TopologicalSpace K] (X : EigenSystem T K)

/-- The good sets. -/
def GoodSet (T : TypeData L ε) (U : Finset ℕ) : Prop := ∀ p ∈ U, T.Good p

/-- The Fourier expansion on finitely supported coordinate vectors. -/
def fourierFin : LinearMap.range (Finsupp.lcoeFun : (X.I →₀ K) →ₗ[K] X.I → K) →ₗ[K] (Pos → K) :=
  Finsupp.linearCombination K (fun i => fun n : Pos => X.e i n) ∘ₗ
    (LinearEquiv.ofInjective (Finsupp.lcoeFun : (X.I →₀ K) →ₗ[K] X.I → K)
      DFunLike.coe_injective).symm.toLinearMap

/-- **The Fourier expansion on the ambient coordinate space**: a linear extension of the Fourier
expansion of the finitely supported vectors (the actual forms). Only its values on finitely
supported vectors are used, and these are `∑ᵢ v i • e i` (`coefKL_supp`). -/
def coefKL : (X.I → K) →ₗ[K] (Pos → K) := (LinearMap.exists_extend X.fourierFin).choose

variable {X}

theorem coefKL_supp {s : Finset X.I} {v : X.I → K} (hv : v ∈ supp (s : Set X.I)) (n : Pos) :
    X.coefKL v n = X.Φ s v n.1 := by
  classical
  have hv' : ∀ i, i ∉ (s : Set X.I) → v i = 0 := hv
  let w : X.I →₀ K := Finsupp.onFinset s v fun i hi => by
    by_contra h
    exact hi (hv' i h)
  have hw : (w : X.I → K) = v := by
    funext i
    simp [w]
  have hmem : v ∈ LinearMap.range (Finsupp.lcoeFun : (X.I →₀ K) →ₗ[K] X.I → K) :=
    ⟨w, hw⟩
  have hext := congrArg (fun f => f ⟨v, hmem⟩) (LinearMap.exists_extend X.fourierFin).choose_spec
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hext
  change (LinearMap.exists_extend X.fourierFin).choose v n = _
  rw [hext]
  have hsymm : (LinearEquiv.ofInjective (Finsupp.lcoeFun : (X.I →₀ K) →ₗ[K] X.I → K)
      DFunLike.coe_injective).symm ⟨v, hmem⟩ = w := by
    apply (LinearEquiv.ofInjective (Finsupp.lcoeFun : (X.I →₀ K) →ₗ[K] X.I → K)
      DFunLike.coe_injective).injective
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext hw.symm
  simp only [fourierFin, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm]
  rw [Finsupp.linearCombination_apply]
  simp only [w]
  rw [Finsupp.onFinset_sum (g := fun i a => a • fun n : Pos => X.e i n) _
    (fun i => zero_smul K _)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fourier_apply]

variable {O : Type} [CommRing O] [Algebra O K]

variable (X O) in
/-- The integral vectors of the ambient space: positive Fourier coefficients in the image of
`O`. -/
def integralC : Submodule O (X.I → K) where
  carrier := {v | ∀ n : Pos, X.coefKL v n ∈ Set.range (algebraMap O K)}
  add_mem' {v w} hv hw n := by
    obtain ⟨a, ha⟩ := hv n
    obtain ⟨b, hb⟩ := hw n
    exact ⟨a + b, by rw [map_add, ha, hb, map_add, Pi.add_apply]⟩
  zero_mem' n := ⟨0, by simp⟩
  smul_mem' c v hv n := by
    obtain ⟨a, ha⟩ := hv n
    refine ⟨c * a, ?_⟩
    rw [map_mul, ha, show c • v = (algebraMap O K c) • v from (algebraMap_smul K c v).symm,
      map_smul]
    rfl

variable (R : Finset ℕ → Subring O) (sU : Finset ℕ → Finset X.I)
variable (gens : Finset ℕ → Set (X.I → K)) (vF : Finset ℕ → X.I → K)

open Classical in
/-- The constituents at `U`, emptied at sets that are not good. -/
def sAt (U : Finset ℕ) : Finset X.I := if GoodSet T U then sU U else ∅

open Classical in
/-- The generators, emptied at sets that are not good. -/
def gensAt (U : Finset ℕ) : Set (X.I → K) := if GoodSet T U then gens U else ∅

open Classical in
/-- The coordinates of `F_U`, zero at sets that are not good. -/
def formAt (U : Finset ℕ) : X.I → K := if GoodSet T U then vF U else 0

/-- **The Hecke module `Λ_U` of the tested set `U`**, over the coefficient ring `R_U` of `U`. -/
abbrev latU (U : Finset ℕ) : Submodule (R U) (X.I → K) := X.heckeMod (R U) (gensAt gens U) U

/-- **The integral module** `Λ`: the `O`-span of the Hecke modules `Λ_U`. -/
def lat : Submodule O (X.I → K) := Submodule.span O (⋃ U, (latU R gens U : Set (X.I → K)))

variable {R sU gens vF}

theorem gensAt_generators (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U)
    (U : Finset ℕ) : X.Generators (R U) (sAt sU U) (gensAt gens U) U := by
  classical
  unfold sAt gensAt
  split_ifs with h
  · exact hg U h
  · exact ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => h.elim, fun _ h => h.elim,
      fun _ _ _ _ h => h.elim⟩

theorem formAt_mem (hvF : ∀ U, GoodSet T U → vF U ∈ gens U) (U : Finset ℕ) :
    X.formAt vF U ∈ latU R gens U := by
  classical
  unfold formAt
  split_ifs with h
  · refine subset_heckeMod (Submodule.subset_span ?_)
    simpa [gensAt, h] using hvF U h
  · exact Submodule.zero_mem _

theorem latU_sub_lat (U : Finset ℕ) {x : X.I → K} (hx : x ∈ latU R gens U) : x ∈ lat R gens :=
  Submodule.subset_span (Set.mem_iUnion.2 ⟨U, hx⟩)

theorem latU_sub_integralC (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U)
    (U : Finset ℕ) {x : X.I → K} (hx : x ∈ latU R gens U) : x ∈ X.integralC O := by
  intro n
  have hgU := gensAt_generators hg U
  obtain ⟨r, hr⟩ := heckeMod_le_integral hgU hx n.1 n.2
  refine ⟨(r : O), ?_⟩
  rw [coefKL_supp (heckeMod_le_supp hgU x hx) n, ← hr]
  rfl

theorem lat_le_integralC (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U) :
    lat R gens ≤ X.integralC O :=
  Submodule.span_le.mpr fun _ hx => by
    obtain ⟨U, hU⟩ := Set.mem_iUnion.1 hx
    exact latU_sub_integralC hg U hU

theorem formAt_supp (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U)
    (hvF : ∀ U, GoodSet T U → vF U ∈ gens U) (U : Finset ℕ) :
    X.formAt vF U ∈ supp (sAt sU U : Set X.I) :=
  heckeMod_le_supp (gensAt_generators hg U) _ (formAt_mem (R := R) hvF U)

/-- Stability of `Λ` under a linear map preserving each `Λ_U`. -/
theorem lat_stable (f : (X.I → K) →ₗ[K] (X.I → K))
    (hf : ∀ U, ∀ v ∈ latU R gens U, f v ∈ latU R gens U) :
    ∀ v ∈ lat R gens, f v ∈ lat R gens := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨U, hU⟩ := Set.mem_iUnion.1 hx
    exact latU_sub_lat U (hf U x hU)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [← algebraMap_smul K c x, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ c hx

theorem injU (inj : Function.Injective (algebraMap O K)) (U : Finset ℕ) :
    Function.Injective (algebraMap (R U) K) :=
  inj.comp Subtype.val_injective

variable [IsTopologicalRing K] [T2Space K] [TopologicalSpace O] [ContinuousSMul O K]

/-- The per-`U` coefficient rings are compact Noetherian subrings of `O`. -/
structure LocalRings (R : Finset ℕ → Subring O) : Prop where
  compact : ∀ U, CompactSpace (R U)
  noetherian : ∀ U, IsNoetherianRing (R U)

theorem latU_stable_t (hR : LocalRings R) (inj : Function.Injective (algebraMap O K))
    (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U) (U : Finset ℕ) :
    ∀ g, ∀ v ∈ latU R gens U, tV X.ρ g v ∈ latU R gens U := by
  have := hR.compact U
  have := hR.noetherian U
  exact heckeMod_stable_t (injU inj U) (gensAt_generators hg U)

theorem latU_stable_d (hR : LocalRings R) (inj : Function.Injective (algebraMap O K))
    (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U) (U : Finset ℕ) :
    ∀ g, ∀ v ∈ latU R gens U, dV X.ρ g v ∈ latU R gens U := by
  have := hR.compact U
  have := hR.noetherian U
  exact heckeMod_stable_d (injU inj U) (gensAt_generators hg U)

theorem lat_stable_t (hR : LocalRings R) (inj : Function.Injective (algebraMap O K))
    (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U) :
    ∀ g, ∀ v ∈ lat R gens, tV X.ρ g v ∈ lat R gens := fun g =>
  lat_stable _ fun U => latU_stable_t hR inj hg U g

theorem lat_stable_d (hR : LocalRings R) (inj : Function.Injective (algebraMap O K))
    (hg : ∀ U, GoodSet T U → X.Generators (R U) (sU U) (gens U) U) :
    ∀ g, ∀ v ∈ lat R gens, dV X.ρ g v ∈ lat R gens := fun g =>
  lat_stable _ fun U => latU_stable_d hR inj hg U g

end EigenSystem

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
