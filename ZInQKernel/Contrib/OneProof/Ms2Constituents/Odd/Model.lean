import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Coords

/-!
# Lane N4-ODD: the constituent model of `θ H_U` at an odd stage

Manuscript `diophantine_zq.tex`, App F (tex 9638–9750, 9754–9873). From the constituent data
`OddCoordData` at one stage this file builds (all PROVED, with the named stage input
`TwoFreshEven` and the local structure `OddLocalData`):

* `hecke`: the good Hecke law at Frobenius elements of good primes outside `U`, from the printed
  trace of Frobenius on each constituent (`EigenSystem.fourier_tV`);
* `det`: the determinant at Frobenius elements up to unary corrections (tex 9719–9727);
* `two_fresh`, `det_orbit` (tex 9712–9745) through `PreCore.two_fresh_of_hecke` and
  `PreCore.det_orbit_of_hecke`, hence the `ConstituentCore` and its `GaloisConstituentModel`
  (`model`, through `ConstituentCore.toModel`: `kummer`, `finiteIndex`, `chebotarev` from the
  finite fields of `EigenSystem.fields_of`);
* the Fourier data `fourierData`, the realization `hexp` of the forms by the lift, the formwise
  Hecke law `hhecke`, unramifiedness `unr` and openness `nOpen`;
* the local input `localInput` from `OddLocalData` (tex 9754–9873).

`TwoFreshEven` (tex 9741–9745) is the statement about the stage alone that two fresh primes
make the coefficient of `θ H_U` even; it is a named input (precision bookkeeping at the actual
stage with `R = 2`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.OddPkg

open ZInQ.Manuscript ZInQ.Manuscript.RC AddressGenuine TraceLimits O12
open ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.ThetaCoeff
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.PrintsArith
open Matrix

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}
variable {O : Type} [CommRing O] [IsDomain O] [CharZero O] [TopologicalSpace O] {M : ℕ}
  {S : AppF.ThetaStage (StageRing O M)}
variable {T : TypeData L ε} {E : Lift S} {δ : ℤ} {Wc : ℕ} {adm : ℕ → Prop}

/-- **Two fresh primes make the coefficient of `θ H_U` even** (tex 9741–9745: "Two fresh primes
outside `S ∪ U` contribute two to the squarefree weight in (O.9). Thus `B_U[n q₁ q₂]` is
divisible by four, no unary correction occurs there, and `H_U[n q₁ q₂]` remains divisible by
two. Here `R ≥ 2` and the actual-stage budget were fixed before the test."). Statement about the
lift of the actual stage alone, at every valid tested set. -/
def TwoFreshEven (E : Lift S) (δ : ℤ) (Wc : ℕ) (adm : ℕ → Prop) : Prop :=
  ∀ (U : Finset ℕ) (h : Valid E δ Wc adm U) {n q r : ℕ}, n ≠ 0 → q.Prime → r.Prime → q ≠ r →
    ¬ q ∣ n → ¬ r ∣ n → q ∉ U → r ∉ U → (2 : O) ∣ E.FourierF h.1 h.2 (r * (q * n))

omit [IsDomain O] [CharZero O] [TopologicalSpace O] in
/-- The unary series has no constant term (PROVED). -/
theorem unary_zero_of_ne {j : ℕ} (hj : j ≠ 0) : E.unary j 0 = 0 := by
  rw [Lift.unary, dite_eq_right]
  rintro ⟨k, hk, _, he⟩
  exact mul_ne_zero hj (pow_ne_zero 2 hk) he.symm

namespace OddCoordData

variable (C : OddCoordData T E δ Wc adm) (B : ℕ) {chiType : GalQ →* Multiplicative L}
  (hchi : OpenTypeKernel chiType) (htyp : IsTypeChar T chiType)

/-- The Fourier coordinates on `Λ`. -/
def coeff (n : ℕ) : (C.pre B hchi htyp).Λ →ₗ[O] O :=
  if h : n = 0 then 0 else LinearMap.proj (⟨n, h⟩ : Pos) ∘ₗ (C.pre B hchi htyp).expand

theorem coeff_zero (v : (C.pre B hchi htyp).Λ) : C.coeff B hchi htyp 0 v = 0 := by
  simp [coeff]

theorem coeff_spec {n : ℕ} (hn : n ≠ 0) (v : (C.pre B hchi htyp).Λ) :
    algebraMap O C.K (C.coeff B hchi htyp n v) = C.sys.coefKL (v : C.sys.I → C.K) ⟨n, hn⟩ := by
  simp only [coeff, dite_eq_right hn, LinearMap.comp_apply, LinearMap.proj_apply]
  exact EigenSystem.expandL_spec C.integral_inclusion C.generators v ⟨n, hn⟩

theorem sAt_eq {U : Finset ℕ} (hU : EigenSystem.GoodSet T U) :
    EigenSystem.sAt C.sU U = C.sU U := by
  classical
  simp [EigenSystem.sAt, hU]

theorem latU_supp {U : Finset ℕ} (hU : EigenSystem.GoodSet T U) {v : C.sys.I → C.K}
    (hv : v ∈ EigenSystem.latU C.RU C.gens U) : v ∈ supp (C.sU U : Set C.sys.I) := by
  have hs := EigenSystem.heckeMod_le_supp (EigenSystem.gensAt_generators C.generators U) v hv
  rwa [C.sAt_eq hU] at hs

theorem coefKL_latU {U : Finset ℕ} (hU : EigenSystem.GoodSet T U) {v : C.sys.I → C.K}
    (hv : v ∈ EigenSystem.latU C.RU C.gens U) (n : Pos) :
    C.sys.coefKL v n = C.sys.Φ (C.sU U) v n.1 := by
  classical
  have hs := EigenSystem.heckeMod_le_supp (EigenSystem.gensAt_generators C.generators U) v hv
  rw [EigenSystem.coefKL_supp hs n]
  simp [EigenSystem.sAt, hU]

theorem pre_F {U : Finset ℕ} (hU : EigenSystem.GoodSet T U) :
    (((C.pre B hchi htyp).F U : (C.pre B hchi htyp).Λ) : C.sys.I → C.K) = C.vF U := by
  classical
  change C.sys.formAt C.vF U = C.vF U
  simp [EigenSystem.formAt, hU]

theorem pre_F_mem (U : Finset ℕ) :
    (((C.pre B hchi htyp).F U : (C.pre B hchi htyp).Λ) : C.sys.I → C.K) ∈
      EigenSystem.latU C.RU C.gens U :=
  EigenSystem.formAt_mem C.vF_mem U

theorem latU_t (U : Finset ℕ) (g : GalQ) {v : C.sys.I → C.K}
    (hv : v ∈ EigenSystem.latU C.RU C.gens U) :
    tV C.sys.ρ g v ∈ EigenSystem.latU C.RU C.gens U :=
  EigenSystem.latU_stable_t C.localRings C.integral_inclusion C.generators U g v hv

theorem latU_d (U : Finset ℕ) (g : GalQ) {v : C.sys.I → C.K}
    (hv : v ∈ EigenSystem.latU C.RU C.gens U) :
    dV C.sys.ρ g v ∈ EigenSystem.latU C.RU C.gens U :=
  EigenSystem.latU_stable_d C.localRings C.integral_inclusion C.generators U g v hv

theorem cont_trace (i : C.sys.I) :
    Continuous fun g => (↑(C.sys.ρ i g) : Matrix (Fin 2) (Fin 2) C.K).trace :=
  (C.sys.cont i).matrix_trace

theorem cont_det (i : C.sys.I) :
    Continuous fun g => (↑(C.sys.ρ i g) : Matrix (Fin 2) (Fin 2) C.K).det :=
  (C.sys.cont i).matrix_det

theorem cont_tV_left (w : C.sys.I → C.K) : Continuous fun g => tV C.sys.ρ g w :=
  continuous_pi fun i => (C.cont_trace i).mul continuous_const

theorem cont_dV_left (w : C.sys.I → C.K) : Continuous fun g => dV C.sys.ρ g w :=
  continuous_pi fun i => (C.cont_det i).mul continuous_const

theorem cont_tV_right {Y : Type*} [TopologicalSpace Y] (g : GalQ) {f : Y → C.sys.I → C.K}
    (hf : Continuous f) : Continuous fun y => tV C.sys.ρ g (f y) :=
  continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp hf)

variable [IsTopologicalRing O]

/-- The Fourier coordinates are continuous along continuous families in a Hecke module
(PROVED: the compact coefficient ring of `U` embeds closedly in `K`). -/
theorem isClosed_coeff {Y : Type*} [TopologicalSpace Y] (U : Finset ℕ)
    (x : Y → (C.pre B hchi htyp).Λ) (hxU : ∀ y, ((x y : (C.pre B hchi htyp).Λ) : C.sys.I → C.K) ∈
      EigenSystem.latU C.RU C.gens U)
    (hx : Continuous fun y => ((x y : (C.pre B hchi htyp).Λ) : C.sys.I → C.K)) (n : ℕ) :
    IsClosed {y | C.coeff B hchi htyp n (x y) ∈ (C.pre B hchi htyp).m} := by
  classical
  by_cases hn : n = 0
  · subst hn
    simp only [coeff, dite_true, LinearMap.zero_apply]
    convert isClosed_univ
    exact Set.eq_univ_of_forall fun _ => (C.pre B hchi htyp).m.zero_mem
  have := C.localRings.compact U
  have := C.localRings.noetherian U
  have hgU := EigenSystem.gensAt_generators C.generators U
  have hmem : ∀ y, C.coeff B hchi htyp n (x y) ∈ C.RU U := by
    intro y
    obtain ⟨r, hr⟩ := EigenSystem.heckeMod_le_integral hgU (hxU y) n hn
    have h1 := C.coeff_spec B hchi htyp hn (x y)
    rw [EigenSystem.coefKL_supp (EigenSystem.heckeMod_le_supp hgU _ (hxU y)) ⟨n, hn⟩, ← hr] at h1
    rw [C.integral_inclusion h1]
    exact r.2
  let c : Y → C.RU U := fun y => ⟨C.coeff B hchi htyp n (x y), hmem y⟩
  have hemb : Topology.IsClosedEmbedding (algebraMap (C.RU U) C.K) :=
    (continuous_algebraMap (C.RU U) C.K).isClosedEmbedding
      (EigenSystem.injU C.integral_inclusion U)
  have hΦ : Continuous fun w : C.sys.I → C.K => C.sys.Φ (EigenSystem.sAt C.sU U) w n :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hc : Continuous c := by
    rw [hemb.isEmbedding.continuous_iff]
    refine (hΦ.comp hx).congr fun y => ?_
    change C.sys.Φ (EigenSystem.sAt C.sU U) (x y : C.sys.I → C.K) n =
      algebraMap O C.K (C.coeff B hchi htyp n (x y))
    rw [C.coeff_spec B hchi htyp hn, EigenSystem.coefKL_supp
      (EigenSystem.heckeMod_le_supp hgU _ (hxU y)) ⟨n, hn⟩]
  have : T2Space (C.RU U) := hemb.isEmbedding.t2Space
  let mU : Ideal (C.RU U) := C.m.comap (C.RU U).subtype
  have hm : IsClosed (mU : Set (C.RU U)) :=
    (mU.isCompact_of_fg (IsNoetherian.noetherian mU)).isClosed
  exact hm.preimage hc

omit [IsTopologicalRing O] in
/-- `r ψ − 1 ∈ 𝔪` for an odd `r` and a two-power root of unity `ψ` (PROVED; tex 9724). -/
theorem odd_mul_root_sub_one_mem {r : ℕ} (hr : Odd r) {ψ : O} {t : ℕ}
    (hψ : ψ ^ (2 ^ t) = 1) : (r : O) * ψ - 1 ∈ C.m := by
  let _ : Field (O ⧸ C.m) := @Ideal.Quotient.field _ _ C.m C.maximal
  have _ : CharP (O ⧸ C.m) 2 := by
    refine (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr ?_
    have : ((2 : ℕ) : O ⧸ C.m) = Ideal.Quotient.mk C.m 2 := by
      rw [map_ofNat]
      rfl
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact C.two_mem
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, map_natCast]
  have hr1 : (r : O ⧸ C.m) = 1 := by
    obtain ⟨k, rfl⟩ := hr
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul,
      zero_add]
  have hψ1 : Ideal.Quotient.mk C.m ψ = 1 := by
    have h := congrArg (Ideal.Quotient.mk C.m) hψ
    rw [map_pow, map_one] at h
    have h0 : (Ideal.Quotient.mk C.m ψ - 1) ^ (2 ^ t) = 0 := by
      rw [sub_pow_char_pow, h, one_pow, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero t two_ne_zero) |>.mp h0)
  rw [hr1, hψ1, one_mul, sub_self]

omit [IsTopologicalRing O] in
/-- The pieces of the module containing `F_U` lie in the Hecke module of `U`. -/
theorem mem_latU_of_orbit {U : Finset ℕ} {v : (C.pre B hchi htyp).Λ}
    (hv : v ∈ insert ((C.pre B hchi htyp).F U)
      (Set.range (fun y => (C.pre B hchi htyp).tL y ((C.pre B hchi htyp).F U)) ∪
      Set.range (fun y => (C.pre B hchi htyp).dL y ((C.pre B hchi htyp).F U)))) :
    (v : C.sys.I → C.K) ∈ EigenSystem.latU C.RU C.gens U := by
  rcases hv with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact C.pre_F_mem B hchi htyp U
  · exact C.latU_t U y (C.pre_F_mem B hchi htyp U)
  · exact C.latU_d U y (C.pre_F_mem B hchi htyp U)

omit [IsTopologicalRing O] in
/-- **The Hecke laws at Frobenius elements** (PROVED from the printed trace of Frobenius on each
constituent, `EigenSystem.fourier_tV`; tex 9660–9662). -/
theorem hecke : (C.pre B hchi htyp).HeckeAtFrobenius (C.coeff B hchi htyp) := by
  intro U hU _ q hq hqU σ hσ v hv
  have hg := EigenSystem.gensAt_generators C.generators U
  have hvU := C.mem_latU_of_orbit B hchi htyp hv
  have hdU := EigenSystem.heckeMod_diam hg hq hqU _ hvU
  have htU := C.latU_t U σ hvU
  let dv : (C.pre B hchi htyp).Λ := ⟨diam C.sys.χ q (v : C.sys.I → C.K),
    EigenSystem.latU_sub_lat U hdU⟩
  refine ⟨dv, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp [coeff]
  apply C.integral_inclusion
  rw [C.coeff_spec B hchi htyp hn]
  change C.sys.coefKL (tV C.sys.ρ σ (v : C.sys.I → C.K)) ⟨n, hn⟩ = _
  rw [C.coefKL_latU hU htU, EigenSystem.fourier_tV (C.levelIn U hU) (C.latU_supp hU hvU) hq hqU
    hσ hn, map_add, C.coeff_spec B hchi htyp (mul_ne_zero hq.1.ne_zero hn), C.coefKL_latU hU hvU]
  split_ifs with hdvd
  · have hn' : n / q ≠ 0 := by
      obtain ⟨k, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ hq.1.pos]
      exact fun h => hn (by simp [h])
    rw [map_mul, map_natCast, C.coeff_spec B hchi htyp hn']
    rw [show C.sys.coefKL ((dv : (C.pre B hchi htyp).Λ) : C.sys.I → C.K) ⟨n / q, hn'⟩ =
      C.sys.Φ (C.sU U) (diam C.sys.χ q (v : C.sys.I → C.K)) (n / q) from
        C.coefKL_latU hU hdU _]
  · rw [map_zero]

omit [IsTopologicalRing O] in
/-- The unary expansion `θ Θ_J` vanishes modulo two off the shells `J k²` (PROVED; tex
9725–9727, `θ ≡ 1` modulo two and the sieve of `Θ_J`). -/
theorem fourierUnary_off_mem {J n : ℕ} (hn : ∀ k : ℕ, n ≠ J * k ^ 2) :
    E.FourierUnary J n ∈ C.m := by
  unfold Lift.FourierUnary timesTheta
  rw [E.unary_off hn, zero_add]
  exact C.m.mul_mem_right _ C.two_mem

omit [IsTopologicalRing O] in
/-- **The determinant at Frobenius elements up to unary corrections** (PROVED; tex 9719–9727:
`d(Fr_r) = r ⟨r⟩` on the constituents, the diamond formula, and `r ψ_U(r) − 1 ∈ 𝔪`). -/
theorem det : (C.pre B hchi htyp).DetAtFrobenius (C.coeff B hchi htyp) := by
  intro U hU _
  refine ⟨subscripts U, fun j n => E.FourierUnary j n, ?_, fun j _ n hn =>
    C.fourierUnary_off_mem hn, fun r hr hrU σ hσ => ?_⟩
  · intro J hJ
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hJ
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (hU p (Finset.mem_powerset.mp hA hp)).1.ne_zero
  obtain ⟨t, hψ⟩ := C.psi_root hU hr hrU
  have hdiam := C.F_diam' hU hr hrU
  refine ⟨fun j => (r : O) * C.aJ U r j, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    have hz : ∀ j ∈ subscripts U, (r : O) * C.aJ U r j * E.FourierUnary j 0 = 0 := by
      intro j hj
      have hj0 : j ≠ 0 := by
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.prod_ne_zero_iff.mpr fun p hp =>
          (hU p (Finset.mem_powerset.mp hA hp)).1.ne_zero
      have h0 : E.FourierUnary j 0 = 0 := by
        unfold Lift.FourierUnary timesTheta
        rw [unary_zero_of_ne hj0]
        simp
      rw [h0, mul_zero]
    rw [Finset.sum_eq_zero hz]
    simp [coeff]
  have hsupp : C.vF U ∈ supp (C.sU U : Set C.sys.I) := C.forms_supp U hU
  have hodd : Odd r := hr.1.odd_of_ne_two fun h2 => by
    exact (hr.1.coprime_iff_not_dvd.mp hr.2) (h2 ▸ T.two_dvd)
  have hFU := C.pre_F_mem B hchi htyp U
  have hmem : dV C.sys.ρ σ (((C.pre B hchi htyp).F U : (C.pre B hchi htyp).Λ) : C.sys.I → C.K) -
      (((C.pre B hchi htyp).F U : (C.pre B hchi htyp).Λ) : C.sys.I → C.K) ∈
        EigenSystem.latU C.RU C.gens U :=
    Submodule.sub_mem _ (C.latU_d U σ hFU) hFU
  have key : C.coeff B hchi htyp n ((C.pre B hchi htyp).dL σ ((C.pre B hchi htyp).F U) -
        (C.pre B hchi htyp).F U) -
      ∑ j ∈ subscripts U, (r : O) * C.aJ U r j * E.FourierUnary j n =
      ((r : O) * C.ψU U r - 1) * C.coeff B hchi htyp n ((C.pre B hchi htyp).F U) := by
    apply C.integral_inclusion
    have hs : algebraMap O C.K (∑ j ∈ subscripts U,
          (r : O) * C.aJ U r j * E.FourierUnary j n) =
        (r : C.K) * ∑ j ∈ subscripts U,
          algebraMap O C.K (C.aJ U r j) * C.sys.Φ (C.sU U) (C.cJ j) n := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, map_mul, map_natCast, ← C.cJ_coeff U hU j hj n hn]
      ring
    rw [map_sub, hs, C.coeff_spec B hchi htyp hn, map_mul, map_sub, map_mul, map_one,
      map_natCast, C.coeff_spec B hchi htyp hn]
    change C.sys.coefKL (dV C.sys.ρ σ (((C.pre B hchi htyp).F U : (C.pre B hchi htyp).Λ) :
        C.sys.I → C.K) - (((C.pre B hchi htyp).F U : (C.pre B hchi htyp).Λ) :
        C.sys.I → C.K)) ⟨n, hn⟩ - _ =
      _ * C.sys.coefKL (((C.pre B hchi htyp).F U : (C.pre B hchi htyp).Λ) :
        C.sys.I → C.K) ⟨n, hn⟩
    rw [C.coefKL_latU hU hmem, C.coefKL_latU hU hFU, C.pre_F B hchi htyp hU,
      EigenSystem.dV_eq_diam (C.levelIn U hU) hsupp hr hrU hσ, hdiam]
    simp only [map_sub, map_smul, map_add, map_sum, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      Finset.sum_apply, smul_eq_mul]
    ring
  rw [key]
  exact C.m.mul_mem_right _ (C.odd_mul_root_sub_one_mem hodd hψ)

theorem closedD : ∀ (U : Finset ℕ) (n : ℕ) (v : GalQ),
    IsClosed {u : GalQ | C.coeff B hchi htyp n ((C.pre B hchi htyp).tL v
      ((C.pre B hchi htyp).dL u ((C.pre B hchi htyp).F U) - (C.pre B hchi htyp).F U)) ∈
        (C.pre B hchi htyp).m} := by
  intro U n v
  refine C.isClosed_coeff B hchi htyp U _ (fun u => C.latU_t U v
    (Submodule.sub_mem _ (C.latU_d U u (C.pre_F_mem B hchi htyp U))
      (C.pre_F_mem B hchi htyp U))) ?_ n
  exact C.cont_tV_right v (((C.cont_dV_left _)).sub continuous_const)

theorem closedT : ∀ (U : Finset ℕ) (n : ℕ) (g : GalQ),
    IsClosed {v : GalQ | C.coeff B hchi htyp n ((C.pre B hchi htyp).tL v
      ((C.pre B hchi htyp).dL g ((C.pre B hchi htyp).F U) - (C.pre B hchi htyp).F U)) ∈
        (C.pre B hchi htyp).m} := by
  intro U n g
  exact C.isClosed_coeff B hchi htyp U _ (fun v => C.latU_t U v
    (Submodule.sub_mem _ (C.latU_d U g (C.pre_F_mem B hchi htyp U))
      (C.pre_F_mem B hchi htyp U))) (C.cont_tV_left _) n

theorem closed : ∀ (U : Finset ℕ) (n : ℕ),
    IsClosed {x : GalQ × GalQ | C.coeff B hchi htyp n ((C.pre B hchi htyp).tL x.1
      ((C.pre B hchi htyp).tL x.2 ((C.pre B hchi htyp).F U))) ∈ (C.pre B hchi htyp).m} := by
  intro U n
  refine C.isClosed_coeff B hchi htyp U _ (fun x => C.latU_t U x.1
    (C.latU_t U x.2 (C.pre_F_mem B hchi htyp U))) ?_ n
  exact continuous_pi fun i => ((C.cont_trace i).comp continuous_fst).mul
    (((C.cont_trace i).comp continuous_snd).mul continuous_const)

open Classical in
/-- The divided form `H_U` at a valid set (zero elsewhere). -/
def Hf (E : Lift S) (δ : ℤ) (Wc : ℕ) (adm : ℕ → Prop) (U : Finset ℕ) : ℕ → O :=
  if h : Valid E δ Wc adm U then E.HU h.1 h.2 else 0

omit [IsTopologicalRing O] in
theorem coeff_forms : ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B → ∀ n, n ≠ 0 →
    C.coeff B hchi htyp n ((C.pre B hchi htyp).F U) = timesTheta (Hf E δ Wc adm U) n := by
  classical
  intro U hU _ n hn
  apply C.integral_inclusion
  rw [C.coeff_spec B hchi htyp hn, C.coefKL_latU hU (C.pre_F_mem B hchi htyp U),
    C.pre_F B hchi htyp hU]
  by_cases hv : Valid E δ Wc adm U
  · rw [C.forms U hU hv n hn, Hf, dite_eq_left hv]
    rfl
  · rw [C.vF_invalid hv, Hf, dite_eq_right hv]
    simp [timesTheta]

/-- **`two_fresh`** (PROVED from the Hecke laws, closedness and `TwoFreshEven`; tex
9712–9717, 9741–9745). -/
theorem two_fresh (h2 : TwoFreshEven E δ Wc adm) :
    ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B → ∀ g h,
      redExpOf (C.pre B hchi htyp).m (C.pre B hchi htyp).expand
        (latT (C.pre B hchi htyp).ρ (C.pre B hchi htyp).Λ (C.pre B hchi htyp).stable_t g
          (latT (C.pre B hchi htyp).ρ (C.pre B hchi htyp).Λ (C.pre B hchi htyp).stable_t h
            ((C.pre B hchi htyp).F U))) = 0 := by
  classical
  refine (C.pre B hchi htyp).two_fresh_of_hecke (C.coeff B hchi htyp) id
    (fun c => ⟨c, rfl⟩) (fun v n => ?_) (Hf E δ Wc adm) (C.coeff_forms B hchi htyp) ?_
    (C.hecke B hchi htyp) (C.closed B hchi htyp)
  · simp only [coeff, dite_eq_right n.2, LinearMap.comp_apply, LinearMap.proj_apply, id]
  · intro U _ _ n q r hn hq hr hne hqn hrn hqU hrU
    by_cases hv : Valid E δ Wc adm U
    · rw [Hf, dite_eq_left hv]
      exact h2 U hv hn hq hr hne hqn hrn hqU hrU
    · rw [Hf, dite_eq_right hv]
      simp [timesTheta]

/-- **`det_orbit`** (PROVED from the Hecke laws, the determinant at Frobenius elements and
closedness; tex 9712–9729). -/
theorem det_orbit : ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B → ∀ u v,
    redExpOf (C.pre B hchi htyp).m (C.pre B hchi htyp).expand
      (latD (C.pre B hchi htyp).ρ (C.pre B hchi htyp).Λ (C.pre B hchi htyp).stable_d u
        (latT (C.pre B hchi htyp).ρ (C.pre B hchi htyp).Λ (C.pre B hchi htyp).stable_t v
          ((C.pre B hchi htyp).F U))) =
      redExpOf (C.pre B hchi htyp).m (C.pre B hchi htyp).expand
        (latT (C.pre B hchi htyp).ρ (C.pre B hchi htyp).Λ (C.pre B hchi htyp).stable_t v
          ((C.pre B hchi htyp).F U)) :=
  (C.pre B hchi htyp).det_orbit_of_hecke (C.coeff B hchi htyp) id (fun c => ⟨c, rfl⟩)
    (fun v n => by
      simp only [coeff, dite_eq_right n.2, LinearMap.comp_apply, LinearMap.proj_apply, id])
    (C.hecke B hchi htyp) (C.det B hchi htyp) (C.closedD B hchi htyp) (C.closedT B hchi htyp)

/-- **The constituent core** (PROVED, definition). -/
def core (h2 : TwoFreshEven E δ Wc adm) : ConstituentCore T B chiType where
  toPreCore := C.pre B hchi htyp
  det_orbit := C.det_orbit B hchi htyp
  two_fresh := C.two_fresh B hchi htyp h2

variable (R₀ : Finset ℕ → ZMod 2) (ap : ℕ → ℤ)
  (hrad : TypeDetectsRadicals chiType T.m.primeFactors) (h2 : TwoFreshEven E δ Wc adm)

/-- **The constituent model of `θ H_U`** (PROVED, definition; `ConstituentCore.toModel`). -/
abbrev model : GaloisConstituentModel T R₀ ap B chiType :=
  (C.core B hchi htyp h2).toModel R₀ ap hrad

/-- **The Fourier data of the model** (definition): positive Fourier coordinates and the
coefficient-one reading. -/
def fourierData : FourierData (C.model B hchi htyp R₀ ap hrad h2) where
  index := id
  coeff := C.coeff B hchi htyp
  expand_coeff := fun v n => by
    simp only [coeff, dite_eq_right n.2, id]
    rfl
  integral_inclusion := C.integral_inclusion
  decode := C.decode
  decode_one := C.decode_one
  read_at_one := fun U v => by
    change C.decode (Ideal.Quotient.mk C.m ((C.pre B hchi htyp).expand v ⟨1, one_ne_zero⟩)) = _
    simp only [coeff, dite_eq_right one_ne_zero]
    rfl

/-- **The formwise Hecke law** (PROVED, `PreCore.formwiseHecke_of_hecke`). -/
theorem hhecke : (C.fourierData B hchi htyp R₀ ap hrad h2).FormwiseHecke :=
  (C.pre B hchi htyp).formwiseHecke_of_hecke (C.coeff B hchi htyp) (C.hecke B hchi htyp)

omit [TopologicalSpace O] [IsTopologicalRing O] in
/-- The divided form vanishes at index zero (PROVED from `Divisions.zero`). -/
theorem HU_zero {U : Finset ℕ} (h : Valid E δ Wc adm U) : E.HU h.1 h.2 0 = 0 := by
  have hraw : E.raw U 0 = 0 := by
    unfold Lift.raw
    induction (U.sort (· ≤ ·)) with
    | nil => exact h.1.zero
    | cons p V ih => simp [TL_cons, Odd.Top, divCoeff, ih]
  have hB : E.B h.1 h.2 0 = 0 :=
    (mul_eq_zero.mp (by rw [B_spec, hraw, mul_zero] :
      (2 : O) ^ (nU δ U).toNat * E.B h.1 h.2 0 = 0)).resolve_left (pow_ne_zero _ (by norm_num))
  have hu : ∀ j ∈ subscripts U, E.B h.1 h.2 j * E.unary j 0 = 0 := by
    intro j hj
    have hj0 : j ≠ 0 := by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        (S.good_prime p (h.2.2 p (Finset.mem_powerset.mp hA hp))).ne_zero
    rw [unary_zero_of_ne hj0, mul_zero]
  have h2' := HU_spec E h.1 h.2 0
  rw [hB, Finset.sum_eq_zero hu, sub_zero] at h2'
  exact (mul_eq_zero.mp h2').resolve_left two_ne_zero

/-- **The forms are realized by the lift** (PROVED): at every valid tested set within the
budget, the Fourier coefficients of `F_U` are those of `θ H_U` for the lift (tex 9672). -/
theorem hexp :
    ∀ (Dv : Divisions E δ Wc 2 adm) (U : Finset ℕ) (hu : Admissible S Wc U),
      (∀ p ∈ U, T.Good p) → U.card + 1 ≤ B → ∀ n,
        (C.fourierData B hchi htyp R₀ ap hrad h2).coeff n
          ((C.model B hchi htyp R₀ ap hrad h2).F U) = E.FourierF Dv hu n := by
  intro Dv U hu hU hUB n
  have hv : Valid E δ Wc adm U := ⟨Dv, hu⟩
  by_cases hn : n = 0
  · subst hn
    refine (C.coeff_zero B hchi htyp ((C.pre B hchi htyp).F U)).trans ?_
    unfold Lift.FourierF timesTheta
    simp [HU_zero hv]
  · change C.coeff B hchi htyp n ((C.pre B hchi htyp).F U) = _
    rw [C.coeff_forms B hchi htyp U hU hUB n hn, Hf, dite_eq_left hv]
    rfl

/-- **Unramifiedness of the constituents of the forms outside `U`** (PROVED from the
unramifiedness of the constituents outside their level, `EigenSystem.unram`, and their levels,
`levelIn`; tex 9524–9548). -/
theorem unr : ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B →
    ∃ Sx : Finset ℕ, ∀ q : ℕ, T.Good q → q ∉ U → q ∉ Sx →
      ∀ Q : Ideal Zbar, Q.IsMaximal → ((q : ℤ) : Zbar) ∈ Q →
        ∀ σ ∈ Q.inertia GalQ, ∀ g : GalQ, ∀ U' ⊆ U,
          tV (C.model B hchi htyp R₀ ap hrad h2).ρ (g * σ)
              ((C.model B hchi htyp R₀ ap hrad h2).F U' :
                (C.model B hchi htyp R₀ ap hrad h2).I → (C.model B hchi htyp R₀ ap hrad h2).K) =
            tV (C.model B hchi htyp R₀ ap hrad h2).ρ g
              ((C.model B hchi htyp R₀ ap hrad h2).F U') := by
  intro U _ _
  refine ⟨∅, fun q hq hqU _ Q hQ hqQ σ hσ g U' hU' => ?_⟩
  refine funext fun (i : C.sys.I) => ?_
  change tV C.sys.ρ (g * σ) (C.sys.formAt C.vF U') i = tV C.sys.ρ g (C.sys.formAt C.vF U') i
  by_cases h0 : C.sys.formAt C.vF U' i = 0
  · simp [tV_apply, h0]
  · have hql : q ∉ C.sys.level i := fun hm =>
      hqU (hU' (not_not.mp fun hn =>
        EigenSystem.not_mem_level (EigenSystem.gensAt_generators C.generators U').level
          (EigenSystem.formAt_supp C.generators C.vF_mem U') hq hn h0 hm))
    rw [tV_apply, tV_apply, map_mul, C.sys.unram i q hq hql Q hQ hqQ σ hσ, mul_one]

/-- **`N_U` is open within the budget** (PROVED, `ConstituentCore.N_isOpen`). -/
theorem nOpen : ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B →
    IsOpen ((C.model B hchi htyp R₀ ap hrad h2).N U : Set GalQ) :=
  fun U hU hB => (C.core B hchi htyp h2).N_isOpen U hU hB

end OddCoordData

/-- **The manuscript's local structure at the added primes** (tex 9754–9873), as
`MsEvenModel.MsLocalData`: the ramified constituents, the operator `U_p^{(2)}` with its Fourier
normalization at coefficient one, the old blocks prime to `p`, and the ramified eigenline
(Casselman 1973, Theorem 1; Carayol 1986, Théorème A; the character pairs on Eisenstein
blocks). -/
structure OddLocalData (C : OddCoordData T E δ Wc adm) where
  ram : Finset ℕ → ℕ → Set C.sys.I
  Up : Finset ℕ → ℕ → (C.sys.I → C.K) →ₗ[C.K] (C.sys.I → C.K)
  Up_supp : ∀ U, EigenSystem.GoodSet T U → ∀ p ∈ U, ∀ v ∈ supp (C.sU U : Set C.sys.I),
    Up U p v ∈ supp (C.sU U : Set C.sys.I)
  Up_one : ∀ U, EigenSystem.GoodSet T U → ∀ p ∈ U, ∀ v ∈ supp (C.sU U : Set C.sys.I),
    C.sys.Φ (C.sU U) (Up U p v) 1 = C.sys.Φ (C.sU U) v p
  Up_ram : ∀ U, EigenSystem.GoodSet T U → ∀ p ∈ U, ∀ v : C.sys.I → C.K,
    (∀ i, i ∉ (C.sU U : Set C.sys.I) ∩ ram U p → v i = 0) →
      ∀ i, i ∉ (C.sU U : Set C.sys.I) ∩ ram U p → Up U p v i = 0
  old : ∀ U, EigenSystem.GoodSet T U → ∀ p ∈ U, ∀ i ∈ (C.sU U : Set C.sys.I), i ∉ ram U p →
    p ∉ C.sys.level i
  line : ∀ U, EigenSystem.GoodSet T U → ∀ p ∈ U, ∀ i ∈ (C.sU U : Set C.sys.I) ∩ ram U p,
    ∃ lam : C.K, (∀ v ∈ supp (C.sU U : Set C.sys.I), Up U p v i = lam * v i) ∧
      ∀ Q : Ideal Zbar, Q.IsMaximal → ((p : ℤ) : Zbar) ∈ Q → ∀ τ ∈ Q.inertia GalQ,
        bitChar p τ = Multiplicative.ofAdd 1 → ∀ φ : GalQ, IsArithFrobAt ℤ φ Q →
        ∃ (b : GL (Fin 2) C.K) (mu : C.K),
          (↑(b * C.sys.ρ i τ * b⁻¹) : Matrix (Fin 2) (Fin 2) C.K) = diagonal ![1, -1] ∧
          (↑(b * C.sys.ρ i φ * b⁻¹) : Matrix (Fin 2) (Fin 2) C.K) = diagonal ![lam, mu]

namespace OddLocalData

variable [IsTopologicalRing O] {C : OddCoordData T E δ Wc adm} (Lc : OddLocalData C) (B : ℕ)
  {chiType : GalQ →* Multiplicative L} (hchi : OpenTypeKernel chiType)
  (htyp : IsTypeChar T chiType) (R₀ : Finset ℕ → ZMod 2) (ap : ℕ → ℤ)
  (hrad : TypeDetectsRadicals chiType T.m.primeFactors) (h2 : TwoFreshEven E δ Wc adm)

/-- **The local blocks at `(U, p)`** (PROVED, definition). -/
def blocks (U : Finset ℕ) (hU : EigenSystem.GoodSet T U) {p : ℕ} (hpU : p ∈ U)
    (P : LocalPair p) : LocalBlocks (C.model B hchi htyp R₀ ap hrad h2) U P where
  active := (C.sU U : Set C.sys.I)
  ramified := Lc.ram U p
  Up := Lc.Up U p
  supported := fun i hi => by
    change C.sys.formAt C.vF U i = 0
    have h := EigenSystem.formAt_supp (R := C.RU) C.generators C.vF_mem U
    rw [C.sAt_eq hU] at h
    exact h i hi
  preserves_ramified := Lc.Up_ram U hU p hpU
  old := fun i hi hr => by
    have hp := hU p hpU
    exact C.sys.unram i p hp (Lc.old U hU p hpU i hi hr) P.Q P.maximal P.above P.τ P.inertia
  newLine := fun i hi => by
    obtain ⟨lam, hUp, hloc⟩ := Lc.line U hU p hpU i hi
    obtain ⟨b, mu, hτ, hφ⟩ := hloc P.Q P.maximal P.above P.τ P.inertia P.flip P.φ P.frob
    exact ⟨b, lam, mu, hτ, hφ, fun v hv => hUp v hv⟩

/-- **`U_p^{(2)}` at coefficient one** on the local blocks (PROVED from `Up_one`). -/
theorem upAtOne (U : Finset ℕ) (hU : EigenSystem.GoodSet T U) {p : ℕ} (hpU : p ∈ U)
    (P : LocalPair p) (hp : p ≠ 0) :
    (C.fourierData B hchi htyp R₀ ap hrad h2).UpAtOne
      (Lc.blocks B hchi htyp R₀ ap hrad h2 U hU hpU P) hp := by
  intro v hv
  change C.sys.coefKL (Lc.Up U p v) ⟨1, one_ne_zero⟩ = C.sys.coefKL v ⟨p, hp⟩
  rw [EigenSystem.coefKL_supp (Lc.Up_supp U hU p hpU v hv), EigenSystem.coefKL_supp hv]
  exact Lc.Up_one U hU p hpU v hv

include Lc in
/-- **The local input** (PROVED). -/
theorem localInput : LocalInput (C.fourierData B hchi htyp R₀ ap hrad h2) :=
  fun U _ hpU hU _ P => ⟨Lc.blocks B hchi htyp R₀ ap hrad h2 U hU hpU P,
    Lc.upAtOne B hchi htyp R₀ ap hrad h2 U hU hpU P _⟩

end OddLocalData

end ZInQ.Manuscript.RC.Ms2Constituents.OddPkg
