import ZInQKernel.Contrib.OneProof.MsEvenModel.Coords

/-!
# The even constituent model: assembling `EvenCoords`

Manuscript `diophantine_zq.tex`, App F (tex 9638–9745). `MsCoordData.evenCoords` builds the first
stage `EvenDensity.EvenCoords` at every budget from the manuscript's constituent data (PROVED,
definition), with:

* `forms` from the coefficients of `θ H_U` (tex 9672);
* `hecke` from the printed Hecke trace at Frobenius elements on each constituent (`fourier_tV`);
* `det` from the printed determinant at Frobenius elements and the diamond formula (tex
  9719–9727): `(d(Fr_r) − 1) F_U = (r ψ_U(r) − 1) F_U + ∑_J r a_J(r) θ Θ_J`, with `r ψ_U(r) − 1 ∈ 𝔪`
  and `θ Θ_J ≡ Θ_J` supported modulo two on the shells `J k²`;
* `closedD`, `closedT`, `closed` from continuity of the representations and the closed embedding
  of the compact coefficient ring.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.PrintsArith
open NumberField

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {D : LabelData W} {G : GenuineEvenSource L hk S} {V : Place F}
  {H : PhaseScalarsAt G.P V} {hS : D.m₂.primeFactors = S}
  {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}

namespace MsCoordData

variable (M : MsCoordData D G V H hS hlow)

theorem cont_tV_left (w : M.sys.I → M.K) : Continuous fun g => tV M.sys.ρ g w :=
  continuous_pi fun i => (M.cont_trace i).mul continuous_const

theorem cont_dV_left (w : M.sys.I → M.K) : Continuous fun g => dV M.sys.ρ g w :=
  continuous_pi fun i => (M.cont_det i).mul continuous_const

theorem cont_tV_right {Y : Type*} [TopologicalSpace Y] (g : GalQ) {f : Y → M.sys.I → M.K}
    (hf : Continuous f) : Continuous fun y => tV M.sys.ρ g (f y) :=
  continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp hf)

theorem latU_t (U : Finset ℕ) (g : GalQ) {v : M.sys.I → M.K}
    (hv : v ∈ EigenSystem.latU M.RU M.gens U) :
    tV M.sys.ρ g v ∈ EigenSystem.latU M.RU M.gens U :=
  EigenSystem.latU_stable_t M.localRings M.integral_inclusion M.generators U g v hv

theorem latU_d (U : Finset ℕ) (g : GalQ) {v : M.sys.I → M.K}
    (hv : v ∈ EigenSystem.latU M.RU M.gens U) :
    dV M.sys.ρ g v ∈ EigenSystem.latU M.RU M.gens U :=
  EigenSystem.latU_stable_d M.localRings M.integral_inclusion M.generators U g v hv

/-- The pieces of the module containing `F_U` lie in the Hecke module of `U`. -/
theorem mem_latU_of_orbit (B : ℕ) {U : Finset ℕ} {v : (M.pre B).Λ}
    (hv : v ∈ insert ((M.pre B).F U) (Set.range (fun y => (M.pre B).tL y ((M.pre B).F U)) ∪
      Set.range (fun y => (M.pre B).dL y ((M.pre B).F U)))) :
    (v : M.sys.I → M.K) ∈ EigenSystem.latU M.RU M.gens U := by
  rcases hv with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact M.pre_F_mem B U
  · exact M.latU_t U y (M.pre_F_mem B U)
  · exact M.latU_d U y (M.pre_F_mem B U)

/-- **The Hecke laws at Frobenius elements** (PROVED from the printed trace of Frobenius on each
constituent and the weight-two coefficient formula, `EigenSystem.fourier_tV`). -/
theorem hecke (B : ℕ) : (M.pre B).HeckeAtFrobenius (M.coeff B) := by
  intro U hU _ q hq hqU σ hσ v hv
  have hg := EigenSystem.gensAt_generators M.generators U
  have hvU := M.mem_latU_of_orbit B hv
  have hdU := EigenSystem.heckeMod_diam hg hq hqU _ hvU
  have htU := M.latU_t U σ hvU
  let dv : (M.pre B).Λ := ⟨diam M.sys.χ q (v : M.sys.I → M.K),
    EigenSystem.latU_sub_lat U hdU⟩
  refine ⟨dv, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp [MsCoordData.coeff]
  apply M.integral_inclusion
  rw [M.coeff_spec B hn]
  change M.sys.coefKL (tV M.sys.ρ σ (v : M.sys.I → M.K)) ⟨n, hn⟩ = _
  rw [M.coefKL_latU hU htU, EigenSystem.fourier_tV (M.levelIn U hU) (M.latU_supp hU hvU) hq hqU
    hσ hn, map_add, M.coeff_spec B (mul_ne_zero hq.1.ne_zero hn), M.coefKL_latU hU hvU]
  split_ifs with hdvd
  · have hn' : n / q ≠ 0 := by
      obtain ⟨k, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ hq.1.pos]
      exact fun h => hn (by simp [h])
    rw [map_mul, map_natCast, M.coeff_spec B hn']
    rw [show M.sys.coefKL ((dv : (M.pre B).Λ) : M.sys.I → M.K) ⟨n / q, hn'⟩ =
      M.sys.Φ (M.sU U) (diam M.sys.χ q (v : M.sys.I → M.K)) (n / q) from M.coefKL_latU hU hdU _]
  · rw [map_zero]

/-- **The determinant at Frobenius elements up to unary corrections** (PROVED; tex 9719–9727:
`d(Fr_r) = r ⟨r⟩` on the constituents (printed determinant), the diamond formula, and
`r ψ_U(r) − 1 ∈ 𝔪`). -/
theorem det (B : ℕ) : (M.pre B).DetAtFrobenius (M.coeff B) := by
  intro U hU _
  refine ⟨ThetaCoeff.subscripts U, unary D G V H M.ι M.i, subscripts_pos hU, fun j _ n hn =>
    unary_off_mem M.ι M.i M.m M.two_mem hn, fun r hr hrU σ hσ => ?_⟩
  obtain ⟨t, hψ⟩ := M.psi_root hU hr hrU
  have hdiam := M.F_diam' hU hr hrU
  refine ⟨fun j => (r : M.O) * M.aJ U r j, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    have hz : ∀ j ∈ ThetaCoeff.subscripts U,
        (r : M.O) * M.aJ U r j * unary D G V H M.ι M.i j 0 = 0 :=
      fun j hj => by rw [unary_zero M.ι M.i (subscripts_pos hU j hj), mul_zero]
    rw [Finset.sum_eq_zero hz]
    simp [MsCoordData.coeff]
  have hsupp : M.vF U ∈ supp (M.sU U : Set M.sys.I) := M.forms_supp U hU
  have hodd : Odd r := hr.1.odd_of_ne_two fun h2 => by
    have h2m : 2 ∣ D.m₂ := dvd_trans (by decide : 2 ∣ (8 : ℕ)) D.eight₂
    exact (hr.1.coprime_iff_not_dvd.mp hr.2) (h2 ▸ h2m)
  have hFU := M.pre_F_mem B U
  have hmem : dV M.sys.ρ σ (((M.pre B).F U : (M.pre B).Λ) : M.sys.I → M.K) -
      (((M.pre B).F U : (M.pre B).Λ) : M.sys.I → M.K) ∈ EigenSystem.latU M.RU M.gens U :=
    Submodule.sub_mem _ (M.latU_d U σ hFU) hFU
  have key : M.coeff B n ((M.pre B).dL σ ((M.pre B).F U) - (M.pre B).F U) -
      ∑ j ∈ ThetaCoeff.subscripts U, (r : M.O) * M.aJ U r j * unary D G V H M.ι M.i j n =
      ((r : M.O) * M.ψU U r - 1) * M.coeff B n ((M.pre B).F U) := by
    apply M.integral_inclusion
    have hs : algebraMap M.O M.K (∑ j ∈ ThetaCoeff.subscripts U,
          (r : M.O) * M.aJ U r j * unary D G V H M.ι M.i j n) =
        (r : M.K) * ∑ j ∈ ThetaCoeff.subscripts U,
          algebraMap M.O M.K (M.aJ U r j) * M.sys.Φ (M.sU U) (M.cJ j) n := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, map_mul, map_natCast, ← M.cJ_coeff U hU j hj n hn]
      ring
    rw [map_sub, hs, M.coeff_spec B hn, map_mul, map_sub, map_mul, map_one, map_natCast,
      M.coeff_spec B hn]
    change M.sys.coefKL (dV M.sys.ρ σ (((M.pre B).F U : (M.pre B).Λ) : M.sys.I → M.K) -
      (((M.pre B).F U : (M.pre B).Λ) : M.sys.I → M.K)) ⟨n, hn⟩ - _ =
      _ * M.sys.coefKL (((M.pre B).F U : (M.pre B).Λ) : M.sys.I → M.K) ⟨n, hn⟩
    rw [M.coefKL_latU hU hmem, M.coefKL_latU hU hFU, M.pre_F B hU,
      EigenSystem.dV_eq_diam (M.levelIn U hU) hsupp hr hrU hσ, hdiam]
    simp only [map_sub, map_smul, map_add, map_sum, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      Finset.sum_apply, smul_eq_mul]
    ring
  rw [key]
  exact M.m.mul_mem_right _ (M.odd_mul_root_sub_one_mem hodd hψ)

theorem expand_coeff (B : ℕ) (v : (M.pre B).Λ) (n : PosIndex) :
    (M.pre B).expand v n = M.coeff B n v := by
  simp only [MsCoordData.coeff, dif_neg n.2, LinearMap.comp_apply, LinearMap.proj_apply]

theorem read_at_one (B : ℕ) (U : Finset ℕ) (v : (M.pre B).Λ) :
    (M.pre B).read U (redExpOf (M.pre B).m (M.pre B).expand v) =
      M.decode (Ideal.Quotient.mk (M.pre B).m (M.coeff B 1 v)) := by
  rw [← M.expand_coeff B v ⟨1, one_ne_zero⟩]
  rfl

theorem coeff_forms (B : ℕ) : ∀ U : Finset ℕ, (∀ p ∈ U, D.T₂.Good p) → U.card + 1 ≤ B → ∀ n, n ≠ 0 →
    M.coeff B n ((M.pre B).F U) =
      ThetaCoeff.timesTheta (evenHOf (mappedHyp D G V H hS hlow M.ι) M.i U) n := by
  intro U hU _ n hn
  apply M.integral_inclusion
  rw [M.coeff_spec B hn, M.coefKL_latU hU (M.pre_F_mem B U), M.pre_F B hU, M.forms U hU n hn]

theorem closedD (B : ℕ) : ∀ (U : Finset ℕ) (n : ℕ) (v : GalQ),
    IsClosed {u : GalQ | M.coeff B n ((M.pre B).tL v ((M.pre B).dL u ((M.pre B).F U) -
      (M.pre B).F U)) ∈ (M.pre B).m} := by
  intro U n v
  refine M.isClosed_coeff B U _ (fun u => M.latU_t U v
    (Submodule.sub_mem _ (M.latU_d U u (M.pre_F_mem B U)) (M.pre_F_mem B U))) ?_ n
  exact M.cont_tV_right v (((M.cont_dV_left _)).sub continuous_const)

theorem closedT (B : ℕ) : ∀ (U : Finset ℕ) (n : ℕ) (g : GalQ),
    IsClosed {v : GalQ | M.coeff B n ((M.pre B).tL v ((M.pre B).dL g ((M.pre B).F U) -
      (M.pre B).F U)) ∈ (M.pre B).m} := by
  intro U n g
  exact M.isClosed_coeff B U _ (fun v => M.latU_t U v
    (Submodule.sub_mem _ (M.latU_d U g (M.pre_F_mem B U)) (M.pre_F_mem B U)))
    (M.cont_tV_left _) n

theorem closed (B : ℕ) : ∀ (U : Finset ℕ) (n : ℕ),
    IsClosed {x : GalQ × GalQ |
      M.coeff B n ((M.pre B).tL x.1 ((M.pre B).tL x.2 ((M.pre B).F U))) ∈ (M.pre B).m} := by
  intro U n
  refine M.isClosed_coeff B U _ (fun x => M.latU_t U x.1 (M.latU_t U x.2 (M.pre_F_mem B U))) ?_ n
  exact continuous_pi fun i => ((M.cont_trace i).comp continuous_fst).mul
    (((M.cont_trace i).comp continuous_snd).mul continuous_const)

/-- **The first stage `EvenCoords` at every budget** (PROVED, definition): the constituent model
of `θ H_U` built from the manuscript's constituent data. -/
def evenCoords (B : ℕ) : EvenCoords D G V H hS hlow B where
  pre := M.pre B
  charZero := M.czK
  maximal := M.maximal
  ι := M.ι
  index := id
  index_surj := fun c => ⟨c, rfl⟩
  coeff := M.coeff B
  expand_coeff := M.expand_coeff B
  integral_inclusion := M.integral_inclusion
  decode := M.decode
  decode_one := M.decode_one
  read_at_one := M.read_at_one B
  i := M.i
  forms := M.coeff_forms B
  hecke := M.hecke B
  det := M.det B
  closedD := M.closedD B
  closedT := M.closedT B
  closed := M.closed B

end MsCoordData

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
