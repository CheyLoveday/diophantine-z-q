import ZInQKernel.Contrib.OneProof.IwasawaLimitConeDataActivePow

/-!
# Lane L3, edition 8: approximate identifications

At old bad primes a Frobenius-stable splitting of the torsion need not exist. Instead of
isomorphisms onto a product, this file accepts maps of systems `f_n : H_n → C_n` whose kernels and
cokernels are killed by `2^k` (`k` independent of `n`).

Generic (namespace `ZInQ.Manuscript.RC.IwasawaLimit`), for a map of systems `f` with `H_n` finite:
* `apx_lim_exact`: `lim H → lim C → lim (C_n ⧸ range f_n)` is exact (Mittag-Leffler, lane L3a);
* `apx_ker_two_pow`: `ker (lim f)` is killed by `2^k`;
* `apx_two_pow_range`: `2^k • y ∈ range (lim f)` for every `y ∈ lim C`;
* `apx_baseChange_injective`, `apx_baseChange_surjective`, `apxBaseChangeEquiv`:
  `R ⊗ lim f : R ⊗ lim H ≃ₗ[R] R ⊗ lim C` for a flat `O`-algebra `R` with `2` a unit.

Cone data (namespace `ZInQ.Manuscript.RC.Even`):
* `coneKerLimEquiv`, `coneCokLimEquiv`: `lim_n (∀ q, ker/coker ψ_{q,n}) ≃ ∀ q, ker/coker ψ q`;
* `coneKerEquivApprox`, `coneCokEquivApprox`: `R ⊗ lim H^i ≃ₗ[R] ∀ q, ker/coker (R ⊗ ψ q)`;
* `K16ConeData.ofEtaleApprox`, `K16ConeData.ofEtaleCycApprox`;
* the product form is the special case `f = projection` (kernel `E`, cokernel `0`):
  `fstOne_isSeqHom`, `fstOne_ker`, `fstOne_cok` (and the `Two` versions), and
  `K16ConeData.ofEtaleWithActivePow_eq_approx`, `K16ConeData.ofEtaleCycWithActivePow_eq_approx`.
-/

noncomputable section

open TensorProduct AlgebraicGeometry CategoryTheory
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16Finiteness

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u v

section Approx

variable {O : Type u} [CommRing O] {H C : ℕ → Type v} [∀ n, AddCommGroup (H n)]
  [∀ n, Module O (H n)] [∀ n, AddCommGroup (C n)] [∀ n, Module O (C n)]
  (pH : ∀ n, H (n + 1) →ₗ[O] H n) (pC : ∀ n, C (n + 1) →ₗ[O] C n) (f : ∀ n, H n →ₗ[O] C n)
  (hf : IsSeqHom pH pC f)

/-- The cokernels of `f`. -/
abbrev apxCokFam (n : ℕ) : Type v := C n ⧸ LinearMap.range (f n)

include hf in
theorem apx_range_le (n : ℕ) :
    LinearMap.range (f (n + 1)) ≤ (LinearMap.range (f n)).comap (pC n) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨pH n x, hf n x⟩

/-- The transition maps of the cokernels. -/
def apxCokTrans (n : ℕ) : apxCokFam f (n + 1) →ₗ[O] apxCokFam f n :=
  Submodule.mapQ _ _ (pC n) (apx_range_le pH pC f hf n)

/-- The projections to the cokernels. -/
def apxCokMk (n : ℕ) : C n →ₗ[O] apxCokFam f n := (LinearMap.range (f n)).mkQ

theorem apxCokMk_isSeqHom : IsSeqHom pC (apxCokTrans pH pC f hf) (apxCokMk f) :=
  fun _ _ => rfl

/-- **Exactness of the limit at `lim C`** (finite `H_n`, Mittag-Leffler). -/
theorem apx_lim_exact (hfin : ∀ n, Finite (H n)) :
    Function.Exact (seqLimMap pH pC f hf)
      (seqLimMap pC (apxCokTrans pH pC f hf) (apxCokMk f) (apxCokMk_isSeqHom pH pC f hf)) :=
  seqLim_exact_of_finite (A := H) (B := C) (C := apxCokFam f) pH pC (apxCokTrans pH pC f hf) f
    (apxCokMk f) hf (apxCokMk_isSeqHom pH pC f hf) hfin
    (fun n => LinearMap.exact_map_mkQ_range (f n))

/-- `ker (lim f)` is killed by `2^k`. -/
theorem apx_ker_two_pow (k : ℕ) (hker : ∀ n x, f n x = 0 → (2 ^ k : ℕ) • x = 0)
    (z : LinearMap.ker (seqLimMap pH pC f hf)) : (2 ^ k : ℕ) • z = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext n
  have hz : f n (((z : seqLim pH) : ∀ n, H n) n) = 0 :=
    congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp z.2)) n
  exact hker n _ hz

/-- `2^k • y` lies in the range of `lim f`. -/
theorem apx_two_pow_range (hfin : ∀ n, Finite (H n)) (k : ℕ)
    (hcok : ∀ n y, ∃ x, f n x = (2 ^ k : ℕ) • y) (y : seqLim pC) :
    ∃ x, seqLimMap pH pC f hf x = (2 ^ k : ℕ) • y := by
  have h0 : seqLimMap pC (apxCokTrans pH pC f hf) (apxCokMk f) (apxCokMk_isSeqHom pH pC f hf)
      ((2 ^ k : ℕ) • y) = 0 := by
    apply Subtype.ext
    funext n
    obtain ⟨x, hx⟩ := hcok n (((y : seqLim pC) : ∀ n, C n) n)
    change (LinearMap.range (f n)).mkQ ((2 ^ k : ℕ) • ((y : seqLim pC) : ∀ n, C n) n) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, hx⟩
  exact (apx_lim_exact pH pC f hf hfin ((2 ^ k : ℕ) • y)).mp h0

variable (R : Type) [CommRing R] [Algebra O R]

theorem apx_baseChange_injective [Module.Flat O R] (h2 : IsUnit (2 : R)) (k : ℕ)
    (hker : ∀ n x, f n x = 0 → (2 ^ k : ℕ) • x = 0) :
    Function.Injective ((seqLimMap pH pC f hf).baseChange R) := by
  have h0 := LinearMap.exact_subtype_ker_map (seqLimMap pH pC f hf)
  have hex := Module.Flat.lTensor_exact (R := O) R (N := ↥(LinearMap.ker (seqLimMap pH pC f hf)))
    (N' := ↥(seqLim pH)) (N'' := ↥(seqLim pC)) h0
  rw [injective_iff_map_eq_zero]
  intro t ht
  have ht' : (seqLimMap pH pC f hf).lTensor R t = 0 := ht
  obtain ⟨s, rfl⟩ := (hex t).mp ht'
  have hs := tensor_eq_zero_of_two_pow_nsmul (O := O) R h2 k
    (L := ↥(LinearMap.ker (seqLimMap pH pC f hf))) (apx_ker_two_pow pH pC f hf k hker) s
  rw [hs, map_zero]

theorem apx_baseChange_surjective (hfin : ∀ n, Finite (H n)) (h2 : IsUnit (2 : R)) (k : ℕ)
    (hcok : ∀ n y, ∃ x, f n x = (2 ^ k : ℕ) • y) :
    Function.Surjective ((seqLimMap pH pC f hf).baseChange R) := by
  obtain ⟨c, hc⟩ := h2
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul r y =>
    obtain ⟨x, hx⟩ := apx_two_pow_range pH pC f hf hfin k hcok y
    refine ⟨(((c⁻¹ : Rˣ) : R) ^ k * r) ⊗ₜ x, ?_⟩
    rw [LinearMap.baseChange_tmul, hx, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow, ← hc, Units.mul_inv,
      one_pow, one_mul]
  | add a b ha hb =>
    obtain ⟨xa, rfl⟩ := ha
    obtain ⟨xb, rfl⟩ := hb
    exact ⟨xa + xb, map_add _ _ _⟩

/-- **The approximate identification becomes an isomorphism after `R ⊗ lim`.** -/
def apxBaseChangeEquiv [Module.Flat O R] (hfin : ∀ n, Finite (H n)) (h2 : IsUnit (2 : R))
    (k : ℕ) (hker : ∀ n x, f n x = 0 → (2 ^ k : ℕ) • x = 0)
    (hcok : ∀ n y, ∃ x, f n x = (2 ^ k : ℕ) • y) :
    R ⊗[O] seqLim pH ≃ₗ[R] R ⊗[O] seqLim pC :=
  LinearEquiv.ofBijective ((seqLimMap pH pC f hf).baseChange R)
    ⟨apx_baseChange_injective pH pC f hf R h2 k hker,
      apx_baseChange_surjective pH pC f hf R hfin h2 k hcok⟩

theorem apxBaseChangeEquiv_apply [Module.Flat O R] (hfin : ∀ n, Finite (H n))
    (h2 : IsUnit (2 : R)) (k : ℕ) (hker : ∀ n x, f n x = 0 → (2 ^ k : ℕ) • x = 0)
    (hcok : ∀ n y, ∃ x, f n x = (2 ^ k : ℕ) • y) (t : R ⊗[O] seqLim pH) :
    apxBaseChangeEquiv pH pC f hf R hfin h2 k hker hcok t =
      (seqLimMap pH pC f hf).baseChange R t :=
  rfl

end Approx

end ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript.RC.IwasawaLimit

section LimEquiv

variable {O : Type} [CommRing O] {ι : Type} (Wq : ι → Type)
  [∀ q, AddCommGroup (Wq q)] [∀ q, Module O (Wq q)] (ψ : ∀ q, Wq q →ₗ[O] Wq q)
  (V : ι → ℕ → Type) [∀ q n, AddCommGroup (V q n)] [∀ q n, Module O (V q n)]
  (v : ∀ q n, V q (n + 1) →ₗ[O] V q n) (ψn : ∀ q n, V q n →ₗ[O] V q n)
  (hψn : ∀ q, IsSeqHom (v q) (v q) (ψn q))
  (κ : ∀ q, Wq q ≃ₗ[O] seqLim (v q))
  (hκ : ∀ q x, κ q (ψ q x) = seqLimMap (v q) (v q) (ψn q) (hψn q) (κ q x))

/-- `lim_n (∀ q, ker ψ_{q,n}) ≃ ∀ q, ker ψ q`. -/
def coneKerLimEquiv :
    seqLim (A := fun n => ∀ q, LinearMap.ker (ψn q n))
        (piTrans (P := fun q n => LinearMap.ker (ψn q n))
          fun q => kerTrans (v q) (ψn q) (hψn q)) ≃ₗ[O] ∀ q, LinearMap.ker (ψ q) :=
  (seqLimPiEquiv (P := fun q n => LinearMap.ker (ψn q n))
      fun q => kerTrans (v q) (ψn q) (hψn q)).trans
    (LinearEquiv.piCongrRight fun q => coneKerκ Wq ψ V v ψn hψn κ hκ q).symm

/-- `lim_n (∀ q, coker ψ_{q,n}) ≃ ∀ q, coker ψ q` (finite levels). -/
def coneCokLimEquiv (hfin : ∀ q n, Finite (V q n)) :
    seqLim (A := fun n => ∀ q, cokFam (ψn q) n)
        (piTrans (P := fun q n => cokFam (ψn q) n)
          fun q => cokTrans (v q) (ψn q) (hψn q)) ≃ₗ[O] ∀ q, Wq q ⧸ LinearMap.range (ψ q) :=
  (seqLimPiEquiv (P := fun q n => cokFam (ψn q) n)
      fun q => cokTrans (v q) (ψn q) (hψn q)).trans
    (LinearEquiv.piCongrRight fun q => coneCokκ Wq ψ V v ψn hψn κ hκ hfin q).symm

end LimEquiv

section ApproxCone

variable {O : Type} [CommRing O] (R : Type) [CommRing R] [Algebra O R] [Module.Flat O R]
  (T : K16Tower.{0, 0} O) {ι : Type} [Fintype ι] [DecidableEq ι] (Wq : ι → Type)
  [∀ q, AddCommGroup (Wq q)] [∀ q, Module O (Wq q)] (ψ : ∀ q, Wq q →ₗ[O] Wq q)
  (V : ι → ℕ → Type) [∀ q n, AddCommGroup (V q n)] [∀ q n, Module O (V q n)]
  (v : ∀ q n, V q (n + 1) →ₗ[O] V q n) (ψn : ∀ q n, V q n →ₗ[O] V q n)
  (hψn : ∀ q, IsSeqHom (v q) (v q) (ψn q))
  (κ : ∀ q, Wq q ≃ₗ[O] seqLim (v q))
  (hκ : ∀ q x, κ q (ψ q x) = seqLimMap (v q) (v q) (ψn q) (hψn q) (κ q x))

/-- **`R ⊗ lim H¹ ≃ ∀ q, ker (R ⊗ ψ q)` from an approximate identification.** -/
def coneKerEquivApprox
    (f1 : ∀ n, (T.E n).Hc1 →ₗ[O] ∀ q, LinearMap.ker (ψn q n))
    (hf1 : IsSeqHom T.pHc1 (piTrans (P := fun q n => LinearMap.ker (ψn q n))
      fun q => kerTrans (v q) (ψn q) (hψn q)) f1)
    (hfinH1 : ∀ n, Finite (T.E n).Hc1) (h2 : IsUnit (2 : R)) (k : ℕ)
    (hker1 : ∀ n x, f1 n x = 0 → (2 ^ k : ℕ) • x = 0)
    (hcok1 : ∀ n y, ∃ x, f1 n x = (2 ^ k : ℕ) • y) :
    R ⊗[O] T.limHc1 ≃ₗ[R] ∀ q, LinearMap.ker ((ψ q).baseChange R) :=
  apxBaseChangeEquiv (H := fun n => (T.E n).Hc1) (C := fun n => ∀ q, LinearMap.ker (ψn q n))
      T.pHc1 _ f1 hf1 R hfinH1 h2 k hker1 hcok1 ≪≫ₗ
    (coneKerLimEquiv Wq ψ V v ψn hψn κ hκ).baseChange O R _ _ ≪≫ₗ baseChangePiKerEquiv R Wq ψ

/-- **`R ⊗ lim H² ≃ ∀ q, coker (R ⊗ ψ q)` from an approximate identification.** -/
def coneCokEquivApprox (hfin : ∀ q n, Finite (V q n))
    (f2 : ∀ n, (T.E n).Hc2 →ₗ[O] ∀ q, cokFam (ψn q) n)
    (hf2 : IsSeqHom T.pHc2 (piTrans (P := fun q n => cokFam (ψn q) n)
      fun q => cokTrans (v q) (ψn q) (hψn q)) f2)
    (hfinH2 : ∀ n, Finite (T.E n).Hc2) (h2 : IsUnit (2 : R)) (k : ℕ)
    (hker2 : ∀ n x, f2 n x = 0 → (2 ^ k : ℕ) • x = 0)
    (hcok2 : ∀ n y, ∃ x, f2 n x = (2 ^ k : ℕ) • y) :
    R ⊗[O] T.limHc2 ≃ₗ[R] ∀ q, (R ⊗[O] Wq q) ⧸ LinearMap.range ((ψ q).baseChange R) :=
  apxBaseChangeEquiv (H := fun n => (T.E n).Hc2) (C := fun n => ∀ q, cokFam (ψn q) n)
      T.pHc2 _ f2 hf2 R hfinH2 h2 k hker2 hcok2 ≪≫ₗ
    (coneCokLimEquiv Wq ψ V v ψn hψn κ hκ hfin).baseChange O R _ _ ≪≫ₗ
    baseChangePiCokEquiv R Wq ψ

/-! ### The product form as the special case `f = projection` -/

omit [Fintype ι] [DecidableEq ι] in
theorem fstOne_isSeqHom (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module O (E1 n)]
    (pE1 : ∀ n, E1 (n + 1) →ₗ[O] E1 n)
    (eOne : ∀ n, (T.E n).Hc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψn q n)) × E1 n)
    (heOne : ∀ n x, eOne n (T.pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (ψn q n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (ψn q n))
          fun q => kerTrans (v q) (ψn q) (hψn q)) pE1 n (eOne (n + 1) x)) :
    IsSeqHom T.pHc1 (piTrans (P := fun q n => LinearMap.ker (ψn q n))
      fun q => kerTrans (v q) (ψn q) (hψn q))
      (fun n => LinearMap.fst O _ _ ∘ₗ (eOne n).toLinearMap) := by
  intro n x
  change (eOne n (T.pHc1 n x)).1 = _
  rw [heOne]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem fstOne_ker (k : ℕ) (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module O (E1 n)]
    (hE1 : ∀ n (z : E1 n), (2 ^ k : ℕ) • z = 0)
    (eOne : ∀ n, (T.E n).Hc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψn q n)) × E1 n) :
    ∀ n x, (LinearMap.fst O _ _ ∘ₗ (eOne n).toLinearMap) x = 0 → (2 ^ k : ℕ) • x = 0 := by
  intro n x hx
  have hx' : (eOne n x).1 = 0 := hx
  apply (eOne n).injective
  rw [map_nsmul, map_zero]
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, hx', smul_zero, Prod.fst_zero]
  · rw [Prod.smul_snd, Prod.snd_zero]
    exact hE1 n _

omit [Fintype ι] [DecidableEq ι] in
theorem fstOne_cok (k : ℕ) (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module O (E1 n)]
    (eOne : ∀ n, (T.E n).Hc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψn q n)) × E1 n) :
    ∀ n y, ∃ x, (LinearMap.fst O _ _ ∘ₗ (eOne n).toLinearMap) x = (2 ^ k : ℕ) • y := by
  intro n y
  refine ⟨(eOne n).symm ((2 ^ k : ℕ) • y, 0), ?_⟩
  change ((eOne n) ((eOne n).symm ((2 ^ k : ℕ) • y, 0))).1 = _
  rw [LinearEquiv.apply_symm_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem fstTwo_isSeqHom (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)] [∀ n, Module O (E2 n)]
    (pE2 : ∀ n, E2 (n + 1) →ₗ[O] E2 n)
    (eTwo : ∀ n, (T.E n).Hc2 ≃ₗ[O] (∀ q, cokFam (ψn q) n) × E2 n)
    (heTwo : ∀ n x, eTwo n (T.pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (ψn q) n) (B := E2)
        (piTrans (P := fun q n => cokFam (ψn q) n)
          fun q => cokTrans (v q) (ψn q) (hψn q)) pE2 n (eTwo (n + 1) x)) :
    IsSeqHom T.pHc2 (piTrans (P := fun q n => cokFam (ψn q) n)
      fun q => cokTrans (v q) (ψn q) (hψn q))
      (fun n => LinearMap.fst O _ _ ∘ₗ (eTwo n).toLinearMap) := by
  intro n x
  change (eTwo n (T.pHc2 n x)).1 = _
  rw [heTwo]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem fstTwo_ker (k : ℕ) (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)] [∀ n, Module O (E2 n)]
    (hE2 : ∀ n (z : E2 n), (2 ^ k : ℕ) • z = 0)
    (eTwo : ∀ n, (T.E n).Hc2 ≃ₗ[O] (∀ q, cokFam (ψn q) n) × E2 n) :
    ∀ n x, (LinearMap.fst O _ _ ∘ₗ (eTwo n).toLinearMap) x = 0 → (2 ^ k : ℕ) • x = 0 := by
  intro n x hx
  have hx' : (eTwo n x).1 = 0 := hx
  apply (eTwo n).injective
  rw [map_nsmul, map_zero]
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, hx', smul_zero, Prod.fst_zero]
  · rw [Prod.smul_snd, Prod.snd_zero]
    exact hE2 n _

omit [Fintype ι] [DecidableEq ι] in
theorem fstTwo_cok (k : ℕ) (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)] [∀ n, Module O (E2 n)]
    (eTwo : ∀ n, (T.E n).Hc2 ≃ₗ[O] (∀ q, cokFam (ψn q) n) × E2 n) :
    ∀ n y, ∃ x, (LinearMap.fst O _ _ ∘ₗ (eTwo n).toLinearMap) x = (2 ^ k : ℕ) • y := by
  intro n y
  refine ⟨(eTwo n).symm ((2 ^ k : ℕ) • y, 0), ?_⟩
  change ((eTwo n) ((eTwo n).symm ((2 ^ k : ℕ) • y, 0))).1 = _
  rw [LinearEquiv.apply_symm_apply]

/-- The product-form `R`-identification for `H¹` equals the approximate one with `f = fst ∘ eOne`. -/
theorem coneKerEquivActivePow_eq_approx (hfinH1 : ∀ n, Finite (T.E n).Hc1)
    (h2 : IsUnit (2 : R)) (k : ℕ)
    (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module O (E1 n)]
    (pE1 : ∀ n, E1 (n + 1) →ₗ[O] E1 n) (hE1 : ∀ n (z : E1 n), (2 ^ k : ℕ) • z = 0)
    (eOne : ∀ n, (T.E n).Hc1 ≃ₗ[O] (∀ q, LinearMap.ker (ψn q n)) × E1 n)
    (heOne : ∀ n x, eOne n (T.pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (ψn q n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (ψn q n))
          fun q => kerTrans (v q) (ψn q) (hψn q)) pE1 n (eOne (n + 1) x)) :
    coneKerEquivActivePow R T Wq ψ (coneE₃ActivePow T Wq ψ V v ψn hψn κ hκ E1 pE1 eOne heOne) k
        (seqLim_two_pow_nsmul pE1 k hE1) h2 =
      coneKerEquivApprox R T Wq ψ V v ψn hψn κ hκ
        (fun n => LinearMap.fst O _ _ ∘ₗ (eOne n).toLinearMap)
        (fstOne_isSeqHom T V v ψn hψn E1 pE1 eOne heOne) hfinH1 h2 k
        (fstOne_ker T V ψn k E1 hE1 eOne) (fstOne_cok T V ψn k E1 eOne) := by
  apply LinearEquiv.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The product-form `R`-identification for `H²` equals the approximate one with `f = fst ∘ eTwo`. -/
theorem coneCokEquivActivePow_eq_approx (hfin : ∀ q n, Finite (V q n))
    (hfinH2 : ∀ n, Finite (T.E n).Hc2) (h2 : IsUnit (2 : R)) (k : ℕ)
    (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)] [∀ n, Module O (E2 n)]
    (pE2 : ∀ n, E2 (n + 1) →ₗ[O] E2 n) (hE2 : ∀ n (z : E2 n), (2 ^ k : ℕ) • z = 0)
    (eTwo : ∀ n, (T.E n).Hc2 ≃ₗ[O] (∀ q, cokFam (ψn q) n) × E2 n)
    (heTwo : ∀ n x, eTwo n (T.pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (ψn q) n) (B := E2)
        (piTrans (P := fun q n => cokFam (ψn q) n)
          fun q => cokTrans (v q) (ψn q) (hψn q)) pE2 n (eTwo (n + 1) x)) :
    coneCokEquivActivePow R T Wq ψ
        (coneE₆ActivePow T Wq ψ V v ψn hψn κ hκ hfin E2 pE2 eTwo heTwo) k
        (seqLim_two_pow_nsmul pE2 k hE2) h2 =
      coneCokEquivApprox R T Wq ψ V v ψn hψn κ hκ hfin
        (fun n => LinearMap.fst O _ _ ∘ₗ (eTwo n).toLinearMap)
        (fstTwo_isSeqHom T V v ψn hψn E2 pE2 eTwo heTwo) hfinH2 h2 k
        (fstTwo_ker T V ψn k E2 hE2 eTwo) (fstTwo_cok T V ψn k E2 eTwo) := by
  apply LinearEquiv.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end ApproxCone

section EtaleApprox

variable (K : Type) [Field K] [NumberField K] (M : ℕ) {X : ℕ → EtaleAb (k16U K M)}
  {τ : ∀ n, X (n + 1) ⟶ X n} {act : ∀ n, cycLevel n →+* End (X n)}
  (hc : IsCompatAction cycTransition X τ act)

/-- **`K16ConeData.ofEtale` with approximate identifications.** `f1 n`, `f2 n` are maps of
systems from `H^i(RΓ(Y, B_n))` to the level cones, with kernels and cokernels killed by `2^k`;
the `H^i(RΓ(Y, B_n))` are finite. -/
def K16ConeData.ofEtaleApprox (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R)) (k : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (Wq : ι → Type) [∀ q, AddCommGroup (Wq q)]
    [∀ q, Module cycIwasawaRing (Wq q)] [∀ q, Module.Free cycIwasawaRing (Wq q)]
    [∀ q, Module.Finite cycIwasawaRing (Wq q)] (ψ : ∀ q, Wq q →ₗ[cycIwasawaRing] Wq q)
    (hφ : ∀ q, Function.Injective ((ψ q).baseChange R))
    (V : ι → ℕ → Type) [∀ q n, AddCommGroup (V q n)] [∀ q n, Module cycIwasawaRing (V q n)]
    (v : ∀ q n, V q (n + 1) →ₗ[cycIwasawaRing] V q n)
    (ψn : ∀ q n, V q n →ₗ[cycIwasawaRing] V q n) (hψn : ∀ q, IsSeqHom (v q) (v q) (ψn q))
    (hfin : ∀ q n, Finite (V q n))
    (κ : ∀ q, Wq q ≃ₗ[cycIwasawaRing] seqLim (v q))
    (hκ : ∀ q x, κ q (ψ q x) = seqLimMap (v q) (v q) (ψn q) (hψn q) (κ q x))
    (hfinH1 : ∀ n, Finite ((katoK16LamTower K M hc).E n).Hc1)
    (f1 : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 →ₗ[cycIwasawaRing]
      ∀ q, LinearMap.ker (ψn q n))
    (hf1 : IsSeqHom (katoK16LamTower K M hc).pHc1
      (piTrans (P := fun q n => LinearMap.ker (ψn q n))
        fun q => kerTrans (v q) (ψn q) (hψn q)) f1)
    (hker1 : ∀ n x, f1 n x = 0 → (2 ^ k : ℕ) • x = 0)
    (hcok1 : ∀ n y, ∃ x, f1 n x = (2 ^ k : ℕ) • y)
    (hfinH2 : ∀ n, Finite ((katoK16LamTower K M hc).E n).Hc2)
    (f2 : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 →ₗ[cycIwasawaRing] ∀ q, cokFam (ψn q) n)
    (hf2 : IsSeqHom (katoK16LamTower K M hc).pHc2
      (piTrans (P := fun q n => cokFam (ψn q) n)
        fun q => cokTrans (v q) (ψn q) (hψn q)) f2)
    (hker2 : ∀ n x, f2 n x = 0 → (2 ^ k : ℕ) • x = 0)
    (hcok2 : ∀ n y, ∃ x, f2 n x = (2 ^ k : ℕ) • y) :
    K16ConeData R :=
  K16ConeData.ofLimitsR R (katoK16LamTower K M hc) Wq ψ
    (katoK16Lam_iwasawa_exact K M hL hM hloc hc)
    (coneKerEquivApprox R (katoK16LamTower K M hc) Wq ψ V v ψn hψn κ hκ f1 hf1 hfinH1 h2 k
      hker1 hcok1)
    (coneCokEquivApprox R (katoK16LamTower K M hc) Wq ψ V v ψn hψn κ hκ hfin f2 hf2 hfinH2 h2 k
      hker2 hcok2) hφ

/-- **The product form is the special case `f = projection`** (kernel `E`, cokernel `0`). -/
theorem K16ConeData.ofEtaleWithActivePow_eq_approx (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R)) (k : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (Wq : ι → Type) [∀ q, AddCommGroup (Wq q)]
    [∀ q, Module cycIwasawaRing (Wq q)] [∀ q, Module.Free cycIwasawaRing (Wq q)]
    [∀ q, Module.Finite cycIwasawaRing (Wq q)] (ψ : ∀ q, Wq q →ₗ[cycIwasawaRing] Wq q)
    (hφ : ∀ q, Function.Injective ((ψ q).baseChange R))
    (V : ι → ℕ → Type) [∀ q n, AddCommGroup (V q n)] [∀ q n, Module cycIwasawaRing (V q n)]
    (v : ∀ q n, V q (n + 1) →ₗ[cycIwasawaRing] V q n)
    (ψn : ∀ q n, V q n →ₗ[cycIwasawaRing] V q n) (hψn : ∀ q, IsSeqHom (v q) (v q) (ψn q))
    (hfin : ∀ q n, Finite (V q n))
    (κ : ∀ q, Wq q ≃ₗ[cycIwasawaRing] seqLim (v q))
    (hκ : ∀ q x, κ q (ψ q x) = seqLimMap (v q) (v q) (ψn q) (hψn q) (κ q x))
    (hfinH1 : ∀ n, Finite ((katoK16LamTower K M hc).E n).Hc1)
    (hfinH2 : ∀ n, Finite ((katoK16LamTower K M hc).E n).Hc2)
    (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module cycIwasawaRing (E1 n)]
    (pE1 : ∀ n, E1 (n + 1) →ₗ[cycIwasawaRing] E1 n)
    (hE1 : ∀ n (z : E1 n), (2 ^ k : ℕ) • z = 0)
    (eOne : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 ≃ₗ[cycIwasawaRing]
      (∀ q, LinearMap.ker (ψn q n)) × E1 n)
    (heOne : ∀ n x, eOne n ((katoK16LamTower K M hc).pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (ψn q n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (ψn q n))
          fun q => kerTrans (v q) (ψn q) (hψn q)) pE1 n (eOne (n + 1) x))
    (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)] [∀ n, Module cycIwasawaRing (E2 n)]
    (pE2 : ∀ n, E2 (n + 1) →ₗ[cycIwasawaRing] E2 n)
    (hE2 : ∀ n (z : E2 n), (2 ^ k : ℕ) • z = 0)
    (eTwo : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 ≃ₗ[cycIwasawaRing]
      (∀ q, cokFam (ψn q) n) × E2 n)
    (heTwo : ∀ n x, eTwo n ((katoK16LamTower K M hc).pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (ψn q) n) (B := E2)
        (piTrans (P := fun q n => cokFam (ψn q) n)
          fun q => cokTrans (v q) (ψn q) (hψn q)) pE2 n (eTwo (n + 1) x)) :
    K16ConeData.ofEtaleWithActivePow K M hc hL hM hloc R h2 k Wq ψ hφ V v ψn hψn hfin κ hκ
        E1 pE1 hE1 eOne heOne E2 pE2 hE2 eTwo heTwo =
      K16ConeData.ofEtaleApprox K M hc hL hM hloc R h2 k Wq ψ hφ V v ψn hψn hfin κ hκ
        hfinH1 (fun n => LinearMap.fst _ _ _ ∘ₗ (eOne n).toLinearMap)
        (fstOne_isSeqHom _ V v ψn hψn E1 pE1 eOne heOne) (fstOne_ker _ V ψn k E1 hE1 eOne)
        (fstOne_cok _ V ψn k E1 eOne)
        hfinH2 (fun n => LinearMap.fst _ _ _ ∘ₗ (eTwo n).toLinearMap)
        (fstTwo_isSeqHom _ V v ψn hψn E2 pE2 eTwo heTwo) (fstTwo_ker _ V ψn k E2 hE2 eTwo)
        (fstTwo_cok _ V ψn k E2 eTwo) := by
  unfold K16ConeData.ofEtaleWithActivePow K16ConeData.ofEtaleApprox
  rw [coneKerEquivActivePow_eq_approx R (katoK16LamTower K M hc) Wq ψ V v ψn hψn κ hκ hfinH1 h2 k
      E1 pE1 hE1 eOne heOne,
    coneCokEquivActivePow_eq_approx R (katoK16LamTower K M hc) Wq ψ V v ψn hψn κ hκ hfin hfinH2
      h2 k E2 pE2 hE2 eTwo heTwo]

/-- **`K16ConeData.ofEtaleCyc` with approximate identifications** (cyclotomic cones). -/
def K16ConeData.ofEtaleCycApprox (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R)) (k : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (κι : ι → Type) [∀ q, Fintype (κι q)]
    [∀ q, DecidableEq (κι q)] (Wb : ι → Type) [∀ q, AddCommGroup (Wb q)]
    [∀ q, Module ℤ_[2] (Wb q)] [∀ q, Module.Free ℤ_[2] (Wb q)] [∀ q, Module.Finite ℤ_[2] (Wb q)]
    (b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)) (Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q)
    (σ : ι → cycIwasawaRingˣ)
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (hfinH1 : ∀ n, Finite ((katoK16LamTower K M hc).E n).Hc1)
    (f1 : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 →ₗ[cycIwasawaRing]
      ∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n))
    (hf1 : IsSeqHom (katoK16LamTower K M hc).pHc1
      (piTrans (P := fun q n => LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n))
        fun q => kerTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
          (cycConeN_isSeqHom (b q) (Fr q) (σ q))) f1)
    (hker1 : ∀ n x, f1 n x = 0 → (2 ^ k : ℕ) • x = 0)
    (hcok1 : ∀ n y, ∃ x, f1 n x = (2 ^ k : ℕ) • y)
    (hfinH2 : ∀ n, Finite ((katoK16LamTower K M hc).E n).Hc2)
    (f2 : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 →ₗ[cycIwasawaRing]
      ∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n)
    (hf2 : IsSeqHom (katoK16LamTower K M hc).pHc2
      (piTrans (P := fun q n => cokFam (cycConeN (b q) (Fr q) (σ q)) n)
        fun q => cokTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
          (cycConeN_isSeqHom (b q) (Fr q) (σ q))) f2)
    (hker2 : ∀ n x, f2 n x = 0 → (2 ^ k : ℕ) • x = 0)
    (hcok2 : ∀ n y, ∃ x, f2 n x = (2 ^ k : ℕ) • y) :
    K16ConeData R :=
  K16ConeData.ofEtaleApprox K M hc hL hM hloc R h2 k
    (fun q => TensorProduct ℤ_[2] cycIwasawaRing (Wb q)) (fun q => cycCone (Fr q) (σ q)) hφ
    (fun q => cycConeLevel (κι q)) (fun q => cycConeTrans (κι q))
    (fun q => cycConeN (b q) (Fr q) (σ q)) (fun q => cycConeN_isSeqHom (b q) (Fr q) (σ q))
    (fun _ n => cycConeLevel_finite n) (fun q => cycKappa (b q))
    (fun q => cycKappa_cone (b q) (Fr q) (σ q)) hfinH1 f1 hf1 hker1 hcok1 hfinH2 f2 hf2 hker2
    hcok2

/-- **The cyclotomic product form is the special case `f = projection`.** -/
theorem K16ConeData.ofEtaleCycWithActivePow_eq_approx (hL : FinitenessLiterature.{0})
    (hM : M ≠ 0) (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R)) (k : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (κι : ι → Type) [∀ q, Fintype (κι q)]
    [∀ q, DecidableEq (κι q)] (Wb : ι → Type) [∀ q, AddCommGroup (Wb q)]
    [∀ q, Module ℤ_[2] (Wb q)] [∀ q, Module.Free ℤ_[2] (Wb q)] [∀ q, Module.Finite ℤ_[2] (Wb q)]
    (b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)) (Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q)
    (σ : ι → cycIwasawaRingˣ)
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (hfinH1 : ∀ n, Finite ((katoK16LamTower K M hc).E n).Hc1)
    (hfinH2 : ∀ n, Finite ((katoK16LamTower K M hc).E n).Hc2)
    (E1 : ℕ → Type) [∀ n, AddCommGroup (E1 n)] [∀ n, Module cycIwasawaRing (E1 n)]
    (pE1 : ∀ n, E1 (n + 1) →ₗ[cycIwasawaRing] E1 n)
    (hE1 : ∀ n (z : E1 n), (2 ^ k : ℕ) • z = 0)
    (eOne : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 ≃ₗ[cycIwasawaRing]
      (∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n)) × E1 n)
    (heOne : ∀ n x, eOne n ((katoK16LamTower K M hc).pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n)) (B := E1)
        (piTrans (P := fun q n => LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n))
          fun q => kerTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
            (cycConeN_isSeqHom (b q) (Fr q) (σ q))) pE1 n (eOne (n + 1) x))
    (E2 : ℕ → Type) [∀ n, AddCommGroup (E2 n)] [∀ n, Module cycIwasawaRing (E2 n)]
    (pE2 : ∀ n, E2 (n + 1) →ₗ[cycIwasawaRing] E2 n)
    (hE2 : ∀ n (z : E2 n), (2 ^ k : ℕ) • z = 0)
    (eTwo : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 ≃ₗ[cycIwasawaRing]
      (∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n) × E2 n)
    (heTwo : ∀ n x, eTwo n ((katoK16LamTower K M hc).pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n) (B := E2)
        (piTrans (P := fun q n => cokFam (cycConeN (b q) (Fr q) (σ q)) n)
          fun q => cokTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
            (cycConeN_isSeqHom (b q) (Fr q) (σ q))) pE2 n (eTwo (n + 1) x)) :
    K16ConeData.ofEtaleCycWithActivePow K M hc hL hM hloc R h2 k κι Wb b Fr σ hφ
        E1 pE1 hE1 eOne heOne E2 pE2 hE2 eTwo heTwo =
      K16ConeData.ofEtaleCycApprox K M hc hL hM hloc R h2 k κι Wb b Fr σ hφ
        hfinH1 (fun n => LinearMap.fst _ _ _ ∘ₗ (eOne n).toLinearMap)
        (fstOne_isSeqHom _ (fun q => cycConeLevel (κι q)) (fun q => cycConeTrans (κι q))
          (fun q => cycConeN (b q) (Fr q) (σ q)) (fun q => cycConeN_isSeqHom (b q) (Fr q) (σ q))
          E1 pE1 eOne heOne)
        (fstOne_ker _ (fun q => cycConeLevel (κι q)) (fun q => cycConeN (b q) (Fr q) (σ q)) k
          E1 hE1 eOne)
        (fstOne_cok _ (fun q => cycConeLevel (κι q)) (fun q => cycConeN (b q) (Fr q) (σ q)) k
          E1 eOne)
        hfinH2 (fun n => LinearMap.fst _ _ _ ∘ₗ (eTwo n).toLinearMap)
        (fstTwo_isSeqHom _ (fun q => cycConeLevel (κι q)) (fun q => cycConeTrans (κι q))
          (fun q => cycConeN (b q) (Fr q) (σ q)) (fun q => cycConeN_isSeqHom (b q) (Fr q) (σ q))
          E2 pE2 eTwo heTwo)
        (fstTwo_ker _ (fun q => cycConeLevel (κι q)) (fun q => cycConeN (b q) (Fr q) (σ q)) k
          E2 hE2 eTwo)
        (fstTwo_cok _ (fun q => cycConeLevel (κι q)) (fun q => cycConeN (b q) (Fr q) (σ q)) k
          E2 eTwo) := by
  unfold K16ConeData.ofEtaleCycWithActivePow K16ConeData.ofEtaleCycApprox
  exact K16ConeData.ofEtaleWithActivePow_eq_approx K M hc hL hM hloc R h2 k _ _ hφ _ _ _ _
    (fun _ n => cycConeLevel_finite n) _ _ hfinH1 hfinH2 E1 pE1 hE1 eOne heOne E2 pE2 hE2 eTwo
    heTwo

end EtaleApprox

end ZInQ.Manuscript.RC.Even
