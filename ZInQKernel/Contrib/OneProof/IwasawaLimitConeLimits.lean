import ZInQKernel.Contrib.OneProof.IwasawaLimitFlat
import ZInQKernel.Contrib.OneProof.K16IwasawaGlueCofinal
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Lane L3, edition 4: limits and base change of kernels and cokernels

Algebraic tools for the identification of the Iwasawa cofiber terms with the local cones.

* `seqLimPiEquiv`: the limit of a product of systems is the product of the limits.
* `seqLimKerEquiv`: the limit of the kernels of a map of systems is the kernel of the limit map
  (no hypothesis: limits are left exact).
* `seqLimCokEquiv`: the limit of the cokernels is the cokernel of the limit map, when every term
  is finite (Mittag-Leffler for the kernels and the images, lane L3a).
* `baseChangeKerEquiv`, `baseChangeCokEquiv`: for a flat `O`-algebra `R`,
  `R ⊗ ker ψ ≃ ker (R ⊗ ψ)` and `R ⊗ coker ψ ≃ coker (R ⊗ ψ)`, `R`-linearly.
-/

noncomputable section

open TensorProduct

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u v w

section Pi

variable {O : Type u} [CommRing O] {ι : Type w} {P : ι → ℕ → Type v}
  [∀ q n, AddCommGroup (P q n)] [∀ q n, Module O (P q n)] (p : ∀ q n, P q (n + 1) →ₗ[O] P q n)

/-- The product of the transition maps. -/
def piTrans (n : ℕ) : (∀ q, P q (n + 1)) →ₗ[O] (∀ q, P q n) :=
  LinearMap.pi fun q => p q n ∘ₗ LinearMap.proj q

/-- **The limit of a product of systems is the product of the limits.** -/
def seqLimPiEquiv : seqLim (A := fun n => ∀ q, P q n) (piTrans p) ≃ₗ[O] ∀ q, seqLim (p q) where
  toFun x q := ⟨fun n => x.1 n q, (mem_seqLim _).mpr fun n =>
    congrFun ((mem_seqLim (A := fun n => ∀ q, P q n) (piTrans p)).mp x.2 n) q⟩
  invFun y := ⟨fun n q => (y q).1 n, (mem_seqLim _).mpr fun n =>
    funext fun q => (mem_seqLim (p q)).mp (y q).2 n⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem seqLimPiEquiv_apply (x : seqLim (A := fun n => ∀ q, P q n) (piTrans p)) (q : ι) (n : ℕ) :
    ((seqLimPiEquiv p x q : seqLim (p q)) : ∀ n, P q n) n = (x : ∀ n, ∀ q, P q n) n q :=
  rfl

end Pi

section KerCok

variable {O : Type u} [CommRing O] {V : ℕ → Type v} [∀ n, AddCommGroup (V n)]
  [∀ n, Module O (V n)] (v : ∀ n, V (n + 1) →ₗ[O] V n) (ψ : ∀ n, V n →ₗ[O] V n)
  (hψ : IsSeqHom v v ψ)

/-- The transition maps of the kernels. -/
def kerTrans (n : ℕ) : LinearMap.ker (ψ (n + 1)) →ₗ[O] LinearMap.ker (ψ n) :=
  (v n).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hψ, hx, map_zero]

/-- **The limit of the kernels is the kernel of the limit map.** -/
def seqLimKerEquiv :
    seqLim (A := fun n => LinearMap.ker (ψ n)) (kerTrans v ψ hψ) ≃ₗ[O]
      LinearMap.ker (seqLimMap v v ψ hψ) where
  toFun x := ⟨⟨fun n => ((x : ∀ n, LinearMap.ker (ψ n)) n : V n), (mem_seqLim v).mpr fun n =>
      congrArg Subtype.val
        ((mem_seqLim (A := fun n => LinearMap.ker (ψ n)) (kerTrans v ψ hψ)).mp x.2 n)⟩, by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    funext n
    exact LinearMap.mem_ker.mp ((x : ∀ n, LinearMap.ker (ψ n)) n).2⟩
  invFun y := ⟨fun n => ⟨((y : seqLim v) : ∀ n, V n) n,
      LinearMap.mem_ker.mpr (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp y.2)) n)⟩,
    (mem_seqLim _).mpr fun n => Subtype.ext ((mem_seqLim v).mp (y : seqLim v).2 n)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

include hψ in
theorem range_le_comap_range (n : ℕ) :
    LinearMap.range (ψ (n + 1)) ≤ (LinearMap.range (ψ n)).comap (v n) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨v n x, hψ n x⟩

/-- The cokernels, as a family. -/
abbrev cokFam (n : ℕ) : Type v := V n ⧸ LinearMap.range (ψ n)

/-- The transition maps of the cokernels. -/
def cokTrans (n : ℕ) : cokFam ψ (n + 1) →ₗ[O] cokFam ψ n :=
  Submodule.mapQ _ _ (v n) (range_le_comap_range v ψ hψ n)

/-- The projections to the cokernels. -/
def cokMk (n : ℕ) : V n →ₗ[O] cokFam ψ n := (LinearMap.range (ψ n)).mkQ

theorem cokMk_isSeqHom : IsSeqHom v (cokTrans v ψ hψ) (cokMk ψ) := fun _ _ => rfl

theorem cokTrans_isSeqHom_zero :
    IsSeqHom (cokTrans v ψ hψ) (cokTrans v ψ hψ) fun _ => (0 : _ →ₗ[O] _) := by
  intro n x
  simp only [LinearMap.zero_apply, map_zero]

/-- The limit of the projections to the cokernels. -/
def limCokMap : seqLim v →ₗ[O] seqLim (cokTrans v ψ hψ) :=
  seqLimMap v (cokTrans v ψ hψ) (cokMk ψ) (cokMk_isSeqHom v ψ hψ)

theorem limCok_exact (hfin : ∀ n, Finite (V n)) :
    Function.Exact (seqLimMap v v ψ hψ) (limCokMap v ψ hψ) :=
  seqLim_exact_of_finite (A := V) (B := V) v v (cokTrans v ψ hψ) ψ (cokMk ψ) hψ
    (cokMk_isSeqHom v ψ hψ) hfin (fun n => LinearMap.exact_map_mkQ_range (ψ n))

theorem limCok_surjective (hfin : ∀ n, Finite (V n)) :
    Function.Surjective (limCokMap v ψ hψ) := by
  have hex : ∀ n, Function.Exact (cokMk ψ n) (0 : cokFam ψ n →ₗ[O] cokFam ψ n) :=
    fun n y => ⟨fun _ => Submodule.mkQ_surjective _ y, fun _ => rfl⟩
  have h := seqLim_exact_of_finite (A := V) v (cokTrans v ψ hψ) (cokTrans v ψ hψ) (cokMk ψ)
    (fun n => 0) (cokMk_isSeqHom v ψ hψ) (cokTrans_isSeqHom_zero v ψ hψ) hfin hex
  intro y
  obtain ⟨x, hx⟩ := (h y).mp (Subtype.ext (funext fun n => rfl))
  exact ⟨x, hx⟩

/-- **The limit of the cokernels is the cokernel of the limit map** (finite terms). -/
def seqLimCokEquiv (hfin : ∀ n, Finite (V n)) :
    (seqLim v ⧸ LinearMap.range (seqLimMap v v ψ hψ)) ≃ₗ[O] seqLim (cokTrans v ψ hψ) :=
  Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp (limCok_exact v ψ hψ hfin)).symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ (limCok_surjective v ψ hψ hfin)

theorem seqLimCokEquiv_mk (hfin : ∀ n, Finite (V n)) (x : seqLim v) :
    seqLimCokEquiv v ψ hψ hfin (Submodule.Quotient.mk x) = limCokMap v ψ hψ x :=
  rfl

end KerCok

section BaseChange

variable {O : Type u} [CommRing O] (R : Type v) [CommRing R] [Algebra O R] [Module.Flat O R]
  {W : Type w} [AddCommGroup W] [Module O W]

/-- **Flat base change of a kernel**, `R`-linearly. -/
def baseChangeKerEquiv (ψ : W →ₗ[O] W) :
    R ⊗[O] LinearMap.ker ψ ≃ₗ[R] LinearMap.ker (ψ.baseChange R) :=
  LinearMap.tensorKerEquiv R R ψ

omit [Module.Flat O R] in
theorem baseChange_mkQ_surjective (ψ : W →ₗ[O] W) :
    Function.Surjective ((LinearMap.range ψ).mkQ.baseChange R) :=
  LinearMap.lTensor_surjective R (Submodule.mkQ_surjective _)

theorem ker_baseChange_mkQ (ψ : W →ₗ[O] W) :
    LinearMap.ker ((LinearMap.range ψ).mkQ.baseChange R) = LinearMap.range (ψ.baseChange R) :=
  LinearMap.exact_iff.mp (baseChange_exact_of_flat R (LinearMap.exact_map_mkQ_range ψ))

/-- **Flat base change of a cokernel**, `R`-linearly. -/
def baseChangeCokEquiv (ψ : W →ₗ[O] W) :
    R ⊗[O] (W ⧸ LinearMap.range ψ) ≃ₗ[R] (R ⊗[O] W) ⧸ LinearMap.range (ψ.baseChange R) :=
  (Submodule.quotEquivOfEq _ _ (ker_baseChange_mkQ R ψ).symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ (baseChange_mkQ_surjective R ψ)).symm

end BaseChange

end ZInQ.Manuscript.RC.IwasawaLimit
