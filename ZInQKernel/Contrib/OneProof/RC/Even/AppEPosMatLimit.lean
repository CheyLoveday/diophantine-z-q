import Mathlib

/-!
# Kernels and cokernels of a matrix over an inverse limit ring

* `matLimKerEquiv`: if `R` is separated and complete for compatible maps `π k : R →+* Rk k`,
  then `ker D` is the group of compatible families in the kernels of the reductions `D.map (π k)`.
* `matLimCokerEquiv`: for `R = ℤ_[2]` and `π k = PadicInt.toZModPow (k + 1)`, `coker D` is the
  group of compatible families in the cokernels `C_k` of the reductions. Injectivity is Krull's
  intersection theorem for the finite `ℤ_[2]`-module `coker D`; surjectivity corrects lifts.
-/

namespace ZInQ.Manuscript.RC.Even.AppE

open Matrix

section General

variable {R : Type*} [CommRing R] {Rk : ℕ → Type*} [∀ k, CommRing (Rk k)] {n₁ n₂ : ℕ}

/-- The kernel of the level-`k` reduction `D.map (π k)`. -/
def matLimKer (D : Matrix (Fin n₂) (Fin n₁) R) (π : ∀ k, R →+* Rk k) (k : ℕ) :
    AddSubgroup (Fin n₁ → Rk k) :=
  (LinearMap.ker (D.map (π k)).mulVecLin).toAddSubgroup

theorem matLimKer_mem_iff (D : Matrix (Fin n₂) (Fin n₁) R) (π : ∀ k, R →+* Rk k) (k : ℕ)
    (v : Fin n₁ → Rk k) : v ∈ matLimKer D π k ↔ D.map (π k) *ᵥ v = 0 :=
  Iff.rfl

/-- Compatible families of kernels of the reductions of `D`. -/
def matLimCompat (D : Matrix (Fin n₂) (Fin n₁) R) (π : ∀ k, R →+* Rk k)
    (ρ : ∀ k, Rk (k + 1) →+* Rk k) : AddSubgroup (∀ k, Fin n₁ → Rk k) where
  carrier := {v | (∀ k i, ρ k (v (k + 1) i) = v k i) ∧ ∀ k, v k ∈ matLimKer D π k}
  add_mem' ha hb := ⟨fun k i => by simp only [Pi.add_apply, map_add, ha.1 k i, hb.1 k i],
    fun k => add_mem (ha.2 k) (hb.2 k)⟩
  zero_mem' := ⟨fun k i => by simp only [Pi.zero_apply, map_zero], fun _ => zero_mem _⟩
  neg_mem' ha := ⟨fun k i => by simp only [Pi.neg_apply, map_neg, ha.1 k i],
    fun k => neg_mem (ha.2 k)⟩

theorem matLim_map_mulVec_apply {S : Type*} [CommRing S] (D : Matrix (Fin n₂) (Fin n₁) R)
    (f : R →+* S) (v : Fin n₁ → R) (j : Fin n₂) :
    (D.map f *ᵥ fun i => f (v i)) j = f ((D *ᵥ v) j) :=
  (RingHom.map_mulVec f D v j).symm

variable (D : Matrix (Fin n₂) (Fin n₁) R) (π : ∀ k, R →+* Rk k) (ρ : ∀ k, Rk (k + 1) →+* Rk k)

/-- The map `v ↦ (π k ∘ v)_k` from `ker D` to compatible families. -/
def matLimKerHom (hπ : ∀ k, (ρ k).comp (π (k + 1)) = π k) :
    LinearMap.ker D.mulVecLin →+ matLimCompat D π ρ where
  toFun v := ⟨fun k i => π k ((v : Fin n₁ → R) i),
    fun k i => RingHom.congr_fun (hπ k) ((v : Fin n₁ → R) i), fun k => by
      have hv : D *ᵥ (v : Fin n₁ → R) = 0 := LinearMap.mem_ker.mp v.2
      refine (matLimKer_mem_iff D π k _).mpr (funext fun j => ?_)
      rw [matLim_map_mulVec_apply]
      simp only [hv, Pi.zero_apply, map_zero]⟩
  map_zero' := Subtype.ext (funext fun k => funext fun _ => map_zero (π k))
  map_add' _ _ := Subtype.ext (funext fun k => funext fun _ => map_add (π k) _ _)

theorem matLimKerHom_injective (hπ : ∀ k, (ρ k).comp (π (k + 1)) = π k)
    (hsep : ∀ a : R, (∀ k, π k a = 0) → a = 0) :
    Function.Injective (matLimKerHom D π ρ hπ) := fun a b hab =>
  Subtype.ext (funext fun i => sub_eq_zero.mp (hsep _ fun k => by
    rw [map_sub, sub_eq_zero]
    exact congrFun (congrFun (congrArg Subtype.val hab) k) i))

theorem matLimKerHom_surjective (hπ : ∀ k, (ρ k).comp (π (k + 1)) = π k)
    (hsep : ∀ a : R, (∀ k, π k a = 0) → a = 0)
    (hlift : ∀ x : ∀ k, Rk k, (∀ k, ρ k (x (k + 1)) = x k) → ∃ a : R, ∀ k, π k a = x k) :
    Function.Surjective (matLimKerHom D π ρ hπ) := by
  rintro ⟨x, hx⟩
  choose a ha using fun i => hlift (fun k => x k i) fun k => hx.1 k i
  have hD : D *ᵥ a = 0 := funext fun j => hsep _ fun k => by
    rw [← matLim_map_mulVec_apply, show (fun i => π k (a i)) = x k from funext fun i => ha i k]
    exact congrFun ((matLimKer_mem_iff D π k _).mp (hx.2 k)) j
  exact ⟨⟨a, LinearMap.mem_ker.mpr hD⟩, Subtype.ext (funext fun k => funext fun i => ha i k)⟩

variable (hπ : ∀ k, (ρ k).comp (π (k + 1)) = π k)
    (hsep : ∀ a : R, (∀ k, π k a = 0) → a = 0)
    (hlift : ∀ x : ∀ k, Rk k, (∀ k, ρ k (x (k + 1)) = x k) → ∃ a : R, ∀ k, π k a = x k)

/-- **Kernels.** `ker D` is the group of compatible families of kernels of the reductions,
via `v ↦ (π k ∘ v)_k`. -/
noncomputable def matLimKerEquiv :
    LinearMap.ker D.mulVecLin ≃+ matLimCompat D π ρ :=
  AddEquiv.ofBijective (matLimKerHom D π ρ hπ)
    ⟨matLimKerHom_injective D π ρ hπ hsep, matLimKerHom_surjective D π ρ hπ hsep hlift⟩

theorem matLimKerEquiv_apply (v : LinearMap.ker D.mulVecLin) (k : ℕ) :
    (matLimKerEquiv D π ρ hπ hsep hlift v : ∀ k, Fin n₁ → Rk k) k =
      fun i => π k ((v : Fin n₁ → R) i) :=
  rfl

theorem matLimKerEquiv_smul (r : R) (v : LinearMap.ker D.mulVecLin) (k : ℕ) :
    (matLimKerEquiv D π ρ hπ hsep hlift (r • v) : ∀ k, Fin n₁ → Rk k) k =
      π k r • (matLimKerEquiv D π ρ hπ hsep hlift v : ∀ k, Fin n₁ → Rk k) k :=
  funext fun i => map_mul (π k) r ((v : Fin n₁ → R) i)

end General

section Red

variable {A B : Type*} [CommRing A] [CommRing B] {n₁ n₂ : ℕ}

/-- Componentwise application of a ring map, semilinear over it. -/
def matLimRedLin (f : A →+* B) (n : ℕ) : (Fin n → A) →ₛₗ[f] Fin n → B where
  toFun w i := f (w i)
  map_add' a b := funext fun i => map_add f (a i) (b i)
  map_smul' r a := funext fun i => map_mul f r (a i)

theorem matLimRedLin_mulVec (f : A →+* B) (E : Matrix (Fin n₂) (Fin n₁) A) (v : Fin n₁ → A) :
    matLimRedLin f n₂ (E *ᵥ v) = E.map f *ᵥ matLimRedLin f n₁ v :=
  funext fun j => RingHom.map_mulVec f E v j

theorem matLimRedLin_range_le (f : A →+* B) (E : Matrix (Fin n₂) (Fin n₁) A)
    (F : Matrix (Fin n₂) (Fin n₁) B) (hEF : E.map f = F) :
    LinearMap.range E.mulVecLin ≤ (LinearMap.range F.mulVecLin).comap (matLimRedLin f n₂) := by
  rintro _ ⟨v, rfl⟩
  subst hEF
  exact ⟨matLimRedLin f n₁ v, (matLimRedLin_mulVec f E v).symm⟩

end Red

section Padic

open PadicInt

variable {n₁ n₂ : ℕ}

/-- The reduction `ℤ/2^(k+2) → ℤ/2^(k+1)`. -/
def matLimRho (k : ℕ) : ZMod (2 ^ (k + 1 + 1)) →+* ZMod (2 ^ (k + 1)) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 1))) _

theorem matLimRho_comp (k : ℕ) :
    (matLimRho k).comp (toZModPow (k + 1 + 1)) = (toZModPow (k + 1) : ℤ_[2] →+* _) :=
  zmod_cast_comp_toZModPow (k + 1) (k + 1 + 1) (Nat.le_succ _)

theorem matLimRho_toZModPow (k : ℕ) (a : ℤ_[2]) :
    matLimRho k (toZModPow (k + 1 + 1) a) = toZModPow (k + 1) a :=
  RingHom.congr_fun (matLimRho_comp k) a

/-- Integer representatives of a residue sequence, reindexed from level zero. -/
def matLimIntSeq (x : ∀ k, ZMod (2 ^ (k + 1))) : ℕ → ℤ
  | 0 => 0
  | k + 1 => (x k).cast

/-- Lifting: a compatible sequence of residues comes from a `2`-adic integer. -/
theorem matLimPadic_lift (x : ∀ k, ZMod (2 ^ (k + 1)))
    (hx : ∀ k, matLimRho k (x (k + 1)) = x k) :
    ∃ a : ℤ_[2], ∀ k, toZModPow (k + 1) a = x k := by
  have hf : ∀ i, ((2 : ℕ) : ℤ) ^ i ∣ matLimIntSeq x (i + 1) - matLimIntSeq x i := by
    rintro (_ | k)
    · rw [pow_zero]
      exact one_dvd _
    · rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
      show (((x k).cast : ℤ) : ZMod (2 ^ (k + 1))) = (((x (k + 1)).cast : ℤ) : ZMod (2 ^ (k + 1)))
      rw [ZMod.intCast_zmod_cast, ZMod.intCast_cast, ← hx k, matLimRho, ZMod.castHom_apply]
  exact ⟨ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ 2 hf), fun k =>
    (toZModPow_ofIntSeq_of_pow_dvd_sub _ 2 hf (k + 1)).trans (ZMod.intCast_zmod_cast (x k))⟩

/-- Separation: a `2`-adic integer with all reductions zero is zero. -/
theorem matLimPadic_sep (a : ℤ_[2]) (ha : ∀ k, toZModPow (k + 1) a = 0) : a = 0 := by
  refine ext_of_toZModPow.mp fun n => ?_
  rcases n with _ | k
  · exact @Subsingleton.elim _ (ZMod.subsingleton_iff.mpr (pow_zero 2)) _ _
  · rw [ha k, map_zero]

/-- `matLimKerEquiv` for `ℤ_[2]` and its reductions modulo `2 ^ (k + 1)`. -/
noncomputable def matLimKerEquivPadic (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) :
    LinearMap.ker D.mulVecLin ≃+
      matLimCompat (Rk := fun k => ZMod (2 ^ (k + 1))) D (fun k => toZModPow (k + 1)) matLimRho :=
  matLimKerEquiv D _ _ matLimRho_comp matLimPadic_sep matLimPadic_lift

theorem matLim_toZModPow_two_pow (k : ℕ) : toZModPow (k + 1) ((2 : ℤ_[2]) ^ (k + 1)) = 0 := by
  rw [map_pow, map_ofNat]
  exact_mod_cast ZMod.natCast_self (2 ^ (k + 1))

/-- The level-`k` cokernel `C_k` of the reduction of `D` modulo `2 ^ (k + 1)`. -/
abbrev matLimCoker (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) (k : ℕ) : Type :=
  (Fin n₂ → ZMod (2 ^ (k + 1))) ⧸ LinearMap.range (D.map (toZModPow (k + 1))).mulVecLin

/-- The transition map `C_{k+1} → C_k`, induced by `matLimRho k`. -/
noncomputable def matLimCokerTrans (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) (k : ℕ) :
    matLimCoker D (k + 1) →ₛₗ[matLimRho k] matLimCoker D k :=
  Submodule.mapQ _ _ (matLimRedLin (matLimRho k) n₂) (matLimRedLin_range_le _ _ _
    (by rw [Matrix.map_map, ← RingHom.coe_comp, matLimRho_comp]))

/-- The class map `coker D → C_k`, `[w] ↦ [toZModPow (k + 1) ∘ w]`. -/
noncomputable def matLimCokerProj (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) (k : ℕ) :
    ((Fin n₂ → ℤ_[2]) ⧸ LinearMap.range D.mulVecLin) →ₛₗ[toZModPow (p := 2) (k + 1)]
      matLimCoker D k :=
  Submodule.mapQ _ _ (matLimRedLin (toZModPow (k + 1)) n₂) (matLimRedLin_range_le _ _ _ rfl)

/-- Compatible families of classes in the level cokernels. -/
def matLimCokerCompat (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) :
    AddSubgroup (∀ k, matLimCoker D k) where
  carrier := {c | ∀ k, matLimCokerTrans D k (c (k + 1)) = c k}
  add_mem' ha hb k := by simp only [Pi.add_apply, map_add, ha k, hb k]
  zero_mem' k := by simp only [Pi.zero_apply, map_zero]
  neg_mem' ha k := by simp only [Pi.neg_apply, map_neg, ha k]

theorem matLimCokerTrans_proj (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) (k : ℕ)
    (m : (Fin n₂ → ℤ_[2]) ⧸ LinearMap.range D.mulVecLin) :
    matLimCokerTrans D k (matLimCokerProj D (k + 1) m) = matLimCokerProj D k m := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  simp only [matLimCokerTrans, matLimCokerProj, Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk (funext fun i => matLimRho_toZModPow k (w i))

/-- The comparison map `coker D → lim C_k`. -/
noncomputable def matLimCokerHom (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) :
    ((Fin n₂ → ℤ_[2]) ⧸ LinearMap.range D.mulVecLin) →+ matLimCokerCompat D :=
  (AddMonoidHom.pi fun k => (matLimCokerProj D k).toAddMonoidHom).codRestrict _
    fun m k => matLimCokerTrans_proj D k m

theorem matLim_mk_mulVec (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) (v : Fin n₁ → ℤ_[2]) :
    (Submodule.Quotient.mk (D *ᵥ v) : (Fin n₂ → ℤ_[2]) ⧸ LinearMap.range D.mulVecLin) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self D.mulVecLin v)

theorem matLim_exists_of_mem (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) (k : ℕ) (w : Fin n₂ → ℤ_[2])
    (hw : matLimRedLin (toZModPow (k + 1)) n₂ w ∈
      LinearMap.range (D.map (toZModPow (k + 1))).mulVecLin) :
    ∃ v : Fin n₁ → ℤ_[2], ∃ b : Fin n₂ → ℤ_[2], w = D *ᵥ v + (2 : ℤ_[2]) ^ (k + 1) • b := by
  obtain ⟨u, hu⟩ := hw
  choose v hv using fun i => ZMod.ringHom_surjective (toZModPow (k + 1) : ℤ_[2] →+* _) (u i)
  have e : matLimRedLin (toZModPow (k + 1)) n₂ (D *ᵥ v) =
      matLimRedLin (toZModPow (k + 1)) n₂ w := by
    rw [matLimRedLin_mulVec, show matLimRedLin (toZModPow (k + 1)) n₁ v = u from funext hv]
    exact hu
  have hb : ∀ j, ∃ b, (w - D *ᵥ v) j = (2 : ℤ_[2]) ^ (k + 1) * b := by
    intro j
    have h0 : (w - D *ᵥ v) j ∈ RingHom.ker (toZModPow (k + 1) : ℤ_[2] →+* _) := by
      rw [RingHom.mem_ker, Pi.sub_apply, map_sub, sub_eq_zero]
      exact (congrFun e j).symm
    rw [ker_toZModPow, Ideal.mem_span_singleton'] at h0
    obtain ⟨b, hb⟩ := h0
    exact ⟨b, by rw [← hb, mul_comm, Nat.cast_ofNat]⟩
  choose b hb using hb
  exact ⟨v, b, funext fun j => by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hb j, Pi.sub_apply, add_sub_cancel]⟩

theorem matLimCokerHom_injective (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) :
    Function.Injective (matLimCokerHom D) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have h2 : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    have h := p_nonunit (p := 2)
    rw [Nat.cast_ofNat] at h
    exact (IsLocalRing.mem_maximalIdeal _).mpr h
  have hmem : ∀ k, Submodule.Quotient.mk w ∈ (IsLocalRing.maximalIdeal ℤ_[2]) ^ k •
      (⊤ : Submodule ℤ_[2] ((Fin n₂ → ℤ_[2]) ⧸ LinearMap.range D.mulVecLin)) := by
    intro k
    have hk : matLimCokerProj D k (Submodule.Quotient.mk w) = 0 :=
      congrArg (fun c : matLimCokerCompat D => (c : ∀ k, matLimCoker D k) k) hm
    rw [matLimCokerProj, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hk
    obtain ⟨v, b, hvb⟩ := matLim_exists_of_mem D k w hk
    rw [hvb, Submodule.Quotient.mk_add, matLim_mk_mulVec, zero_add, Submodule.Quotient.mk_smul,
      pow_succ, mul_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow h2 k) Submodule.mem_top
  have h := (Submodule.mem_iInf _).mpr hmem
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := (Fin n₂ → ℤ_[2]) ⧸ LinearMap.range D.mulVecLin)
    _ (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).ne_top] at h
  exact (Submodule.mem_bot ℤ_[2]).mp h

theorem matLimCokerHom_surjective (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) :
    Function.Surjective (matLimCokerHom D) := by
  rintro ⟨c, hc⟩
  have hrep : ∀ k, ∃ w : Fin n₂ → ℤ_[2],
      matLimCokerProj D k (Submodule.Quotient.mk w) = c k := by
    intro k
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (c k)
    choose w hw using fun i => ZMod.ringHom_surjective (toZModPow (k + 1) : ℤ_[2] →+* _) (u i)
    refine ⟨w, ?_⟩
    rw [matLimCokerProj, Submodule.mapQ_apply, ← hu]
    exact congrArg Submodule.Quotient.mk (funext hw)
  choose w hw using hrep
  have hdiff : ∀ k, ∃ a : Fin n₁ → ℤ_[2], ∃ b : Fin n₂ → ℤ_[2],
      w (k + 1) - w k = D *ᵥ a + (2 : ℤ_[2]) ^ (k + 1) • b := by
    intro k
    refine matLim_exists_of_mem D k _ ?_
    have h1 : matLimCokerTrans D k (c (k + 1)) = c k := hc k
    rw [← hw (k + 1), ← hw k, matLimCokerTrans_proj, matLimCokerProj, Submodule.mapQ_apply,
      Submodule.mapQ_apply, Submodule.Quotient.eq, ← map_sub] at h1
    exact h1
  choose a b hab using hdiff
  have hw' : ∀ k, (w (k + 1) - D *ᵥ ∑ j ∈ Finset.range (k + 1), a j) -
      (w k - D *ᵥ ∑ j ∈ Finset.range k, a j) = (2 : ℤ_[2]) ^ (k + 1) • b k := by
    intro k
    rw [Finset.sum_range_succ, Matrix.mulVec_add,
      ← add_sub_cancel_left (D *ᵥ a k) ((2 : ℤ_[2]) ^ (k + 1) • b k), ← hab k]
    abel
  have hcompat : ∀ i k, matLimRho k (toZModPow (k + 1 + 1)
      ((w (k + 1) - D *ᵥ ∑ j ∈ Finset.range (k + 1), a j) i)) =
      toZModPow (k + 1) ((w k - D *ᵥ ∑ j ∈ Finset.range k, a j) i) := by
    intro i k
    rw [matLimRho_toZModPow, ← sub_eq_zero, ← map_sub, ← Pi.sub_apply, hw' k, Pi.smul_apply,
      smul_eq_mul, map_mul, matLim_toZModPow_two_pow, zero_mul]
  choose W hW using fun i => matLimPadic_lift
    (fun k => toZModPow (k + 1) ((w k - D *ᵥ ∑ j ∈ Finset.range k, a j) i)) (hcompat i)
  refine ⟨Submodule.Quotient.mk W, Subtype.ext (funext fun k => ?_)⟩
  show matLimCokerProj D k (Submodule.Quotient.mk W) = c k
  rw [← hw k, ← sub_eq_zero, ← map_sub, ← Submodule.Quotient.mk_sub, matLimCokerProj,
    Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨-matLimRedLin (toZModPow (k + 1)) n₁ (∑ j ∈ Finset.range k, a j), funext fun i => ?_⟩
  have := hW i k
  rw [Pi.sub_apply, map_sub] at this
  rw [map_neg, Pi.neg_apply]
  show -((D.map (toZModPow (k + 1)) *ᵥ fun l => toZModPow (k + 1)
    ((∑ j ∈ Finset.range k, a j) l)) i) = toZModPow (k + 1) (W i - w k i)
  rw [matLim_map_mulVec_apply, map_sub, this]
  abel

/-- **Cokernels.** `coker D` is the group of compatible families of the level cokernels,
via `[w] ↦ ([toZModPow (k + 1) ∘ w])_k`. -/
noncomputable def matLimCokerEquiv (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) :
    ((Fin n₂ → ℤ_[2]) ⧸ LinearMap.range D.mulVecLin) ≃+ matLimCokerCompat D :=
  AddEquiv.ofBijective (matLimCokerHom D) ⟨matLimCokerHom_injective D, matLimCokerHom_surjective D⟩

theorem matLimCokerEquiv_apply (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2])
    (m : (Fin n₂ → ℤ_[2]) ⧸ LinearMap.range D.mulVecLin) (k : ℕ) :
    (matLimCokerEquiv D m : ∀ k, matLimCoker D k) k = matLimCokerProj D k m :=
  rfl

theorem matLimCokerEquiv_mk (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) (w : Fin n₂ → ℤ_[2]) (k : ℕ) :
    (matLimCokerEquiv D (Submodule.Quotient.mk w) : ∀ k, matLimCoker D k) k =
      Submodule.Quotient.mk fun i => toZModPow (k + 1) (w i) :=
  rfl

theorem matLimCokerEquiv_smul (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) (r : ℤ_[2])
    (m : (Fin n₂ → ℤ_[2]) ⧸ LinearMap.range D.mulVecLin) (k : ℕ) :
    (matLimCokerEquiv D (r • m) : ∀ k, matLimCoker D k) k =
      toZModPow (k + 1) r • (matLimCokerEquiv D m : ∀ k, matLimCoker D k) k :=
  (matLimCokerProj D k).map_smulₛₗ r m

end Padic

end ZInQ.Manuscript.RC.Even.AppE
