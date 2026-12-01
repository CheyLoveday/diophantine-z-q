import Mathlib
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowLim
import ZInQKernel.Contrib.OneProof.IwasawaLimitLambda

/-!
# Cokernels of a matrix over an inverse limit of finite rings

Let `Rk k` be finite commutative rings with transitions `ρ k : Rk (k + 1) →+* Rk k`, and let `R`
be their inverse limit: compatible maps `π k : R →+* Rk k` that are jointly injective, such that
every compatible family comes from `R`. For a matrix `D` over `R` with reductions
`D.map (π k) = Dk k`, `limCokerEquiv` identifies `coker D` with the compatible families of the
level cokernels `coker (Dk k)`. Both directions use that an inverse sequence of nonempty finite
sets has a compatible family (`limCoker_exists_compat`).
-/

namespace ZInQ.Manuscript.RC.Even.AppE

open Matrix CategoryTheory

/-- An inverse sequence of nonempty finite types has a compatible family. -/
theorem limCoker_exists_compat {X : ℕ → Type*} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    (f : ∀ k, X (k + 1) → X k) : ∃ x : ∀ k, X k, ∀ k, f k (x (k + 1)) = x k := by
  obtain ⟨s, hs⟩ := @nonempty_sections_of_finite_inverse_system ℕ _ _
    (Functor.ofOpSequence fun k => TypeCat.ofHom (f k))
    (fun j => inferInstanceAs (Finite (X j.unop))) (fun j => inferInstanceAs (Nonempty (X j.unop)))
  refine ⟨fun k => s (Opposite.op k), fun k => ?_⟩
  have h := hs (homOfLE (Nat.le_succ k)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact h

section Red

variable {A B : Type*} [CommRing A] [CommRing B] {n₁ n₂ : ℕ}

/-- Componentwise application of a ring map, semilinear over it. -/
def limCokerRed (f : A →+* B) (n : ℕ) : (Fin n → A) →ₛₗ[f] Fin n → B where
  toFun w i := f (w i)
  map_add' a b := funext fun i => map_add f (a i) (b i)
  map_smul' r a := funext fun i => map_mul f r (a i)

theorem limCokerRed_mulVec (f : A →+* B) (E : Matrix (Fin n₂) (Fin n₁) A) (v : Fin n₁ → A) :
    limCokerRed f n₂ (E *ᵥ v) = E.map f *ᵥ limCokerRed f n₁ v :=
  funext fun j => RingHom.map_mulVec f E v j

theorem limCokerRed_comp {C : Type*} [CommRing C] (f : A →+* B) (g : B →+* C) (n : ℕ)
    (w : Fin n → A) : limCokerRed g n (limCokerRed f n w) = limCokerRed (g.comp f) n w :=
  rfl

theorem limCokerRed_range_le (f : A →+* B) (E : Matrix (Fin n₂) (Fin n₁) A)
    (F : Matrix (Fin n₂) (Fin n₁) B) (hEF : E.map f = F) :
    LinearMap.range E.mulVecLin ≤ (LinearMap.range F.mulVecLin).comap (limCokerRed f n₂) := by
  rintro _ ⟨v, rfl⟩
  subst hEF
  exact ⟨limCokerRed f n₁ v, (limCokerRed_mulVec f E v).symm⟩

end Red

section General

variable {R : Type*} [CommRing R] {Rk : ℕ → Type*} [∀ k, CommRing (Rk k)] {n₁ n₂ : ℕ}
  (π : ∀ k, R →+* Rk k) (ρ : ∀ k, Rk (k + 1) →+* Rk k)
  (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (Rk k)) (hmap : ∀ k, (Dk (k + 1)).map (ρ k) = Dk k)
  (D : Matrix (Fin n₂) (Fin n₁) R) (hD : ∀ k, D.map (π k) = Dk k)

/-- The transition `coker (Dk (k + 1)) → coker (Dk k)` induced by `ρ k`. -/
def limCokerTrans (k : ℕ) :
    (Fin n₂ → Rk (k + 1)) ⧸ LinearMap.range (Dk (k + 1)).mulVecLin →ₛₗ[ρ k]
      (Fin n₂ → Rk k) ⧸ LinearMap.range (Dk k).mulVecLin :=
  Submodule.mapQ _ _ (limCokerRed (ρ k) n₂) (limCokerRed_range_le _ _ _ (hmap k))

/-- Compatible families of classes in the level cokernels. -/
def limCokerFamilies :
    AddSubgroup (∀ k, (Fin n₂ → Rk k) ⧸ LinearMap.range (Dk k).mulVecLin) where
  carrier := {c | ∀ k, limCokerTrans ρ Dk hmap k (c (k + 1)) = c k}
  add_mem' ha hb k := by simp only [Pi.add_apply, map_add, ha k, hb k]
  zero_mem' k := by simp only [Pi.zero_apply, map_zero]
  neg_mem' ha k := by simp only [Pi.neg_apply, map_neg, ha k]

/-- The class map `coker D → coker (Dk k)`, `[w] ↦ [π k ∘ w]`. -/
def limCokerProj (k : ℕ) :
    (Fin n₂ → R) ⧸ LinearMap.range D.mulVecLin →ₛₗ[π k]
      (Fin n₂ → Rk k) ⧸ LinearMap.range (Dk k).mulVecLin :=
  Submodule.mapQ _ _ (limCokerRed (π k) n₂) (limCokerRed_range_le _ _ _ (hD k))

theorem limCokerTrans_proj (hπ : ∀ k, (ρ k).comp (π (k + 1)) = π k) (k : ℕ)
    (m : (Fin n₂ → R) ⧸ LinearMap.range D.mulVecLin) :
    limCokerTrans ρ Dk hmap k (limCokerProj π Dk D hD (k + 1) m) = limCokerProj π Dk D hD k m := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  simp only [limCokerTrans, limCokerProj, Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk (funext fun i => RingHom.congr_fun (hπ k) (w i))

/-- The comparison map `coker D → lim coker (Dk k)`. -/
def limCokerHom (hπ : ∀ k, (ρ k).comp (π (k + 1)) = π k) :
    (Fin n₂ → R) ⧸ LinearMap.range D.mulVecLin →+ limCokerFamilies ρ Dk hmap :=
  (AddMonoidHom.pi fun k => (limCokerProj π Dk D hD k).toAddMonoidHom).codRestrict _
    fun m k => limCokerTrans_proj π ρ Dk hmap D hD hπ k m

variable [∀ k, Finite (Rk k)]

theorem limCokerHom_injective (hπ : ∀ k, (ρ k).comp (π (k + 1)) = π k)
    (hsep : ∀ a : R, (∀ k, π k a = 0) → a = 0)
    (hlift : ∀ x : ∀ k, Rk k, (∀ k, ρ k (x (k + 1)) = x k) → ∃ a : R, ∀ k, π k a = x k) :
    Function.Injective (limCokerHom π ρ Dk hmap D hD hπ) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hne : ∀ k, Nonempty {u : Fin n₁ → Rk k // Dk k *ᵥ u = limCokerRed (π k) n₂ w} := by
    intro k
    have h : limCokerProj π Dk D hD k (Submodule.Quotient.mk w) = 0 :=
      congrArg (fun c : limCokerFamilies ρ Dk hmap =>
        (c : ∀ k, (Fin n₂ → Rk k) ⧸ LinearMap.range (Dk k).mulVecLin) k) hm
    rw [limCokerProj, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨u, hu⟩ := h
    exact ⟨⟨u, hu⟩⟩
  obtain ⟨x, hx⟩ := limCoker_exists_compat
    (X := fun k => {u : Fin n₁ → Rk k // Dk k *ᵥ u = limCokerRed (π k) n₂ w})
    fun k u => ⟨limCokerRed (ρ k) n₁ u.1, by
      have hu : Dk (k + 1) *ᵥ u.1 = limCokerRed (π (k + 1)) n₂ w := u.2
      rw [← hmap k, ← limCokerRed_mulVec, hu, limCokerRed_comp, hπ k]⟩
  choose v hv using fun i =>
    hlift (fun k => (x k).1 i) fun k => congrFun (congrArg Subtype.val (hx k)) i
  have hDv : D *ᵥ v = w := funext fun j => sub_eq_zero.mp (hsep _ fun k => by
    have e1 : ⇑(π k) ∘ v = (x k).1 := funext fun i => hv i k
    rw [map_sub, sub_eq_zero, RingHom.map_mulVec, hD k, e1]
    exact congrFun (x k).2 j)
  rw [← hDv]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self D.mulVecLin v)

theorem limCokerHom_surjective (hπ : ∀ k, (ρ k).comp (π (k + 1)) = π k)
    (hlift : ∀ x : ∀ k, Rk k, (∀ k, ρ k (x (k + 1)) = x k) → ∃ a : R, ∀ k, π k a = x k) :
    Function.Surjective (limCokerHom π ρ Dk hmap D hD hπ) := by
  rintro ⟨c, hc⟩
  have hne : ∀ k, Nonempty {u : Fin n₂ → Rk k //
      (Submodule.Quotient.mk u : (Fin n₂ → Rk k) ⧸ LinearMap.range (Dk k).mulVecLin) = c k} :=
    fun k => (Submodule.Quotient.mk_surjective _ (c k)).elim fun u hu => ⟨⟨u, hu⟩⟩
  obtain ⟨x, hx⟩ := limCoker_exists_compat (X := fun k => {u : Fin n₂ → Rk k //
      (Submodule.Quotient.mk u : (Fin n₂ → Rk k) ⧸ LinearMap.range (Dk k).mulVecLin) = c k})
    fun k u => ⟨limCokerRed (ρ k) n₂ u.1, by
      have hu : (Submodule.Quotient.mk u.1 : (Fin n₂ → Rk (k + 1)) ⧸
          LinearMap.range (Dk (k + 1)).mulVecLin) = c (k + 1) := u.2
      exact (congrArg (limCokerTrans ρ Dk hmap k) hu).trans (hc k)⟩
  choose W hW using fun i =>
    hlift (fun k => (x k).1 i) fun k => congrFun (congrArg Subtype.val (hx k)) i
  refine ⟨Submodule.Quotient.mk W, Subtype.ext (funext fun k => ?_)⟩
  have hxk : (Submodule.Quotient.mk (x k).1 : (Fin n₂ → Rk k) ⧸
      LinearMap.range (Dk k).mulVecLin) = c k := (x k).2
  show limCokerProj π Dk D hD k (Submodule.Quotient.mk W) = c k
  rw [limCokerProj, Submodule.mapQ_apply, ← hxk]
  exact congrArg Submodule.Quotient.mk (funext fun i => hW i k)

variable (hπ : ∀ k, (ρ k).comp (π (k + 1)) = π k) (hsep : ∀ a : R, (∀ k, π k a = 0) → a = 0)
  (hlift : ∀ x : ∀ k, Rk k, (∀ k, ρ k (x (k + 1)) = x k) → ∃ a : R, ∀ k, π k a = x k)

/-- **Cokernels over an inverse limit of finite rings.** `coker D` is the group of compatible
families of classes in the level cokernels `coker (Dk k)`, via `[w] ↦ ([π k ∘ w])_k`. -/
noncomputable def limCokerEquiv :
    (Fin n₂ → R) ⧸ LinearMap.range D.mulVecLin ≃+ limCokerFamilies ρ Dk hmap :=
  AddEquiv.ofBijective (limCokerHom π ρ Dk hmap D hD hπ)
    ⟨limCokerHom_injective π ρ Dk hmap D hD hπ hsep hlift,
      limCokerHom_surjective π ρ Dk hmap D hD hπ hlift⟩

theorem limCokerEquiv_apply (m : (Fin n₂ → R) ⧸ LinearMap.range D.mulVecLin) (k : ℕ) :
    (limCokerEquiv π ρ Dk hmap D hD hπ hsep hlift m :
      ∀ k, (Fin n₂ → Rk k) ⧸ LinearMap.range (Dk k).mulVecLin) k = limCokerProj π Dk D hD k m :=
  rfl

theorem limCokerEquiv_mk (w : Fin n₂ → R) (k : ℕ) :
    (limCokerEquiv π ρ Dk hmap D hD hπ hsep hlift (Submodule.Quotient.mk w) :
      ∀ k, (Fin n₂ → Rk k) ⧸ LinearMap.range (Dk k).mulVecLin) k =
      Submodule.Quotient.mk fun i => π k (w i) :=
  rfl

theorem limCokerEquiv_smul (r : R) (m : (Fin n₂ → R) ⧸ LinearMap.range D.mulVecLin) (k : ℕ) :
    (limCokerEquiv π ρ Dk hmap D hD hπ hsep hlift (r • m) :
      ∀ k, (Fin n₂ → Rk k) ⧸ LinearMap.range (Dk k).mulVecLin) k =
      π k r • (limCokerEquiv π ρ Dk hmap D hD hπ hsep hlift m :
        ∀ k, (Fin n₂ → Rk k) ⧸ LinearMap.range (Dk k).mulVecLin) k :=
  (limCokerProj π Dk D hD k).map_smulₛₗ r m

end General

section Tower

attribute [local instance] finite_towR

theorem towLimCoker_hmap {nb n₁ n₂ : ℕ} (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k))
    (hmap : ∀ k, bcMat (towRho nb k) (Dk (k + 1)) = Dk k) (k : ℕ) :
    (Dk (k + 1)).map (towRho nb k) = Dk k := by
  simpa only [bcMat_eq] using hmap k

theorem towLimCoker_hπ (nb k : ℕ) : (towRho nb k).comp (towLam nb (k + 1)) = towLam nb k :=
  RingHom.ext (towRho_towLam nb k)

theorem towLimCoker_hsep {nb : ℕ} (a : Outer.LamGroupRing nb) (ha : ∀ k, towLam nb k a = 0) :
    a = 0 :=
  towLam_eq_zero a ha

theorem towLimCoker_hlift {nb : ℕ} (x : ∀ k, towR nb k)
    (hx : ∀ k, towRho nb k (x (k + 1)) = x k) :
    ∃ a : Outer.LamGroupRing nb, ∀ k, towLam nb k a = x k :=
  ⟨towLift x hx, towLam_towLift x hx⟩

variable {nb n₁ n₂ : ℕ} (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k))
  (hmap : ∀ k, bcMat (towRho nb k) (Dk (k + 1)) = Dk k)

/-- Compatible families in the cokernels of the tower levels, transitions induced by
`towRho`. -/
noncomputable def towCokerFamilies :
    AddSubgroup (∀ k, (Fin n₂ → towR nb k) ⧸ LinearMap.range (Dk k).mulVecLin) :=
  limCokerFamilies (towRho nb) Dk (towLimCoker_hmap Dk hmap)

/-- **Cokernels over the tower limit** `Outer.LamGroupRing nb`, via
`[v] ↦ ([towLam nb k ∘ v])_k`. -/
noncomputable def towLimCokerEquiv (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))
    (hDA : ∀ k, DA.map (towLam nb k) = Dk k) :
    (Fin n₂ → Outer.LamGroupRing nb) ⧸ LinearMap.range DA.mulVecLin ≃+
      towCokerFamilies Dk hmap :=
  limCokerEquiv (towLam nb) (towRho nb) Dk (towLimCoker_hmap Dk hmap) DA hDA
    (towLimCoker_hπ nb) towLimCoker_hsep towLimCoker_hlift

theorem towLimCokerEquiv_mk (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))
    (hDA : ∀ k, DA.map (towLam nb k) = Dk k) (w : Fin n₂ → Outer.LamGroupRing nb) (k : ℕ) :
    (towLimCokerEquiv Dk hmap DA hDA (Submodule.Quotient.mk w) :
      ∀ k, (Fin n₂ → towR nb k) ⧸ LinearMap.range (Dk k).mulVecLin) k =
      Submodule.Quotient.mk fun i => towLam nb k (w i) :=
  rfl

theorem towLimCokerEquiv_smul (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))
    (hDA : ∀ k, DA.map (towLam nb k) = Dk k) (r : Outer.LamGroupRing nb)
    (m : (Fin n₂ → Outer.LamGroupRing nb) ⧸ LinearMap.range DA.mulVecLin) (k : ℕ) :
    (towLimCokerEquiv Dk hmap DA hDA (r • m) :
      ∀ k, (Fin n₂ → towR nb k) ⧸ LinearMap.range (Dk k).mulVecLin) k =
      towLam nb k r • (towLimCokerEquiv Dk hmap DA hDA m :
        ∀ k, (Fin n₂ → towR nb k) ⧸ LinearMap.range (Dk k).mulVecLin) k :=
  limCokerEquiv_smul (towLam nb) (towRho nb) Dk (towLimCoker_hmap Dk hmap) DA hDA
    (towLimCoker_hπ nb) towLimCoker_hsep towLimCoker_hlift r m k

end Tower

/-- Extend a sequence given from level one on by its image at level zero. -/
def limCokerSeqExtend {O : ℕ → Type*} [∀ n, CommRing (O n)] (ρ : ∀ n, O (n + 1) →+* O n)
    (x : ∀ k, O (k + 1)) : ∀ n, O n
  | 0 => ρ 0 (x 0)
  | k + 1 => x k

section SeqRingLim

open IwasawaLimit

variable {O : ℕ → Type*} [∀ n, CommRing (O n)] (ρ : ∀ n, O (n + 1) →+* O n)

theorem limCokerSeq_hπ (k : ℕ) :
    (ρ (k + 1)).comp (seqRingLimProj ρ (k + 1 + 1)) = seqRingLimProj ρ (k + 1) :=
  RingHom.ext (seqRingLimProj_compat ρ (k + 1))

/-- Separation for the ring of compatible sequences, read from level one on. -/
theorem limCokerSeqSep (a : seqRingLim ρ) (ha : ∀ k, seqRingLimProj ρ (k + 1) a = 0) :
    a = 0 := by
  have h0 := seqRingLimProj_compat ρ 0 a
  rw [ha 0, map_zero] at h0
  refine Subtype.ext (funext fun n => ?_)
  rcases n with _ | k
  · exact h0.symm
  · exact ha k

/-- Lifting for the ring of compatible sequences, read from level one on. -/
theorem limCokerSeqLift (x : ∀ k, O (k + 1)) (hx : ∀ k, ρ (k + 1) (x (k + 1)) = x k) :
    ∃ a : seqRingLim ρ, ∀ k, seqRingLimProj ρ (k + 1) a = x k :=
  ⟨⟨limCokerSeqExtend ρ x, fun n => match n with
    | 0 => rfl
    | k + 1 => hx k⟩, fun _ => rfl⟩

end SeqRingLim

section Cyc

open IwasawaLimit

attribute [local instance] finite_cycLevel

theorem limCokerCyc_hEmap {nb n₁ n₂ : ℕ} (x : Fin nb → ZMod 2)
    (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k))
    (hmap : ∀ k, bcMat (towRho nb k) (Dk (k + 1)) = Dk k)
    (hchar : ∀ k, (cycTransition (k + 1)).comp (charTow x (k + 1)) =
      (charTow x k).comp (towRho nb k)) (k : ℕ) :
    ((Dk (k + 1)).map (charTow x (k + 1))).map (cycTransition (k + 1)) =
      (Dk k).map (charTow x k) := by
  rw [Matrix.map_map, ← RingHom.coe_comp, hchar k, RingHom.coe_comp, ← Matrix.map_map,
    towLimCoker_hmap Dk hmap k]

theorem limCokerCyc_hE {nb n₁ n₂ : ℕ} (x : Fin nb → ZMod 2)
    (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k))
    (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))
    (hDA : ∀ k, DA.map (towLam nb k) = Dk k) (xΛ : Outer.LamGroupRing nb →+* cycIwasawaRing)
    (hxΛ : ∀ k, (seqRingLimProj cycTransition (k + 1)).comp xΛ =
      (charTow x k).comp (towLam nb k)) (k : ℕ) :
    (DA.map xΛ).map (seqRingLimProj cycTransition (k + 1)) = (Dk k).map (charTow x k) := by
  rw [Matrix.map_map, ← RingHom.coe_comp, hxΛ k, RingHom.coe_comp, ← Matrix.map_map, hDA k]

variable {n₁ n₂ : ℕ} (Ek : ∀ k, Matrix (Fin n₂) (Fin n₁) (cycLevel (k + 1)))
  (hEmap : ∀ k, (Ek (k + 1)).map (cycTransition (k + 1)) = Ek k)

/-- Compatible families in the cokernels of the cyclotomic levels `cycLevel (k + 1)`. -/
noncomputable def limCokerCycFamilies :
    AddSubgroup (∀ k, (Fin n₂ → cycLevel (k + 1)) ⧸ LinearMap.range (Ek k).mulVecLin) :=
  limCokerFamilies (fun k => cycTransition (k + 1)) Ek hEmap

/-- **Cokernels over `cycIwasawaRing`**, the limit of the levels `cycLevel (k + 1)`, via
`[v] ↦ ([seqRingLimProj cycTransition (k + 1) ∘ v])_k`. -/
noncomputable def limCokerCycEquiv (E : Matrix (Fin n₂) (Fin n₁) cycIwasawaRing)
    (hE : ∀ k, E.map (seqRingLimProj cycTransition (k + 1)) = Ek k) :
    (Fin n₂ → cycIwasawaRing) ⧸ LinearMap.range E.mulVecLin ≃+ limCokerCycFamilies Ek hEmap :=
  limCokerEquiv (fun k => seqRingLimProj cycTransition (k + 1)) (fun k => cycTransition (k + 1))
    Ek hEmap E hE (limCokerSeq_hπ cycTransition) (limCokerSeqSep cycTransition)
    (limCokerSeqLift cycTransition)

theorem limCokerCycEquiv_mk (E : Matrix (Fin n₂) (Fin n₁) cycIwasawaRing)
    (hE : ∀ k, E.map (seqRingLimProj cycTransition (k + 1)) = Ek k)
    (w : Fin n₂ → cycIwasawaRing) (k : ℕ) :
    (limCokerCycEquiv Ek hEmap E hE (Submodule.Quotient.mk w) :
      ∀ k, (Fin n₂ → cycLevel (k + 1)) ⧸ LinearMap.range (Ek k).mulVecLin) k =
      Submodule.Quotient.mk fun i => seqRingLimProj cycTransition (k + 1) (w i) :=
  rfl

theorem limCokerCycEquiv_smul (E : Matrix (Fin n₂) (Fin n₁) cycIwasawaRing)
    (hE : ∀ k, E.map (seqRingLimProj cycTransition (k + 1)) = Ek k) (r : cycIwasawaRing)
    (m : (Fin n₂ → cycIwasawaRing) ⧸ LinearMap.range E.mulVecLin) (k : ℕ) :
    (limCokerCycEquiv Ek hEmap E hE (r • m) :
      ∀ k, (Fin n₂ → cycLevel (k + 1)) ⧸ LinearMap.range (Ek k).mulVecLin) k =
      seqRingLimProj cycTransition (k + 1) r • (limCokerCycEquiv Ek hEmap E hE m :
        ∀ k, (Fin n₂ → cycLevel (k + 1)) ⧸ LinearMap.range (Ek k).mulVecLin) k :=
  limCokerEquiv_smul (fun k => seqRingLimProj cycTransition (k + 1))
    (fun k => cycTransition (k + 1)) Ek hEmap E hE (limCokerSeq_hπ cycTransition)
    (limCokerSeqSep cycTransition) (limCokerSeqLift cycTransition) r m k

/-- The form used downstream: `DA` over the tower limit, pushed to `cycIwasawaRing` along a
map `xΛ` compatible with the level characters `charTow x k`. -/
noncomputable def limCokerCycEquivOfTow {nb : ℕ} (x : Fin nb → ZMod 2)
    (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k))
    (hmap : ∀ k, bcMat (towRho nb k) (Dk (k + 1)) = Dk k)
    (hchar : ∀ k, (cycTransition (k + 1)).comp (charTow x (k + 1)) =
      (charTow x k).comp (towRho nb k))
    (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))
    (hDA : ∀ k, DA.map (towLam nb k) = Dk k) (xΛ : Outer.LamGroupRing nb →+* cycIwasawaRing)
    (hxΛ : ∀ k, (seqRingLimProj cycTransition (k + 1)).comp xΛ =
      (charTow x k).comp (towLam nb k)) :
    (Fin n₂ → cycIwasawaRing) ⧸ LinearMap.range (DA.map xΛ).mulVecLin ≃+
      limCokerCycFamilies (fun k => (Dk k).map (charTow x k)) (limCokerCyc_hEmap x Dk hmap hchar) :=
  limCokerCycEquiv _ _ (DA.map xΛ) (limCokerCyc_hE x Dk DA hDA xΛ hxΛ)

end Cyc

end ZInQ.Manuscript.RC.Even.AppE
