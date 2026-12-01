import ZInQKernel.Contrib.OneProof.KatoEtaleEllCone

/-!
# ELLIOT E9, file 3 (X3): the Iwasawa-level identification `ε_q` and its base change (PROVED)

Generic in the input data, no engine needed. Given

* an inverse system of additive groups `A k` with transitions `tA k : A (k+1) →+ A k`;
* levelwise actions `actA k : cycLevel (k+1) →+* AddMonoid.End (A k)` compatible with `tA` and
  `cycTransition` (`hAct`);
* a system of `cycIwasawaRing`-modules `B n` with transitions `pB n : B (n+1) →ₗ B n` (instantiated
  with `B n = (T.E n).Hf1`, `pB = T.pHf1`, resp. `Hf2`, for a K16 tower `T`);
* additive equivalences `φ k : A k ≃+ B (k+1)` compatible with the transitions (`hφt`) and the
  actions (`hφa`: `φ k (actA k (proj_{k+1} l) a) = l • φ k a`),

we get:

* `E9Lev actA k` (`= A k`) with `e9ActModule k`: the `cycIwasawaRing`-module through
  `actA k ∘ proj_{k+1}`; `e9LimMod`: the
  compatible-sequence limit `lim_k A k` (`seqLim` of the `tA`), acting levelwise;
* `e9Shift`: `lim_n B (n+1) ≃ lim_n B n` (dropping level `0`);
* **`e9Eps`**: `lim_k A k ≃ₗ[cycIwasawaRing] lim_n B n`, `(a_k)_k ↦ (b_n)_n` with
  `b_{k+1} = φ k a_k`;
* for a K16 tower `T`: `e9Eps1`/`e9Eps2` into `T.limHf1`/`T.limHf2`;
* **`e9EpsAtPrime1`/`e9EpsAtPrime2`**: for `katoK16EllConeData ℓ hℓ fam x 𝔭` (whose tower is
  `katoK16LamTower ℚ (ellFamilyM ℓ fam) (conc_hc …)`, `rfl`):
  `A_𝔭 ⊗[cycIwasawaRing] lim_k A k ≃ₗ[A_𝔭] C.Mfull`, resp. `C.H2full`.

Checked by `rfl`: `cycIwasawaRing = seqRingLim cycTransition` (`O n = cycLevel n`);
`katoELAtPrimeAlgebra 𝔭 = cycLocalizationAlgebra 𝔭`; `C.Mfull = A_𝔭 ⊗ (katoK16LamTower …).limHf1`,
`C.H2full = A_𝔭 ⊗ (…).limHf2`; `(k16TermF (Xs := k16U ℚ M) q).obj F = (katoK16HqU ℚ M q).obj F`.

Edition 2: universe-polymorphic in the levels (`A : ℕ → Type u`, `B : ℕ → Type v`); `e9Eps` now
goes through the cross-universe levelwise equivalence `e9LimEquiv` (same maps, same `rfl` lemmas).

Local instances only: `e9LevAddCommGroup`, `e9ActModule` on the type synonym `E9Lev` (consumers add
`attribute [local instance] AppE.e9LevAddCommGroup AppE.e9ActModule`).
-/

noncomputable section

open scoped TensorProduct
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16Finiteness ZInQ.Contrib.CloudB3RC53

namespace ZInQ.Manuscript.RC.Even.AppE

universe u v

section Shift

variable {R : Type*} [Ring R] {B : ℕ → Type*} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
  (pB : ∀ n, B (n + 1) →ₗ[R] B n)

/-- Prepend level `0` to a sequence indexed from `1`. -/
def e9Prepend (y : ∀ n, B (n + 1)) : ∀ n, B n
  | 0 => pB 0 (y 0)
  | n + 1 => y n

/-- **Dropping level `0`**: `lim_n B (n+1) ≃ₗ lim_n B n`. -/
def e9Shift : seqLim (A := fun n => B (n + 1)) (fun n => pB (n + 1)) ≃ₗ[R] seqLim pB where
  toFun y := ⟨e9Prepend pB y.1, (mem_seqLim _).mpr fun n => by
    cases n with
    | zero => rfl
    | succ n => exact (mem_seqLim _).mp y.2 n⟩
  invFun x := ⟨fun n => x.1 (n + 1), (mem_seqLim _).mpr fun n => (mem_seqLim _).mp x.2 (n + 1)⟩
  map_add' y y' := by
    apply Subtype.ext
    funext n
    cases n with
    | zero => exact map_add _ _ _
    | succ n => rfl
  map_smul' r y := by
    apply Subtype.ext
    funext n
    cases n with
    | zero => exact map_smul _ _ _
    | succ n => rfl
  left_inv y := rfl
  right_inv x := by
    apply Subtype.ext
    funext n
    cases n with
    | zero => exact (mem_seqLim _).mp x.2 0
    | succ n => rfl

theorem e9Shift_apply_succ (y : seqLim (A := fun n => B (n + 1)) (fun n => pB (n + 1))) (n : ℕ) :
    (e9Shift pB y).1 (n + 1) = y.1 n := rfl

end Shift

section Lim

variable {A : ℕ → Type u} [∀ k, AddCommGroup (A k)] (tA : ∀ k, A (k + 1) →+ A k)
  (actA : ∀ k, cycLevel (k + 1) →+* AddMonoid.End (A k))
  (hAct : ∀ k (r : cycLevel (k + 2)) (a : A (k + 1)),
    tA k (actA (k + 1) r a) = actA k (cycTransition (k + 1) r) (tA k a))

/-- The level `A k`, tagged with the action `actA` (so that its module structure is an instance). -/
def E9Lev (_actA : ∀ k, cycLevel (k + 1) →+* AddMonoid.End (A k)) (k : ℕ) : Type u := A k

/-- The additive group of `E9Lev actA k` (local instance). -/
abbrev e9LevAddCommGroup (k : ℕ) : AddCommGroup (E9Lev actA k) :=
  inferInstanceAs (AddCommGroup (A k))

attribute [local instance] e9LevAddCommGroup

/-- `A k` as a `cycIwasawaRing`-module through `actA k ∘ proj_{k+1}` (local instance). -/
abbrev e9ActModule (k : ℕ) : Module cycIwasawaRing (E9Lev actA k) :=
  Module.compHom (A k) ((actA k).comp (seqRingLimProj cycTransition (k + 1)))

attribute [local instance] e9ActModule

theorem e9Act_smul (k : ℕ) (l : cycIwasawaRing) (a : E9Lev actA k) :
    l • a = actA k (seqRingLimProj cycTransition (k + 1) l) a := rfl

theorem e9Proj_succ (k : ℕ) (l : cycIwasawaRing) :
    cycTransition (k + 1) (seqRingLimProj cycTransition (k + 2) l) =
      seqRingLimProj cycTransition (k + 1) l :=
  l.2 (k + 1)

include hAct in
/-- The transitions as `cycIwasawaRing`-linear maps. -/
def e9LinT (k : ℕ) : E9Lev actA (k + 1) →ₗ[cycIwasawaRing] E9Lev actA k where
  toFun := tA k
  map_add' := map_add _
  map_smul' l a := by
    exact (hAct k (seqRingLimProj cycTransition (k + 2) l) a).trans
      (congrArg (fun r => actA k r (tA k a)) (e9Proj_succ k l))

/-- **`lim_k A k`** as a `cycIwasawaRing`-module, acting levelwise. -/
abbrev e9LimMod : Submodule cycIwasawaRing (∀ k, E9Lev actA k) := seqLim (e9LinT tA actA hAct)

variable {B : ℕ → Type v} [∀ n, AddCommGroup (B n)] [∀ n, Module cycIwasawaRing (B n)]
  (pB : ∀ n, B (n + 1) →ₗ[cycIwasawaRing] B n) (φ : ∀ k, A k ≃+ B (k + 1))
  (hφt : ∀ k (a : A (k + 1)), φ k (tA k a) = pB (k + 1) (φ (k + 1) a))
  (hφa : ∀ k (l : cycIwasawaRing) (a : A k),
    φ k (actA k (seqRingLimProj cycTransition (k + 1) l) a) = l • φ k a)

include hφa in
/-- The level equivalences as `cycIwasawaRing`-linear equivalences. -/
def e9LinEquiv (k : ℕ) : E9Lev actA k ≃ₗ[cycIwasawaRing] B (k + 1) where
  toAddEquiv := φ k
  map_smul' l a := hφa k l a

include hφt hφa in
/-- The levelwise equivalence of the limits (the levels may lie in different universes). -/
def e9LimEquiv : e9LimMod tA actA hAct ≃ₗ[cycIwasawaRing]
    seqLim (A := fun n => B (n + 1)) (fun n => pB (n + 1)) where
  toFun a := ⟨fun k => φ k (a.1 k), (mem_seqLim _).mpr fun k => by
    have h : tA k (a.1 (k + 1)) = a.1 k := (mem_seqLim _).mp a.2 k
    change pB (k + 1) (φ (k + 1) (a.1 (k + 1))) = φ k (a.1 k)
    exact (hφt k (a.1 (k + 1))).symm.trans (congrArg (φ k) h)⟩
  invFun b := ⟨fun k => (φ k).symm (b.1 k), (mem_seqLim _).mpr fun k => by
    have h : pB (k + 1) (b.1 (k + 1)) = b.1 k := (mem_seqLim _).mp b.2 k
    change tA k ((φ (k + 1)).symm (b.1 (k + 1))) = (φ k).symm (b.1 k)
    rw [(φ k).eq_symm_apply, hφt, AddEquiv.apply_symm_apply]
    exact h⟩
  map_add' a a' := Subtype.ext (funext fun k => map_add (φ k) (a.1 k) (a'.1 k))
  map_smul' l a := Subtype.ext (funext fun k => hφa k l (a.1 k))
  left_inv a := Subtype.ext (funext fun k => (φ k).symm_apply_apply (a.1 k))
  right_inv b := Subtype.ext (funext fun k => (φ k).apply_symm_apply (b.1 k))

include hφt hφa in
/-- **`ε`**: `lim_k A k ≃ₗ[cycIwasawaRing] lim_n B n`, `b_{k+1} = φ k a_k`. -/
def e9Eps : e9LimMod tA actA hAct ≃ₗ[cycIwasawaRing] seqLim pB :=
  (e9LimEquiv tA actA hAct pB φ hφt hφa).trans (e9Shift pB)

theorem e9Eps_apply_succ (a : e9LimMod tA actA hAct) (k : ℕ) :
    (e9Eps tA actA hAct pB φ hφt hφa a).1 (k + 1) = φ k (a.1 k) := rfl

theorem e9Eps_apply_zero (a : e9LimMod tA actA hAct) :
    (e9Eps tA actA hAct pB φ hφt hφa a).1 0 = pB 0 (φ 0 (a.1 0)) := rfl

section Tower

variable (T : K16Tower cycIwasawaRing)

/-- **`ε₁`** into a K16 tower's `limHf1`. -/
def e9Eps1 (φ : ∀ k, A k ≃+ (T.E (k + 1)).Hf1)
    (hφt : ∀ k (a : A (k + 1)), φ k (tA k a) = T.pHf1 (k + 1) (φ (k + 1) a))
    (hφa : ∀ k (l : cycIwasawaRing) (a : A k),
      φ k (actA k (seqRingLimProj cycTransition (k + 1) l) a) = l • φ k a) :
    e9LimMod tA actA hAct ≃ₗ[cycIwasawaRing] T.limHf1 :=
  e9Eps (B := fun n => (T.E n).Hf1) tA actA hAct T.pHf1 φ hφt hφa

/-- **`ε₂`** into a K16 tower's `limHf2`. -/
def e9Eps2 (φ : ∀ k, A k ≃+ (T.E (k + 1)).Hf2)
    (hφt : ∀ k (a : A (k + 1)), φ k (tA k a) = T.pHf2 (k + 1) (φ (k + 1) a))
    (hφa : ∀ k (l : cycIwasawaRing) (a : A k),
      φ k (actA k (seqRingLimProj cycTransition (k + 1) l) a) = l • φ k a) :
    e9LimMod tA actA hAct ≃ₗ[cycIwasawaRing] T.limHf2 :=
  e9Eps (B := fun n => (T.E n).Hf2) tA actA hAct T.pHf2 φ hφt hφa

end Tower

section AtPrime

variable {N₀ : ℕ} (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
  (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

/-- **The base change of `ε₁` at `𝔭`**: `A_𝔭 ⊗ lim_k A k ≃ₗ[A_𝔭] C.Mfull` for
`C = katoK16EllConeData ℓ hℓ fam x 𝔭` (`C.Mfull = A_𝔭 ⊗ (katoK16LamTower …).limHf1`, `rfl`). -/
def e9EpsAtPrime1
    (φ : ∀ k, A k ≃+ haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      ((katoK16LamTower ℚ (ellFamilyM ℓ fam) (conc_hc (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x))).E (k + 1)).Hf1)
    (hφt : ∀ k (a : A (k + 1)), φ k (tA k a) =
      haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      (katoK16LamTower ℚ (ellFamilyM ℓ fam) (conc_hc (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x))).pHf1 (k + 1) (φ (k + 1) a))
    (hφa : ∀ k (l : cycIwasawaRing) (a : A k),
      φ k (actA k (seqRingLimProj cycTransition (k + 1) l) a) = l • φ k a) :
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] e9LimMod tA actA hAct ≃ₗ[Localization.AtPrime 𝔭]
      (katoK16EllConeData ℓ hℓ fam x 𝔭).Mfull :=
  letI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  LinearEquiv.baseChange cycIwasawaRing (Localization.AtPrime 𝔭) _ _
    (e9Eps1 tA actA hAct _ φ hφt hφa)

/-- **The base change of `ε₂` at `𝔭`**: `A_𝔭 ⊗ lim_k A k ≃ₗ[A_𝔭] C.H2full`. -/
def e9EpsAtPrime2
    (φ : ∀ k, A k ≃+ haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      ((katoK16LamTower ℚ (ellFamilyM ℓ fam) (conc_hc (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x))).E (k + 1)).Hf2)
    (hφt : ∀ k (a : A (k + 1)), φ k (tA k a) =
      haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      (katoK16LamTower ℚ (ellFamilyM ℓ fam) (conc_hc (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x))).pHf2 (k + 1) (φ (k + 1) a))
    (hφa : ∀ k (l : cycIwasawaRing) (a : A k),
      φ k (actA k (seqRingLimProj cycTransition (k + 1) l) a) = l • φ k a) :
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] e9LimMod tA actA hAct ≃ₗ[Localization.AtPrime 𝔭]
      (katoK16EllConeData ℓ hℓ fam x 𝔭).H2full :=
  letI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  LinearEquiv.baseChange cycIwasawaRing (Localization.AtPrime 𝔭) _ _
    (e9Eps2 tA actA hAct _ φ hφt hφa)

theorem e9EpsAtPrime1_tmul
    (φ : ∀ k, A k ≃+ haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      ((katoK16LamTower ℚ (ellFamilyM ℓ fam) (conc_hc (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x))).E (k + 1)).Hf1)
    (hφt : ∀ k (a : A (k + 1)), φ k (tA k a) =
      haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      (katoK16LamTower ℚ (ellFamilyM ℓ fam) (conc_hc (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x))).pHf1 (k + 1) (φ (k + 1) a))
    (hφa : ∀ k (l : cycIwasawaRing) (a : A k),
      φ k (actA k (seqRingLimProj cycTransition (k + 1) l) a) = l • φ k a)
    (r : Localization.AtPrime 𝔭) (a : e9LimMod tA actA hAct) :
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    e9EpsAtPrime1 tA actA hAct ℓ hℓ fam x 𝔭 φ hφt hφa (r ⊗ₜ a) =
      haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      (r ⊗ₜ e9Eps1 tA actA hAct _ φ hφt hφa a :
        Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] _) := rfl

end AtPrime

end Lim

end ZInQ.Manuscript.RC.Even.AppE
