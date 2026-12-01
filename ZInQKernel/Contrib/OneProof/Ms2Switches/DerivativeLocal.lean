import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Selmer

/-!
# Derivative local conditions as actual objects (Proposition 9.6, switches at new inert primes)

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-derivative-switch` (tex 4834–4908): at a
derivative prime one uses the split local model
```
L_v = D⁰ ⊕ (F_v ⊕ S_v)[-1] ⊕ D²[-2]
```
with zero differential, where `D⁰` and `D²` are dual and `F_v`, `S_v` are the finite and singular
isotropic planes, and the four local conditions
```
U_str = D⁰,  U_F = D⁰ ⊕ F_v[-1],  U_S = D⁰ ⊕ S_v[-1],  U_rel = D⁰ ⊕ (F_v ⊕ S_v)[-1]
```
(the relaxed condition omits `D²[-2]`). The text records `U_str^⊥ = U_rel`, that the two plane
conditions are self-orthogonal (tex 5165–5170: `D⁰` pairs with `D²`, `S` pairs perfectly with
`F`, the pairing on `S` is zero, hence `(D⁰ ⊕ S[-1])^⊥ = D⁰ ⊕ S[-1]`), and the cone triangles
`C_str → C_F → F_v[-1] →` and `C_str → C_S → S_v[-1] →`.

This file builds these objects over an arbitrary commutative coefficient ring `k`:

* `zCx k A B C`: the complex `A ⊕ B[-1] ⊕ C[-2]` with zero differential (as a `GCx k`), and
  `zHom a b c` the chain map given by three linear maps; `splitL k D0 F S D2 = zCx k D0 (F × S) D2`.
* `condStr`, `condF`, `condS`, `condRel` and their inclusions `inclStr`, `inclF`, `inclS`,
  `inclRel` into `splitL` (degreewise injective, `incl*_injective`), the inclusions
  `strToF`, `strToS`, `fToRel`, `sToRel`, `strToRel`, all compatible (`*_compat`), and all
  bijective in degree `0` (`incl*_bijective_zero`: the four conditions retain `D⁰`).
* `SplitPairing`: a perfect pairing `π02 : D0 × D2 → k` and a perfect pairing `β` on `F × S`
  with `F × 0` and `0 × S` isotropic and perfect cross pairing; `splitPair` (degree `n` against
  degree `2 − n`), the degreewise orthogonal `orth`, and
  `orth_condStr : orth (img inclStr) = img inclRel`, `orth_condRel`, `orth_condF`, `orth_condS`.
* The transported pairing `β(x, y) = ε ⟨x, J y⟩` on `k × k` (`transportedForm`, with `altForm`
  alternating and perfect, `jMap ∘ jMap = id`), packaged as a `SplitPairing`
  (`transportedPairing`), which is also the non-vacuity example.
* The model short exact sequences `0 → condStr → condF → F[-1] → 0`, `0 → condStr → condS →
  S[-1] → 0`, `0 → condStr → condRel → (F × S)[-1] → 0`, `0 → condF → condRel → S[-1] → 0`,
  `0 → condS → condRel → F[-1] → 0` (`*SES_shortExact`, Mathlib `ShortComplex.ShortExact` of
  the cochain complexes).
* At a new place: local conditions `Δ` on the old places `ι`, a new place `none : Option ι` with
  its local group `Gv none` and localization `loc none`, and a chain map
  `iL : splitL → C^•_cont(G_none, M)` (not assumed to be a quasi-isomorphism); the extended
  conditions `extendCond Δ (ghomComp inclX iL)` (`condsStr`, `condsF`, `condsS`, `condsRel`),
  their Selmer data, the change-of-condition chain maps of Selmer complexes (`selStrToF`, ...,
  via the repo's `condMap`), their compatibility, and the short exact sequences of Selmer
  complexes `0 → C_str → C_F → F[-1] → 0`, `0 → C_str → C_S → S[-1] → 0`,
  `0 → C_F → C_rel → S[-1] → 0`, `0 → C_S → C_rel → F[-1] → 0`,
  `0 → C_str → C_rel → (F × S)[-1] → 0` (`sel*SES_shortExact`), with long exact cohomology
  sequences (`selStrFSES_les`, `selStrSSES_les`).

Not formalized here: the comparison `iL` with the actual local cochains at a new inert prime and
its quasi-isomorphism property, and the isotropy homotopies on the actual local complex (separate
local inputs).

Kinds: all declarations are genuine definitions or PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Switches

open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.SelmerDuality ZInQ.Manuscript.RC.SelmerComplex

universe u

variable {k : Type u} [CommRing k]

/-! ### Short exact sequences of relation-indexed complexes -/

section SES

variable {A B C : GCx k}

/-- The short complex `A → B → C` of Mathlib cochain complexes attached to two chain maps with
zero composite. -/
def ghomSES (f : GHom A B) (g : GHom B C)
    (hfg : ∀ i (x : A.X i), g.f i i rfl (f.f i i rfl x) = 0) :
    ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  ShortComplex.mk (GHom.toCC f) (GHom.toCC g) (by
    rw [GHom.toCC_comp]
    ext i x
    exact hfg i x)

/-- A degreewise short exact pair of chain maps gives a short exact sequence of cochain
complexes. PROVED. -/
theorem ghomSES_shortExact (f : GHom A B) (g : GHom B C)
    (hfg : ∀ i (x : A.X i), g.f i i rfl (f.f i i rfl x) = 0)
    (hi : ∀ i, Function.Injective (f.f i i rfl)) (hs : ∀ i, Function.Surjective (g.f i i rfl))
    (he : ∀ i (y : B.X i), g.f i i rfl y = 0 → ∃ x, f.f i i rfl x = y) :
    (ghomSES f g hfg).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ?_
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    exact he i y hy
  · rw [ModuleCat.mono_iff_injective]
    exact hi i
  · rw [ModuleCat.epi_iff_surjective]
    exact hs i

end SES

/-! ### Three-term complexes with zero differential -/

section ThreeTerm

variable (k)

/-- The terms of `A ⊕ B[-1] ⊕ C[-2]`: `A` in degree `0`, `B` in degree `1`, `C` in degree `2`,
zero elsewhere. -/
def zX (A B C : Type u) [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] : ℤ → ModuleCat.{u} k
  | .ofNat 0 => ModuleCat.of k A
  | .ofNat 1 => ModuleCat.of k B
  | .ofNat 2 => ModuleCat.of k C
  | _ => ModuleCat.of k PUnit.{u + 1}

/-- **The complex `A ⊕ B[-1] ⊕ C[-2]` with zero differential.** -/
def zCx (A B C : Type u) [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] : GCx k where
  X := zX k A B C
  d _ _ _ := 0
  d_d _ _ _ _ _ _ := rfl

variable {k}
variable {A B C A' B' C' A'' B'' C'' : Type u}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  [AddCommGroup A'] [Module k A'] [AddCommGroup B'] [Module k B'] [AddCommGroup C'] [Module k C']
  [AddCommGroup A''] [Module k A''] [AddCommGroup B''] [Module k B'']
  [AddCommGroup C''] [Module k C'']

/-- The components of `zHom`. -/
def zF (a : A →ₗ[k] A') (b : B →ₗ[k] B') (c : C →ₗ[k] C') :
    ∀ i : ℤ, zX k A B C i →ₗ[k] zX k A' B' C' i
  | .ofNat 0 => a
  | .ofNat 1 => b
  | .ofNat 2 => c
  | _ => 0

/-- **The chain map `zCx A B C → zCx A' B' C'` given by `a`, `b`, `c` in degrees `0, 1, 2`.** -/
def zHom (a : A →ₗ[k] A') (b : B →ₗ[k] B') (c : C →ₗ[k] C') :
    GHom (zCx k A B C) (zCx k A' B' C') where
  f i j h := by subst h; exact zF a b c i
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    change zF a b c i₁ 0 = 0
    exact map_zero _

variable (a : A →ₗ[k] A') (b : B →ₗ[k] B') (c : C →ₗ[k] C')
  (a' : A' →ₗ[k] A'') (b' : B' →ₗ[k] B'') (c' : C' →ₗ[k] C'')

theorem zHom_f_zero (x : A) : (zHom a b c).f 0 0 rfl x = a x := rfl

theorem zHom_f_one (x : B) : (zHom a b c).f 1 1 rfl x = b x := rfl

theorem zHom_f_two (x : C) : (zHom a b c).f 2 2 rfl x = c x := rfl

/-- Composition of `zHom`s, degreewise. PROVED. -/
theorem zHom_comp_apply :
    ∀ (i : ℤ) (x : (zCx k A B C).X i),
      (zHom a' b' c').f i i rfl ((zHom a b c).f i i rfl x) =
        (zHom (a'.comp a) (b'.comp b) (c'.comp c)).f i i rfl x
  | .ofNat 0, _ => rfl
  | .ofNat 1, _ => rfl
  | .ofNat 2, _ => rfl
  | .ofNat (_ + 3), _ => rfl
  | .negSucc _, _ => rfl

/-- Compatibility of `zHom`s from compatibility of their components. PROVED. -/
theorem zHom_comp_eq {a'' : A →ₗ[k] A''} {b'' : B →ₗ[k] B''} {c'' : C →ₗ[k] C''}
    (ha : a'.comp a = a'') (hb : b'.comp b = b'') (hc : c'.comp c = c'') (i : ℤ)
    (x : (zCx k A B C).X i) :
    (zHom a' b' c').f i i rfl ((zHom a b c).f i i rfl x) = (zHom a'' b'' c'').f i i rfl x := by
  subst ha hb hc
  exact zHom_comp_apply a b c a' b' c' i x

/-- `zHom` is degreewise injective when its components are. PROVED. -/
theorem zHom_injective (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) : ∀ i, Function.Injective ((zHom a b c).f i i rfl)
  | .ofNat 0 => ha
  | .ofNat 1 => hb
  | .ofNat 2 => hc
  | .ofNat (_ + 3) => fun _ _ _ => rfl
  | .negSucc _ => fun _ _ _ => rfl

/-- `zHom` is degreewise surjective when its components are. PROVED. -/
theorem zHom_surjective (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hc : Function.Surjective c) : ∀ i, Function.Surjective ((zHom a b c).f i i rfl)
  | .ofNat 0 => ha
  | .ofNat 1 => hb
  | .ofNat 2 => hc
  | .ofNat (_ + 3) => fun _ => ⟨PUnit.unit, rfl⟩
  | .negSucc _ => fun _ => ⟨PUnit.unit, rfl⟩

/-- `zHom`s are degreewise exact when their components are. PROVED. -/
theorem zHom_exact (ea : Function.Exact a a') (eb : Function.Exact b b')
    (ec : Function.Exact c c') :
    ∀ i (y : (zCx k A' B' C').X i), (zHom a' b' c').f i i rfl y = 0 →
      ∃ x, (zHom a b c).f i i rfl x = y
  | .ofNat 0, y, hy => (ea y).1 hy
  | .ofNat 1, y, hy => (eb y).1 hy
  | .ofNat 2, y, hy => (ec y).1 hy
  | .ofNat (_ + 3), _, _ => ⟨PUnit.unit, rfl⟩
  | .negSucc _, _, _ => ⟨PUnit.unit, rfl⟩

/-- `zHom`s have zero composite when their components do. PROVED. -/
theorem zHom_comp_zero (ea : Function.Exact a a') (eb : Function.Exact b b')
    (ec : Function.Exact c c') :
    ∀ i (x : (zCx k A B C).X i), (zHom a' b' c').f i i rfl ((zHom a b c).f i i rfl x) = 0
  | .ofNat 0, x => (ea (a x)).2 ⟨x, rfl⟩
  | .ofNat 1, x => (eb (b x)).2 ⟨x, rfl⟩
  | .ofNat 2, x => (ec (c x)).2 ⟨x, rfl⟩
  | .ofNat (_ + 3), _ => rfl
  | .negSucc _, _ => rfl

end ThreeTerm

/-! ### Elementary exactness facts -/

section Exact

variable {X Y Z : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]

theorem exact_id_zero : Function.Exact (LinearMap.id : X →ₗ[k] X) (0 : X →ₗ[k] PUnit.{u + 1}) :=
  fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩

theorem exact_zero_id : Function.Exact (0 : PUnit.{u + 1} →ₗ[k] X) (LinearMap.id : X →ₗ[k] X) :=
  fun _ => ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

theorem exact_zero_zero :
    Function.Exact (0 : PUnit.{u + 1} →ₗ[k] PUnit.{u + 1}) (0 : PUnit.{u + 1} →ₗ[k] PUnit.{u + 1}) :=
  fun _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩

theorem exact_inl_snd : Function.Exact (LinearMap.inl k X Y) (LinearMap.snd k X Y) := by
  intro y
  constructor
  · intro h
    exact ⟨y.1, Prod.ext rfl h.symm⟩
  · rintro ⟨x, rfl⟩
    rfl

theorem exact_inr_fst : Function.Exact (LinearMap.inr k X Y) (LinearMap.fst k X Y) := by
  intro y
  constructor
  · intro h
    exact ⟨y.2, Prod.ext h.symm rfl⟩
  · rintro ⟨x, rfl⟩
    rfl

theorem injective_zero_punit (f : PUnit.{u + 1} →ₗ[k] X) : Function.Injective f :=
  fun _ _ _ => rfl

theorem surjective_zero_punit (f : X →ₗ[k] PUnit.{u + 1}) : Function.Surjective f :=
  fun _ => ⟨0, rfl⟩

end Exact

/-! ### The split local model and the four derivative conditions -/

section Model

variable (k) (D0 F S D2 : Type u) [AddCommGroup D0] [Module k D0] [AddCommGroup F] [Module k F]
  [AddCommGroup S] [Module k S] [AddCommGroup D2] [Module k D2]

/-- **The split local model** `L_v = D⁰ ⊕ (F_v ⊕ S_v)[-1] ⊕ D²[-2]` with zero differential
(tex 4838). -/
def splitL : GCx k := zCx k D0 (F × S) D2

/-- `U_str = D⁰`. -/
def condStr : GCx k := zCx k D0 PUnit.{u + 1} PUnit.{u + 1}

/-- `U_F = D⁰ ⊕ F_v[-1]`. -/
def condF : GCx k := zCx k D0 F PUnit.{u + 1}

/-- `U_S = D⁰ ⊕ S_v[-1]`. -/
def condS : GCx k := zCx k D0 S PUnit.{u + 1}

/-- `U_rel = D⁰ ⊕ (F_v ⊕ S_v)[-1]` (omitting `D²[-2]`: not the full local complex). -/
def condRel : GCx k := zCx k D0 (F × S) PUnit.{u + 1}

/-- `F_v[-1]`. -/
def shF : GCx k := zCx k PUnit.{u + 1} F PUnit.{u + 1}

/-- `S_v[-1]`. -/
def shS : GCx k := zCx k PUnit.{u + 1} S PUnit.{u + 1}

/-- `(F_v ⊕ S_v)[-1]`. -/
def shFS : GCx k := zCx k PUnit.{u + 1} (F × S) PUnit.{u + 1}

variable {k D0 F S D2}

/-- `U_str → L_v`. -/
def inclStr : GHom (condStr k D0) (splitL k D0 F S D2) :=
  zHom LinearMap.id 0 0

/-- `U_F → L_v`. -/
def inclF : GHom (condF k D0 F) (splitL k D0 F S D2) :=
  zHom LinearMap.id (LinearMap.inl k F S) 0

/-- `U_S → L_v`. -/
def inclS : GHom (condS k D0 S) (splitL k D0 F S D2) :=
  zHom LinearMap.id (LinearMap.inr k F S) 0

/-- `U_rel → L_v`. -/
def inclRel : GHom (condRel k D0 F S) (splitL k D0 F S D2) :=
  zHom LinearMap.id LinearMap.id 0

/-- `U_str → U_F`. -/
def strToF : GHom (condStr k D0) (condF k D0 F) := zHom LinearMap.id 0 0

/-- `U_str → U_S`. -/
def strToS : GHom (condStr k D0) (condS k D0 S) := zHom LinearMap.id 0 0

/-- `U_F → U_rel`. -/
def fToRel : GHom (condF k D0 F) (condRel k D0 F S) := zHom LinearMap.id (LinearMap.inl k F S) 0

/-- `U_S → U_rel`. -/
def sToRel : GHom (condS k D0 S) (condRel k D0 F S) := zHom LinearMap.id (LinearMap.inr k F S) 0

/-- `U_str → U_rel`. -/
def strToRel : GHom (condStr k D0) (condRel k D0 F S) := zHom LinearMap.id 0 0

/-- `U_F → F_v[-1]`. -/
def fQuot : GHom (condF k D0 F) (shF k F) := zHom 0 LinearMap.id 0

/-- `U_S → S_v[-1]`. -/
def sQuot : GHom (condS k D0 S) (shS k S) := zHom 0 LinearMap.id 0

/-- `U_rel → S_v[-1]` (cokernel of `U_F → U_rel`). -/
def relQuotS : GHom (condRel k D0 F S) (shS k S) := zHom 0 (LinearMap.snd k F S) 0

/-- `U_rel → F_v[-1]` (cokernel of `U_S → U_rel`). -/
def relQuotF : GHom (condRel k D0 F S) (shF k F) := zHom 0 (LinearMap.fst k F S) 0

/-- `U_rel → (F_v ⊕ S_v)[-1]` (cokernel of `U_str → U_rel`). -/
def relQuot : GHom (condRel k D0 F S) (shFS k F S) := zHom 0 LinearMap.id 0

theorem inclStr_injective : ∀ i, Function.Injective ((inclStr (F := F) (S := S) (D2 := D2) :
    GHom (condStr k D0) _).f i i rfl) :=
  zHom_injective _ _ _ Function.injective_id (injective_zero_punit _) (injective_zero_punit _)

theorem inclF_injective : ∀ i, Function.Injective ((inclF (S := S) (D2 := D2) :
    GHom (condF k D0 F) _).f i i rfl) :=
  zHom_injective _ _ _ Function.injective_id LinearMap.inl_injective (injective_zero_punit _)

theorem inclS_injective : ∀ i, Function.Injective ((inclS (F := F) (D2 := D2) :
    GHom (condS k D0 S) _).f i i rfl) :=
  zHom_injective _ _ _ Function.injective_id LinearMap.inr_injective (injective_zero_punit _)

theorem inclRel_injective : ∀ i, Function.Injective ((inclRel (D2 := D2) :
    GHom (condRel k D0 F S) _).f i i rfl) :=
  zHom_injective _ _ _ Function.injective_id Function.injective_id (injective_zero_punit _)

/-- All four conditions retain the degree-zero term `D⁰` of the local model. PROVED. -/
theorem incl_bijective_zero :
    Function.Bijective ((inclStr (F := F) (S := S) (D2 := D2) : GHom (condStr k D0) _).f 0 0 rfl) ∧
    Function.Bijective ((inclF (S := S) (D2 := D2) : GHom (condF k D0 F) _).f 0 0 rfl) ∧
    Function.Bijective ((inclS (F := F) (D2 := D2) : GHom (condS k D0 S) _).f 0 0 rfl) ∧
    Function.Bijective ((inclRel (D2 := D2) : GHom (condRel k D0 F S) _).f 0 0 rfl) :=
  ⟨Function.bijective_id, Function.bijective_id, Function.bijective_id, Function.bijective_id⟩

/-- `U_str → U_F → L_v` is `U_str → L_v`. PROVED. -/
theorem strToF_compat (i : ℤ) (x : (condStr k D0).X i) :
    (inclF (S := S) (D2 := D2)).f i i rfl ((strToF (F := F)).f i i rfl x) =
      (inclStr (F := F) (S := S) (D2 := D2)).f i i rfl x :=
  zHom_comp_eq _ _ _ _ _ _ (LinearMap.id_comp _) (LinearMap.comp_zero _) (LinearMap.comp_zero _) i x

/-- `U_str → U_S → L_v` is `U_str → L_v`. PROVED. -/
theorem strToS_compat (i : ℤ) (x : (condStr k D0).X i) :
    (inclS (F := F) (D2 := D2)).f i i rfl ((strToS (S := S)).f i i rfl x) =
      (inclStr (F := F) (S := S) (D2 := D2)).f i i rfl x :=
  zHom_comp_eq _ _ _ _ _ _ (LinearMap.id_comp _) (LinearMap.comp_zero _) (LinearMap.comp_zero _) i x

/-- `U_F → U_rel → L_v` is `U_F → L_v`. PROVED. -/
theorem fToRel_compat (i : ℤ) (x : (condF k D0 F).X i) :
    (inclRel (D2 := D2)).f i i rfl ((fToRel (S := S)).f i i rfl x) =
      (inclF (S := S) (D2 := D2)).f i i rfl x :=
  zHom_comp_eq _ _ _ _ _ _ (LinearMap.id_comp _) (LinearMap.id_comp _) (LinearMap.comp_zero _) i x

/-- `U_S → U_rel → L_v` is `U_S → L_v`. PROVED. -/
theorem sToRel_compat (i : ℤ) (x : (condS k D0 S).X i) :
    (inclRel (D2 := D2)).f i i rfl ((sToRel (F := F)).f i i rfl x) =
      (inclS (F := F) (D2 := D2)).f i i rfl x :=
  zHom_comp_eq _ _ _ _ _ _ (LinearMap.id_comp _) (LinearMap.id_comp _) (LinearMap.comp_zero _) i x

/-- `U_str → U_rel → L_v` is `U_str → L_v`. PROVED. -/
theorem strToRel_compat (i : ℤ) (x : (condStr k D0).X i) :
    (inclRel (D2 := D2)).f i i rfl ((strToRel (F := F) (S := S)).f i i rfl x) =
      (inclStr (F := F) (S := S) (D2 := D2)).f i i rfl x :=
  zHom_comp_eq _ _ _ _ _ _ (LinearMap.id_comp _) (LinearMap.comp_zero _) (LinearMap.comp_zero _) i x

/-- `U_str → U_F → U_rel` is `U_str → U_rel`. PROVED. -/
theorem strToF_fToRel (i : ℤ) (x : (condStr k D0).X i) :
    (fToRel (S := S)).f i i rfl ((strToF (F := F)).f i i rfl x) =
      (strToRel (F := F) (S := S)).f i i rfl x :=
  zHom_comp_eq _ _ _ _ _ _ (LinearMap.id_comp _) (LinearMap.comp_zero _) (LinearMap.comp_zero _) i x

/-- `U_str → U_S → U_rel` is `U_str → U_rel`. PROVED. -/
theorem strToS_sToRel (i : ℤ) (x : (condStr k D0).X i) :
    (sToRel (F := F)).f i i rfl ((strToS (S := S)).f i i rfl x) =
      (strToRel (F := F) (S := S)).f i i rfl x :=
  zHom_comp_eq _ _ _ _ _ _ (LinearMap.id_comp _) (LinearMap.comp_zero _) (LinearMap.comp_zero _) i x

/-! #### The cone triangles of the model: degreewise short exact sequences -/

theorem strToF_fQuot_zero : ∀ i (x : (condStr k D0).X i),
    (fQuot (F := F)).f i i rfl ((strToF (F := F)).f i i rfl x) = 0 :=
  zHom_comp_zero _ _ _ _ _ _ exact_id_zero exact_zero_id exact_zero_zero

/-- `0 → U_str → U_F → F_v[-1] → 0`. -/
def strFSES : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  ghomSES (strToF (D0 := D0) (F := F)) fQuot strToF_fQuot_zero

/-- **`0 → U_str → U_F → F_v[-1] → 0` is short exact.** PROVED. -/
theorem strFSES_shortExact : (strFSES (k := k) (D0 := D0) (F := F)).ShortExact :=
  ghomSES_shortExact _ _ _
    (zHom_injective _ _ _ Function.injective_id (injective_zero_punit _) (injective_zero_punit _))
    (zHom_surjective _ _ _ (surjective_zero_punit _) Function.surjective_id
      (surjective_zero_punit _))
    (zHom_exact _ _ _ _ _ _ exact_id_zero exact_zero_id exact_zero_zero)

theorem strToS_sQuot_zero : ∀ i (x : (condStr k D0).X i),
    (sQuot (S := S)).f i i rfl ((strToS (S := S)).f i i rfl x) = 0 :=
  zHom_comp_zero _ _ _ _ _ _ exact_id_zero exact_zero_id exact_zero_zero

/-- `0 → U_str → U_S → S_v[-1] → 0`. -/
def strSSES : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  ghomSES (strToS (D0 := D0) (S := S)) sQuot strToS_sQuot_zero

/-- **`0 → U_str → U_S → S_v[-1] → 0` is short exact.** PROVED. -/
theorem strSSES_shortExact : (strSSES (k := k) (D0 := D0) (S := S)).ShortExact :=
  ghomSES_shortExact _ _ _
    (zHom_injective _ _ _ Function.injective_id (injective_zero_punit _) (injective_zero_punit _))
    (zHom_surjective _ _ _ (surjective_zero_punit _) Function.surjective_id
      (surjective_zero_punit _))
    (zHom_exact _ _ _ _ _ _ exact_id_zero exact_zero_id exact_zero_zero)

theorem strToRel_relQuot_zero : ∀ i (x : (condStr k D0).X i),
    (relQuot (F := F) (S := S)).f i i rfl ((strToRel (F := F) (S := S)).f i i rfl x) = 0 :=
  zHom_comp_zero _ _ _ _ _ _ exact_id_zero exact_zero_id exact_zero_zero

/-- `0 → U_str → U_rel → (F_v ⊕ S_v)[-1] → 0`. -/
def strRelSES : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  ghomSES (strToRel (D0 := D0) (F := F) (S := S)) relQuot strToRel_relQuot_zero

/-- **`0 → U_str → U_rel → (F_v ⊕ S_v)[-1] → 0` is short exact.** PROVED. -/
theorem strRelSES_shortExact : (strRelSES (k := k) (D0 := D0) (F := F) (S := S)).ShortExact :=
  ghomSES_shortExact _ _ _
    (zHom_injective _ _ _ Function.injective_id (injective_zero_punit _) (injective_zero_punit _))
    (zHom_surjective _ _ _ (surjective_zero_punit _) Function.surjective_id
      (surjective_zero_punit _))
    (zHom_exact _ _ _ _ _ _ exact_id_zero exact_zero_id exact_zero_zero)

theorem fToRel_relQuotS_zero : ∀ i (x : (condF k D0 F).X i),
    (relQuotS (F := F) (S := S)).f i i rfl ((fToRel (S := S)).f i i rfl x) = 0 :=
  zHom_comp_zero _ _ _ _ _ _ exact_id_zero exact_inl_snd exact_zero_zero

/-- `0 → U_F → U_rel → S_v[-1] → 0`. -/
def fRelSES : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  ghomSES (fToRel (D0 := D0) (F := F) (S := S)) relQuotS fToRel_relQuotS_zero

/-- **`0 → U_F → U_rel → S_v[-1] → 0` is short exact.** PROVED. -/
theorem fRelSES_shortExact : (fRelSES (k := k) (D0 := D0) (F := F) (S := S)).ShortExact :=
  ghomSES_shortExact _ _ _
    (zHom_injective _ _ _ Function.injective_id LinearMap.inl_injective (injective_zero_punit _))
    (zHom_surjective _ _ _ (surjective_zero_punit _) LinearMap.snd_surjective
      (surjective_zero_punit _))
    (zHom_exact _ _ _ _ _ _ exact_id_zero exact_inl_snd exact_zero_zero)

theorem sToRel_relQuotF_zero : ∀ i (x : (condS k D0 S).X i),
    (relQuotF (F := F) (S := S)).f i i rfl ((sToRel (F := F)).f i i rfl x) = 0 :=
  zHom_comp_zero _ _ _ _ _ _ exact_id_zero exact_inr_fst exact_zero_zero

/-- `0 → U_S → U_rel → F_v[-1] → 0`. -/
def sRelSES : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  ghomSES (sToRel (D0 := D0) (F := F) (S := S)) relQuotF sToRel_relQuotF_zero

/-- **`0 → U_S → U_rel → F_v[-1] → 0` is short exact.** PROVED. -/
theorem sRelSES_shortExact : (sRelSES (k := k) (D0 := D0) (F := F) (S := S)).ShortExact :=
  ghomSES_shortExact _ _ _
    (zHom_injective _ _ _ Function.injective_id LinearMap.inr_injective (injective_zero_punit _))
    (zHom_surjective _ _ _ (surjective_zero_punit _) LinearMap.fst_surjective
      (surjective_zero_punit _))
    (zHom_exact _ _ _ _ _ _ exact_id_zero exact_inr_fst exact_zero_zero)

end Model

/-! ### The pairing datum and orthogonality -/

section Orth

variable {D0 F S D2 : Type u} [AddCommGroup D0] [Module k D0] [AddCommGroup F] [Module k F]
  [AddCommGroup S] [Module k S] [AddCommGroup D2] [Module k D2]

/-- The cross pairing `F × S → k`, `(f, s) ↦ β((f, 0), (0, s))`. -/
def crossFS (β : (F × S) →ₗ[k] (F × S) →ₗ[k] k) : F →ₗ[k] S →ₗ[k] k :=
  (β.comp (LinearMap.inl k F S)).compl₂ (LinearMap.inr k F S)

theorem crossFS_apply (β : (F × S) →ₗ[k] (F × S) →ₗ[k] k) (f : F) (s : S) :
    crossFS β f s = β (f, 0) (0, s) := rfl

/-- **The pairing datum of the split local model** (tex 4838–4842, 5165–5170): `D⁰` and `D²`
perfectly paired by `π02`; a perfect pairing `β` on `F ⊕ S` (degree `1` against degree `1`) for
which `F` and `S` are isotropic, with perfect cross pairing `F × S → k`. Perfect means
bijective in both variables (onto `Hom_k(−, k)`). -/
structure SplitPairing (D0 F S D2 : Type u) [AddCommGroup D0] [Module k D0] [AddCommGroup F]
    [Module k F] [AddCommGroup S] [Module k S] [AddCommGroup D2] [Module k D2] where
  /-- The pairing `D⁰ × D² → k`. -/
  π02 : D0 →ₗ[k] D2 →ₗ[k] k
  /-- The pairing on the degree-one term `F ⊕ S`. -/
  β : (F × S) →ₗ[k] (F × S) →ₗ[k] k
  π02_bij : Function.Bijective π02
  π02_flip_bij : Function.Bijective π02.flip
  β_bij : Function.Bijective β
  β_flip_bij : Function.Bijective β.flip
  isoF : ∀ f f' : F, β (f, 0) (f', 0) = 0
  isoS : ∀ s s' : S, β (0, s) (0, s') = 0
  cross_bij : Function.Bijective (crossFS β)
  cross_flip_bij : Function.Bijective (crossFS β).flip

variable (P : SplitPairing (k := k) D0 F S D2)

/-- **The pairing of the split model, degree `n` against degree `m = 2 − n`**: `π02` in degrees
`(0, 2)`, `β` in degrees `(1, 1)`, `π02` (flipped) in degrees `(2, 0)`. -/
def splitPair : ∀ n m : ℤ, n + m = 2 →
    ((splitL k D0 F S D2).X n →ₗ[k] (splitL k D0 F S D2).X m →ₗ[k] k)
  | .ofNat 0, .ofNat 2, _ => P.π02
  | .ofNat 1, .ofNat 1, _ => P.β
  | .ofNat 2, .ofNat 0, _ => P.π02.flip
  | _, _, _ => 0

/-- The degreewise image of a sub-condition `j : U → L_v`. -/
def img {U : GCx k} (j : GHom U (splitL k D0 F S D2)) (n : ℤ) :
    Submodule k ((splitL k D0 F S D2).X n) :=
  LinearMap.range (j.f n n rfl)

/-- **The degreewise orthogonal** of a family of submodules of the split model: in degree `n`,
the elements pairing to zero with the given submodule in degree `2 − n`. -/
def orth (N : ∀ n, Submodule k ((splitL k D0 F S D2).X n)) (n : ℤ) :
    Submodule k ((splitL k D0 F S D2).X n) :=
  ⨅ (m : ℤ) (h : n + m = 2), ⨅ y ∈ N m, LinearMap.ker ((splitPair P n m h).flip y)

theorem mem_orth (N : ∀ n, Submodule k ((splitL k D0 F S D2).X n)) (n : ℤ)
    (x : (splitL k D0 F S D2).X n) :
    x ∈ orth P N n ↔ ∀ m (h : n + m = 2), ∀ y ∈ N m, splitPair P n m h x y = 0 := by
  simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]

omit [Module k D0] [Module k D2] in
theorem prod_decomp (x : F × S) : x = (x.1, 0) + (0, x.2) :=
  Prod.ext (by simp) (by simp)

/-- An element of `F ⊕ S` orthogonal to `F` lies in `F`. PROVED. -/
theorem SplitPairing.snd_eq_zero {x : F × S} (h : ∀ f : F, P.β x (f, 0) = 0) : x.2 = 0 := by
  have h0 : P.β (0, x.2) = 0 := by
    refine LinearMap.ext fun y => ?_
    have e1 : P.β (0, x.2) (y.1, 0) = 0 := by
      have := h y.1
      rw [prod_decomp x, map_add, LinearMap.add_apply, P.isoF, zero_add] at this
      exact this
    rw [prod_decomp y, map_add, e1, P.isoS, add_zero]
    rfl
  have : ((0 : F), x.2) = 0 := P.β_bij.1 (by rw [h0, map_zero])
  exact congrArg Prod.snd this

/-- An element of `F ⊕ S` orthogonal to `S` lies in `S`. PROVED. -/
theorem SplitPairing.fst_eq_zero {x : F × S} (h : ∀ s : S, P.β x (0, s) = 0) : x.1 = 0 := by
  have h0 : P.β (x.1, 0) = 0 := by
    refine LinearMap.ext fun y => ?_
    have e1 : P.β (x.1, 0) (0, y.2) = 0 := by
      have := h y.2
      rw [prod_decomp x, map_add, LinearMap.add_apply, P.isoS, add_zero] at this
      exact this
    rw [prod_decomp y, map_add, e1, P.isoF, zero_add]
    rfl
  have : (x.1, (0 : S)) = 0 := P.β_bij.1 (by rw [h0, map_zero])
  exact congrArg Prod.fst this

/-- In degree `2` the orthogonal of all of `D⁰` is zero. -/
theorem SplitPairing.eq_zero_of_orth_D0 {x : D2} (h : ∀ y : D0, P.π02 y x = 0) : x = 0 :=
  P.π02_flip_bij.1 (by rw [map_zero]; exact LinearMap.ext h)

/-- **`U_str^⊥ = U_rel`** (tex 4840). PROVED. -/
theorem orth_condStr :
    ∀ n, orth P (img (inclStr (k := k) (D0 := D0) (F := F) (S := S) (D2 := D2))) n =
      img (inclRel (D2 := D2)) n
  | .ofNat 0 => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨x, rfl⟩, fun _ m h y hy => ?_⟩
      obtain rfl : m = 2 := by simp only [Int.ofNat_eq_natCast] at h; omega
      obtain ⟨z, rfl⟩ := hy
      change P.π02 x 0 = 0
      exact map_zero _
  | .ofNat 1 => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨x, rfl⟩, fun _ m h y hy => ?_⟩
      obtain rfl : m = 1 := by simp only [Int.ofNat_eq_natCast] at h; omega
      obtain ⟨z, rfl⟩ := hy
      change P.β x 0 = 0
      exact map_zero _
  | .ofNat 2 => by
      ext x
      rw [mem_orth]
      constructor
      · intro hx
        refine ⟨PUnit.unit, ?_⟩
        change (0 : D2) = x
        refine (P.eq_zero_of_orth_D0 fun y => ?_).symm
        exact hx 0 (by rfl) y ⟨y, rfl⟩
      · rintro ⟨z, rfl⟩ m h y _
        obtain rfl : m = 0 := by simp only [Int.ofNat_eq_natCast] at h; omega
        change P.π02 y 0 = 0
        exact map_zero _
  | .ofNat (_ + 3) => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ m h y _ => ?_⟩
      rw [show x = 0 from rfl, LinearMap.map_zero₂]
  | .negSucc _ => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ m h y _ => ?_⟩
      rw [show x = 0 from rfl, LinearMap.map_zero₂]

/-- **`U_rel^⊥ = U_str`**. PROVED. -/
theorem orth_condRel :
    ∀ n, orth P (img (inclRel (k := k) (D0 := D0) (F := F) (S := S) (D2 := D2))) n =
      img (inclStr (F := F) (S := S) (D2 := D2)) n
  | .ofNat 0 => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨x, rfl⟩, fun _ m h y hy => ?_⟩
      obtain rfl : m = 2 := by simp only [Int.ofNat_eq_natCast] at h; omega
      obtain ⟨z, rfl⟩ := hy
      change P.π02 x 0 = 0
      exact map_zero _
  | .ofNat 1 => by
      ext x
      rw [mem_orth]
      constructor
      · intro hx
        refine ⟨PUnit.unit, ?_⟩
        have h1 : x.1 = 0 := P.fst_eq_zero fun s => hx 1 (by rfl) (0, s) ⟨(0, s), rfl⟩
        have h2 : x.2 = 0 := P.snd_eq_zero fun f => hx 1 (by rfl) (f, 0) ⟨(f, 0), rfl⟩
        change (0 : F × S) = x
        exact (Prod.ext h1 h2).symm
      · rintro ⟨z, rfl⟩ m h y _
        obtain rfl : m = 1 := by simp only [Int.ofNat_eq_natCast] at h; omega
        change P.β 0 (y : F × S) = 0
        exact LinearMap.map_zero₂ _ _
  | .ofNat 2 => by
      ext x
      rw [mem_orth]
      constructor
      · intro hx
        refine ⟨PUnit.unit, ?_⟩
        change (0 : D2) = x
        refine (P.eq_zero_of_orth_D0 fun y => ?_).symm
        exact hx 0 (by rfl) y ⟨y, rfl⟩
      · rintro ⟨z, rfl⟩ m h y _
        obtain rfl : m = 0 := by simp only [Int.ofNat_eq_natCast] at h; omega
        change P.π02 y 0 = 0
        exact map_zero _
  | .ofNat (_ + 3) => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ m h y _ => ?_⟩
      rw [show x = 0 from rfl, LinearMap.map_zero₂]
  | .negSucc _ => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ m h y _ => ?_⟩
      rw [show x = 0 from rfl, LinearMap.map_zero₂]

/-- **`U_F^⊥ = U_F`**: the finite plane condition is self-orthogonal. PROVED. -/
theorem orth_condF :
    ∀ n, orth P (img (inclF (k := k) (D0 := D0) (F := F) (S := S) (D2 := D2))) n =
      img (inclF (S := S) (D2 := D2)) n
  | .ofNat 0 => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨x, rfl⟩, fun _ m h y hy => ?_⟩
      obtain rfl : m = 2 := by simp only [Int.ofNat_eq_natCast] at h; omega
      obtain ⟨z, rfl⟩ := hy
      change P.π02 x 0 = 0
      exact map_zero _
  | .ofNat 1 => by
      ext x
      rw [mem_orth]
      constructor
      · intro hx
        have h2 : x.2 = 0 := P.snd_eq_zero fun f => hx 1 (by rfl) (f, 0) ⟨f, rfl⟩
        refine ⟨x.1, ?_⟩
        change ((x.1, 0) : F × S) = x
        exact Prod.ext rfl h2.symm
      · rintro ⟨f, rfl⟩ m h y hy
        obtain rfl : m = 1 := by simp only [Int.ofNat_eq_natCast] at h; omega
        obtain ⟨f', rfl⟩ := hy
        exact P.isoF f f'
  | .ofNat 2 => by
      ext x
      rw [mem_orth]
      constructor
      · intro hx
        refine ⟨PUnit.unit, ?_⟩
        change (0 : D2) = x
        refine (P.eq_zero_of_orth_D0 fun y => ?_).symm
        exact hx 0 (by rfl) y ⟨y, rfl⟩
      · rintro ⟨z, rfl⟩ m h y _
        obtain rfl : m = 0 := by simp only [Int.ofNat_eq_natCast] at h; omega
        change P.π02 y 0 = 0
        exact map_zero _
  | .ofNat (_ + 3) => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ m h y _ => ?_⟩
      rw [show x = 0 from rfl, LinearMap.map_zero₂]
  | .negSucc _ => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ m h y _ => ?_⟩
      rw [show x = 0 from rfl, LinearMap.map_zero₂]

/-- **`U_S^⊥ = U_S`**: the singular plane condition is self-orthogonal (tex 5165–5170). PROVED. -/
theorem orth_condS :
    ∀ n, orth P (img (inclS (k := k) (D0 := D0) (F := F) (S := S) (D2 := D2))) n =
      img (inclS (F := F) (D2 := D2)) n
  | .ofNat 0 => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨x, rfl⟩, fun _ m h y hy => ?_⟩
      obtain rfl : m = 2 := by simp only [Int.ofNat_eq_natCast] at h; omega
      obtain ⟨z, rfl⟩ := hy
      change P.π02 x 0 = 0
      exact map_zero _
  | .ofNat 1 => by
      ext x
      rw [mem_orth]
      constructor
      · intro hx
        have h1 : x.1 = 0 := P.fst_eq_zero fun s => hx 1 (by rfl) (0, s) ⟨s, rfl⟩
        refine ⟨x.2, ?_⟩
        change ((0, x.2) : F × S) = x
        exact Prod.ext h1.symm rfl
      · rintro ⟨s, rfl⟩ m h y hy
        obtain rfl : m = 1 := by simp only [Int.ofNat_eq_natCast] at h; omega
        obtain ⟨s', rfl⟩ := hy
        exact P.isoS s s'
  | .ofNat 2 => by
      ext x
      rw [mem_orth]
      constructor
      · intro hx
        refine ⟨PUnit.unit, ?_⟩
        change (0 : D2) = x
        refine (P.eq_zero_of_orth_D0 fun y => ?_).symm
        exact hx 0 (by rfl) y ⟨y, rfl⟩
      · rintro ⟨z, rfl⟩ m h y _
        obtain rfl : m = 0 := by simp only [Int.ofNat_eq_natCast] at h; omega
        change P.π02 y 0 = 0
        exact map_zero _
  | .ofNat (_ + 3) => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ m h y _ => ?_⟩
      rw [show x = 0 from rfl, LinearMap.map_zero₂]
  | .negSucc _ => by
      ext x
      rw [mem_orth]
      refine ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ m h y _ => ?_⟩
      rw [show x = 0 from rfl, LinearMap.map_zero₂]

end Orth

/-! ### The transported pairing `β(x, y) = ε ⟨x, J y⟩` and non-vacuity -/

section Transported

/-- The alternating form `⟨x, y⟩ = x₁ y₂ − x₂ y₁` on `k²`. -/
def altForm : (k × k) →ₗ[k] (k × k) →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem altForm_apply (x y : k × k) : altForm x y = x.1 * y.2 - x.2 * y.1 := rfl

/-- `⟨,⟩` is alternating. PROVED. -/
theorem altForm_self (x : k × k) : altForm x x = 0 := by
  rw [altForm_apply]
  ring

/-- `J(y₁, y₂) = (y₁, −y₂)`. -/
def jMap : (k × k) →ₗ[k] (k × k) := (LinearMap.fst k k k).prod (-LinearMap.snd k k k)

theorem jMap_apply (y : k × k) : jMap y = (y.1, -y.2) := rfl

/-- `J² = 1`. PROVED. -/
theorem jMap_jMap : jMap.comp jMap = (LinearMap.id : (k × k) →ₗ[k] (k × k)) := by
  refine LinearMap.ext fun y => ?_
  change ((y.1, - -y.2) : k × k) = y
  rw [neg_neg]

/-- The hyperbolic form `c (x₁ y₂ + x₂ y₁)` on `k × k`. -/
def hypForm (c : k) : (k × k) →ₗ[k] (k × k) →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y => c * (x.1 * y.2 + x.2 * y.1))
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c' x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c' x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem hypForm_apply (c : k) (x y : k × k) : hypForm c x y = c * (x.1 * y.2 + x.2 * y.1) := rfl

/-- **The transported pairing** `β(x, y) = ε ⟨x, J y⟩` (tex 4838–4842). -/
def transportedForm (ε : kˣ) : (k × k) →ₗ[k] (k × k) →ₗ[k] k :=
  (ε : k) • altForm.compl₂ jMap

theorem transportedForm_apply (ε : kˣ) (x y : k × k) :
    transportedForm ε x y = (ε : k) * altForm x (jMap y) := rfl

/-- `ε ⟨x, J y⟩ = −ε (x₁ y₂ + x₂ y₁)`. PROVED. -/
theorem transportedForm_eq (ε : kˣ) : transportedForm ε = hypForm (-(ε : k)) := by
  refine LinearMap.ext₂ fun x y => ?_
  rw [transportedForm_apply, altForm_apply, jMap_apply, hypForm_apply]
  ring

/-- Every linear form on `k × k` is determined by its values on the standard basis. -/
theorem form_apply_decomp (φ : (k × k) →ₗ[k] k) (y : k × k) :
    φ y = y.1 * φ (1, 0) + y.2 * φ (0, 1) := by
  have e : y = y.1 • ((1 : k), (0 : k)) + y.2 • ((0 : k), (1 : k)) :=
    Prod.ext (by simp) (by simp)
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The hyperbolic form with unit coefficient is perfect. PROVED. -/
theorem hypForm_bij (c : kˣ) : Function.Bijective (hypForm (c : k)) := by
  constructor
  · intro x x' h
    have h1 := LinearMap.congr_fun h ((1 : k), (0 : k))
    have h2 := LinearMap.congr_fun h ((0 : k), (1 : k))
    simp only [hypForm_apply, mul_one, mul_zero, zero_add, add_zero] at h1 h2
    exact Prod.ext (c.isUnit.mul_left_cancel h2) (c.isUnit.mul_left_cancel h1)
  · intro φ
    refine ⟨((c⁻¹ : kˣ) * φ (0, 1), (c⁻¹ : kˣ) * φ (1, 0)), LinearMap.ext fun y => ?_⟩
    rw [hypForm_apply, form_apply_decomp φ y]
    have hc : (c : k) * (c⁻¹ : kˣ) = 1 := c.mul_inv
    linear_combination (y.2 * φ (0, 1) + y.1 * φ (1, 0)) * hc

/-- The hyperbolic form is symmetric. PROVED. -/
theorem hypForm_flip (c : k) : (hypForm c).flip = hypForm c := by
  refine LinearMap.ext₂ fun x y => ?_
  rw [LinearMap.flip_apply, hypForm_apply, hypForm_apply]
  ring

/-- A bilinear form on `k` with unit value at `(1, 1)` is perfect. PROVED. -/
theorem bij_of_unit_one (B : k →ₗ[k] k →ₗ[k] k) (hB : IsUnit (B 1 1)) : Function.Bijective B := by
  have key : ∀ x y : k, B x y = x * y * B 1 1 := by
    intro x y
    have : B x y = (x • y • B 1 1 : k) := by
      rw [← map_smul, ← LinearMap.smul_apply, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one,
        mul_one]
    rw [this, smul_eq_mul, smul_eq_mul, mul_assoc]
  obtain ⟨u, hu⟩ := hB
  constructor
  · intro x x' h
    have h1 := LinearMap.congr_fun h 1
    rw [key x 1, key x' 1, mul_one, mul_one, ← hu] at h1
    exact u.isUnit.mul_right_cancel h1
  · intro φ
    refine ⟨φ 1 * (u⁻¹ : kˣ), LinearMap.ext fun y => ?_⟩
    have hφ : φ y = y * φ 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [key (φ 1 * (u⁻¹ : kˣ)) y, ← hu, hφ]
    have hc : ((u⁻¹ : kˣ) : k) * u = 1 := u.inv_mul
    linear_combination (φ 1 * y) * hc

/-- The cross pairing of the hyperbolic form is `(f, s) ↦ c f s`. -/
theorem crossFS_hypForm (c : k) (f s : k) : crossFS (hypForm c) f s = c * (f * s) := by
  rw [crossFS_apply, hypForm_apply]
  ring

/-- **The standard split pairing** on `D⁰ = D² = F = S = k`: `π02 = ` multiplication and the
hyperbolic form `β = c (x₁ y₂ + x₂ y₁)` for a unit `c`. All hypotheses PROVED. -/
def hypPairing (c : kˣ) : SplitPairing (k := k) k k k k where
  π02 := LinearMap.mul k k
  β := hypForm (c : k)
  π02_bij := bij_of_unit_one _ (by simp)
  π02_flip_bij := bij_of_unit_one _ (by simp)
  β_bij := hypForm_bij c
  β_flip_bij := by rw [hypForm_flip]; exact hypForm_bij c
  isoF f f' := by rw [hypForm_apply]; ring
  isoS s s' := by rw [hypForm_apply]; ring
  cross_bij := bij_of_unit_one _ (by rw [crossFS_hypForm, mul_one, mul_one]; exact c.isUnit)
  cross_flip_bij := bij_of_unit_one _ (by
    rw [LinearMap.flip_apply, crossFS_hypForm, mul_one, mul_one]; exact c.isUnit)

/-- **The transported split pairing**: `β(x, y) = ε ⟨x, J y⟩` with `ε` a unit, `J² = 1` and
`⟨,⟩` alternating, on `F = S = k` (the lines `k × 0` and `0 × k` of `k²`), with
`D⁰ = D² = k` paired by multiplication. All hypotheses of `SplitPairing` PROVED. -/
def transportedPairing (ε : kˣ) : SplitPairing (k := k) k k k k where
  π02 := LinearMap.mul k k
  β := transportedForm ε
  π02_bij := (hypPairing (-ε)).π02_bij
  π02_flip_bij := (hypPairing (-ε)).π02_flip_bij
  β_bij := by rw [transportedForm_eq]; exact (hypPairing (-ε)).β_bij
  β_flip_bij := by rw [transportedForm_eq]; exact (hypPairing (-ε)).β_flip_bij
  isoF f f' := by rw [transportedForm_eq]; exact (hypPairing (-ε)).isoF f f'
  isoS s s' := by rw [transportedForm_eq]; exact (hypPairing (-ε)).isoS s s'
  cross_bij := by rw [transportedForm_eq]; exact (hypPairing (-ε)).cross_bij
  cross_flip_bij := by rw [transportedForm_eq]; exact (hypPairing (-ε)).cross_flip_bij

theorem transportedPairing_β (ε : kˣ) (x y : k × k) :
    (transportedPairing ε).β x y = (ε : k) * altForm x (jMap y) := rfl

/-- **The cross pairing of the transported form is perfect.** PROVED. -/
theorem transported_cross_perfect (ε : kˣ) :
    Function.Bijective (crossFS (transportedForm ε)) ∧
      Function.Bijective (crossFS (transportedForm ε)).flip :=
  ⟨(transportedPairing ε).cross_bij, (transportedPairing ε).cross_flip_bij⟩

/-- **The alternating form `⟨,⟩` is perfect.** PROVED. -/
theorem altForm_bij : Function.Bijective (altForm : (k × k) →ₗ[k] (k × k) →ₗ[k] k) := by
  have e : (altForm : (k × k) →ₗ[k] (k × k) →ₗ[k] k) = (transportedForm (1 : kˣ)).compl₂ jMap := by
    refine LinearMap.ext₂ fun x y => ?_
    rw [LinearMap.compl₂_apply, transportedForm_apply, altForm_apply, altForm_apply, jMap_apply,
      jMap_apply]
    simp
  have hJ : Function.Bijective (jMap : (k × k) →ₗ[k] (k × k)) :=
    Function.bijective_iff_has_inverse.2 ⟨jMap, fun y => LinearMap.congr_fun jMap_jMap y,
      fun y => LinearMap.congr_fun jMap_jMap y⟩
  rw [e]
  have hT := (transportedPairing (k := k) 1).β_bij
  constructor
  · intro x x' h
    apply hT.1
    refine LinearMap.ext fun y => ?_
    have := LinearMap.congr_fun h (jMap y)
    rw [LinearMap.compl₂_apply, LinearMap.compl₂_apply,
      show jMap (jMap y) = y from LinearMap.congr_fun jMap_jMap y] at this
    exact this
  · intro φ
    obtain ⟨x, hx⟩ := hT.2 (φ.comp jMap)
    refine ⟨x, LinearMap.ext fun y => ?_⟩
    rw [LinearMap.compl₂_apply]
    have := LinearMap.congr_fun hx (jMap y)
    rw [LinearMap.comp_apply, show jMap (jMap y) = y from LinearMap.congr_fun jMap_jMap y] at this
    exact this

/-- **Non-vacuity**: the hypotheses of `SplitPairing` are satisfiable over every commutative
ring, and the orthogonality statements hold for the transported pairing. PROVED. -/
theorem splitPairing_nonvacuous :
    Nonempty (SplitPairing (k := k) k k k k) ∧
      (∀ n, orth (transportedPairing (k := k) 1)
        (img (inclS (k := k) (D0 := k) (F := k) (S := k) (D2 := k))) n =
          img (inclS (F := k) (D2 := k)) n) :=
  ⟨⟨transportedPairing 1⟩, orth_condS _⟩

end Transported

/-! ### At a new place: extended local conditions and their Selmer complexes -/

section NewPlace

variable {GS : Type u} [Group GS] [TopologicalSpace GS] [IsTopologicalGroup GS]
  {ι : Type u} {Gv : Option ι → Type u} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] {loc : ∀ v, Gv v →ₜ* GS}
  {M : Type u} [AddCommGroup M] [Module k M] [DistribMulAction GS M] [SMulCommClass GS k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul GS M]

/-- The local condition complexes of `extendCond`: `U0` at the new place `none`, `Δ.U v` at the
old places `some v`. -/
def extU (Δ : LocalConditions k GS (fun v => Gv (some v)) (fun v => loc (some v)) M)
    (U0 : GCx k) : Option ι → GCx k
  | none => U0
  | some v => Δ.U v

/-- The local condition maps of `extendCond`. -/
def extI (Δ : LocalConditions k GS (fun v => Gv (some v)) (fun v => loc (some v)) M)
    {U0 : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none)) :
    ∀ o, GHom (extU Δ U0 o) (localCx k GS Gv loc M o)
  | none => i0
  | some v => Δ.i v

/-- **Local conditions extended by a new place**: the old conditions `Δ` at the places
`some v`, and `i0 : U0 → C^•_cont(G_none, M)` at the new place `none`. -/
def extendCond (Δ : LocalConditions k GS (fun v => Gv (some v)) (fun v => loc (some v)) M)
    {U0 : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none)) : LocalConditions k GS Gv loc M :=
  ⟨extU Δ U0, extI Δ i0⟩

variable (Δ : LocalConditions k GS (fun v => Gv (some v)) (fun v => loc (some v)) M)

omit [IsTopologicalGroup GS] in
theorem extendCond_U_none {U0 : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none)) :
    (extendCond Δ i0).U none = U0 := rfl

omit [IsTopologicalGroup GS] in
theorem extendCond_U_some {U0 : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none)) (v : ι) :
    (extendCond Δ i0).U (some v) = Δ.U v := rfl

omit [IsTopologicalGroup GS] in
theorem extendCond_i_none {U0 : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none)) :
    (extendCond Δ i0).i none = i0 := rfl

omit [IsTopologicalGroup GS] in
theorem extendCond_i_some {U0 : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none)) (v : ι) :
    (extendCond Δ i0).i (some v) = Δ.i v := rfl

/-- An element of `⊕_o U_o` for the extended conditions, from its new and old components. -/
def extElt {U0 : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none)) {i : ℤ} (u0 : U0.X i)
    (u : ∀ v, (Δ.U v).X i) : (piCx (extendCond Δ i0).U).X i :=
  fun o => match o with
    | none => u0
    | some v => u v

/-- The morphism of extended local conditions given by `g : U0 → U0'` at the new place and the
identity at the old places. -/
def extF {U0 U0' : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none))
    (i0' : GHom U0' (localCx k GS Gv loc M none)) (g : GHom U0 U0') :
    ∀ o, GHom ((extendCond Δ i0).U o) ((extendCond Δ i0').U o)
  | none => g
  | some v => idGHom (Δ.U v)

/-- **The change-of-condition chain map of Selmer complexes** `C(Δ ∪ U0) → C(Δ ∪ U0')` induced by
`g : U0 → U0'` with `i0' ∘ g = i0` (the repo's `condMap`). -/
def extChange {U0 U0' : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none))
    (i0' : GHom U0' (localCx k GS Gv loc M none)) (g : GHom U0 U0')
    (hg : ∀ i (u : U0.X i), i0'.f i i rfl (g.f i i rfl u) = i0.f i i rfl u) :
    GHom (selCx (selData k GS Gv loc M (extendCond Δ i0)))
      (selCx (selData k GS Gv loc M (extendCond Δ i0'))) :=
  condMap _ _ (extF Δ i0 i0' g) (fun o => match o with
    | none => hg
    | some _ => fun _ _ => rfl)

/-- The projection of the Selmer complex onto the new place, followed by `q : U0 → W`:
`(a, u, x) ↦ q (u_none)`. -/
def extQuot {U0 W : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none)) (q : GHom U0 W) :
    GHom (selCx (selData k GS Gv loc M (extendCond Δ i0))) W where
  f i j h := by
    subst h
    exact
      { toFun := fun c => q.f i i rfl (c.2.1 none)
        map_add' := fun c c' => map_add (q.f i i rfl) (c.2.1 none) (c'.2.1 none)
        map_smul' := fun r c => map_smul (q.f i i rfl) r (c.2.1 none) }
  comm i i₁ j j₁ hij h₁ h₂ hj c := by
    subst hij hj
    obtain ⟨a, u, x⟩ := c
    exact q.comm i i₁ i i₁ rfl h₁ h₂ rfl (u none)

/-- The short complex `C(Δ ∪ U0) → C(Δ ∪ U0') → W` of Selmer complexes. -/
def extSES {U0 U0' W : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none))
    (i0' : GHom U0' (localCx k GS Gv loc M none)) (g : GHom U0 U0')
    (hg : ∀ i (u : U0.X i), i0'.f i i rfl (g.f i i rfl u) = i0.f i i rfl u) (q : GHom U0' W)
    (hgq : ∀ i (u : U0.X i), q.f i i rfl (g.f i i rfl u) = 0) :
    ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  ghomSES (extChange Δ i0 i0' g hg) (extQuot Δ i0' q) (fun i c => hgq i (c.2.1 none))

/-- **Changing the condition at the new place along a degreewise short exact sequence
`0 → U0 → U0' → W → 0` gives a short exact sequence of Selmer complexes
`0 → C(Δ ∪ U0) → C(Δ ∪ U0') → W → 0`.** PROVED. -/
theorem extSES_shortExact {U0 U0' W : GCx k} (i0 : GHom U0 (localCx k GS Gv loc M none))
    (i0' : GHom U0' (localCx k GS Gv loc M none)) (g : GHom U0 U0')
    (hg : ∀ i (u : U0.X i), i0'.f i i rfl (g.f i i rfl u) = i0.f i i rfl u) (q : GHom U0' W)
    (hgq : ∀ i (u : U0.X i), q.f i i rfl (g.f i i rfl u) = 0)
    (hi : ∀ i, Function.Injective (g.f i i rfl)) (hs : ∀ i, Function.Surjective (q.f i i rfl))
    (he : ∀ i (y : U0'.X i), q.f i i rfl y = 0 → ∃ x, g.f i i rfl x = y) :
    (extSES Δ i0 i0' g hg q hgq).ShortExact := by
  refine ghomSES_shortExact _ _ _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · intro c c' h
    obtain ⟨a, u, x⟩ := c
    obtain ⟨a', u', x'⟩ := c'
    have h1 : a = a' := congrArg Prod.fst h
    have h3 : x = x' := congrArg (fun c => c.2.2) h
    have h2 : ∀ o, (extF Δ i0 i0' g o).f i i rfl (u o) = (extF Δ i0 i0' g o).f i i rfl (u' o) :=
      fun o => congrFun (congrArg (fun c => c.2.1) h) o
    have hu : u = u' := by
      funext o
      cases o with
      | none => exact hi i (h2 none)
      | some v => exact h2 (some v)
    rw [h1, hu, h3]
  · intro w
    obtain ⟨u0, hu0⟩ := hs i w
    exact ⟨(0, extElt Δ i0' u0 (fun _ => 0), 0), hu0⟩
  · intro c hc
    obtain ⟨a, u, x⟩ := c
    obtain ⟨u0, hu0⟩ := he i (u none) hc
    refine ⟨(a, extElt Δ i0 u0 (fun v => u (some v)), x), ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext o
    cases o with
    | none => exact hu0
    | some v => rfl

/-! #### The four derivative conditions at the new place -/

variable {D0 F S D2 : Type u} [AddCommGroup D0] [Module k D0] [AddCommGroup F] [Module k F]
  [AddCommGroup S] [Module k S] [AddCommGroup D2] [Module k D2]
  (iL : GHom (splitL k D0 F S D2) (localCx k GS Gv loc M none))

/-- The extended strict derivative conditions: `U_str = D⁰` at the new place, via `iL ∘ inclStr`. -/
def condsStr : LocalConditions k GS Gv loc M := extendCond Δ (ghomComp inclStr iL)

/-- The extended finite-plane conditions: `U_F = D⁰ ⊕ F[-1]` at the new place. -/
def condsF : LocalConditions k GS Gv loc M := extendCond Δ (ghomComp inclF iL)

/-- The extended singular-plane conditions: `U_S = D⁰ ⊕ S[-1]` at the new place. -/
def condsS : LocalConditions k GS Gv loc M := extendCond Δ (ghomComp inclS iL)

/-- The extended relaxed derivative conditions: `U_rel = D⁰ ⊕ (F ⊕ S)[-1]` at the new place. -/
def condsRel : LocalConditions k GS Gv loc M := extendCond Δ (ghomComp inclRel iL)

/-- **The Selmer data `C_str`.** -/
def selStr : SelData k := selData k GS Gv loc M (condsStr Δ iL)

/-- **The Selmer data `C_F`.** -/
def selF : SelData k := selData k GS Gv loc M (condsF Δ iL)

/-- **The Selmer data `C_S`.** -/
def selS : SelData k := selData k GS Gv loc M (condsS Δ iL)

/-- **The Selmer data `C_rel`.** -/
def selRel : SelData k := selData k GS Gv loc M (condsRel Δ iL)

/-- **`C_str → C_F`**, a chain map. -/
def selStrToF : GHom (selCx (selStr Δ iL)) (selCx (selF Δ iL)) :=
  extChange Δ _ _ strToF fun i u => congrArg (iL.f i i rfl) (strToF_compat i u)

/-- **`C_str → C_S`**, a chain map. -/
def selStrToS : GHom (selCx (selStr Δ iL)) (selCx (selS Δ iL)) :=
  extChange Δ _ _ strToS fun i u => congrArg (iL.f i i rfl) (strToS_compat i u)

/-- **`C_F → C_rel`**, a chain map. -/
def selFToRel : GHom (selCx (selF Δ iL)) (selCx (selRel Δ iL)) :=
  extChange Δ _ _ fToRel fun i u => congrArg (iL.f i i rfl) (fToRel_compat i u)

/-- **`C_S → C_rel`**, a chain map. -/
def selSToRel : GHom (selCx (selS Δ iL)) (selCx (selRel Δ iL)) :=
  extChange Δ _ _ sToRel fun i u => congrArg (iL.f i i rfl) (sToRel_compat i u)

/-- **`C_str → C_rel`**, a chain map. -/
def selStrToRel : GHom (selCx (selStr Δ iL)) (selCx (selRel Δ iL)) :=
  extChange Δ _ _ strToRel fun i u => congrArg (iL.f i i rfl) (strToRel_compat i u)

/-- `C_str → C_F → C_rel` is `C_str → C_rel`. PROVED. -/
theorem selStrToF_selFToRel (i : ℤ) (c : (selCx (selStr Δ iL)).X i) :
    (selFToRel Δ iL).f i i rfl ((selStrToF Δ iL).f i i rfl c) = (selStrToRel Δ iL).f i i rfl c := by
  obtain ⟨a, u, x⟩ := c
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext o
  cases o with
  | none => exact strToF_fToRel i (u none)
  | some v => rfl

/-- `C_str → C_S → C_rel` is `C_str → C_rel`. PROVED. -/
theorem selStrToS_selSToRel (i : ℤ) (c : (selCx (selStr Δ iL)).X i) :
    (selSToRel Δ iL).f i i rfl ((selStrToS Δ iL).f i i rfl c) = (selStrToRel Δ iL).f i i rfl c := by
  obtain ⟨a, u, x⟩ := c
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext o
  cases o with
  | none => exact strToS_sToRel i (u none)
  | some v => rfl

/-- `0 → C_str → C_F → F[-1] → 0`. -/
def selStrFSES : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  extSES Δ (ghomComp inclStr iL) (ghomComp inclF iL) strToF (fun i u => congrArg (iL.f i i rfl) (strToF_compat i u)) fQuot
    strToF_fQuot_zero

/-- **The cone triangle `C_str → C_F → F_v[-1] → C_str[1]`: `0 → C_str → C_F → F[-1] → 0` is a
short exact sequence of complexes** (cokernel `F` concentrated in degree `1`). PROVED. -/
theorem selStrFSES_shortExact : (selStrFSES Δ iL).ShortExact :=
  extSES_shortExact Δ _ _ _ _ _ _
    (zHom_injective _ _ _ Function.injective_id (injective_zero_punit _) (injective_zero_punit _))
    (zHom_surjective _ _ _ (surjective_zero_punit _) Function.surjective_id
      (surjective_zero_punit _))
    (zHom_exact _ _ _ _ _ _ exact_id_zero exact_zero_id exact_zero_zero)

/-- `0 → C_str → C_S → S[-1] → 0`. -/
def selStrSSES : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  extSES Δ (ghomComp inclStr iL) (ghomComp inclS iL) strToS (fun i u => congrArg (iL.f i i rfl) (strToS_compat i u)) sQuot
    strToS_sQuot_zero

/-- **The cone triangle `C_str → C_S → S_v[-1] → C_str[1]`: `0 → C_str → C_S → S[-1] → 0` is a
short exact sequence of complexes** (cokernel `S` concentrated in degree `1`). PROVED. -/
theorem selStrSSES_shortExact : (selStrSSES Δ iL).ShortExact :=
  extSES_shortExact Δ _ _ _ _ _ _
    (zHom_injective _ _ _ Function.injective_id (injective_zero_punit _) (injective_zero_punit _))
    (zHom_surjective _ _ _ (surjective_zero_punit _) Function.surjective_id
      (surjective_zero_punit _))
    (zHom_exact _ _ _ _ _ _ exact_id_zero exact_zero_id exact_zero_zero)

/-- `0 → C_F → C_rel → S[-1] → 0`. -/
def selFRelSES : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  extSES Δ (ghomComp inclF iL) (ghomComp inclRel iL) fToRel (fun i u => congrArg (iL.f i i rfl) (fToRel_compat i u)) relQuotS
    fToRel_relQuotS_zero

/-- **`0 → C_F → C_rel → S[-1] → 0` is short exact.** PROVED. -/
theorem selFRelSES_shortExact : (selFRelSES Δ iL).ShortExact :=
  extSES_shortExact Δ _ _ _ _ _ _
    (zHom_injective _ _ _ Function.injective_id LinearMap.inl_injective (injective_zero_punit _))
    (zHom_surjective _ _ _ (surjective_zero_punit _) LinearMap.snd_surjective
      (surjective_zero_punit _))
    (zHom_exact _ _ _ _ _ _ exact_id_zero exact_inl_snd exact_zero_zero)

/-- `0 → C_S → C_rel → F[-1] → 0`. -/
def selSRelSES : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  extSES Δ (ghomComp inclS iL) (ghomComp inclRel iL) sToRel (fun i u => congrArg (iL.f i i rfl) (sToRel_compat i u)) relQuotF
    sToRel_relQuotF_zero

/-- **`0 → C_S → C_rel → F[-1] → 0` is short exact.** PROVED. -/
theorem selSRelSES_shortExact : (selSRelSES Δ iL).ShortExact :=
  extSES_shortExact Δ _ _ _ _ _ _
    (zHom_injective _ _ _ Function.injective_id LinearMap.inr_injective (injective_zero_punit _))
    (zHom_surjective _ _ _ (surjective_zero_punit _) LinearMap.fst_surjective
      (surjective_zero_punit _))
    (zHom_exact _ _ _ _ _ _ exact_id_zero exact_inr_fst exact_zero_zero)

/-- `0 → C_str → C_rel → (F ⊕ S)[-1] → 0`. -/
def selStrRelSES : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  extSES Δ (ghomComp inclStr iL) (ghomComp inclRel iL) strToRel (fun i u => congrArg (iL.f i i rfl) (strToRel_compat i u)) relQuot
    strToRel_relQuot_zero

/-- **`0 → C_str → C_rel → (F ⊕ S)[-1] → 0` is short exact.** PROVED. -/
theorem selStrRelSES_shortExact : (selStrRelSES Δ iL).ShortExact :=
  extSES_shortExact Δ _ _ _ _ _ _
    (zHom_injective _ _ _ Function.injective_id (injective_zero_punit _) (injective_zero_punit _))
    (zHom_surjective _ _ _ (surjective_zero_punit _) Function.surjective_id
      (surjective_zero_punit _))
    (zHom_exact _ _ _ _ _ _ exact_id_zero exact_zero_id exact_zero_zero)

/-- **The long exact cohomology sequence of `C_str → C_F → F[-1] →`.** PROVED (Mathlib's homology
sequence of the short exact sequence `selStrFSES`). -/
theorem selStrFSES_les (i j : ℤ) (hij : i + 1 = j) :
    (ShortComplex.mk _ _ ((selStrFSES_shortExact Δ iL).δ_comp i j hij)).Exact ∧
    (ShortComplex.mk (HomologicalComplex.homologyMap (selStrFSES Δ iL).f i)
      (HomologicalComplex.homologyMap (selStrFSES Δ iL).g i) (by
        rw [← HomologicalComplex.homologyMap_comp, (selStrFSES Δ iL).zero,
          HomologicalComplex.homologyMap_zero])).Exact ∧
    (ShortComplex.mk _ _ ((selStrFSES_shortExact Δ iL).comp_δ i j hij)).Exact :=
  ⟨(selStrFSES_shortExact Δ iL).homology_exact₁ i j hij,
    (selStrFSES_shortExact Δ iL).homology_exact₂ i,
    (selStrFSES_shortExact Δ iL).homology_exact₃ i j hij⟩

/-- **The long exact cohomology sequence of `C_str → C_S → S[-1] →`.** PROVED. -/
theorem selStrSSES_les (i j : ℤ) (hij : i + 1 = j) :
    (ShortComplex.mk _ _ ((selStrSSES_shortExact Δ iL).δ_comp i j hij)).Exact ∧
    (ShortComplex.mk (HomologicalComplex.homologyMap (selStrSSES Δ iL).f i)
      (HomologicalComplex.homologyMap (selStrSSES Δ iL).g i) (by
        rw [← HomologicalComplex.homologyMap_comp, (selStrSSES Δ iL).zero,
          HomologicalComplex.homologyMap_zero])).Exact ∧
    (ShortComplex.mk _ _ ((selStrSSES_shortExact Δ iL).comp_δ i j hij)).Exact :=
  ⟨(selStrSSES_shortExact Δ iL).homology_exact₁ i j hij,
    (selStrSSES_shortExact Δ iL).homology_exact₂ i,
    (selStrSSES_shortExact Δ iL).homology_exact₃ i j hij⟩

end NewPlace

end ZInQ.Contrib.OneProof.Ms2Switches
