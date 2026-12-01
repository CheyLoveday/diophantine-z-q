import ZInQKernel.Contrib.OneProof.ClearingLeaf.Actual
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Staged

/-!
# The universal quadratic character of a binary family and the family character over `A[G]`

Manuscript `diophantine_zq.tex`: tex 2728–2729 ("For a fixed binary group `G`, use `A_i[G]` and
the universal quadratic character"), Definition `ex:arith-data` (tex 2744–2758: one binary group
`G`, one real sign and common local squareclasses at `2N`), tex 2768–2772 (`R_i = A_i[G]`,
`α_i = χ₀ ε Ψ_i`, with `ε : G_K → G` the restriction of the universal quadratic character) and
tex 3433–3440 (every sign character evaluates `ε` on `G_{K_v}`).

For a family `F` (with `h_x = ∏_{q ∈ Q} q*^{λ_q(x)}`, `Family.h`) and square roots `√q* ∈ K_S`
of the `q* = (−1)^{(q−1)/2} q`, `q ∈ Q`:

* `quadSign`, `IsQuadRoot` and their multiplicativity (`quadSign_mul`, `quadSign_prod`,
  `quadSign_pow`, `quadSign_congr`): the quadratic sign `σ ↦ ±1` of a square root of an element of
  `K` (PROVED);
* `univQuad F sq … : G_{K,S} →* G`, `G = SignGroup F.b`: the universal quadratic character
  `σ ↦ ∏_{q ∈ Q} g_q^{a_q(σ)}` with `g_q` the inertia element of `q` (`inertiaElt`) and
  `(−1)^{a_q(σ)}` the quadratic character of `√q*` (definition);
* **`sgnChar_univQuad`** (PROVED): `x(ε(σ)) = ∏_q χ_{q*}(σ)^{λ_q(x)}`;
* **`quadChar_eq_prod`** (PROVED): every square root `s` of `h_x` in `K_S` has
  `χ_s = ∏_q χ_{q*}^{λ_q(x)}`; hence **`sgnChar_univQuad_eq_quadChar`**: `x ∘ ε = χ_{h_x}`;
* `famChar F sq … A ψ : G_{K,S} →* A[G]ˣ`: the family character `ε · ψ` over the group ring, for
  a scalar character `ψ` (the moving part) (definition);
* **`signEval_famChar`** (PROVED): the sign specialisation `A[G] → A` at `x` sends the family
  character to `χ_{h_x} ψ`; **`signEval_famChar_alphaStage`**, **`signEval_famChar_staged`**
  (PROVED): at a stage it is the address character `alphaStage s √h_x ξ ψ`, and for the address
  presentation of `CommonCoordinate19Staged.lean` the address character
  `alphaF s s = χ_{h_x} (1 + t)^{ξ_s}`;
* **`univQuad_eq_one`**, **`famChar_eq_scalar`** (PROVED): where every `√q*` is fixed (the
  decomposition groups above `2N`, tex 3433–3437), `ε` is trivial and the family character is the
  scalar character extended to `A[G]`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsFamilySelmer

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (GKS)
open ZInQ.Manuscript.RC.Determinant (SignGroup sgnChar signEval)
open ZInQ.Contrib.OneProof.ClearingLeaf (inertiaElt sgnChar_inertiaElt)

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-! ### Quadratic signs -/

/-- **The quadratic sign of an element of `K_S`**: `σ ↦ 1` if `σ` fixes `s`, `−1` otherwise
(the underlying function of `quadChar`). Kind: definition. -/
def quadSign (s : KS K S) (σ : GKS K S) : ℤˣ := if galS K S σ s = s then 1 else -1

/-- `quadChar` is the quadratic sign (PROVED). -/
theorem quadChar_apply (s : KS K S) {h : K} (hs : s ^ 2 = algebraMap K (KS K S) h) (hs0 : s ≠ 0)
    (σ : GKS K S) : quadChar s hs hs0 σ = quadSign s σ := by
  by_cases h : galS K S σ s = s <;> simp [quadChar, quadSign, h]

/-- **A nonzero square root of an element of `K`.** Kind: definition. -/
def IsQuadRoot (s : KS K S) : Prop := s ≠ 0 ∧ ∃ h : K, s ^ 2 = algebraMap K (KS K S) h

theorem isQuadRoot_one : IsQuadRoot (1 : KS K S) :=
  ⟨one_ne_zero, 1, by rw [one_pow, map_one]⟩

theorem IsQuadRoot.mul {s s' : KS K S} (hs : IsQuadRoot s) (hs' : IsQuadRoot s') :
    IsQuadRoot (s * s') := by
  obtain ⟨h0, h, hh⟩ := hs
  obtain ⟨h0', h', hh'⟩ := hs'
  exact ⟨mul_ne_zero h0 h0', h * h', by rw [mul_pow, hh, hh', map_mul]⟩

theorem IsQuadRoot.pow {s : KS K S} (hs : IsQuadRoot s) (n : ℕ) : IsQuadRoot (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isQuadRoot_one
  | succ n ih => rw [pow_succ]; exact ih.mul hs

theorem IsQuadRoot.prod {ι : Type} (t : Finset ι) {f : ι → KS K S}
    (hf : ∀ i ∈ t, IsQuadRoot (f i)) : IsQuadRoot (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isQuadRoot_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- In `K_S` (characteristic zero) a nonzero element is not its own negative. PROVED. -/
theorem neg_ne_self_KS {u : KS K S} (hu : u ≠ 0) : -u ≠ u := by
  intro h
  have h2 : (2 : KS K S) ≠ 0 := by
    have : algebraMap K (KS K S) 2 = 2 := map_ofNat _ 2
    rw [← this]
    exact (map_ne_zero_iff _ (algebraMap K (KS K S)).injective).2 two_ne_zero
  apply hu
  have : (2 : KS K S) * u = 0 := by rw [two_mul]; nth_rewrite 1 [← h]; exact neg_add_cancel u
  exact (mul_eq_zero.1 this).resolve_left h2

/-- **A Galois element sends a square root of an element of `K` to `±` itself.** PROVED. -/
theorem galS_eq_or_neg {s : KS K S} (hs : IsQuadRoot s) (σ : GKS K S) :
    galS K S σ s = s ∨ galS K S σ s = -s := by
  obtain ⟨-, h, hh⟩ := hs
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, hh, AlgEquiv.commutes]

/-- **The quadratic sign is multiplicative in the square root.** PROVED. -/
theorem quadSign_mul {s s' : KS K S} (hs : IsQuadRoot s) (hs' : IsQuadRoot s') (σ : GKS K S) :
    quadSign (s * s') σ = quadSign s σ * quadSign s' σ := by
  have hn := neg_ne_self_KS hs.1
  have hn' := neg_ne_self_KS hs'.1
  have hnn := neg_ne_self_KS (hs.mul hs').1
  unfold quadSign
  rw [map_mul]
  rcases galS_eq_or_neg hs σ with h | h <;> rcases galS_eq_or_neg hs' σ with h' | h' <;>
    simp only [h, h', hn, hn', hnn, neg_mul, mul_neg, neg_neg, ite_true, ite_false, mul_one]

theorem quadSign_one (σ : GKS K S) : quadSign (1 : KS K S) σ = 1 := by
  simp [quadSign]

theorem quadSign_pow {s : KS K S} (hs : IsQuadRoot s) (n : ℕ) (σ : GKS K S) :
    quadSign (s ^ n) σ = quadSign s σ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, quadSign_one]
  | succ n ih => rw [pow_succ, quadSign_mul (hs.pow n) hs, ih, pow_succ]

theorem quadSign_prod {ι : Type} (t : Finset ι) {f : ι → KS K S}
    (hf : ∀ i ∈ t, IsQuadRoot (f i)) (σ : GKS K S) :
    quadSign (∏ i ∈ t, f i) σ = ∏ i ∈ t, quadSign (f i) σ := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, quadSign_one]
  | insert a t ha ih =>
    have hf' : ∀ i ∈ t, IsQuadRoot (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      quadSign_mul (hf a (Finset.mem_insert_self a t)) (IsQuadRoot.prod t hf'), ih hf']

/-- **Two square roots of the same element have the same quadratic sign.** PROVED. -/
theorem quadSign_congr {s s' : KS K S} (hss : s ^ 2 = s' ^ 2) (σ : GKS K S) :
    quadSign s σ = quadSign s' σ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hss with h | h
  · rw [h]
  · have hs' : s' = -s := by rw [h, neg_neg]
    subst hs'
    simp only [quadSign, map_neg, neg_inj]

/-! ### The universal quadratic character -/

/-- `±1 ↦ 0, 1 ∈ 𝔽₂`. Kind: definition. -/
def unitsBit : ℤˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if u = 1 then 0 else 1)
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      decide

/-- **The contribution of one prime**: `σ ↦ g_q^{a(σ)}` with `(−1)^{a(σ)} = χ(σ)`.
Kind: definition. -/
def primeHom {G : Type} [Group G] (F : Family) (q : ℕ) (χ : G →* ℤˣ) : G →* SignGroup F.b where
  toFun σ := Multiplicative.ofAdd
    (Multiplicative.toAdd (unitsBit (χ σ)) • Multiplicative.toAdd (inertiaElt F q))
  map_one' := by simp
  map_mul' σ τ := by
    rw [map_mul, map_mul, toAdd_mul, add_smul, ofAdd_add]

theorem sgnChar_ofAdd_smul {b : ℕ} (x : Fin b → ZMod 2) (a : ZMod 2) (v : Fin b → ZMod 2) :
    sgnChar x (Multiplicative.ofAdd (a • v)) =
      if a = 0 then 1 else sgnChar x (Multiplicative.ofAdd v) := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, ofAdd_zero, map_one]; simp
  · have h1 : a = 1 := by
      fin_cases a
      · exact absurd rfl ha
      · rfl
    rw [h1, one_smul]; simp

/-- **The sign of one prime's contribution**: `x(g_q^{a(σ)}) = χ(σ)^{λ_q(x)}`. PROVED. -/
theorem sgnChar_primeHom {G : Type} [Group G] (F : Family) (q : ℕ) (χ : G →* ℤˣ)
    (x : Fin F.b → ZMod 2) (σ : G) :
    sgnChar x (primeHom F q χ σ) = χ σ ^ (F.lam q x).val := by
  change sgnChar x (Multiplicative.ofAdd
    (Multiplicative.toAdd (unitsBit (χ σ)) • Multiplicative.toAdd (inertiaElt F q))) = _
  rw [sgnChar_ofAdd_smul, ofAdd_toAdd, sgnChar_inertiaElt]
  generalize F.lam q x = l
  rcases Int.units_eq_one_or (χ σ) with h | h <;> rw [h] <;> fin_cases l <;> decide

variable (F : Family) (sq : F.Q → KS K S)
  (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap K (KS K S) ((qstar (q : ℕ) : ℤ) : K))
  (hsq0 : ∀ q : F.Q, sq q ≠ 0)

/-- **The universal quadratic character of the family** `ε : G_{K,S} → G`, `G = SignGroup F.b`
(tex 2728–2729, 2768–2772): `ε(σ) = ∏_{q ∈ Q} g_q^{a_q(σ)}`, `(−1)^{a_q(σ)} = χ_{q*}(σ)`.
Kind: definition. -/
def univQuad : GKS K S →* SignGroup F.b :=
  ∏ q : F.Q, primeHom F q (quadChar (sq q) (hsq q) (hsq0 q))

/-- **`x(ε(σ)) = ∏_q χ_{q*}(σ)^{λ_q(x)}`** (tex 2768–2772). PROVED. -/
theorem sgnChar_univQuad (x : Fin F.b → ZMod 2) (σ : GKS K S) :
    sgnChar x (univQuad F sq hsq hsq0 σ) =
      ∏ q : F.Q, quadChar (sq q) (hsq q) (hsq0 q) σ ^ (F.lam q x).val := by
  rw [univQuad, MonoidHom.finsetProd_apply, map_prod]
  exact Finset.prod_congr rfl fun q _ => sgnChar_primeHom F q _ x σ

omit [NumberField K] in
theorem isQuadRoot_of {s : KS K S} {h : K} (hs : s ^ 2 = algebraMap K (KS K S) h) (hs0 : s ≠ 0) :
    IsQuadRoot s := ⟨hs0, h, hs⟩

/-- **Every square root of `h_x` has the quadratic character `∏_q χ_{q*}^{λ_q(x)}`**
(`h_x = ∏_q q*^{λ_q(x)}`, `Family.h`). PROVED. -/
theorem quadChar_eq_prod (x : Fin F.b → ZMod 2) (sh : KS K S)
    (hsh : sh ^ 2 = algebraMap K (KS K S) ((F.h x : ℤ) : K)) (hsh0 : sh ≠ 0) (σ : GKS K S) :
    quadChar sh hsh hsh0 σ = ∏ q : F.Q, quadChar (sq q) (hsq q) (hsq0 q) σ ^ (F.lam q x).val := by
  have hsq2 : sh ^ 2 = (∏ q : F.Q, sq q ^ (F.lam q x).val) ^ 2 := by
    rw [hsh, ← Finset.prod_pow]
    simp_rw [← pow_mul, mul_comm _ 2, pow_mul, hsq]
    rw [Family.h, Int.cast_prod, map_prod, ← Finset.prod_coe_sort F.Q]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Int.cast_pow, map_pow]
  rw [quadChar_apply, quadSign_congr hsq2,
    quadSign_prod _ (fun q _ => (isQuadRoot_of (hsq q) (hsq0 q)).pow _)]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [quadChar_apply]
  exact quadSign_pow (isQuadRoot_of (hsq q) (hsq0 q)) _ σ

/-- **`x ∘ ε = χ_{h_x}`** (tex 2768–2772, 3433–3437). PROVED. -/
theorem sgnChar_univQuad_eq_quadChar (x : Fin F.b → ZMod 2) (sh : KS K S)
    (hsh : sh ^ 2 = algebraMap K (KS K S) ((F.h x : ℤ) : K)) (hsh0 : sh ≠ 0) (σ : GKS K S) :
    sgnChar x (univQuad F sq hsq hsq0 σ) = quadChar sh hsh hsh0 σ := by
  rw [sgnChar_univQuad, quadChar_eq_prod F sq hsq hsq0 x sh hsh hsh0]

/-! ### The family character over the group ring -/

/-- **The family character `ε ψ : G_{K,S} → A[G]ˣ`** for a scalar character `ψ`
(tex 2768–2772: `α_i = χ₀ ε Ψ_i`; here `χ₀ = 1`, the base `h_0 = 1`). Kind: definition. -/
def famChar (A : Type) [CommRing A] (ψ : GKS K S →* Aˣ) :
    GKS K S →* (MonoidAlgebra A (SignGroup F.b))ˣ :=
  charMul ((MonoidAlgebra.of A (SignGroup F.b)).toHomUnits.comp (univQuad F sq hsq hsq0))
    ((Units.map (algebraMap A (MonoidAlgebra A (SignGroup F.b))).toMonoidHom).comp ψ)

theorem signEval_of {A : Type} [CommRing A] {b : ℕ} (x : Fin b → ZMod 2) (g : SignGroup b) :
    signEval (O := A) (sgnChar x) (MonoidAlgebra.of A (SignGroup b) g) =
      ((intUnitsTo A (sgnChar x g) : Aˣ) : A) := by
  simp [signEval, intUnitsTo]

/-- **The sign specialisation of the family character** (tex 2768–2772): at `x`, the family
character `ε ψ` becomes `χ_{h_x} ψ`, for any square root `s` of `h_x` in `K_S`. PROVED. -/
theorem signEval_famChar (A : Type) [CommRing A] (ψ : GKS K S →* Aˣ) (x : Fin F.b → ZMod 2)
    (sh : KS K S) (hsh : sh ^ 2 = algebraMap K (KS K S) ((F.h x : ℤ) : K)) (hsh0 : sh ≠ 0)
    (σ : GKS K S) :
    Units.map (signEval (O := A) (sgnChar x)).toMonoidHom (famChar F sq hsq hsq0 A ψ σ) =
      charMul ((intUnitsTo A).comp (quadChar sh hsh hsh0)) ψ σ := by
  ext
  change signEval (O := A) (sgnChar x)
      (MonoidAlgebra.of A (SignGroup F.b) (univQuad F sq hsq hsq0 σ) *
        algebraMap A (MonoidAlgebra A (SignGroup F.b)) (ψ σ : A)) =
    ((intUnitsTo A (quadChar sh hsh hsh0 σ) : Aˣ) : A) * (ψ σ : A)
  rw [map_mul, signEval_of, sgnChar_univQuad_eq_quadChar F sq hsq hsq0 x sh hsh hsh0,
    AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- **At a stage, the family character specialises to the address character**
`alphaStage s √h_x ξ ψ = χ_{h_x} ψ(ξ)` (tex 2724–2737, 2768–2772). PROVED. -/
theorem signEval_famChar_alphaStage (s : ℕ) {Δ : Type} [CommGroup Δ] (π : GKS K S →* Δ)
    (ψ : Δ →* (HeegnerAlgebra.Acoef s)ˣ) (x : Fin F.b → ZMod 2) (sh : KS K S)
    (hsh : sh ^ 2 = algebraMap K (KS K S) ((F.h x : ℤ) : K)) (hsh0 : sh ≠ 0) (σ : GKS K S) :
    Units.map (signEval (O := HeegnerAlgebra.Acoef s) (sgnChar x)).toMonoidHom
        (famChar F sq hsq hsq0 (HeegnerAlgebra.Acoef s) (ψ.comp π) σ) =
      ZInQ.Contrib.CloudB3E2.NormCochain.alphaStage s sh hsh hsh0 π ψ σ :=
  signEval_famChar F sq hsq hsq0 _ (ψ.comp π) x sh hsh hsh0 σ

/-- **At the address presentation of the stage `s`, the family character specialises to the
address character** `alphaF s s = χ_{h_x} (1 + t)^{ξ_s}` (tex 2724–2737, 2768–2772), for the
square roots `√q*` in `K_{S₀ s}`. PROVED. -/
theorem signEval_famChar_staged {ℓ : ℕ} {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {D : RCData ℓ} {x : Addr F.b}
    {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ) (s : ℕ)
    (sq : F.Q → KS C.K (P.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (σ : GKS C.K (P.S₀ s)) :
    Units.map (signEval (O := HeegnerAlgebra.Acoef s) (sgnChar x)).toMonoidHom
        (famChar F sq hsq hsq0 (HeegnerAlgebra.Acoef s) ((P.ψf s s).comp (P.ξ s)) σ) =
      P.alphaF s s σ :=
  signEval_famChar_alphaStage F sq hsq hsq0 s (P.ξ s) (P.ψf s s) x (P.sh s) (P.hs s) (P.hs0 s) σ

/-- **`ε` is trivial where every `√q*` is fixed** (tex 3433–3437: at the decomposition groups
above `2N`, where every `h_x` has the local squareclass of `h_0 = 1`). PROVED. -/
theorem univQuad_eq_one {σ : GKS K S} (hfix : ∀ q : F.Q, galS K S σ (sq q) = sq q) :
    univQuad F sq hsq hsq0 σ = 1 := by
  rw [univQuad, MonoidHom.finsetProd_apply]
  refine Finset.prod_eq_one fun q _ => ?_
  have : quadChar (sq q) (hsq q) (hsq0 q) σ = 1 := by
    rw [quadChar_apply]; simp [quadSign, hfix q]
  simp only [primeHom, MonoidHom.coe_mk, OneHom.coe_mk, this, map_one, toAdd_one, zero_smul,
    ofAdd_zero]

/-- **Where `ε` is trivial, the family character is the scalar character extended to `A[G]`**
(tex 3436–3440: the `A_i[G]` Kummer condition is a scalar extension). PROVED. -/
theorem famChar_eq_scalar (A : Type) [CommRing A] (ψ : GKS K S →* Aˣ) {σ : GKS K S}
    (hfix : ∀ q : F.Q, galS K S σ (sq q) = sq q) :
    famChar F sq hsq hsq0 A ψ σ =
      Units.map (algebraMap A (MonoidAlgebra A (SignGroup F.b))).toMonoidHom (ψ σ) := by
  simp only [famChar, charMul, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp,
    Function.comp_apply, univQuad_eq_one F sq hsq hsq0 hfix, map_one, one_mul]

end ZInQ.Contrib.OneProof.MsFamilySelmer
