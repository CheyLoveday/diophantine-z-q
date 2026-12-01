import ZInQKernel.Contrib.CloudB3RC53.PairedFunctional.SelmerPairing

/-!
# Maps of Selmer data: inflation, a change of local condition, and the induced chain map

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3933–3938: "At the fixed old places the Kummer
maps and their duality homotopies are retained unchanged"), (5.7c) (tex 5315–5324: "Replacing it
by the full condition adds the singular complex").

The repository's Selmer complex of local-condition data `G --res--> L <--ι-- U` is
`selCx D = Cone(G ⊕ U → L)[−1]`, `d(a, u, x) = (da, du, res a − ι u − dx)`. The stage comparison
`ιₛ` of Lemma 8.8 is built from three maps of such data:

* a map of the global complexes `φ_G : G → G'` (inflation along `G_{K,S'} → G_{K,S}`, composed
  with a map of coefficients);
* maps of the local complexes `φ_L : L → L'` and of the local conditions `φ_U : U → U'`, with
  `ι' ∘ φ_U = φ_L ∘ ι` (the old conditions retained; at a place where the condition becomes full,
  `φ_U` is the inclusion of the Kummer condition into the full one);
* a correction `κ : G → U'` with `res' ∘ φ_G = φ_L ∘ res + ι' ∘ κ` (at a new place carrying the full
  condition, `κ` is the restriction of the inflated cochain, and `φ_L` is zero there: this is how a
  class unconstrained at that place in the source enters the full condition of the target).

**`SelDataHom.toGHom`** (PROVED): such data induce the chain map
`(a, u, x) ↦ (φ_G a, φ_U u + κ a, φ_L x)` of Selmer complexes. Also: `SelDataHom.id`,
`SelDataHom.comp` and the composition law `toGHom_comp_apply` (PROVED).

Provenance: lane E4's file of the same name, re-homed under this namespace with the body
unchanged (the edition MS7 folded only E4's stage inverse).

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open ZInQ.Contrib.CloudB3RC53.PairedFunctional

universe u

variable {S : Type u} [CommRing S]

/-- **A map of Selmer data** `D → D'` (tex 3933–3938, 5315–5324): maps of the global complexes,
of the local conditions and of the local complexes, and a correction `κ : G → U'`, with
`ι' φ_U = φ_L ι` and `res' φ_G = φ_L res + ι' κ`. The identities are stated at index-varying
components, as the repository's chain maps are. Definition (data). -/
structure SelDataHom (D D' : SelData S) where
  /-- the map of the global complexes (inflation and coefficients) -/
  φG : GHom D.G D'.G
  /-- the map of the local conditions -/
  φU : GHom D.U D'.U
  /-- the map of the local complexes -/
  φL : GHom D.L D'.L
  /-- the correction into the target's conditions (restriction at the places that become full) -/
  κ : GHom D.G D'.U
  /-- the conditions are carried to the conditions -/
  hι : ∀ (i j : ℤ) (h : i = j) (u : D.U.X i),
    D'.ι.f i j h (φU.f i i rfl u) = φL.f j j rfl (D.ι.f i j h u)
  /-- restriction, up to the correction -/
  hres : ∀ (i j : ℤ) (h : i = j) (a : D.G.X i),
    D'.res.f i j h (φG.f i i rfl a) = φL.f j j rfl (D.res.f i j h a) + D'.ι.f i j h (κ.f i i rfl a)

namespace SelDataHom

variable {D D' D'' : SelData S} (Φ : SelDataHom D D')

/-- The component in degree `n`: `(a, u, x) ↦ (φ_G a, φ_U u + κ a, φ_L x)`. Definition. -/
def at_ (n : ℤ) : selT D n →ₗ[S] selT D' n where
  toFun c := (Φ.φG.f n n rfl c.1, Φ.φU.f n n rfl c.2.1 + Φ.κ.f n n rfl c.1,
    Φ.φL.f (n - 1) (n - 1) rfl c.2.2)
  map_add' c c' := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [map_add, Prod.fst_add]
    · simp only [map_add, Prod.snd_add, Prod.fst_add]
      exact add_add_add_comm _ _ _ _
    · simp only [map_add, Prod.snd_add]
  map_smul' r c := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add]

theorem at_apply (n : ℤ) (a : D.G.X n) (u : D.U.X n) (x : D.L.X (n - 1)) :
    Φ.at_ n (a, u, x) = (Φ.φG.f n n rfl a, Φ.φU.f n n rfl u + Φ.κ.f n n rfl a,
      Φ.φL.f (n - 1) (n - 1) rfl x) := rfl

/-- The components commute with the Selmer differentials. PROVED. -/
theorem at_comm (i j : ℤ) (h : i + 1 = j) (c : selT D i) :
    Φ.at_ j (selD D i j h c) = selD D' i j h (Φ.at_ i c) := by
  obtain ⟨a, u, x⟩ := c
  have eG := Φ.φG.comm i j i j rfl h h rfl a
  have eU := Φ.φU.comm i j i j rfl h h rfl u
  have eK := Φ.κ.comm i j i j rfl h h rfl a
  have eL := Φ.φL.comm (i - 1) (j - 1) (i - 1) (j - 1) rfl (by omega) (by omega) rfl x
  have eR := Φ.hres i (j - 1) (by omega) a
  have eI := Φ.hι i (j - 1) (by omega) u
  change (Φ.φG.f j j rfl (D.G.d i j h a),
      Φ.φU.f j j rfl (D.U.d i j h u) + Φ.κ.f j j rfl (D.G.d i j h a),
      Φ.φL.f (j - 1) (j - 1) rfl (D.res.f i (j - 1) _ a - D.ι.f i (j - 1) _ u -
        D.L.d (i - 1) (j - 1) _ x)) =
    (D'.G.d i j h (Φ.φG.f i i rfl a), D'.U.d i j h (Φ.φU.f i i rfl u + Φ.κ.f i i rfl a),
      D'.res.f i (j - 1) _ (Φ.φG.f i i rfl a) -
        D'.ι.f i (j - 1) _ (Φ.φU.f i i rfl u + Φ.κ.f i i rfl a) -
        D'.L.d (i - 1) (j - 1) _ (Φ.φL.f (i - 1) (i - 1) rfl x))
  refine Prod.ext eG (Prod.ext ?_ ?_)
  · change _ = D'.U.d i j h (Φ.φU.f i i rfl u + Φ.κ.f i i rfl a)
    rw [map_add, ← eU, ← eK]
  · change _ = D'.res.f i (j - 1) _ (Φ.φG.f i i rfl a) -
        D'.ι.f i (j - 1) _ (Φ.φU.f i i rfl u + Φ.κ.f i i rfl a) -
        D'.L.d (i - 1) (j - 1) _ (Φ.φL.f (i - 1) (i - 1) rfl x)
    rw [map_sub, map_sub, eL, eR, map_add, eI]
    abel_nf

/-- **The chain map of Selmer complexes induced by a map of Selmer data** (tex 3933–3938,
5315–5324). Definition (its commutation PROVED). -/
def toGHom : GHom (selCx D) (selCx D') where
  f i j h := h ▸ Φ.at_ i
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij
    subst hj
    exact Φ.at_comm i i₁ h₁ x

theorem toGHom_f (n : ℤ) (c : selT D n) : Φ.toGHom.f n n rfl c = Φ.at_ n c := rfl

/-- The identity map of Selmer data. Definition. -/
def id (D : SelData S) : SelDataHom D D where
  φG := ⟨fun i j h => h ▸ LinearMap.id, fun i i₁ j j₁ hij h₁ h₂ hj x => by subst hij hj; rfl⟩
  φU := ⟨fun i j h => h ▸ LinearMap.id, fun i i₁ j j₁ hij h₁ h₂ hj x => by subst hij hj; rfl⟩
  φL := ⟨fun i j h => h ▸ LinearMap.id, fun i i₁ j j₁ hij h₁ h₂ hj x => by subst hij hj; rfl⟩
  κ := ⟨fun _ _ _ => 0, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  hι i j h u := by subst h; simp
  hres i j h a := by subst h; simp

/-- The identity map of Selmer data induces the identity. PROVED. -/
theorem id_toGHom (n : ℤ) (c : selT D n) : (SelDataHom.id D).toGHom.f n n rfl c = c := by
  obtain ⟨a, u, x⟩ := c
  change ((a, u + 0, x) : selT D n) = (a, u, x)
  rw [add_zero]

/-- Composition of chain maps with index-varying components. Definition. -/
def ghComp {A B C : GCx S} (g : GHom B C) (f : GHom A B) : GHom A C where
  f i j h := (g.f i j h).comp (f.f i i rfl)
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    change g.f i₁ i₁ rfl (f.f i₁ i₁ rfl (A.d i i₁ h₁ x)) = C.d i i₁ h₂ (g.f i i rfl (f.f i i rfl x))
    rw [f.comm i i₁ i i₁ rfl h₁ h₁ rfl x, g.comm i i₁ i i₁ rfl h₁ h₂ rfl]

/-- **Composition of maps of Selmer data**: `φ = φ' φ`, `κ'' = φ'_U κ + κ' φ_G`. Definition. -/
def comp (Ψ : SelDataHom D' D'') : SelDataHom D D'' where
  φG := ghComp Ψ.φG Φ.φG
  φU := ghComp Ψ.φU Φ.φU
  φL := ghComp Ψ.φL Φ.φL
  κ := ⟨fun i j h => (ghComp Ψ.φU Φ.κ).f i j h + (ghComp Ψ.κ Φ.φG).f i j h,
    fun i i₁ j j₁ hij h₁ h₂ hj x => by
      rw [LinearMap.add_apply, LinearMap.add_apply, map_add,
        (ghComp Ψ.φU Φ.κ).comm i i₁ j j₁ hij h₁ h₂ hj x,
        (ghComp Ψ.κ Φ.φG).comm i i₁ j j₁ hij h₁ h₂ hj x]⟩
  hι i j h u := by
    subst h
    change D''.ι.f i i rfl (Ψ.φU.f i i rfl (Φ.φU.f i i rfl u)) =
      Ψ.φL.f i i rfl (Φ.φL.f i i rfl (D.ι.f i i rfl u))
    rw [Ψ.hι, Φ.hι]
  hres i j h a := by
    subst h
    change D''.res.f i i rfl (Ψ.φG.f i i rfl (Φ.φG.f i i rfl a)) =
      Ψ.φL.f i i rfl (Φ.φL.f i i rfl (D.res.f i i rfl a)) +
        D''.ι.f i i rfl (Ψ.φU.f i i rfl (Φ.κ.f i i rfl a) + Ψ.κ.f i i rfl (Φ.φG.f i i rfl a))
    rw [Ψ.hres, Φ.hres, map_add, map_add, Ψ.hι]
    exact add_assoc _ _ _

/-- **The induced chain map of a composite is the composite of the induced chain maps.** PROVED. -/
theorem toGHom_comp_apply (Ψ : SelDataHom D' D'') (n : ℤ) (c : selT D n) :
    (Φ.comp Ψ).toGHom.f n n rfl c = Ψ.toGHom.f n n rfl (Φ.toGHom.f n n rfl c) := by
  obtain ⟨a, u, x⟩ := c
  change ((Ψ.φG.f n n rfl (Φ.φG.f n n rfl a),
      Ψ.φU.f n n rfl (Φ.φU.f n n rfl u) +
        (Ψ.φU.f n n rfl (Φ.κ.f n n rfl a) + Ψ.κ.f n n rfl (Φ.φG.f n n rfl a)),
      Ψ.φL.f (n - 1) (n - 1) rfl (Φ.φL.f (n - 1) (n - 1) rfl x)) : selT D'' n) =
    (Ψ.φG.f n n rfl (Φ.φG.f n n rfl a),
      Ψ.φU.f n n rfl (Φ.φU.f n n rfl u + Φ.κ.f n n rfl a) + Ψ.κ.f n n rfl (Φ.φG.f n n rfl a),
      Ψ.φL.f (n - 1) (n - 1) rfl (Φ.φL.f (n - 1) (n - 1) rfl x))
  rw [map_add, add_assoc]

end SelDataHom

end ZInQ.Contrib.OneProof.Ms7Mx.E4
