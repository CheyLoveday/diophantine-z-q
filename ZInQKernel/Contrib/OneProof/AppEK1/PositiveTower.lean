import ZInQKernel.Contrib.OneProof.AppEK1.PositiveCone

/-!
# The positive complex along the coefficient tower, and positive Iwasawa cohomology

Appendix E, proof of Proposition `ex:app-even-scalar` (tex 7386–7426): the positive complexes of
the successive finite coefficient quotients are compared by reduction, "reduction of continuous
cochains is termwise surjective", and the comparison cones are passed to the inverse limit. This
file makes the positive complex functorial in the coefficients and builds its tower:

* `selMapOf` — a morphism of Selmer data (`G → G'`, `U → U'`, `L → L'` commuting with `res` and
  `ι`) induces a chain map of Selmer complexes `(a, u, x) ↦ (g a, g u, g x)`; PROVED;
* `posMap f` — for an equivariant map `f : M → M'` of discrete modules, the chain map
  `C⁺(M) → C⁺(M')` (global and real cochains pushed forward along `f`); PROVED, using the
  naturality square `posSquare` of restriction to the real place;
* `posMap_surjective` — if `f` is onto, `C⁺(M) → C⁺(M')` is termwise onto (tex 7404–7409); PROVED
  from `contCochainsMap_surjective`;
* for a tower `T` of coefficient modules over `G_{ℚ,S}` (`famTower`, `primTower`): the precision
  and level chain maps `posPrec`, `posLev` of the positive complexes, their maps on cohomology, and
  **positive Iwasawa cohomology** `IwHPos T q = lim_{n,i} H^q(C⁺_{n,i})` (compatible families for
  both transitions), the positive analogue of `IwTower.lim`; `posPrec_surjective` gives the
  termwise surjectivity of the precision transitions of the positive complexes whenever the
  coefficient precision maps are onto.

Only finite (discrete) coefficients occur; the limit is formed after cohomology, as for `IwH`.
Kinds: genuine definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

/-! ### Morphisms of Selmer data -/

section SelMap

variable {k : Type} [CommRing k]

/-- **The chain map of Selmer complexes induced by a morphism of Selmer data**
`(a, u, x) ↦ (g_G a, g_U u, g_L x)`, for `g_L ∘ res = res' ∘ g_G` and `g_L ∘ ι = ι' ∘ g_U`.
PROVED (a chain map). -/
def selMapOf {D D' : SelData k} (gG : GHom D.G D'.G) (gU : GHom D.U D'.U) (gL : GHom D.L D'.L)
    (hres : ∀ i (a : D.G.X i), gL.f i i rfl (D.res.f i i rfl a) = D'.res.f i i rfl (gG.f i i rfl a))
    (hι : ∀ i (u : D.U.X i), gL.f i i rfl (D.ι.f i i rfl u) = D'.ι.f i i rfl (gU.f i i rfl u)) :
    GHom (selCx D) (selCx D') where
  f i j h := by
    subst h
    exact (gG.f i i rfl).prodMap ((gU.f i i rfl).prodMap (gL.f (i - 1) (i - 1) rfl))
  comm i i₁ j j₁ hij h₁ h₂ hj c := by
    subst hij hj
    obtain ⟨a, u, x⟩ := c
    have hii : i = i₁ - 1 := by omega
    subst hii
    change ((gG.f i₁ i₁ rfl (D.G.d _ _ h₁ a), gU.f i₁ i₁ rfl (D.U.d _ _ h₁ u),
      gL.f (i₁ - 1) (i₁ - 1) rfl (D.res.f (i₁ - 1) (i₁ - 1) rfl a - D.ι.f (i₁ - 1) (i₁ - 1) rfl u -
        D.L.d (i₁ - 1 - 1) (i₁ - 1) (by omega) x)) : selT D' i₁) =
      (D'.G.d _ _ h₂ (gG.f _ _ rfl a), D'.U.d _ _ h₂ (gU.f _ _ rfl u),
        D'.res.f (i₁ - 1) (i₁ - 1) rfl (gG.f _ _ rfl a) -
          D'.ι.f (i₁ - 1) (i₁ - 1) rfl (gU.f _ _ rfl u) -
          D'.L.d (i₁ - 1 - 1) (i₁ - 1) (by omega) (gL.f _ _ rfl x))
    rw [map_sub, map_sub, hres, hι, gG.comm _ _ _ _ rfl h₁ h₂ rfl a,
      gU.comm _ _ _ _ rfl h₁ h₂ rfl u, gL.comm _ _ _ _ rfl (by omega) (by omega) rfl x]

theorem selMapOf_apply {D D' : SelData k} (gG : GHom D.G D'.G) (gU : GHom D.U D'.U)
    (gL : GHom D.L D'.L) (hres) (hι) (i : ℤ) (a : D.G.X i) (u : D.U.X i) (x : D.L.X (i - 1)) :
    (selMapOf gG gU gL hres hι).f i i rfl ((a, u, x) : selT D i) =
      ((gG.f i i rfl a, gU.f i i rfl u, gL.f (i - 1) (i - 1) rfl x) : selT D' i) :=
  rfl

end SelMap

/-! ### Functoriality of the positive complex in the coefficients -/

section Functoriality

variable {k : Type} [CommRing k] {S : Set (HeightOneSpectrum (𝓞 ℚ))}
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction (GKS ℚ S) M]
  [SMulCommClass (GKS ℚ S) k M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul (GKS ℚ S) M]
  {M' : Type} [AddCommGroup M'] [Module k M'] [DistribMulAction (GKS ℚ S) M']
  [SMulCommClass (GKS ℚ S) k M'] [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousAdd M']
  [ContinuousSMul (GKS ℚ S) M']
  (f : M →ₗ[k] M') (hf : ∀ (g : GKS ℚ S) (m : M), f (g • m) = g • f m)

/-- The global cochain map `C^•_cont(G_{ℚ,S}, M) → C^•_cont(G_{ℚ,S}, M')` along `f`. -/
abbrev posGlobalMap : contCochains k (GKS ℚ S) M ⟶ contCochains k (GKS ℚ S) M' :=
  contCochainsMap (ContinuousMonoidHom.id _) f continuous_of_discreteTopology hf

/-- `f` read on the modules restricted to `G_ℝ`. -/
def resModMap : ResMod (realLocMap S) M →ₗ[k] ResMod (realLocMap S) M' := f

include hf in
/-- `f` is compatible with the real localization. -/
theorem resModMap_compat (g : GR) (m : ResMod (realLocMap S) M) :
    resModMap f ((ContinuousMonoidHom.id GR) g • m) = g • resModMap f m :=
  hf (realLocMap S g) m

/-- The real cochain map `C^•_cont(G_ℝ, M) → C^•_cont(G_ℝ, M')` along `f`. -/
abbrev posRealMap : contCochains k GR (ResMod (realLocMap S) M) ⟶
    contCochains k GR (ResMod (realLocMap S) M') :=
  contCochainsMap (ContinuousMonoidHom.id GR) (resModMap f) continuous_of_discreteTopology
    (resModMap_compat f hf)

/-- **Restriction to the real place is natural in the coefficients.** PROVED. -/
theorem posSquare : resCochains (k := k) (M := M) (realLocMap S) ≫ posRealMap f hf =
    posGlobalMap f hf ≫ resCochains (k := k) (M := M') (realLocMap S) := by
  ext n c
  rfl

/-- **The chain map of positive complexes** `C⁺(M) → C⁺(M')` along an equivariant `f`.
PROVED (a chain map). -/
def posMap : GHom (posCx k S M) (posCx k S M') :=
  selMapOf (natHom (posGlobalMap f hf)) (idGHom _) (piMap fun _ => natHom (posRealMap f hf))
    (fun i a => by
      funext v
      change natF (posRealMap f hf) i (natF (resCochains (k := k) (M := M) (realLocMap S)) i a) =
        natF (resCochains (k := k) (M := M') (realLocMap S)) i (natF (posGlobalMap f hf) i a)
      match i, a with
      | Int.ofNat n, a => exact congrArg (fun φ => (φ.f n).hom a) (posSquare f hf)
      | Int.negSucc _, _ => rfl)
    (fun i u => by
      funext v
      exact map_zero ((natHom (posRealMap f hf)).f i i rfl))

/-- Extension by zero preserves termwise surjectivity. PROVED. -/
theorem natF_surjective {K L : CochainComplex (ModuleCat.{0} k) ℕ} (φ : K ⟶ L)
    (h : ∀ n, Function.Surjective (φ.f n).hom) : ∀ i, Function.Surjective (natF φ i)
  | Int.ofNat n => h n
  | Int.negSucc _ => fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩

/-- **`C⁺(M) → C⁺(M')` is termwise surjective when `f` is** (tex 7404–7409). PROVED. -/
theorem posMap_surjective (hsurj : Function.Surjective f) (i : ℤ) :
    Function.Surjective ((posMap f hf).f i i rfl) := by
  have hG := natF_surjective (posGlobalMap f hf)
    (contCochainsMap_surjective f hsurj hf) i
  have hL := natF_surjective (posRealMap f hf)
    (contCochainsMap_surjective (resModMap f) hsurj (resModMap_compat f hf)) (i - 1)
  rintro ⟨b, w, y⟩
  obtain ⟨a, ha⟩ := hG b
  choose x hx using fun v => hL (y v)
  exact ⟨(a, w, x), Prod.ext ha (Prod.ext rfl (funext hx))⟩

end Functoriality

/-! ### The positive tower and positive Iwasawa cohomology -/

section Tower

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} (T : IwTower (GKS ℚ S))

/-- The positive complex at level `k + 2`, precision `2^i`, of a coefficient tower. -/
abbrev towerPosCx (k i : ℕ) : GCx ℤ := posCx ℤ S (T.M k i)

/-- **The precision chain map** `C⁺_{n,i+1} → C⁺_{n,i}`. -/
def posPrec (k i : ℕ) : GHom (towerPosCx T k (i + 1)) (towerPosCx T k i) :=
  posMap (T.prec k i) (T.prec_smul k i)

/-- **The level chain map** `C⁺_{n+1,i} → C⁺_{n,i}`. -/
def posLev (k i : ℕ) : GHom (towerPosCx T (k + 1) i) (towerPosCx T k i) :=
  posMap (T.lev k i) (T.lev_smul k i)

/-- **The precision transitions of the positive complexes are termwise surjective** when the
coefficient precision maps are onto (tex 7404–7409). PROVED. -/
theorem posPrec_surjective (k i : ℕ) (hsurj : Function.Surjective (T.prec k i)) (n : ℤ) :
    Function.Surjective ((posPrec T k i).f n n rfl) :=
  posMap_surjective _ _ hsurj n

/-- `H^q(C⁺_{n,i})`. -/
abbrev posTowerH (q : ℤ) (k i : ℕ) : ModuleCat.{0} ℤ := (towerPosCx T k i).toCC.homology q

/-- The precision transition on `H^q(C⁺)`. -/
abbrev posPrecH (q : ℤ) (k i : ℕ) : posTowerH T q k (i + 1) →ₗ[ℤ] posTowerH T q k i :=
  (HomologicalComplex.homologyMap (GHom.toCC (posPrec T k i)) q).hom

/-- The level transition on `H^q(C⁺)`. -/
abbrev posLevH (q : ℤ) (k i : ℕ) : posTowerH T q (k + 1) i →ₗ[ℤ] posTowerH T q k i :=
  (HomologicalComplex.homologyMap (GHom.toCC (posLev T k i)) q).hom

/-- **Positive Iwasawa cohomology** `lim_{n,i} H^q(C⁺_{n,i})`: compatible families for both
transitions (the positive analogue of `IwTower.lim`; `IwHPos (famTower E fam hN)` for (K1)). -/
def IwHPos (q : ℤ) : AddSubgroup (∀ k i : ℕ, posTowerH T q k i) where
  carrier := {x | ∀ k i, posPrecH T q k i (x k (i + 1)) = x k i ∧
    posLevH T q k i (x (k + 1) i) = x k i}
  add_mem' {x y} hx hy k i :=
    ⟨by simp only [Pi.add_apply, map_add, (hx k i).1, (hy k i).1],
     by simp only [Pi.add_apply, map_add, (hx k i).2, (hy k i).2]⟩
  zero_mem' k i := ⟨map_zero _, map_zero _⟩
  neg_mem' {x} hx k i :=
    ⟨by simp only [Pi.neg_apply, map_neg, (hx k i).1],
     by simp only [Pi.neg_apply, map_neg, (hx k i).2]⟩

end Tower

end ZInQ.Manuscript.AppEK1
