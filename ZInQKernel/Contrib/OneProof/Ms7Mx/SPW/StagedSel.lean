import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StagedCond

/-!
# S2 chain τ, part 3: the transport of Selmer complexes over a permutation of the places

Manuscript `diophantine_zq.tex`: the conjugate datum permutes the places of the support, the old
places by `κ` and the two places above each relaxed prime by the swap (tex 2794–2813, 3808–3810).

For local conditions indexed by any type `I` with primes `pr : I → v` and a reindexing `e` with
`trPlace κ (pr (e x)) = pr x`:

* `selTransportG` (definition): CP-A3's `selTransport` with the place match removed — the map of
  Selmer data `(c^* f, φ_U, f_x)` into the data with restrictions twisted by the inner defects,
  then main's `Q2.trSelHtpy` for the conjugation homotopy place by place.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

namespace ChainTau

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GHom GCx SelData selT selCx)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (selCxMap)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2

section TransportG

variable {K : Type} [Field K] [NumberField K] {S₀ S : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (C₀ : ActualConj K S₀)
  (hSt : ∀ v w : HeightOneSpectrum (𝓞 K),
      w.asIdeal = Ideal.map (NumberField.RingOfIntegers.mapRingEquiv C₀.κ : 𝓞 K →+* 𝓞 K)
        v.asIdeal → (v ∈ S ↔ w ∈ S))
  (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.map (C₀.κ : K →+* K) = W) (i : ℕ)
  (α : GKS K S₀ →* (Acoef i)ˣ) [IsOpenKer α] (hα : ∀ σ, α (C₀.conj σ) = (α σ)⁻¹)
  {I : Type} (pr : I → HeightOneSpectrum (𝓞 K)) (e : I → I)
  (hpr : ∀ x, trPlace C₀.κ (pr (e x)) = pr x)

attribute [local instance] acoefTop acoefTop_discrete mcoefStageS₀ mcoefStageCommS₀
  mcoefStageContS₀ charInvOpenS

/-- The local transport at the index `x`, from `e x`. Kind: definition. -/
abbrev locAtG (x : I) :=
  natHom (conjLocS hS C₀ hSt W hW i α hα (hpr x))

variable
  (Δ₁ : LocalConditions (StageRing i) (GKS K S) (fun x => Gloc K (pr x))
    (fun x => locMap K S (pr x)) (MinS hS W i α))
  (Δ₂ : LocalConditions (StageRing i) (GKS K S) (fun x => Gloc K (pr x))
    (fun x => locMap K S (pr x)) (MinS hS W i (charInv α)))
  (φU : ∀ x : I, GHom (Δ₁.U (e x)) (Δ₂.U x))
  (hφU : ∀ (x : I) (n : ℤ) (y : (Δ₁.U (e x)).X n),
    (Δ₂.i x).f n n rfl ((φU x).f n n rfl y) =
      (locAtG hS C₀ hSt W hW i α hα pr e hpr x).f n n rfl ((Δ₁.i (e x)).f n n rfl y))

/-- The restrictions of the target data twisted by the inner defects. Kind: definition. -/
def resTwG : GHom (selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x))
      (fun x => locMap K S (pr x)) (MinS hS W i (charInv α)) Δ₂).G
    (selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x)) (fun x => locMap K S (pr x))
      (MinS hS W i (charInv α)) Δ₂).L :=
  piLift fun x => natHom (trConjMap (StageRing i) (MinS hS W i (charInv α))
    (trLocS C₀.κ (hpr x) C₀.τ C₀.hτ S) ≫ resCochains (k := StageRing i) (locMap K S (pr x)))

/-- **The map of Selmer data** `(c^* f, φ_U, f_x)` into the data with twisted restrictions.
Kind: definition. -/
def selMapTwG : GHom
    (selCx (selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x)) (fun x => locMap K S (pr x))
      (MinS hS W i α) Δ₁))
    (selCx (trWithRes (selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x))
      (fun x => locMap K S (pr x)) (MinS hS W i (charInv α)) Δ₂)
      (resTwG hS C₀ W i α pr e hpr Δ₂))) :=
  selCxMap (natHom (conjGlobS hS C₀ hSt W hW i α hα)) (trPiRe e φU)
    (trPiRe e (locAtG hS C₀ hSt W hW i α hα pr e hpr))
    (fun n j h a => by
      subst h
      funext x
      exact trNatSq (conjResSquareS hS C₀ hSt W hW i α hα (hpr x)) n a)
    (fun n j h u => by
      subst h
      funext x
      exact (hφU x n (u (e x))).symm)

/-- The homotopy between the twisted and the untwisted restrictions, place by place.
Kind: definition. -/
def hRelTwG : ∀ n j : ℤ, j + 1 = n →
    (selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x)) (fun x => locMap K S (pr x))
      (MinS hS W i (charInv α)) Δ₂).G.X n →ₗ[StageRing i]
    (selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x)) (fun x => locMap K S (pr x))
      (MinS hS W i (charInv α)) Δ₂).L.X j := fun n j h => by
  subst h
  exact LinearMap.pi fun x => trHz (resCochains (k := StageRing i) (locMap K S (pr x)))
    (trConjHtpy (StageRing i) (MinS hS W i (charInv α)) (trLocS C₀.κ (hpr x) C₀.τ C₀.hτ S)) j

omit [W.IsElliptic] in
/-- The twisted restrictions are homotopic to the restrictions. PROVED. -/
theorem hResTwG (n j l n' : ℤ) (hij : n = j) (hl : l + 1 = n) (hi' : n + 1 = n')
    (y : (selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x)) (fun x => locMap K S (pr x))
      (MinS hS W i (charInv α)) Δ₂).G.X n) :
    (resTwG hS C₀ W i α pr e hpr Δ₂).f n j hij y =
      (selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x)) (fun x => locMap K S (pr x))
          (MinS hS W i (charInv α)) Δ₂).res.f n j hij y +
        hRelTwG hS C₀ W i α pr e hpr Δ₂ n' j (by omega)
          ((selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x)) (fun x => locMap K S (pr x))
            (MinS hS W i (charInv α)) Δ₂).G.d n n' hi' y) +
        (selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x)) (fun x => locMap K S (pr x))
          (MinS hS W i (charInv α)) Δ₂).L.d l j (by omega)
          (hRelTwG hS C₀ W i α pr e hpr Δ₂ n l hl y) := by
  subst hij hi' hl
  funext x
  exact trHz_spec
    (trConjHtpy_comm (k := StageRing i) (M := MinS hS W i (charInv α))
      (trLocS C₀.κ (hpr x) C₀.τ C₀.hτ S))
    (trConjHtpy_comm_zero (k := StageRing i) (M := MinS hS W i (charInv α))
      (trLocS C₀.κ (hpr x) C₀.τ C₀.hτ S)) l y

/-- **The conjugation transport of Selmer complexes over a permutation of the places**
`C(Δ₁) → C(Δ₂)`. Kind: definition. -/
def selTransportG : GHom
    (selCx (selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x)) (fun x => locMap K S (pr x))
      (MinS hS W i α) Δ₁))
    (selCx (selData (StageRing i) (GKS K S) (fun x => Gloc K (pr x)) (fun x => locMap K S (pr x))
      (MinS hS W i (charInv α)) Δ₂)) :=
  ghomComp (trSelHtpy _ (resTwG hS C₀ W i α pr e hpr Δ₂) (hRelTwG hS C₀ W i α pr e hpr Δ₂)
      (hResTwG hS C₀ W i α pr e hpr Δ₂))
    (selMapTwG hS C₀ hSt W hW i α hα pr e hpr Δ₁ Δ₂ φU hφU)

end TransportG

end ChainTau

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
