# Abhyankar: `TameBranchNormal` (Abhyankar's lemma for a tame cover of a regular surface germ)

This directory, with its umbrella module `ZInQKernel/Contrib/OneProof/Abhyankar.lean`, proves
`SGRDirect.NVLocal.TameBranchNormal` (`ZInQKernel/Contrib/OneProof/SGRDirectNVLocal.lean`), the
dimension-two case of Abhyankar's lemma in this form: at a closed point of the normalization of a
tame Galois cover of a regular local ring `R_m` of dimension 2, `m = (f, g)`, ramified only along
`fg = 0`, the branch of `f = 0` is unique and normal. The proof uses Mathlib and theorems already
proved in the chain, and takes no hypothesis. Through `SGRDirect.NVLocal.nvLocalInertia_of_tame`
it gives `SGRDirect.NVLocalInertia`, the type of the glue field `nvLocalInertia` of the bundle
`HDec.HSyn.OpenGlue8`. `ZInQKernel/OneProof/H/TailZ39.lean` added that field when it bypassed two
fields at their single consumer `HeckeRestNV.HeckeVertWitness` by route NV; its module docstring
names them `shimuraIntegralModelRep` and `quotientP1Coordinate`, which PruneScan removed from
every generation. `ZInQKernel/OneProof/H/TailZ43.lean` imports the
umbrella module and fills the field with `_root_.Abhyankar.nvLocalInertia` in
`HDec.HSyn.openGlue8_proof`; its "Fields removed" line is `nvLocalInertia`, it adds no field, and
`HDec.HSyn.sixContactMin_of_open36` takes no glue bundle. `TailZ43.lean` is the only module that
imports the umbrella, and the umbrella is the only module outside the directory that imports the
directory's modules. No later generation adds the field back. At 682898088,
`ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`) takes no glue bundle,
`nvLocalInertia` is not among the open statements of `docs/one-proof/OPEN.md`, and
`openGlue8_proof` is the only proof of `OpenGlue8` in the tree. The copy chains of later re-roots
pass it on: `HDec.HSyn.GR9.sixContactMin_of_open36_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj`
(`CMjReroute/Chain1.lean`) and its copy with the suffix `_vk` (`VonKanelReroute/Chain5.lean`),
which, at 583a46e94, the route of `frozenTarget` reaches from `TailZ119.lean` through
`ZInQKernel/OneProof/H/AbProjChain.lean` and `VonKanelReroute/Chain7.lean`.

Notation below: `A = R_m`, `S` the integral closure of `R` (or of `A`) in `L`, `N = [L : K]`,
`Ω = L(t, u)` with `t^N = f`, `u^N = g`, `A'' = A[t, u] ⊆ Ω`, and `S'` the integral closure of
`A''` in `Ω`.

## Main results

* `Abhyankar.tameBranchNormal : SGRDirect.NVLocal.TameBranchNormal` (`Abhyankar.lean`). Let `R`
  be a noetherian domain with fraction field `K`, `L/K` finite Galois, `m` a maximal ideal with
  `R_m` regular local of Krull dimension 2, `m = (f, g)` with `(f)` prime, and `p` a prime with
  `p ∈ m` and `[L : K] < p`. Suppose every prime of `S` over a height-one prime `P ⊆ m` with
  `f, g ∉ P` has ramification index 1. Then for every maximal ideal `𝔓` of `S` over `m` and every
  prime `Q ≤ 𝔓` of `S` over `(f)`: every prime `Q' ≤ 𝔓` over `(f)` equals `Q`, and every element
  of a fraction field of `S/Q` that is integral over `S/Q` is `a/s` with `s ∉ 𝔓`.
* `Abhyankar.nvLocalInertia : SGRDirect.NVLocalInertia`, as
  `SGRDirect.NVLocal.nvLocalInertia_of_tame tameBranchNormal`.
* `tameBranchNormal_of_kummerUnram`, `tameBranchNormal_of_branch` and the matching
  `nvLocalInertia_of_*`: the same conclusions from `KummerUnram`, or from `KummerUnramBranch`.
* `tameBranchNormal_of_local : TBNLocal → TameBranchNormal` (`Transport.lean`): localization at
  `m`. `S_A` is the localization of `S` at `R ∖ m`, with heights and ramification indices kept.
* `tbnLocal_of_pieces : KummerBase → KummerUnram → EtaleBranch → BranchDescent → TBNLocal`
  (`Assembly.lean`). `exists_kummer_field`: for `N > 0` invertible in `L` and `a, b ≠ 0`, there
  is a finite separable `Ω/L` with no prime `q > N` dividing `[Ω : L]`, and `t, u ∈ Ω` with
  `t^N = a`, `u^N = b`, `L(t, u) = Ω`. Purity (`HDec.TPurity3.purityGlobalDim2'`) makes `S'`
  étale over `A''`.
* `kummerBase : KummerBase` (`KummerBase.lean`): for `A` regular local of dimension 2 with
  maximal ideal `(f, g)` inside a field `Ω`, and `t^a = f`, `u^b = g` (`a, b > 0`), `A[t, u]` is
  regular local of dimension 2 and `(t, u)` is maximal.
* `kummerUnram_of_branch : KummerUnramBranch → KummerUnram` (`KummerUnram.lean`) and
  `kummerUnramBranch : KummerUnramBranch` (`KummerBranchFinal.lean`). `KummerUnram`: `S'` is
  finite over `A''` and unramified over `A''` at every height-one prime. `KummerUnramBranch` is
  the case of a height-one prime of `S'` whose contraction to `A` contains `f`, without the
  hypothesis off `fg = 0`. Off `fg = 0` the proof is base change of `L/K`
  (`unram_of_baseChange`, with residue separability from `tame_at`); at `(t)` it is Abhyankar's
  lemma for DVRs at `A_(f)` (`branch_e`), then base change from `A₁_(t₁)` to `A''_P`
  (`branch_final`); at `(u)` the roles of `f, t` and `g, u` are exchanged (`span_prime_of_pair`).
* `etaleBranch : EtaleBranch` (`EtaleBranch.lean`): for `B` regular local of dimension 2 with
  maximal ideal `(t, u)`, `t ≠ 0`, and `S'` a finite étale `B`-algebra that is a domain
  containing `B`, at each maximal ideal `𝔓'` of `S'` all primes `Q' ⊊ 𝔓'` containing `t`
  coincide, and `(S'/Q')_{𝔓'}` is integrally closed (in the encoding of reading 1 below).
* `branchDescent : BranchDescent` (`Descent.lean`): for `A` integrally closed, `L/K` and `Ω/L`
  finite separable, and `A'' ⊆ Ω` integral over `A` with `S'` noetherian, if every maximal ideal
  of `S'` carries a unique normal branch over a prime `𝔮` of `A`, so does every maximal ideal `𝔓`
  of `S` with `[Ω : L] ∉ 𝔓`. Uniqueness is going down; normality uses `Tr_{Ω/L}` as a Reynolds
  operator.

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Defs.lean` | (`SGRDirectNVLocal`) | `BranchConcl` and the named steps `TBNLocal`, `KummerBase`, `KummerUnram`, `EtaleBranch`, `BranchDescent` |
| `Transport.lean` | `Defs` | `tameBranchNormal_of_local` |
| `Assembly.lean` | `Defs` | `exists_kummer_field`, `isIntegrallyClosed_tower`, `tbnLocal_of_pieces` |
| `KummerBase.lean` | `Defs` | `kummerBase` |
| `EtaleBranch.lean` | `Defs` | `principal_local_structure` (a noetherian local ring with maximal ideal `(π)`, `π` not nilpotent, is a domain whose nonzero elements are `π^n · unit`), `etaleBranch` |
| `Descent.lean` | `Defs` | `transfer_rel`, `branchDescent` |
| `KummerUnramBasic.lean` | `Assembly`, `KummerBase`, `EtaleBranch` | `height_under_eq_one`, `dvr_atPrime`, `unramifiedAt_of_local` |
| `KummerUnramTame.lean` | `KummerUnramBasic` | `tame_at` (ramification indices divide `N` and are units, residue extensions separable), `unram_of_baseChange` |
| `KummerUnram.lean` | `KummerUnramTame` | `span_prime_of_pair`, `KummerUnramBranch`, `kummerUnram_of_branch` |
| `KummerBranch.lean` | `KummerUnram` | `kummerBase'`, `branch_e` (index 1 over `(t₁)` for `A₁ = A[t₁, g]`) |
| `KummerBranchFinal.lean` | `KummerBranch` | `finrank_le_of_adjoin`, `branch_final`, `kummerUnramBranch` |
| `../Abhyankar.lean` (umbrella) | `Assembly`, `Transport`, `KummerBase`, `EtaleBranch`, `Descent`, `KummerUnram`, `KummerBranchFinal` | `tameBranchNormal`, `nvLocalInertia` and the conditional variants |

## Assumptions and inputs

`tameBranchNormal` and `nvLocalInertia` take no hypothesis and introduce no leaf. The named Props
of `Defs.lean` and `KummerUnramBranch` are intermediate steps, not bundle fields; each follows from
theorems of this directory (`TBNLocal` from `tbnLocal_of_pieces`, which the umbrella applies to
`kummerBase`, `kummerUnram_of_branch kummerUnramBranch`, `etaleBranch` and `branchDescent`). The
inputs beyond Mathlib are theorems proved elsewhere in the tree: `HDec.HSyn.t2_proved` (Abhyankar's
lemma for DVRs, `ZInQKernel/OneProof/H/LPrefix.lean`), `HDec.TPurity3.purityGlobalDim2'` and
`HDec.TPurity3.normalFreeDim2` (purity and freeness in dimension 2),
`HDec.TsKummer.unramBaseChange`, `HDec.TsKummer.fu_of_unram` and
`HDec.TsKummer.intCl_isLocalization` (all five in `ZInQKernel/OneProof/H/TailG.lean`), and
`SGRDirect.NVLocal.ramificationIdx_map_localization`.

Readings:

1. "Normal branch" is encoded as in `BranchConcl` (`Defs.lean`): every element of a fraction
   field of `S/Q` integral over `S/Q` is `a/s` with `s ∉ 𝔓`, that is, `(S/Q)_𝔓` is integrally
   closed. "Unique branch" is: all primes of `S` over `(f)` inside `𝔓` coincide.
2. The literature locators in the docstrings (SGA 1 XIII 5.2-5.3, SGA 1 X 3.6,
   Grothendieck-Murre, LNM 208, §2.3) are marked UNVERIFIED in the source. None is used as a
   hypothesis.
3. Tameness enters as `[L : K] < p` with `p ∈ m`. The hypothesis that `L/K` is unramified off
   `fg = 0` is kept as stated. The third test case of `docs/research/nv-local.md` §2.3, computed
   by hand there and not in Lean, has two branches of `X = b` through one closed point when it
   fails.

Research notes: `docs/research/abhyankar.md` (proof plan, step table, axiom output),
`docs/research/nv-local.md` (`TameBranchNormal` and the reduction of `NVLocalInertia` to it) and
`docs/research/sgr-fold.md` (the bypass that introduced `nvLocalInertia`).
