#!/usr/bin/env python3
"""Deterministic generator for the vendored AFLT files of the `TorsionDensity` vendor directory.

Reads ONLY the named upstream files listed below from a checkout of anthropics/fermats-last-theorem at the pinned
commit, and writes the vendored copies, the import shims, SOURCE_MANIFEST.json, README.md, LICENSE,
NOTICE.upstream and ATTRIBUTION.upstream.md under VENDOR_DIR. The relocation rule is the one of
ZInQKernel/Contrib/ProperPushforward/Vendor/AnthropicFLT and ZInQKernel/Contrib/CuspFormIntegralBasis/Vendor/AnthropicFLT
(banner; upstream-module imports prefixed with the local prefix; one blank line and the four upstream lakefile options
as set_option lines after the import block).

Checks: the upstream checkout is at the pin; every upstream import of a vendored file is vendored here or shimmed;
LICENSE matches the license file already shipped by the repository's AFLT vendors (sha256); every vendored file
round-trips to the upstream bytes (strip the banner and the option lines, undo the import prefix, revert the listed
port patches: byte-identical).

Usage: gen_torsion_density_vendor.py <aflt checkout> <repo root> [--check | --imports | --list]
  --check:   write nothing; verify that the files under VENDOR_DIR equal the generated output.
  --imports: write nothing; list the upstream imports of the vendored files that are neither vendored nor shimmed.
  --list:    write nothing; print the repository paths of all generated files.
"""
import hashlib
import json
import sys

PIN = "6e837e75355538c7f80bab5b956861e86c4eacc2"
REPOSITORY = "anthropics/fermats-last-theorem"
VENDOR_DIR = "ZInQKernel/Contrib/TorsionDensity/Vendor/AnthropicFLT"
LOCAL_PREFIX = "ZInQKernel.Contrib.TorsionDensity.Vendor.AnthropicFLT"
DATE = "2026-12-04"
LICENSE_SHA256 = "746bc52848eabf8765635fe532e0680756a10b18e7b3fb26e7433ab4edf34034"
UPSTREAM_PREFIXES = ("Definitions", "P2M", "Theorems")
OPTIONS = [
    "set_option maxHeartbeats 4000000",
    "set_option synthInstance.maxHeartbeats 400000",
    "set_option backward.isDefEq.respectTransparency.types false",
    "set_option autoImplicit false",
]
# The upstream lakefile line (lakefile.lean at PIN) each option line copies, verbatim; checked by the generator.
OPTION_SOURCES = {
    "set_option maxHeartbeats 4000000": "    ⟨`maxHeartbeats, (4000000 : Nat)⟩,",
    "set_option synthInstance.maxHeartbeats 400000": "    ⟨`synthInstance.maxHeartbeats, (400000 : Nat)⟩,",
    "set_option backward.isDefEq.respectTransparency.types false":
        "    ⟨`backward.isDefEq.respectTransparency.types, false⟩",
    "set_option autoImplicit false": "    ⟨`autoImplicit, false⟩,",
}
OPTION_NOTES = {
    "set_option maxHeartbeats 4000000": "elaboration time limit",
    "set_option synthInstance.maxHeartbeats 400000": "instance-search time limit",
    "set_option backward.isDefEq.respectTransparency.types false":
        "an upstream elaborator option, not soundness-affecting (a meta-level unification setting; the kernel "
        "re-checks every declaration); not a debug or skip option",
    "set_option autoImplicit false": "no auto-bound implicit arguments",
}

ROOTS = [
    "Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_forall_mem_of_isClosed_of_forall_torsion_mem",
]

_R = "renamed copy only"
_N = "no copy"
# The 38 vendored upstream modules: 12 with no copy in the repository, and 26 whose only copies in the repository are
# the renamed ones under `ZInQ.Contrib.CloudW03NeronSurj.FLT` (CloudR2NOS/Source).
VENDORED = [
    ("Definitions.Def_AlgebraicGeometry_NeronSpecialFibreRestriction", _R),
    ("Definitions.Def_AlgebraicGeometry_RiemannForm", _N),
    ("Definitions.Def_EllipticCurve_TateModule", _N),
    ("Definitions.Def_GaloisRep_Adic", _N),
    ("Definitions.Def_GaloisRep_Residual", _N),
    ("Definitions.Def_GaloisRep_ResidualEquiv", _N),
    ("Definitions.Def_GoodReductionJacobian_RelativeGroupLawAlgPointsV2", _N),
    ("Definitions.Def_GoodReductionJacobian_RelativeGroupLawBaseChange", _R),
    ("P2M.Sol.S_Algebra_TensorProduct_isReduced_of_perfectField_of_isReduced", _R),
    ("P2M.Sol.S_AlgebraicGeometry_GeometricallyReduced_of_isReduced_of_perfectField", _R),
    ("P2M.Sol.S_AlgebraicGeometry_Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_and_le_ker", _R),
    ("P2M.Sol.S_AlgebraicGeometry_Smooth_exists_smoothOfRelativeDimension_of_preconnectedSpace", _R),
    ("P2M.Sol.S_AlgebraicGeometry_isIntegral_of_smooth_of_preconnectedSpace", _R),
    ("P2M.Sol.S_AlgebraicGeometry_topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected", _N),
    ("P2M.Sol.S_GoodReductionJacobian_AbelianSchemePropertyBundle_baseChange_of_field", _R),
    ("P2M.Sol.S_GoodReductionJacobian_AbelianSchemePropertyBundle_forall_mem_of_isClosed_of_forall_torsion_mem", _N),
    ("P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_mem_irreducibleComponents_of_apply_closedPoint_mem", _R),
    ("P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem",
     _R),
    ("P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_"
     "connectedComponent_of_perfectField", _R),
    ("P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_geometricallyConnected_range_eq_"
     "connectedComponent", _R),
    ("P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_irreducibleSpace_range_eq_"
     "connectedComponent_finiteIndex", _R),
    ("P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq", _N),
    ("P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_smooth_of_geometricallyReduced_of_locallyOfFiniteType", _R),
    ("Theorems.Thm_Algebra_TensorProduct_isReduced_of_perfectField_of_isReduced", _R),
    ("Theorems.Thm_AlgebraicGeometry_GeometricallyReduced_of_isReduced_of_perfectField", _R),
    ("Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_and_le_ker", _R),
    ("Theorems.Thm_AlgebraicGeometry_Smooth_exists_smoothOfRelativeDimension_of_preconnectedSpace", _R),
    ("Theorems.Thm_AlgebraicGeometry_isIntegral_of_smooth_of_preconnectedSpace", _R),
    ("Theorems.Thm_AlgebraicGeometry_topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected", _N),
    ("Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_baseChange_of_field", _R),
    ("Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_forall_mem_of_isClosed_of_forall_torsion_mem", _N),
    ("Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_eq_of_mem_irreducibleComponents_of_apply_closedPoint_mem", _R),
    ("Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_"
     "mul_mem", _R),
    ("Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_"
     "connectedComponent_of_perfectField", _R),
    ("Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_geometricallyConnected_range_eq_"
     "connectedComponent", _R),
    ("Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_irreducibleSpace_range_eq_"
     "connectedComponent_finiteIndex", _R),
    ("Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq",
     _N),
    ("Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_smooth_of_geometricallyReduced_of_locallyOfFiniteType", _R),
]

# Upstream modules already vendored in the repository under their upstream names: import shims only.
# Filled from `--imports` and the environment's module list (each target is the copy that declares the module's
# constants, not a shim).
_W16 = "ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT."
SHIMS = {
    "Definitions.Def_AlgebraicGeometry_NeronModelEndomorphismExtension":
        _W16 + "Definitions.Def_AlgebraicGeometry_NeronModelEndomorphismExtension",
    "Definitions.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier":
        _W16 + "Definitions.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier",
    "Definitions.Def_AlgebraicGeometry_RelativeGroupLaw": _W16 + "Definitions.Def_AlgebraicGeometry_RelativeGroupLaw",
    "Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree":
        _W16 + "Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree",
    "Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj":
        _W16 + "Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj",
    "Definitions.Def_AlgebraicGeometry_RelativePicardFunctor":
        _W16 + "Definitions.Def_AlgebraicGeometry_RelativePicardFunctor",
    "Definitions.Def_EllipticCurve_FrobeniusTrace":
        "ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Definitions.Def_EllipticCurve_FrobeniusTrace",
    "Definitions.Def_FLTPrelim_Modularity":
        "ZInQKernel.Contrib.CuspFormIntegralBasis.Vendor.AnthropicFLT.Definitions.Def_FLTPrelim_Modularity",
    "Definitions.Def_GoodReductionJacobian_RelativeGroupLawFibre":
        _W16 + "Definitions.Def_GoodReductionJacobian_RelativeGroupLawFibre",
    "Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel":
        _W16 + "Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel",
    "Definitions.Def_JacJ1Iface": _W16 + "Definitions.Def_JacJ1Iface",
    "P2M.Util": "ZInQKernel.Contrib.CloudW02Connectedness.Vendor.AnthropicFLT.P2M.Util",
    "Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected":
        _W16 + "Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected",
    "Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_of_irreducibleSpace_of_isAlgClosed":
        _W16 + "Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_of_irreducibleSpace_of_isAlgClosed",
    "Theorems.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_le_topologicalKrullDim":
        _W16 + "Theorems.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_le_topologicalKrullDim",
    "Theorems.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le":
        _W16 + "Theorems.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le",
    "Theorems.Thm_AlgebraicGeometry_Smooth_isRegularLocalRing_stalk":
        _W16 + "Theorems.Thm_AlgebraicGeometry_Smooth_isRegularLocalRing_stalk",
    "Theorems.Thm_AlgebraicGeometry_geometricallyIntegral_of_isAlgClosed":
        _W16 + "Theorems.Thm_AlgebraicGeometry_geometricallyIntegral_of_isAlgClosed",
    "Theorems.Thm_AlgebraicGeometry_isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk":
        _W16 + "Theorems.Thm_AlgebraicGeometry_isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_"
               "stalk",
    "Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral":
        _W16 + "Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral",
    "Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero":
        _W16 + "Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero",
    "Theorems.Thm_GoodReductionJacobian_abelianSchemePropertyBundle_fibreStr":
        "ZInQKernel.Contrib.OneProof.CharPolyPort.Vendor.AnthropicFLT.Theorems."
        "Thm_GoodReductionJacobian_abelianSchemePropertyBundle_fibreStr",
    "Theorems.Thm_IsIrreducible_topologicalKrullDim_add_one_le_of_isClosed_of_ne":
        _W16 + "Theorems.Thm_IsIrreducible_topologicalKrullDim_add_one_le_of_isClosed_of_ne",
    "Theorems.Thm_IsRegularLocalRing_isDomain": _W16 + "Theorems.Thm_IsRegularLocalRing_isDomain",
}

# Port patches: module -> list of (old, new, note); applied to the upstream text before relocation. Each `new`
# carries a `-- [port]` comment.
_RENAME_NOTE = ("the repository's copy of this upstream theorem (the import shim's target, a CloudB3W16Torsion vendor file) "
                "declares it with the suffix `FLT`; the reference is renamed accordingly")
_CONVERT_NOTE = ("on the target Mathlib, `convert` already closes the goal, so the following "
                 "`exact Subsingleton.elim _ _` (an error, 'no goals') is removed")
PORT_PATCHES = {
    "P2M.Sol.S_AlgebraicGeometry_isIntegral_of_smooth_of_preconnectedSpace": [
        ("      haveI := AlgebraicGeometry.Smooth.isRegularLocalRing_stalk (f := f) x\n",
         "      haveI := AlgebraicGeometry.Smooth.isRegularLocalRing_stalkFLT (f := f) x -- [port] renamed copy\n",
         _RENAME_NOTE),
    ],
    "P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_geometricallyConnected_range_eq_"
    "connectedComponent": [
        ("  AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected (f₀ L)\n",
         "  AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnectedFLT (f₀ L) -- [port] renamed copy\n",
         _RENAME_NOTE),
    ],
    "Definitions.Def_EllipticCurve_TateModule": [
        ("    convert ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral\n    exact Subsingleton.elim _ _\n",
         "    convert ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral\n"
         "    -- [port] `exact Subsingleton.elim _ _` removed: `convert` closes the goal on the target Mathlib\n",
         _CONVERT_NOTE),
    ],
}

METADATA = [("LICENSE", "LICENSE"), ("NOTICE", "NOTICE.upstream"), ("ATTRIBUTION.md", "ATTRIBUTION.upstream.md")]

# Port patches of a second kind: entries of upstream `attribute [...]` lines that name constants absent from the target
# closure of the file (checked per file by importing exactly its import list: such a constant does not exist there, so
# the entry has no effect and only fails to elaborate). Each affected line loses exactly the listed entries and gains a
# `-- [port]` comment; the generator checks that every listed name occurs exactly once as an entry.
_ABSENT_MODULES_CLOSURE = [
    "SheafOfModules.symmetricCategory",
    "SheafOfModules.monoidalCategory",
    "AlgebraicGeometry.Scheme.Modules.symmetricCategory",
    "AlgebraicGeometry.Scheme.Modules.monoidalCategory",
    "AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap",
    "AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap",
    "PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHom"
    "CarrierCarrierPb",
    "instAlgebraSubtypeMemValuationSubring_definitions",
    "IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubring"
    "AdicCompletionIntegers_definitions",
    "IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubring"
    "AdicCompletionIntegers_definitions",
    "IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubring"
    "AdicCompletionIntegers_definitions",
    "IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZero"
    "MultiplicativeInt_definitions",
    "IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_definitions",
    "AlgebraicGeometry.Scheme.Modules.tensorPow_zero",
    "AlgebraicGeometry.Scheme.Modules.tensorPow_succ",
    "AlgebraicGeometry.Scheme.Modules.pullbackSection_def",
    "AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero",
]
DROP_ATTRIBUTE_NAMES = {
    "P2M.Sol.S_GoodReductionJacobian_RelativeGroupLaw_natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq":
        _ABSENT_MODULES_CLOSURE,
    "Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq":
        _ABSENT_MODULES_CLOSURE,
    "P2M.Sol.S_GoodReductionJacobian_AbelianSchemePropertyBundle_forall_mem_of_isClosed_of_forall_torsion_mem":
        _ABSENT_MODULES_CLOSURE,
    "Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_forall_mem_of_isClosed_of_forall_torsion_mem":
        _ABSENT_MODULES_CLOSURE,
}
_DROP_COMMENT = " -- [port] entries naming constants absent from the target closure removed"


def attribute_drop_patches(module, text):
    """The (old, new, note) port patches that remove the DROP_ATTRIBUTE_NAMES entries of `module`."""
    drop = DROP_ATTRIBUTE_NAMES.get(module, [])
    if not drop:
        return []
    found = {n: 0 for n in drop}
    patches = []
    for line in text.split("\n"):
        if not line.startswith("attribute ["):
            continue
        tokens = line.split(" ")
        keep = [t for t in tokens if t not in found]
        if keep == tokens:
            continue
        removed = [t for t in tokens if t in found]
        for t in removed:
            found[t] += 1
        patches.append((line + "\n", " ".join(keep) + _DROP_COMMENT + "\n",
                        "attribute entries removed (constants absent from the target closure of this file): " +
                        ", ".join(removed)))
    for n, c in found.items():
        if c != 1:
            die(f"{module}: attribute entry {n} found {c} times")
    return patches


def die(msg):
    sys.stderr.write("error: " + msg + "\n")
    sys.exit(1)


def sha256(b):
    return hashlib.sha256(b).hexdigest()


def blob_sha(b):
    return hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest()


def upstream_path(module):
    return module.replace(".", "/") + ".lean"


def banner(module):
    return (
        "/-\n"
        f"Vendored from {REPOSITORY}, commit {PIN}, Apache-2.0.\n"
        f"Upstream module: {module}\n"
        f"Modified for the Z-in-Q kernel ({DATE}): import paths of upstream modules are relocated under\n"
        f"`{LOCAL_PREFIX}` and the upstream lakefile options are set as\n"
        "`set_option` lines after the imports; any other change is marked `-- [port]`.\n"
        "Original copyright/attribution notices: Vendor/AnthropicFLT/NOTICE.upstream and\n"
        "Vendor/AnthropicFLT/ATTRIBUTION.upstream.md; license: Vendor/AnthropicFLT/LICENSE.\n"
        "-/\n"
    )


def shim_text(module, target):
    return (
        "/-\n"
        f"Import shim (Z-in-Q kernel, {DATE}). Upstream module `{module}` of {REPOSITORY},\n"
        f"commit {PIN}, is already vendored in this repository as\n"
        f"`{target}`.\n"
        "This module only re-exports that copy, so that the relocated imports of the files vendored here resolve to it;\n"
        "it declares nothing.\n"
        "-/\n"
        f"import {target}\n"
    )


def is_upstream(mod):
    return mod.split(".")[0] in UPSTREAM_PREFIXES


def import_block(text):
    lines = text.split("\n")
    i = 0
    while i < len(lines) and lines[i].startswith("import "):
        i += 1
    return lines, i


def relocate(module, text):
    """Returns (local text, rewritten import count, upstream imports)."""
    lines, i = import_block(text)
    if i == 0:
        die(f"{module}: no import block")
    imports = []
    out = []
    rewritten = 0
    for line in lines[:i]:
        mod = line[len("import "):].strip()
        if is_upstream(mod):
            imports.append(mod)
            out.append("import " + LOCAL_PREFIX + "." + mod)
            rewritten += 1
        else:
            out.append(line)
    local = banner(module) + "\n".join(out + [""] + OPTIONS + lines[i:])
    return local, rewritten, imports


def unrelocate(local):
    """Inverse of `relocate` for a file without port patches."""
    b = local.index("-/\n") + 3
    lines = local[b:].split("\n")
    i = 0
    while i < len(lines) and lines[i].startswith("import "):
        i += 1
    imports = []
    for line in lines[:i]:
        if line.startswith("import " + LOCAL_PREFIX + "."):
            imports.append("import " + line[len("import " + LOCAL_PREFIX + "."):])
        else:
            imports.append(line)
    if lines[i:i + 1 + len(OPTIONS)] != [""] + OPTIONS:
        die("option block not found")
    return "\n".join(imports + lines[i + 1 + len(OPTIONS):])


def main():
    if len(sys.argv) < 3:
        die(__doc__)
    aflt, repo = sys.argv[1], sys.argv[2]
    check = "--check" in sys.argv[3:]
    list_imports = "--imports" in sys.argv[3:]
    head = open(aflt + "/.git/HEAD").read().strip()
    if head != PIN:
        die(f"upstream checkout HEAD is {head}, expected {PIN}")
    vendored = [m for m, _ in VENDORED]
    if len(set(vendored)) != len(vendored):
        die("duplicate vendored module")
    if list_imports:
        missing = {}
        for module in vendored:
            text = open(aflt + "/" + upstream_path(module), "rb").read().decode("utf-8")
            lines, i = import_block(text)
            for line in lines[:i]:
                mod = line[len("import "):].strip()
                if is_upstream(mod) and mod not in vendored and mod not in SHIMS:
                    missing.setdefault(mod, []).append(module)
        for mod in sorted(missing):
            print(f"needs-shim {mod} (imported by {len(missing[mod])} vendored files)")
        print(f"{len(missing)} upstream imports neither vendored nor shimmed")
        return
    outputs = {}
    files = []
    used_shims = set()
    for module, kind in VENDORED:
        path = upstream_path(module)
        raw = open(aflt + "/" + path, "rb").read()
        text = raw.decode("utf-8")
        patched = text
        notes = []
        patches = PORT_PATCHES.get(module, []) + attribute_drop_patches(module, text)
        for old, new, note in patches:
            if patched.count(old) != 1:
                die(f"{module}: port patch anchor not unique: {old!r}")
            patched = patched.replace(old, new)
            notes.append(note)
        local, rewritten, imports = relocate(module, patched)
        for imp in imports:
            if imp not in vendored and imp not in SHIMS:
                die(f"{module}: upstream import {imp} is neither vendored nor shimmed")
            if imp in SHIMS:
                used_shims.add(imp)
        # round trip: undo the relocation, then the port patches (new -> old): the upstream bytes exactly
        back = unrelocate(local)
        for old, new, _ in patches:
            if back.count(new) != 1:
                die(f"{module}: port patch not found once in the relocated file")
            back = back.replace(new, old)
        if back.encode("utf-8") != raw:
            die(f"{module}: round trip does not reproduce the upstream bytes")
        lb = local.encode("utf-8")
        outputs[VENDOR_DIR + "/" + path] = lb
        files.append({
            "upstream_module": module,
            "local_module": LOCAL_PREFIX + "." + module,
            "upstream_path": path,
            "upstream_blob_sha": blob_sha(raw),
            "upstream_bytes": len(raw),
            "upstream_lines": text.count("\n"),
            "upstream_sha256": sha256(raw),
            "url": f"https://github.com/{REPOSITORY}/blob/{PIN}/{path}",
            "local_sha256": sha256(lb),
            "imports_rewritten": rewritten,
            "modified_bodies": bool(notes),
            "port_patches": notes,
            "repository_copies": kind,
        })
    if used_shims != set(SHIMS):
        die(f"shims not imported by any vendored file: {sorted(set(SHIMS) - used_shims)}")
    shims = []
    for module, target in SHIMS.items():
        st = shim_text(module, target).encode("utf-8")
        outputs[VENDOR_DIR + "/" + upstream_path(module)] = st
        shims.append({"upstream_module": module, "local_module": LOCAL_PREFIX + "." + module,
                      "target_module": target, "local_sha256": sha256(st)})
    metadata = []
    for up, loc in METADATA:
        raw = open(aflt + "/" + up, "rb").read()
        if up == "LICENSE" and sha256(raw) != LICENSE_SHA256:
            die("upstream LICENSE differs from the license file shipped by the repository's AFLT vendors")
        outputs[VENDOR_DIR + "/" + loc] = raw
        metadata.append({"upstream_path": up, "local_path": loc, "sha256": sha256(raw)})
    # every option line copies an upstream lakefile option verbatim; no debug or skip option
    lakefile = open(aflt + "/lakefile.lean", "rb").read()
    lake_lines = lakefile.decode("utf-8").split("\n")
    option_rows = []
    for opt in OPTIONS:
        src = OPTION_SOURCES[opt]
        if lake_lines.count(src) != 1:
            die(f"option {opt!r}: upstream lakefile line {src!r} not found exactly once")
        name = opt.split()[1]
        if name.startswith("debug.") or "skip" in name.lower():
            die(f"option {opt!r} is a debug or skip option")
        option_rows.append({"set_option": opt, "upstream_lakefile_line": lake_lines.index(src) + 1,
                            "upstream_lakefile_text": src.strip(), "note": OPTION_NOTES[opt]})
    n_none = sum(1 for _, k in VENDORED if k == _N)
    n_ren = sum(1 for _, k in VENDORED if k == _R)
    manifest = {
        "repository": REPOSITORY,
        "revision": PIN,
        "source_lean_toolchain": "leanprover/lean4:v4.33.1",
        "source_mathlib_revision": "db584cd6d46c92f209a44c0f1c829460d327499d",
        "target_lean_toolchain": "leanprover/lean4:v4.35.0",
        "target_mathlib_revision": "56a005855ea17e0b0958f73ec801ae140b0a1679",
        "local_prefix": LOCAL_PREFIX,
        "roots": ROOTS,
        "relocation_rule": (
            "Each file is the upstream file at the revision, with its port patches (listed per file) applied first, "
            "then: (1) the banner comment prepended; (2) every import of an upstream module (first component "
            "Definitions, P2M or Theorems) prefixed with local_prefix, other imports unchanged; (3) one blank line "
            "and the four leanOptions of the upstream lakefile (maxHeartbeats 4000000, synthInstance.maxHeartbeats "
            "400000, backward.isDefEq.respectTransparency.types false, autoImplicit false) inserted as set_option "
            "lines after the import block. Nothing else changes. Generated by gen_torsion_density_vendor.py."),
        "reused_published": shims,
        "upstream_metadata": metadata,
        "upstream_lakefile": {"path": "lakefile.lean", "sha256": sha256(lakefile), "options": option_rows},
        "files": files,
        "note": (
            f"Import-directed closure of the root above at the revision: {len(files)} upstream modules are vendored "
            f"here ({n_none} with no copy in this repository; {n_ren} whose only copies in this repository are the "
            "renamed ones under ZInQ.Contrib.CloudW03NeronSurj.FLT, which files keeping their upstream names cannot "
            f"import); the {len(shims)} upstream modules in reused_published are already vendored under their "
            "upstream names and are reused through import shims. Files with modified_bodies=true carry `-- [port]` "
            "comments at each change."),
    }
    outputs[VENDOR_DIR + "/SOURCE_MANIFEST.json"] = (json.dumps(manifest, indent=1, ensure_ascii=False) + "\n").encode()
    readme = [
        "# Vendored AFLT files: density of ℓ-power torsion on abelian varieties over an algebraically closed field",
        "",
        f"Upstream: {REPOSITORY} at commit `{PIN}` (Apache-2.0; `LICENSE`, `NOTICE.upstream`,",
        "`ATTRIBUTION.upstream.md`). Relocation rule and per-file data: `SOURCE_MANIFEST.json`.",
        "",
        f"## Vendored files ({len(files)})",
        "",
        "| upstream path | lines | git blob | sha256 | copies elsewhere in the repository |",
        "| --- | --- | --- | --- | --- |",
    ]
    for f in files:
        readme.append(f"| `{f['upstream_path']}` | {f['upstream_lines']} | `{f['upstream_blob_sha']}` | "
                      f"`{f['upstream_sha256']}` | {f['repository_copies']} |")
    readme += ["", f"## Import shims ({len(shims)})", "", "| upstream module | re-exports |", "| --- | --- |"]
    for s in shims:
        readme.append(f"| `{s['upstream_module']}` | `{s['target_module']}` |")
    readme += [
        "",
        "## Options",
        "",
        "Each vendored file sets, after its imports, exactly the four options of the upstream lakefile "
        f"(`lakefile.lean` at `{PIN}`, sha256 `{sha256(lakefile)}`), copied verbatim. None of them is a `debug.*` or "
        "skip option, and none affects the kernel: `backward.isDefEq.respectTransparency.types false` is an upstream "
        "elaborator option, not soundness-affecting. The precedent is the repository's CuspFormIntegralBasis and "
        "ProperPushforward vendors (`ZInQKernel/Contrib/CuspFormIntegralBasis/Vendor/AnthropicFLT/`, "
        "`ZInQKernel/Contrib/ProperPushforward/Vendor/AnthropicFLT/`, relocation rule in their "
        "`SOURCE_MANIFEST.json`), whose files carry the same four lines. The exemption from the repository's "
        "no-options rule covers only these vendored lines.",
        "",
        "| option line | upstream `lakefile.lean` line | upstream text | note |",
        "| --- | --- | --- | --- |",
    ]
    for r in option_rows:
        readme.append(f"| `{r['set_option']}` | {r['upstream_lakefile_line']} | `` {r['upstream_lakefile_text']} `` | "
                      f"{r['note']} |")
    readme.append("")
    outputs[VENDOR_DIR + "/README.md"] = "\n".join(readme).encode()
    bad = 0
    if "--list" in sys.argv[3:]:
        for rel in sorted(outputs):
            print(rel)
        return
    for rel in sorted(outputs):
        p = repo + "/" + rel
        if check:
            try:
                cur = open(p, "rb").read()
            except FileNotFoundError:
                cur = None
            if cur != outputs[rel]:
                sys.stderr.write(f"differs: {rel}\n")
                bad += 1
        else:
            import os
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, "wb").write(outputs[rel])
    print(f"{'checked' if check else 'wrote'} {len(outputs)} files ({len(files)} vendored, {len(shims)} shims, "
          f"{len(metadata)} metadata, manifest, README); upstream lines {sum(f['upstream_lines'] for f in files)}")
    if bad:
        die(f"{bad} files differ")


if __name__ == "__main__":
    main()
