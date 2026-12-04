#!/usr/bin/env python3
"""Deterministic generator for the vendored AFLT files of the `ProperPushforward` vendor directory.

Reads ONLY the named upstream files listed below from a checkout of anthropics/fermats-last-theorem at the pinned
commit, and writes the vendored copies, the import shims, SOURCE_MANIFEST.json, README.md, LICENSE,
NOTICE.upstream and ATTRIBUTION.upstream.md under VENDOR_DIR. The relocation rule is the one of
ZInQKernel/Contrib/CuspFormIntegralBasis/Vendor/AnthropicFLT (banner; upstream-module imports prefixed with the
local prefix; one blank line and the four upstream lakefile options as set_option lines after the import block).

Checks: the upstream checkout is at the pin; every upstream import of a vendored file is vendored here or shimmed;
LICENSE matches the license file already shipped by the repository's AFLT vendors (sha256); every vendored file
round-trips to the upstream bytes (strip the banner and the option lines, undo the import prefix, revert the listed
port patches: byte-identical).

Usage: gen_pushforward_vendor.py <aflt checkout> <repo root> [--check]
  --check: write nothing; verify that the files under VENDOR_DIR equal the generated output.
"""
import hashlib
import json
import sys

PIN = "6e837e75355538c7f80bab5b956861e86c4eacc2"
REPOSITORY = "anthropics/fermats-last-theorem"
VENDOR_DIR = "ZInQKernel/Contrib/ProperPushforward/Vendor/AnthropicFLT"
LOCAL_PREFIX = "ZInQKernel.Contrib.ProperPushforward.Vendor.AnthropicFLT"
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
    "Theorems.Thm_AlgebraicGeometry_bijective_app_of_forall_isAffineOpen",
    "Theorems.Thm_AlgebraicGeometry_bijective_app_of_bijective_appTop_morphismRestrict",
    "Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_forall_isMaximal",
    "Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing",
    "Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected",
]

# The 17 vendored upstream modules: 12 with no copy in the repository, and 5 whose only copies in the repository
# are the renamed ones under `ZInQ.Contrib.CloudW03NeronSurj.FLT` (CloudR2NOS/Source).
VENDORED = [
    ("Definitions.Def_AdicCompletionLocalRing", "renamed copy only"),
    ("P2M.Sol.S_AdicCompletion_isNoetherianRing_of_isNoetherianRing", "renamed copy only"),
    ("P2M.Sol.S_AlgebraicGeometry_bijective_appTop_of_forall_isMaximal", "no copy"),
    ("P2M.Sol.S_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isAdicComplete", "no copy"),
    ("P2M.Sol.S_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing", "no copy"),
    ("P2M.Sol.S_AlgebraicGeometry_bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected",
     "no copy"),
    ("P2M.Sol.S_AlgebraicGeometry_bijective_app_of_bijective_appTop_morphismRestrict", "no copy"),
    ("P2M.Sol.S_AlgebraicGeometry_bijective_app_of_forall_isAffineOpen", "no copy"),
    ("P2M.Sol.S_MvPowerSeries_isNoetherianRing_of_finite", "renamed copy only"),
    ("Theorems.Thm_AdicCompletion_isNoetherianRing_of_isNoetherianRing", "renamed copy only"),
    ("Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_forall_isMaximal", "no copy"),
    ("Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isAdicComplete", "no copy"),
    ("Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isNoetherianRing_of_isLocalRing",
     "no copy"),
    ("Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected",
     "no copy"),
    ("Theorems.Thm_AlgebraicGeometry_bijective_app_of_bijective_appTop_morphismRestrict", "no copy"),
    ("Theorems.Thm_AlgebraicGeometry_bijective_app_of_forall_isAffineOpen", "no copy"),
    ("Theorems.Thm_MvPowerSeries_isNoetherianRing_of_finite", "renamed copy only"),
]

# Upstream modules already vendored in the repository under their upstream names: import shims only.
SHIMS = {
    "P2M.Util": "ZInQKernel.Contrib.CloudW02Connectedness.Vendor.AnthropicFLT.P2M.Util",
    "Theorems.Thm_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat":
        "ZInQKernel.Contrib.CloudW02Connectedness.Vendor.AnthropicFLT.Theorems."
        "Thm_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat",
}

# Port patches: module -> list of (old, new, note); applied to the upstream text before relocation. Each `new`
# carries a `-- [port]` comment.
_COEFF_NOTE = ("Mathlib 56a00585 (Lean v4.35): `MvPolynomial.coeff x (P j)` no longer elaborates (unknown constant); "
               "written as `(P j).coeff x`, as the repository's renamed copy of this file does")
PORT_PATCHES = {
    "P2M.Sol.S_AdicCompletion_isNoetherianRing_of_isNoetherianRing": [
        ("    fun x => ∑ j ∈ Finset.range (Finsupp.degree x + 1), MvPolynomial.coeff x (P j)\n",
         "    fun x => ∑ j ∈ Finset.range (Finsupp.degree x + 1), (P j).coeff x -- [port]\n",
         _COEFF_NOTE),
        ("    change (∑ j ∈ Finset.range (Finsupp.degree x + 1), MvPolynomial.coeff x (P j)) = _\n",
         "    change (∑ j ∈ Finset.range (Finsupp.degree x + 1), (P j).coeff x) = _ -- [port]\n",
         _COEFF_NOTE),
    ],
}

METADATA = [("LICENSE", "LICENSE"), ("NOTICE", "NOTICE.upstream"), ("ATTRIBUTION.md", "ATTRIBUTION.upstream.md")]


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


def relocate(module, text):
    """Returns (local text, rewritten import count, upstream imports)."""
    lines = text.split("\n")
    i = 0
    while i < len(lines) and lines[i].startswith("import "):
        i += 1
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
    head = open(aflt + "/.git/HEAD").read().strip()
    if head != PIN:
        die(f"upstream checkout HEAD is {head}, expected {PIN}")
    vendored = [m for m, _ in VENDORED]
    outputs = {}
    files = []
    used_shims = set()
    for module, kind in VENDORED:
        path = upstream_path(module)
        raw = open(aflt + "/" + path, "rb").read()
        text = raw.decode("utf-8")
        patched = text
        notes = []
        for old, new, note in PORT_PATCHES.get(module, []):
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
        for old, new, _ in PORT_PATCHES.get(module, []):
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
            "lines after the import block. Nothing else changes. Generated by gen_pushforward_vendor.py."),
        "reused_published": shims,
        "upstream_metadata": metadata,
        "upstream_lakefile": {"path": "lakefile.lean", "sha256": sha256(lakefile), "options": option_rows},
        "files": files,
        "note": (
            "Import-directed closure of the roots above at the revision: 20 upstream modules, of which 17 are "
            "vendored here (12 with no copy in this repository; 5 whose only copies in this repository are the "
            "renamed ones under ZInQ.Contrib.CloudW03NeronSurj.FLT, which files keeping their upstream names cannot "
            "import) and 3 were already vendored under their upstream names: P2M.Util and "
            "Theorems.Thm_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat, imported by "
            "the files here and reused through the import shims in reused_published, and the latter's solution "
            "module, reached only through the existing copy. Files with modified_bodies=true carry `-- [port]` "
            "comments at each change."),
    }
    outputs[VENDOR_DIR + "/SOURCE_MANIFEST.json"] = (json.dumps(manifest, indent=1, ensure_ascii=False) + "\n").encode()
    readme = [
        "# Vendored AFLT files: pushforward of the structure sheaf along proper morphisms",
        "",
        f"Upstream: {REPOSITORY} at commit `{PIN}` (Apache-2.0; `LICENSE`, `NOTICE.upstream`,",
        "`ATTRIBUTION.upstream.md`). Relocation rule and per-file data: `SOURCE_MANIFEST.json`.",
        "",
        "## Vendored files (17)",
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
        "elaborator option, not soundness-affecting. The precedent is the repository's CuspFormIntegralBasis vendor "
        "(`ZInQKernel/Contrib/CuspFormIntegralBasis/Vendor/AnthropicFLT/`, relocation rule in its "
        "`SOURCE_MANIFEST.json`), whose files carry the same four lines. The W02 vendor "
        "(`ZInQKernel/Contrib/CloudW02Connectedness/Vendor/AnthropicFLT/`) does not carry these four lines; its files "
        "keep per-file option lines of their own (for example `set_option autoImplicit false` in the theorem file "
        "shimmed here). The exemption from the repository's no-options rule covers only these vendored lines.",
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
