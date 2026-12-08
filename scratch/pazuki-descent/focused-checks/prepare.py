#!/usr/bin/env python3
"""Assemble the focused-check packet from bound DZQ source bytes."""

import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent


def unpack(stream, packet, sources, *, strip_prefix):
    wanted = {
        **{name: (packet / "dzq/project" / name, digest)
           for name, digest in sources["project"].items()},
        **{name: (packet / "notices" / name, digest)
           for name, digest in sources["notices"].items()},
    }
    seen = set()
    with tarfile.open(fileobj=stream, mode="r|*") as archive:
        for member in archive:
            name = member.name.partition("/")[2] if strip_prefix else member.name
            if name not in wanted:
                continue
            if name in seen or not member.isfile():
                raise ValueError(f"Invalid source member: {name}")
            target, digest = wanted[name]
            entry = archive.extractfile(member)
            if entry is None:
                raise ValueError(f"Source member has no bytes: {name}")
            with entry:
                data = entry.read()
            if sha256(data).hexdigest() != digest:
                raise ValueError(f"Source hash mismatch: {name}")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            seen.add(name)
    if missing := wanted.keys() - seen:
        raise ValueError(f"Missing {len(missing)} pinned source files, starting with {min(missing)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="Fresh packet directory")
    parser.add_argument("--source-archive", type=Path, help="GitHub tarball at the pinned revision")
    args = parser.parse_args()
    dest = args.destination.resolve()
    if dest.exists():
        parser.error("Select a fresh packet directory")
    sources = json.loads((HERE / "SOURCES.json").read_bytes())
    for name in sources["project"].keys() | sources["notices"].keys():
        path = PurePosixPath(name)
        if path.is_absolute() or ".." in path.parts or path.as_posix() != name:
            raise ValueError(f"Invalid source path: {name}")
    revision = sources["source_revision"]
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("The source revision must be a full Git object ID")

    dest.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=dest.parent, prefix=".pazuki-packet-") as temp:
        packet = Path(temp) / "packet"
        packet.mkdir()
        for name in ("algebra", "dzq", "preflight"):
            shutil.copytree(HERE / name, packet / name)
        for name in ("README.md", "SOURCES.json", "run.sh"):
            shutil.copy2(HERE / name, packet / name)
        if args.source_archive:
            with args.source_archive.open("rb") as stream:
                unpack(stream, packet, sources, strip_prefix=True)
        else:
            paths = sorted({name.split("/")[0] for name in
                            sources["project"].keys() | sources["notices"].keys()})
            command = ["git", "-C", str(HERE), "archive", revision, "--", *paths]
            with subprocess.Popen(command, stdout=subprocess.PIPE) as process:
                assert process.stdout is not None
                unpack(process.stdout, packet, sources, strip_prefix=False)
                if process.wait():
                    raise RuntimeError("Git could not archive the pinned source")
        scalar = sources["scalar_source"]["path"]
        algebra_scalar = packet / "algebra/project" / scalar
        algebra_scalar.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(packet / "dzq/project" / scalar, algebra_scalar)
        matrix = packet / "algebra/project/MatrixIdempotentRigidity.lean"
        if sha256(matrix.read_bytes()).hexdigest() != sources["original_matrix_sha256"]:
            raise ValueError("The archived matrix source hash changed")
        paths = sorted(p for p in packet.rglob("*") if p.is_file())
        (packet / "MANIFEST.sha256").write_text("".join(
            f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(packet).as_posix()}\n"
            for p in paths
        ))
        if dest.exists():
            raise FileExistsError(dest)
        packet.rename(dest)
    print(f"Assembled {dest}")


if __name__ == "__main__":
    main()
