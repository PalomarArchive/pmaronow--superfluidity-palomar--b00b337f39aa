#!/usr/bin/env python3
"""Check the repository's static Palomar constraints without network access.

Policy: https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md
A successful run does not establish proof correctness, Comparator acceptance,
editorial suitability, repository visibility, or permission to publish.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib
from urllib.parse import urlsplit


EXCLUDED = {".git", ".lake"}
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
MODULE_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
SHA = re.compile(r"[0-9a-f]{40}\Z")
MANUSCRIPT = {
    "superfluid_stiffness_ncri.tex": "823c9fda0e75f308980f63c5efa0605358888047348c5097d1694a498b16eff3",
    "superfluid_stiffness_ncri.bib": "0cc38ee5625c31970d05c8c8cd68b48b5b03a3120f61252b92039be0e3e5318e",
}
ARTIFACT = re.compile(r"(?:\.(?:olean|ilean)(?:\..*)?|\.(?:a|bc|dll|dylib|o|obj|so|trace|exe|ir))\Z", re.I)
HAZARD = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|skipKernelTC|sorryAx|Lean\.ofReduceBool)\b")
IMPORT = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([^\n]+)", re.M)
LICENSE_NAME = re.compile(r"(?:LICENSE|LICENCE|COPYING|UNLICENSE|OFL)(?:\.(?:md|markdown|txt))?\Z", re.I)


# Match the official source-requirements scanner's Lean identifier boundary.
# https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/check-lean-sources.py
ID_LETTER = (r"\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
             r"\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
             r"\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f")
ID_FIRST = rf"A-Za-z_{ID_LETTER}"
ID_REST = rf"{ID_FIRST}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
CONTINUATION = re.compile(rf"[{ID_REST}]|\.[{ID_FIRST}«]")
COMMENT_MARKER = re.compile(r"/-|-/")


def has_module_header(source: str) -> bool:
    index = 0
    while index < len(source):
        if source[index] in " \r\n":
            index += 1
        elif source.startswith("--", index):
            end = source.find("\n", index + 2)
            index = len(source) if end < 0 else end + 1
        elif source.startswith("/-", index) and not source.startswith(("/--", "/-!"), index):
            index += 3
            depth = 1
            while depth:
                marker = COMMENT_MARKER.search(source, index)
                if marker is None:
                    return False
                depth += 1 if marker.group() == "/-" else -1
                index = marker.end()
        else:
            return source.startswith("module", index) and CONTINUATION.match(source, index + 6) is None
    return False


def scrub(source: str) -> str:
    """Blank nested comments and strings, preserving offsets and newlines."""
    out = list(source)
    i = 0
    while i < len(source):
        start = i
        if source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        elif source.startswith("/-", i):
            depth = 1
            i += 2
            while i < len(source) and depth:
                if source.startswith("/-", i):
                    depth += 1
                    i += 2
                elif source.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
        elif source[i] == '"':
            i += 1
            while i < len(source):
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        else:
            i += 1
            continue
        for j in range(start, min(i, len(source))):
            if source[j] not in "\r\n":
                out[j] = " "
    return "".join(out)


class Check:
    def __init__(self, root: Path):
        self.root = root
        self.errors: list[str] = []
        self.warnings: list[str] = []
        self.sources: dict[Path, str] = {}
        self.packages: dict[str, dict] = {}
        self.trusted: set[str] = set()
        self.core: Path | None = None

    def fail(self, message: str) -> None:
        self.errors.append(message)

    def read(self, path: Path) -> str:
        if path not in self.sources:
            self.sources[path] = path.read_text(encoding="utf-8")
        return self.sources[path]

    def regular(self, path: Path, maximum: int | None = None) -> bool:
        if path.is_symlink() or not path.is_file():
            self.fail(f"{path.relative_to(self.root)} must be a regular, non-symlink file")
            return False
        if maximum and path.stat().st_size > maximum:
            self.fail(f"{path.relative_to(self.root)} exceeds {maximum} bytes")
            return False
        return True

    def files(self):
        for directory, dirs, files in os.walk(self.root, followlinks=False):
            dirs[:] = sorted(d for d in dirs if d not in EXCLUDED)
            for name in sorted(files + [d for d in dirs if Path(directory, d).is_symlink()]):
                yield Path(directory, name)

    def repository(self) -> int:
        total = count = 0
        for path in self.files():
            rel = path.relative_to(self.root)
            if path.is_symlink():
                if path.suffix == ".lean":
                    self.fail(f"{rel}: Lean symlinks are forbidden")
                continue
            data = path.read_bytes()
            total += len(data)
            if ARTIFACT.search(path.name):
                self.fail(f"{rel}: compiled build artifact outside .lake")
            if data.startswith(b"version https://git-lfs.github.com/spec/v1"):
                self.fail(f"{rel}: Git LFS pointer")
            if b"\0" in data[:4096]:
                self.fail(f"{rel}: binary material outside .lake")
            if path.suffix != ".lean":
                continue
            count += 1
            lines = data.count(b"\n") + bool(data and not data.endswith(b"\n"))
            if lines > 10_000:
                self.fail(f"{rel}: {lines} physical lines exceeds 10,000")
            try:
                text = self.read(path)
            except UnicodeDecodeError:
                self.fail(f"{rel}: Lean source is not UTF-8")
                continue
            if path.name != "lakefile.lean" and not has_module_header(text):
                self.fail(f"{rel}: missing initial module header")
        if total > 500 * 1024 * 1024:
            self.fail(f"checkout is {total} bytes, exceeding 500 MiB")
        result = subprocess.run(["git", "ls-files", "--stage", "-z"], cwd=self.root, capture_output=True)
        if result.returncode:
            self.fail("cannot inspect Git index for submodules")
        elif any(item.startswith(b"160000 ") for item in result.stdout.split(b"\0")):
            self.fail("Git submodules are forbidden")
        return count

    def dependencies(self) -> None:
        lakefiles = [p for p in (self.root / "lakefile.toml", self.root / "lakefile.lean") if p.exists() or p.is_symlink()]
        if len(lakefiles) != 1:
            self.fail("exactly one root lakefile.toml or lakefile.lean is required")
        for path in lakefiles:
            if self.regular(path, 1024 * 1024) and path.suffix == ".toml":
                tomllib.loads(self.read(path))
        toolchain = self.root / "lean-toolchain"
        if self.regular(toolchain):
            tc = self.read(toolchain).strip()
            if not re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?", tc):
                self.fail("lean-toolchain must name a Lean release")
        else:
            tc = ""
        manifest = self.root / "lake-manifest.json"
        if not self.regular(manifest):
            return
        manifest_data = json.loads(self.read(manifest))
        for package in manifest_data.get("packages", []):
            name = package.get("name", "<unnamed>")
            self.packages[name] = package
            url = urlsplit(package.get("url", ""))
            if package.get("type") != "git" or not SHA.fullmatch(package.get("rev", "")):
                self.fail(f"dependency {name}: must be Git pinned to a lowercase 40-character SHA")
            if url.scheme != "https" or url.netloc != "github.com" or url.query or url.fragment or not re.fullmatch(r"/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/?", url.path):
                self.fail(f"dependency {name}: requires credential-free canonical GitHub HTTPS URL")
        canonical = {
            "leanprover-community/mathlib4", "leanprover/cslib",
            "taucetiproject/tauceti", "formalfrontier/tauceti",
        }
        for name, package in self.packages.items():
            actual = package.get("url", "").removeprefix("https://github.com/").removesuffix("/").removesuffix(".git").lower()
            if actual not in canonical:
                continue
            directory = self.root / ".lake/packages" / name
            own = directory / "lake-manifest.json"
            if not own.is_file():
                self.fail(f"{name}: dependency sources unavailable; run lake exe cache get first")
                continue
            self.trusted.add(name)
            for dep in json.loads(own.read_text()).get("packages", []):
                pinned = self.packages.get(dep.get("name"))
                if not pinned or (pinned.get("rev"), pinned.get("url", "").removesuffix(".git")) != (dep.get("rev"), dep.get("url", "").removesuffix(".git")):
                    self.fail(f"{name}: root manifest differs from canonical dependency {dep.get('name')}")
                else:
                    self.trusted.add(dep["name"])
            pinned_tc = directory / "lean-toolchain"
            if actual == "leanprover-community/mathlib4" and (not pinned_tc.is_file() or pinned_tc.read_text().strip() != tc):
                self.fail("project and resolved Mathlib lean-toolchain differ")
        try:
            lake = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=self.root, capture_output=True, text=True)
        except FileNotFoundError:
            self.fail("lake is not on PATH; activate the pinned toolchain before validation")
            return
        if lake.returncode == 0:
            self.core = Path(lake.stdout.strip()) / "src/lean"
        else:
            self.fail("cannot locate pinned Lean core sources through lake env lean --print-prefix")

    def resolve(self, module: str) -> tuple[Path | None, str]:
        relative = Path(*module.split(".")).with_suffix(".lean")
        local = self.root / relative
        if local.exists():
            return local, "project"
        for name in self.packages:
            directory = self.root / ".lake/packages" / name
            for prefix in (directory, directory / "src"):
                candidate = prefix / relative
                if candidate.is_file():
                    return candidate, name
        if self.core and (self.core / relative).is_file():
            return self.core / relative, "core"
        return None, "missing"

    def closure(self, entry: str, *, challenge: bool) -> int:
        stack = [(entry, None)]
        seen = set()
        while stack:
            module, parent = stack.pop()
            if module in seen:
                continue
            seen.add(module)
            path, origin = self.resolve(module)
            if not path:
                self.fail(f"{parent or entry}: unresolved import {module}")
                continue
            if path.is_symlink():
                self.fail(f"{module}: source must not be a symlink")
                continue
            if origin != "project":
                if challenge and origin not in self.trusted | {"core"}:
                    self.fail(f"Challenge imports noncanonical dependency {module} ({origin})")
                continue
            if challenge and module != entry:
                self.fail(f"Challenge imports project-specific source {module}")
            source = scrub(self.read(path))
            if not challenge:
                for match in HAZARD.finditer(source):
                    line = source.count("\n", 0, match.start()) + 1
                    self.fail(f"{path.relative_to(self.root)}:{line}: forbidden proof-closure token {match.group()}")
            for match in IMPORT.finditer(source):
                for imported in match.group(1).split():
                    if MODULE_NAME.fullmatch(imported):
                        stack.append((imported, module))
                    else:
                        self.fail(f"{module}: cannot statically parse import {imported!r}")
        return len(seen)

    def comparator(self, relative: str) -> tuple[int, int]:
        path = self.root / relative
        if not self.regular(path, 1024 * 1024):
            return 0, 0
        config = json.loads(self.read(path))
        required = {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
        if not isinstance(config, dict) or not required <= config.keys() or config.keys() - required - {"definition_names", "enable_nanoda"}:
            self.fail("comparator configuration has missing or unsupported keys")
            return 0, 0
        for key in ("theorem_names", "permitted_axioms"):
            values = config[key]
            if not isinstance(values, list) or any(not isinstance(v, str) or not v for v in values):
                self.fail(f"comparator {key}: expected an array of nonempty strings")
                return 0, 0
        if not config["theorem_names"]:
            self.fail("comparator theorem_names must be nonempty")
        if config.get("definition_names", []) != []:
            self.fail("this artifact must not exempt any definition values")
        if not set(config["permitted_axioms"]) <= ALLOWED_AXIOMS:
            self.fail("comparator permits nonstandard axioms")
        if "enable_nanoda" in config and not isinstance(config["enable_nanoda"], bool):
            self.fail("comparator enable_nanoda must be boolean when present")
        modules = [config["challenge_module"], config["solution_module"]]
        if any(not isinstance(m, str) or not MODULE_NAME.fullmatch(m) for m in modules) or modules[0] == modules[1]:
            self.fail("Challenge and Solution must be distinct valid dotted module names")
            return 0, 0
        challenge, origin = self.resolve(modules[0])
        solution, solution_origin = self.resolve(modules[1])
        if origin != "project" or solution_origin != "project":
            self.fail("Challenge and Solution must be committed project sources")
        if challenge and self.regular(challenge):
            data = challenge.read_bytes()
            lines = data.count(b"\n") + bool(data and not data.endswith(b"\n"))
            if len(data) > 100 * 1024 or lines > 1000:
                self.fail(f"Challenge exceeds 100 KiB / 1000 lines ({len(data)} bytes, {lines} lines)")
            elif len(data) > 32 * 1024 or lines > 300:
                self.warnings.append(f"Challenge exceeds preferred 32 KiB / 300 lines ({len(data)} bytes, {lines} lines)")
        challenge_count = self.closure(modules[0], challenge=True)
        solution_count = self.closure(modules[1], challenge=False)
        return challenge_count, solution_count

    def license_and_manuscript(self) -> None:
        licenses = [p for p in self.root.iterdir() if LICENSE_NAME.fullmatch(p.name)]
        if len(licenses) != 1:
            self.fail("exactly one conventional root license file is required")
        elif self.regular(licenses[0], 1024 * 1024):
            text = self.read(licenses[0])
            if not text.strip() or not re.search(r"Apache License\s+Version 2\.0", text):
                self.fail("root license must contain this project's Apache-2.0 license text")
        metadata = self.root / "formalization.yaml"
        if self.regular(metadata):
            match = re.search(r"^project:\s*\n((?:[ \t]+[^\n]*\n|\s*\n)*)", self.read(metadata), re.M)
            project = match.group(1) if match else ""
            if not re.search(r"^\s+license:\s*['\"]?Apache-2\.0['\"]?\s*$", project, re.M):
                self.fail("formalization.yaml project.license must match Apache-2.0")
        sums = self.root / "manuscript/SHA256SUMS"
        expected = "".join(f"{digest}  {name}\n" for name, digest in MANUSCRIPT.items())
        if self.regular(sums) and self.read(sums) != expected:
            self.fail("manuscript/SHA256SUMS differs from uploaded source provenance")
        for name, expected_digest in MANUSCRIPT.items():
            path = self.root / "manuscript" / name
            if self.regular(path) and hashlib.sha256(path.read_bytes()).hexdigest() != expected_digest:
                self.fail(f"manuscript/{name}: checksum differs from uploaded manuscript")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--comparator", default="comparator.json")
    args = parser.parse_args()
    check = Check(args.root.resolve())
    sources = challenge = solution = 0
    try:
        sources = check.repository()
        check.dependencies()
        challenge, solution = check.comparator(args.comparator)
        check.license_and_manuscript()
    except (OSError, UnicodeError, ValueError, KeyError, TypeError) as error:
        check.fail(f"cannot finish static validation: {error}")
    for warning in check.warnings:
        print(f"WARNING: {warning}")
    for error in check.errors:
        print(f"ERROR: {error}")
    print(f"Checked {sources} repository Lean files; import graph: {challenge} Challenge / {solution} Solution modules.")
    if check.errors:
        print(f"Static validation failed: {len(check.errors)} error(s).")
        return 1
    print("Static validation passed. Build, axiom audit and Comparator verification are separate requirements.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
