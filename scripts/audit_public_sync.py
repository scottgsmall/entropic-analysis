#!/usr/bin/env python3
"""Report source/public differences that must be classified before promotion."""
from pathlib import Path
import argparse
import hashlib

IGNORED_DIRS = {".git", ".lake", "__pycache__", ".venv"}
IGNORED_SUFFIXES = {".bin", ".pyc", ".log"}


def inventory(root: Path) -> tuple[dict[str, str], list[str]]:
    files: dict[str, str] = {}
    symlinks: list[str] = []
    for path in root.rglob("*"):
        relative = path.relative_to(root)
        if any(part in IGNORED_DIRS for part in relative.parts):
            continue
        name = relative.as_posix()
        if path.is_symlink():
            symlinks.append(name)
        elif path.is_file() and path.suffix not in IGNORED_SUFFIXES:
            files[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    return files, symlinks


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--public-root", type=Path, required=True)
    args = parser.parse_args()
    source, source_links = inventory(args.source_root.resolve())
    public, public_links = inventory(args.public_root.resolve())
    assert not source_links, f"source symlinks require review: {source_links}"
    assert not public_links, f"public symlinks require review: {public_links}"

    common = source.keys() & public.keys()
    groups = {
        "PUBLIC_ONLY": sorted(public.keys() - source.keys()),
        "SOURCE_ONLY": sorted(source.keys() - public.keys()),
        "DIFFERENT_COMMON": sorted(name for name in common if source[name] != public[name]),
        "IDENTICAL_COMMON": sorted(name for name in common if source[name] == public[name]),
    }
    print(f"Source files: {len(source)}; public files: {len(public)}")
    for label, names in groups.items():
        print(f"\n{label} ({len(names)})")
        for name in names:
            print(name)
    print("\nClassify every PUBLIC_ONLY and DIFFERENT_COMMON entry as backport, "
          "intentional curation, or synchronized before the next export.")


if __name__ == "__main__":
    main()
