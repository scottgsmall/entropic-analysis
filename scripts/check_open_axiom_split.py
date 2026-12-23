#!/usr/bin/env python3
"""Enforce the default-root / opt-in-open-problems Lean boundary."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
OPEN_MODULE = "HolarchicAnalysis.OpenProblems"
EXPECTED_OPEN_AXIOMS = {
    "piNatSet_superpolynomial",
    "factorial_partial_sum_linear_ones",
}


def local_imports(module: str) -> list[str]:
    path = ROOT / (module.replace(".", "/") + ".lean")
    text = path.read_text(encoding="utf-8")
    return [
        name for name in re.findall(r"^import\s+([A-Za-z0-9_.]+)", text, re.M)
        if name == "HolarchicAnalysis" or name.startswith("HolarchicAnalysis.")
    ]


def root_closure() -> set[str]:
    seen: set[str] = set()
    pending = ["HolarchicAnalysis"]
    while pending:
        module = pending.pop()
        if module not in seen:
            seen.add(module)
            pending.extend(local_imports(module))
    return seen


def axiom_declarations(path: Path) -> list[str]:
    pattern = r"^(?:open Classical in )?(?:unsafe )?axiom\s+([A-Za-z0-9_.]+)"
    return re.findall(pattern, path.read_text(encoding="utf-8"), re.M)


def main() -> None:
    closure = root_closure()
    assert OPEN_MODULE not in closure, f"default root imports {OPEN_MODULE}"
    root_axioms = {
        (module, axiom)
        for module in closure
        for axiom in axiom_declarations(ROOT / (module.replace(".", "/") + ".lean"))
    }
    assert not root_axioms, f"axioms in default root: {sorted(root_axioms)}"

    all_axioms = {
        axiom
        for path in (ROOT / "HolarchicAnalysis").rglob("*.lean")
        for axiom in axiom_declarations(path)
    }
    assert all_axioms == EXPECTED_OPEN_AXIOMS, (
        f"unexpected axiom inventory: {sorted(all_axioms)}; "
        "move new open assumptions into the reviewed opt-in module"
    )
    print(f"PASS: {len(closure)} default-root modules contain no axiom declarations")
    print(f"PASS: only opt-in open axioms are {sorted(EXPECTED_OPEN_AXIOMS)}")


if __name__ == "__main__":
    main()
