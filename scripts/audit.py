"""Reconcile the source indexes and check every imported project constant."""

from collections import Counter
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile


ROOT = "OnlineTransportation"
CONTROLS = {ROOT + ".MatchingChecks", ROOT + ".CompanionChecks"}
INDEXES = {"statements": 112, "supplement": 19, "auxiliary": 494}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read_indexes():
    names = {}
    arities = {}
    inspected = []
    for index, count in INDEXES.items():
        before = len(names)
        module = None
        for line in Path(f"scripts/{index}.txt").read_text().splitlines():
            if line.startswith("# OnlineTransportation."):
                module = line[2:]
            elif line:
                name, sep, k = line.partition(":")
                require(module and sep and k.isdecimal(), f"Bad index entry {line}")
                require(name not in names, f"Duplicate entry {name}")
                names[name] = module
                arities[name] = int(k)
                if index != "auxiliary":
                    inspected.append(line)
        require(len(names) - before == count, f"Unexpected size of {index} index")
    return names, arities, inspected


def check_headers(text, arities):
    """Count binders before the top-level colon in the pinned printer's #check output."""
    headers = re.split(r"\n(?=OnlineTransportation\.)", text.strip())
    for (name, k), header in zip(arities.items(), headers, strict=True):
        head = re.match(re.escape(name) + r"(?:\.\{[^}]+\})?\s+", header)
        require(head, f"Unexpected type header for {name}")
        depth = count = 0
        for i in range(head.end(), len(header)):
            char = header[i]
            if char == ":" and depth == 0:
                break
            if char in "({[⦃":
                if depth == 0:
                    start = i + 1
                depth += 1
            elif char in ")}]⦄":
                depth -= 1
                if depth == 0:
                    group = header[start:i]
                    count += len(group.split(":")[0].split()) if ":" in group else 1
        else:
            raise SystemExit(f"Missing conclusion for {name}")
        require(k == count, f"{name} has {count} binders, expected {k}")


def sources(names):
    """Check the declaration syntax used here. The kernel inventory is independent."""
    found = {}
    private = set()
    imports = {}
    for path in [Path(ROOT + ".lean"), *sorted(Path(ROOT).rglob("*.lean"))]:
        module = ".".join(path.with_suffix("").parts)
        imports[module] = set()
        scopes = []
        for line in path.read_text().splitlines():
            if line.startswith("public import OnlineTransportation."):
                imports[module].add(line.split()[2])
            if line.startswith("namespace "):
                scopes.append(line.split()[1])
            if line.startswith("end "):
                require(scopes.pop() == line.split()[1], f"Namespace mismatch in {module}")
            match = re.match(r"^(?:@\[.*?\] )?(private )?"
                             r"(theorem|lemma|def|structure|inductive|abbrev|instance) (\S+)", line)
            if not match:
                continue
            hidden, kind, short = match.groups()
            if kind == "instance" and short == ":":
                # Lean supplies the names of the anonymous metric instances.
                cls = line.split()[2]
                candidates = [n for n, mod in names.items() if mod == module
                              and n.split(".")[-1].startswith("inst" + cls)]
                require(len(candidates) == 1, f"Check instance in {module}: {line}")
                name = candidates[0]
            else:
                name = ".".join([*scopes, short])
            if hidden:
                private.add((module, f"_private.{module}.0.{name}"))
            else:
                require(name not in found, f"Repeated declaration {name}")
                found[name] = module
    require(found == names, f"Source/index mismatch {found.items() ^ names.items()}")
    seen = set()
    pending = {ROOT}
    while pending:
        mod = pending.pop()
        seen.add(mod)
        pending.update(imports[mod] - seen)
    require(seen == set(imports) - CONTROLS, "Unexpected public import closure")
    return set(imports), private


# An ordinary (non-module) client sees private data as well as public exports.
# Use module membership, since even a generated name can lie outside the namespace.
DRIVER = """
import OnlineTransportation
import OnlineTransportation.MatchingChecks
import OnlineTransportation.CompanionChecks
import Lean.Util.CollectAxioms
import Batteries.Tactic.Lint.Misc

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let check := fun (n : Name) => do
    unless (env.find? n).isSome do throwError "Missing constant {n}"
    let axioms ← collectAxioms n
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    return axioms
  for mod in env.header.moduleNames, data in env.header.moduleData, i in [:env.header.moduleData.size] do
    if mod.getRoot != `OnlineTransportation then continue
    IO.println s!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let n := info.name
      if info.isAxiom then throwError "Local axiom {n}"
      let axioms ← check n
      -- Generated equation lemmas can occur in several modules under the same name.
      -- Also check the dependencies of any body shadowed in the merged environment.
      if (env.getModuleIdxFor? n).map (·.toNat) != some i then
        for dep in info.getUsedConstantsAsSet do
          discard <| check dep
      IO.println s!"CONST {mod} {n} {axioms}"

elab "#inspectArgs " n:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  liftTermElabM do
    let unused ← Batteries.Tactic.Lint.unusedArguments.test name
    logInfo m!"ARGS {name} {unused}"
"""


def audit():
    names, arities, inspected = read_indexes()
    modules, private = sources(names)
    args = [line.split(":")[0] for line in inspected]
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder, "Audit.lean")
        path.write_text(DRIVER + "".join(f"#inspectArgs {n}\n" for n in args)
                        + "".join(f"#check {n}\n" for n in names)
                        + "".join(f"#print axioms {n}\n" for n in names))
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                                stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="")
        result.check_returncode()

    inventory, types = result.stdout.split("\nOnlineTransportation.", 1)
    types, reports = types.split("\n'", 1)
    check_headers("OnlineTransportation." + types, arities)
    counts = {m: int(n) for m, n in re.findall(r"^MODULE (\S+) (\d+)$", inventory, re.M)}
    entries = re.findall(r"^CONST (\S+) (\S+) #\[.*\]$", inventory, re.M)
    require(set(counts) == modules, "Incomplete module inventory")
    require(Counter(m for m, n in entries) == Counter(counts), "Incomplete constant inventory")
    authored = private | {(mod, name) for name, mod in names.items()}
    require(authored <= set(entries), f"Missing kernel entries {authored - set(entries)}")
    require(re.findall(r"^ARGS (\S+) none$", inventory, re.M) == args, "Unused argument check failed")

    for name, entry in zip(names, re.split(r"\n(?=')", "'" + reports), strict=True):
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                             r"does not depend on any axioms)", entry.strip())
        require(match and match[1] == name, f"Unexpected report for {name}")
        if match[2]:
            for item in match[2].split(","):
                require(item.strip() in {"propext", "Quot.sound", "Classical.choice"},
                        f"{name} uses {item}")
    print(f"Checked {len(names)} public and {len(private)} private declarations, "
          f"{len(entries)} kernel entries across {len(modules)} modules, "
          f"{len(args)} unused argument checks", flush=True)
    # Inspect all selected statements together in the full closure, including both tests.
    if linter := os.environ.get("STATEMENT_LINTER"):
        command = [sys.executable, "-IB", linter, "run", "--project", str(Path.cwd()),
                   "--module", ROOT + ".CompanionChecks", "--strict"]
        if report := os.environ.get("STATEMENT_REPORT"):
            command.extend(["--out", report])
        for item in inspected:
            command.extend(["--decl", item])
        sys.exit(subprocess.run(command).returncode)


if __name__ == "__main__":
    audit()
