"""Extract the self-contained verified-program item from its immutable pilot sources."""
import re
from pilot_snapshot import git_file


def declaration(source, name):
    """The thesis modules use unindented declarations with indented bodies."""
    match = re.search(rf"^(?:private )?(?:def|inductive|theorem|instance) {re.escape(name)}(?=\s|:)", source, re.M)
    if match is None:
        raise ValueError(f"missing declaration {name}")
    tail = source[match.start():]
    stop = re.search(r"\n(?=(?:/[-*]|--|(?:private |public )?(?:def|theorem|inductive|instance) |end |example |namespace ))", tail)
    return (tail[:stop.start()] if stop is not None else tail).rstrip()


def program_bundle(inv):
    revision = inv["formal_revision"]
    paths = ["Thesis/Algorithms/RuleAsc", "Thesis/Partitions", "Thesis/Algorithms/RuleAscCount"]
    sources = {path + ".lean": git_file(revision, "lean/" + path + ".lean") for path in paths}
    machine, _, counts = sources.values()
    names = ["run_partition_bound", "visits_iff", "visits_sorted", "charged_writes"]
    claims = {name: declaration(counts if name in (names[0], names[3]) else machine, name)
              for name in names}
    # The new task supplies only definitions. The model must find the induction and invariant proof.
    definitions = ["PC", "Event", "Step", "events", "visits", "writes"]
    header, proof = declaration(machine, "block_writes").split(" := ", 1)
    prompt = "import Std\n\nnamespace Thesis.RuleAsc\n\n" + "\n\n".join(
        declaration(machine, name) for name in definitions) + "\n\n" + header + " :="
    return dict(module_sources=sources, toolchain=git_file(revision, "lean/lean-toolchain").strip(),
                lake_manifest=git_file(revision, "lean/lake-manifest.json"),
                specification_and_proofs=claims, headline_declarations=names[:3],
                machine_task=dict(id="ruleasc.block_writes", declaration="Thesis.RuleAsc.block_writes",
                                  prompt_context=prompt, completion=proof))
