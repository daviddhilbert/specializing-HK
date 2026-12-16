# Adapted from daviddhilbert/special-transformations (MIT), via the ACVF-QE, Fubini-theorems,
# diamond-integral and Fourier-ACVF blueprints; see blueprint/README.md.
"""Render a clickable dependency graph, labelled and coloured as in nodes.json."""

import json
import re
import sys
from pathlib import Path
from textwrap import fill

from plasTeX.PackageResource import PackagePreCleanupCB

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import render  # noqa: E402


def registry():
    """Map each LaTeX label of the blueprint to its paper number, title and status."""
    nodes = json.loads((ROOT / "nodes.json").read_text(encoding="utf-8"))
    sections = {s["number"]: s for s in json.loads((ROOT / "sections.json").read_text(encoding="utf-8"))}
    entries = {}
    for n in nodes:
        section = sections[n["section"]]
        number = render.display_number(n, section)
        if section["paper"]:  # "Claim in the proof of Theorem 4.2" -> "... Theorem II.4.2"
            number = re.sub(r"\b([A-Z][a-z]+) (\d+\.\d+)\b", rf"\1 {section['paper']}.\2", number)
        entries[render.node_label(n)] = (number, n["title"], n["lean_status"])
    return entries


def render_graph(document):
    graph = document.userdata["dep_graph"]["graphs"][document]
    dot = graph.to_dot(document.userdata["dep_graph"]["shapes"]).tred()
    dot.graph_attr.update(bgcolor="white", pad="0.2")
    dot.node_attr.update(fontname="sans-serif", fontsize="10")
    entries = registry()
    missing = []
    for node in graph.nodes:
        if node.id not in entries:
            missing.append(node.id)
            continue
        number, title, status = entries[node.id]
        label = fill(title if number.startswith("Input") else f"{number}. {title}", width=30)
        dot.get_node(node.id).attr.update(
            label=label, URL=str(node.url), style="filled", fillcolor=render.STATUS_COLORS[status],
            tooltip=status,
        )
    if missing:
        raise ValueError("graph nodes not in nodes.json: " + " ".join(missing))

    output = "dependency-graph.svg"
    dot.write("dependency-graph.dot")
    dot.draw(output, prog="dot")
    return [output, "dependency-graph.dot"]


def ProcessOptions(options, document):
    data = document.userdata["dep_graph"]
    data.setdefault("shapes", {"definition": "box"}).update(
        notation="box", convention="box", blueprintentry="ellipse"
    )
    document.addPackageResource(PackagePreCleanupCB(data=render_graph))
