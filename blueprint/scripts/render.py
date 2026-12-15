#!/usr/bin/env python3
"""Validate the blueprint registries (Sections 2–6 of paper I, Sections 3–6 of paper II, and Sections 3–5 of paper III) and render the TeX, Markdown, and DOT views.

A section of the registry belongs to one of the papers (field "paper", e.g. "I", "II" or "III") and has
its number in that paper ("paper_section"); its "number" is an internal identifier.
"""

from collections import Counter
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
STATUS_COLORS = {
    "formalized": "#8fd19e",
    "provided": "#ccebd8",
    "adapter": "#fce3a9",
    "cited": "#e7dcf7",
    "planned": "#d8e8fc",
    "later": "#e7e7e7",
}
KINDS = {
    "definition", "notation", "convention", "lemma", "proposition",
    "theorem", "corollary", "fact", "remark", "example",
}
NUMBERED = re.compile(r"([A-Za-z]+) (\d+)\.(\d+)$")
REFERENCE = re.compile(r"\\(?:eqref|ref)\{([^}]+)\}")
NODE_FIELDS = {
    "id", "label", "section", "number", "kind", "title", "statement", "proof",
    "uses", "proof_uses", "lean_status", "scope_note", "declarations", "lean_target",
    "cited",
}
TEX_ESCAPES = {
    "\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "$": r"\$", "#": r"\#",
    "_": r"\_", "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}",
    "^": r"\textasciicircum{}",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def node_label(node):
    return node["label"] or node["id"]


def validate(nodes, sections):
    require(isinstance(nodes, list) and isinstance(sections, list), "Expected two JSON arrays")
    section_ids = set()
    labels = set()
    for section in sections:
        require(isinstance(section, dict), "Expected section objects")
        number = section.get("number")
        require(type(number) is int and number > 0 and number not in section_ids,
                f"Invalid or duplicate section number {number!r}")
        section_ids.add(number)
        require(isinstance(section.get("paper"), str) and type(section.get("paper_section")) is int,
                f"Section {number} needs paper and paper_section")
        for field in ("title", "label", "intro"):
            require(nonempty(section.get(field)), f"Section {number} needs {field}")
        require(section["label"] not in labels, f"Duplicate label {section['label']}")
        labels.add(section["label"])

    section_by_id = {section["number"]: section for section in sections}
    by_id = {}
    paper_numbers = set()
    targets = set()
    for node in nodes:
        require(isinstance(node, dict) and NODE_FIELDS <= node.keys(),
                "A node is missing required fields")
        identifier = node["id"]
        require(nonempty(identifier) and bool(re.fullmatch(r"[A-Za-z0-9-]+", identifier)),
                f"Invalid node ID {identifier!r}")
        require(identifier not in by_id, f"Duplicate node ID {identifier}")
        by_id[identifier] = node
        require(node["section"] in section_ids, f"{identifier} refers to an unknown section")
        require(node["kind"] in KINDS, f"{identifier} has an invalid kind")
        for field in ("number", "title", "statement"):
            require(nonempty(node[field]), f"{identifier} needs {field}")
        for field in ("label", "proof", "scope_note"):
            require(node[field] is None or nonempty(node[field]),
                    f"{identifier} has an invalid {field}")
        for field in ("uses", "proof_uses"):
            deps = node[field]
            require(isinstance(deps, list) and all(nonempty(dep) for dep in deps),
                    f"{identifier} has invalid {field}")
            require(len(deps) == len(set(deps)) and identifier not in deps,
                    f"{identifier} has a duplicate or self dependency in {field}")

        label = node_label(node)
        require(label not in labels, f"Duplicate label {label}")
        labels.add(label)
        for inner in re.findall(r"\\label\{([^}]+)\}", node["statement"]):
            require(inner not in labels, f"Duplicate label {inner}")
            labels.add(inner)

        number = NUMBERED.fullmatch(node["number"])
        if number:
            kind, section, item = number.groups()
            home = section_by_id[node["section"]]
            key = home["paper"], int(section), int(item)
            require(kind.lower() == node["kind"] and key[1] == home["paper_section"] and key[2] > 0
                    and key not in paper_numbers, f"{identifier} has an invalid paper number")
            paper_numbers.add(key)

        status = node["lean_status"]
        require(status in STATUS_COLORS, f"{identifier} has an invalid status {status!r}")
        target = node["lean_target"]
        if status in {"planned", "adapter", "formalized"}:
            require(isinstance(target, dict) and nonempty(target.get("name"))
                    and nonempty(target.get("file")), f"{identifier} needs a Lean target and file")
            require(target["name"] not in targets, f"Duplicate Lean target {target['name']}")
            targets.add(target["name"])
        else:
            require(target is None, f"{identifier} has an unexpected Lean target")
        citation = node["cited"]
        if status == "cited":
            require(isinstance(citation, dict) and nonempty(citation.get("reference"))
                    and nonempty(citation.get("form")), f"{identifier} needs a citation and Lean form")
        else:
            require(citation is None, f"{identifier} has an unexpected citation")
        declarations = node["declarations"]
        require(isinstance(declarations, list), f"{identifier} has invalid declarations")
        if status in {"provided", "adapter"}:
            require(declarations, f"{identifier} needs provider declarations")
        elif status != "formalized":
            require(not declarations, f"{identifier} has unexpected provider declarations")
        for anchor in declarations:
            require(isinstance(anchor, dict)
                    and all(nonempty(anchor.get(key)) for key in ("name", "provider", "file"))
                    and type(anchor.get("line")) is int and anchor["line"] > 0,
                    f"{identifier} has a malformed provider anchor")

    for node in nodes:
        identifier = node["id"]
        for dependency in node["uses"] + node["proof_uses"]:
            require(dependency in by_id, f"{identifier} has unknown dependency {dependency}")
        for label in REFERENCE.findall(node["statement"] + "\n" + (node["proof"] or "")):
            require(label in labels, f"{identifier} refers to unknown TeX label {label}")
    return by_id


def section_heading(section):
    prefix = f"{section['paper']}." if section["paper"] else ""
    return f"{prefix}{section['paper_section']}. {section['title']}"


def display_number(node, section):
    number = NUMBERED.fullmatch(node["number"])
    if number and section["paper"]:
        return f"{number[1]} {section['paper']}.{number[2]}.{number[3]}"
    return node["number"]


def tex_text(value):
    return "".join(TEX_ESCAPES.get(char, char) for char in value)


def tex_uses(dependencies, by_id):
    if not dependencies:
        return []
    return [r"\uses{" + ", ".join(node_label(by_id[dep]) for dep in dependencies) + "}"]


def render_tex(nodes, sections, by_id):
    lines = [
        "% Generated by scripts/render.py from nodes.json and sections.json.",
        "% Use the paper's macros and leanblueprint theorem environments.",
        r"\newtheorem{blueprintentry}{Blueprint item}",
        r"\renewcommand{\theblueprintentry}{}",
        "",
    ]
    for section in sections:
        heading = section["title"] + (f" (paper {section['paper']})" if section["paper"] else "")
        lines.extend([
            rf"\setcounter{{section}}{{{section['paper_section'] - 1}}}",
            rf"\section{{{tex_text(heading)}}}",
            rf"\label{{{section['label']}}}",
            section["intro"],
            "",
        ])
        for node in (entry for entry in nodes if entry["section"] == section["number"]):
            number = NUMBERED.fullmatch(node["number"])
            title = tex_text(node["title"])
            if number:
                environment = node["kind"]
                lines.append(rf"\setcounter{{theorem}}{{{int(number[3]) - 1}}}")
            else:
                environment = "blueprintentry"
                if node["number"] == "Input":
                    title = "Quoted input. " + title
            lines.extend([rf"\begin{{{environment}}}[{{{title}}}]",
                          rf"\label{{{node_label(node)}}}"])
            lines.extend(tex_uses(node["uses"], by_id))
            names = [anchor["name"] for anchor in node["declarations"]]
            if node["lean_target"]:
                names.insert(0, node["lean_target"]["name"])
            if names:
                lines.append(r"\lean{" + ", ".join(names) + "}")
            if node["lean_status"] in {"provided", "formalized"}:
                lines.append(r"\leanok")
            lines.append(node["statement"])
            if node["scope_note"]:
                lines.extend(["", r"\emph{Formalization.} " + tex_text(node["scope_note"])])
            if node["cited"]:
                citation = node["cited"]
                lines.extend(["", r"\emph{Literature input.} " + tex_text(citation["reference"]),
                              tex_text(citation["form"])])
            if node["proof_uses"] and not node["proof"]:
                lines.extend(tex_uses(node["proof_uses"], by_id))
            lines.append(rf"\end{{{environment}}}")
            if node["proof"]:
                lines.append(r"\begin{proof}[Proof outline]")
                if node["lean_status"] == "formalized":
                    lines.append(r"\leanok")
                lines.extend(tex_uses(node["proof_uses"], by_id))
                lines.extend([node["proof"], r"\end{proof}"])
            lines.append("")
    return "\n".join(lines)


def markdown_cell(value):
    return value.replace("|", r"\|").replace("\n", " ")


def render_markdown(nodes, sections):
    lines = [
        "# Stage-1 blueprint", "",
        "The tables keep the paper's numbering. Quoted inputs have their own rows. "
        "The full statements and proof outlines are in the node registry and the Lean blueprint source.",
        "",
    ]
    for section in sections:
        lines.extend([f"## {section_heading(section)}", ""])
        entries = [node for node in nodes if node["section"] == section["number"]]
        if not entries:
            lines.extend([section["intro"].replace(r"\emph{", "{").replace("{", "").replace("}", "")
                          .replace("~", " ").replace("--", "–"), ""])
            continue
        lines.extend([
            "| Number | Title | Status | Lean target or provider declaration | Note |",
            "| --- | --- | --- | --- | --- |",
        ])
        for node in entries:
            if node["lean_target"]:
                names = [node["lean_target"]["name"]]
            else:
                names = [anchor["name"] for anchor in node["declarations"]]
            lean = ", ".join(f"`{name}`" for name in names) or "—"
            row = [display_number(node, section), node["title"], node["lean_status"], lean, node["scope_note"] or "—"]
            lines.append("| " + " | ".join(map(markdown_cell, row)) + " |")
        lines.append("")
    lines.extend(["## Cited inputs", ""])
    for node in nodes:
        citation = node["cited"]
        if citation:
            lines.append(f"- **{node['title']}.** {citation['reference']} {citation['form']}")
    counts = Counter(node["lean_status"] for node in nodes)
    lines.extend(["", "## Node counts", "", "| Status | Nodes |", "| --- | ---: |"])
    lines.extend(f"| {status} | {counts[status]} |" for status in STATUS_COLORS)
    lines.extend([f"| **Total** | **{len(nodes)}** |", ""])
    return "\n".join(lines)


def dot_string(value):
    return json.dumps(value, ensure_ascii=False)


def render_dot(nodes, sections):
    lines = [
        "digraph specializing_hk_stage_1 {",
        '  graph [rankdir=LR, label="Arrows point to dependencies. Solid = statement, dashed = proof.", labelloc=t];',
        '  node [shape=box, style="rounded,filled"];',
    ]
    for section in sections:
        entries = [node for node in nodes if node["section"] == section["number"]]
        if not entries:
            continue
        lines.append(f"  subgraph cluster_{section['number']} {{")
        caption = dot_string(section_heading(section))
        lines.append(f"    label={caption};")
        for node in entries:
            identifier = dot_string(node["id"])
            label = dot_string(f"{display_number(node, section)}\n{node['title']}")
            color = dot_string(STATUS_COLORS[node["lean_status"]])
            status = dot_string(node["lean_status"])
            lines.append(f"    {identifier} [label={label}, fillcolor={color}, tooltip={status}];")
        lines.append("  }")
    for node in nodes:
        source = dot_string(node["id"])
        for field, style in (("uses", "solid"), ("proof_uses", "dashed")):
            for dependency in node[field]:
                lines.append(f"  {source} -> {dot_string(dependency)} [style={style}];")
    lines.extend(["}", ""])
    return "\n".join(lines)


def main():
    try:
        nodes = json.loads((ROOT / "nodes.json").read_text(encoding="utf-8"))
        sections = json.loads((ROOT / "sections.json").read_text(encoding="utf-8"))
        by_id = validate(nodes, sections)
        rendered = {
            ROOT / "src" / "content.tex": render_tex(nodes, sections, by_id),
            ROOT / "BLUEPRINT.md": render_markdown(nodes, sections),
            ROOT / "dependency-graph.dot": render_dot(nodes, sections),
        }
        for path, content in rendered.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
    except (OSError, ValueError, TypeError) as error:
        print(f"render.py: {error}", file=sys.stderr)
        return 1
    print(f"Validated {len(nodes)} nodes in {len(sections)} sections and wrote {len(rendered)} views.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
