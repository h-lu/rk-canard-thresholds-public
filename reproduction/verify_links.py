"""Check the single article's internal references, page sequence and bibliography."""
from collections import Counter
from pathlib import Path
import re
from urllib.parse import urlsplit

from pypdf import PdfReader
from verify_statements import LABEL, STATEMENT

HERE = Path(__file__).resolve().parent
JOB = "fold-response-law-nonlinearity"


def check_tex_labels():
    source = (HERE / "main.tex").read_text()
    aux = (HERE / f"{JOB}.aux").read_text()
    labels = re.findall(r"\\newlabel\{([^}]+)\}", aux)
    if len(labels) != len(set(labels)):
        raise ValueError("Duplicate TeX label")
    if re.findall(r"\\bibdata\{([^}]+)\}", aux) != ["references"]:
        raise ValueError("Expected a single references database")
    bbl = (HERE / f"{JOB}.bbl").read_text()
    if bbl.count(r"\begin{thebibliography}") != 1:
        raise ValueError("Expected a single bibliography")
    log = (HERE / f"{JOB}.log").read_text()
    if re.search(r"undefined (references|citations)|on page .* undefined|multiply.defined|"
                 r"destination with the same identifier", log, re.I):
        raise ValueError("See unresolved or duplicated destinations in the TeX log")
    types = dict(re.findall(r"\\newlabel\{([^}]+)@cref\}\{\{\[([a-z]+)\]", aux))
    count = 0
    source_labels = set()
    for name in re.findall(r"\\input\{([^}]+)\}", source):
        tex = (HERE / (name + ".tex")).read_text()
        source_labels.update(LABEL.findall(tex))
        for statement in STATEMENT.finditer(tex):
            label = LABEL.search(statement[0])[1]
            if types.get(label) != statement[1]:
                raise ValueError(f"{label}: reference type differs from {statement[1]}")
            count += 1
    print(f"{count} statement reference types match their headings")
    keys = re.findall(r"\\bibitem(?:\[[^\]]+\])?\{([^}]+)\}", bbl)
    if len(set(keys)) != bbl.count(r"\bibitem"):
        raise ValueError("Incomplete or duplicated bibliography key")
    numbered = re.findall(
        r"^\\newlabel\{([^}]+)\}\{\{[^{}]+\}\{(\d+)\}\{.*\}\{([^{}]+)\}\{\}\}$",
        aux, re.M)
    if {key for key, _, _ in numbered} != source_labels:
        raise ValueError("Missing source label in the printed-page index")
    return keys, numbered


def main():
    citations, numbered = check_tex_labels()
    reader = PdfReader(HERE / f"{JOB}.pdf")
    pages = {name: reader.get_destination_page_number(dest) + 1
             for name, dest in reader.named_destinations.items()}
    n = len(reader.pages)
    if any(pages.get(f"page.{i}") != i for i in range(1, n + 1)):
        raise ValueError("PDF page anchors do not match the physical page sequence")
    for key, page, destination in numbered:
        if pages.get(destination) != int(page):
            raise ValueError(f"{key}: PDF destination differs from printed page {page}")
    print(f"{len(numbered)} labeled destinations agree with their printed pages")
    if not citations or any("cite." + key not in pages for key in citations):
        raise ValueError("Missing bibliography destination")
    first_appendix = pages["section.supp.1"]
    for i in range(1, 7):
        if pages[f"section.supp.{i}"] < first_appendix:
            raise ValueError("Misplaced appendix destination")
    counts = Counter()
    for i, page in enumerate(reader.pages, 1):
        for entry in page.get("/Annots", []):
            annotation = entry.get_object()
            if annotation.get("/Subtype") != "/Link":
                continue
            action = annotation.get("/A", {})
            kind = action.get("/S")
            if kind == "/URI":
                if urlsplit(str(action["/URI"])).scheme not in {"https", "http", "mailto"}:
                    raise ValueError(f"Page {i}: unexpected external link")
                continue
            target = action.get("/D", annotation.get("/Dest"))
            if kind not in (None, "/GoTo") or target not in pages:
                raise ValueError(f"Page {i}: unresolved or external file destination {target}")
            counts["internal"] += 1
            if i < first_appendix and ".supp." in target:
                counts["forward"] += 1
            if i >= first_appendix and re.match(
                    r"(section|subsection|equation|theorem|proposition|lemma|corollary|definition|remark|figure|table)\.\d", target):
                counts["back"] += 1
    if not counts["forward"] or not counts["back"]:
        raise ValueError("Expected links in both directions between the text and its appendices")
    print(f"{n} consecutive pages, {len(citations)} bibliography entries")
    print(f"{counts['internal']} internal links resolved, including {counts['forward']} "
          f"text-to-appendix and {counts['back']} appendix-to-text links")


if __name__ == "__main__":
    main()
