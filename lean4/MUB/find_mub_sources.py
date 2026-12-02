"""Find MUB-related Lean sources by declaration, filename, text or directory."""

import argparse
import csv
import io
import os
import re
import sys
import unicodedata
import zipfile
from pathlib import Path, PurePosixPath


def folded(text):
    return "".join(c for c in unicodedata.normalize("NFKD", text.casefold())
                   if not unicodedata.combining(c))


# Match both identifiers such as SzollosiLaurentPairing and prose such as Diţă torus.
NAMES = re.compile(r"mub|mutually[\s_-]*unbiased|dita[\s_-]*torus|fourier[\W_]*dita|"
                   r"szollosi|karlsson|haagerup|tao[\s_-]*(?:phase|matrix|laurent|fourier)|"
                   r"hadamard[\s_-]*cube[\s_-]*fib|cubefib(?:er|re)s?\b|conjecture2generalmechanization")
TOPICS = re.compile(r"unbiased\s+(?:basis|bases)|complex\s+hadamard|matolcsi|"
                    r"zauner.{0,16}conjecture|two[\s_-]*circulant|rowratio_cubefiber|"
                    r"six_seed_(?:centers|neighborhood_gap|no_common_vector)|"
                    r"fourier_and_family_bound|family_size_le_five|balanced_monomial_pairing|"
                    r"within_basis_gram|between_basis_norm|tao_spectrum|tao_all_balanced_masks|"
                    r"gauge_cover_gap|bottom_exponent_odd|openaifamilybound|"
                    r"cube_fibers_cancel|six_entry_histograms")
DECL = re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial|public)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:{(]+)")
SOURCE_DIRS = {"mub", "mub6", "mutuallyunbiased", "ditatorus", "hadamardsix"}


def find_match(path, lines):
    parts = PurePosixPath(path.replace("\\", "/")).parts
    name_match = NAMES.search(folded(parts[-1]))
    folder = next((part for part in reversed(parts[:-1]) if folded(part) in SOURCE_DIRS), None)
    first_text = None
    for number, line in enumerate(lines, 1):
        text = folded(line)
        decl = DECL.match(text)
        if decl and (NAMES.search(decl[1]) or TOPICS.search(decl[1])):
            source_decl = DECL.match(line)
            return "declaration", number, source_decl[1] if source_decl else decl[1]
        if first_text is None:
            hit = NAMES.search(text) or TOPICS.search(text)
            if hit:
                first_text = ("text", number, hit[0])
    if name_match:
        return "filename", first_text[1] if first_text else "", parts[-1]
    if first_text:
        return first_text
    if folder:
        return "directory", "", folder
    return None


def candidates(root, archives, lake_packages):
    def walk_error(error):
        print(error, file=sys.stderr)

    for folder, dirs, files in os.walk(root, onerror=walk_error):
        dirs[:] = sorted(d for d in dirs if d not in {".git", "target", "__pycache__"}
                         and (d != ".lake" or lake_packages))
        if Path(folder).name == ".lake":
            dirs[:] = [d for d in dirs if d == "packages"]
        for name in sorted(files):
            path = Path(folder, name)
            suffix = path.suffix.casefold()
            rel = path.relative_to(root).as_posix()
            try:
                if suffix == ".lean":
                    with path.open(encoding="utf-8-sig", errors="replace") as source:
                        hit = find_match(rel, source)
                    if hit:
                        yield (rel, *hit)
                elif archives and suffix == ".zip":
                    with zipfile.ZipFile(path) as bundle:
                        for member in bundle.infolist():
                            if not member.filename.casefold().endswith(".lean"):
                                continue
                            with bundle.open(member) as raw, io.TextIOWrapper(
                                raw, encoding="utf-8-sig", errors="replace"
                            ) as source:
                                hit = find_match(member.filename, source)
                            if hit:
                                yield (f"{rel}!/{member.filename}", *hit)
            except (OSError, RuntimeError, zipfile.BadZipFile) as error:
                print(f"{rel}: {error}", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="top directory of the collection")
    parser.add_argument("--archives", action="store_true", help="also read .lean members of ZIP files")
    parser.add_argument("--lake-packages", action="store_true", help="also search .lake/packages")
    parser.add_argument("--output", type=Path, help="write a UTF-8 TSV (default: standard output)")
    args = parser.parse_args()
    if not args.root.is_dir():
        parser.error(f"directory does not exist: {args.root}")
    rank = {"declaration": 0, "filename": 1, "text": 2, "directory": 3}
    rows = sorted(candidates(args.root, args.archives, args.lake_packages),
                  key=lambda row: (rank[row[1]], row[0]))

    def write(stream):
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("source", "match", "line", "evidence"))
        writer.writerows(rows)

    if args.output:
        with args.output.open("w", encoding="utf-8", newline="") as dest:
            write(dest)
    else:
        write(sys.stdout)
    print(f"{len(rows)} matching Lean sources", file=sys.stderr)


if __name__ == "__main__":
    main()
