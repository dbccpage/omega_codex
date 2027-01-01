from pathlib import Path


REPOSITORY = Path(__file__).resolve().parents[2]
CRATES = REPOSITORY / "omega_engine" / "crates_rs"
ALLOWED_ROOT_FILES = {"Cargo.toml", "build.rs"}
DOCUMENT_SUFFIXES = {".doc", ".docx", ".md", ".pdf", ".rst", ".txt"}


def production_crates() -> list[Path]:
    return sorted(
        path
        for path in CRATES.iterdir()
        if path.is_dir() and path.name != "tests" and (path / "Cargo.toml").is_file()
    )


def test_no_yaml_lives_under_crates_rs() -> None:
    yaml = sorted(
        path.relative_to(REPOSITORY).as_posix()
        for path in CRATES.rglob("*")
        if path.is_file() and path.suffix.lower() in {".yaml", ".yml"}
    )
    assert yaml == []


def test_every_production_crate_has_only_the_src_directory() -> None:
    failures: list[str] = []
    for crate in production_crates():
        directories = sorted(path.name for path in crate.iterdir() if path.is_dir())
        root_files = sorted(
            path.name
            for path in crate.iterdir()
            if path.is_file() and path.name not in ALLOWED_ROOT_FILES
        )
        if directories != ["src"] or root_files:
            failures.append(
                f"{crate.name}: directories={directories!r}, extra_files={root_files!r}"
            )
    assert failures == []


def test_no_document_files_live_under_production_crates() -> None:
    documents = sorted(
        path.relative_to(REPOSITORY).as_posix()
        for crate in production_crates()
        for path in crate.rglob("*")
        if path.is_file() and path.suffix.lower() in DOCUMENT_SUFFIXES
    )
    assert documents == []


def test_crates_rs_contains_only_packages_and_the_shared_test_tree() -> None:
    nonpackages = sorted(
        path.name
        for path in CRATES.iterdir()
        if path.is_dir() and path.name != "tests" and not (path / "Cargo.toml").is_file()
    )
    assert nonpackages == []
    assert (CRATES / "tests" / "Cargo.toml").is_file()


def test_contract_yaml_corpus_is_owned_by_governance() -> None:
    corpus = REPOSITORY / "omega_engine_governance" / "contracts" / "contract_canonical_definitions"
    yaml = list(corpus.rglob("*.yaml")) + list(corpus.rglob("*.yml"))
    assert len(yaml) >= 300


def test_alpha_engine_layout_conforms() -> None:
    """ANOM-INT-011: the alpha_engine crate holds only Cargo.toml and src/.

    Its integration test lives in the shared tree and its receipt twin under
    src/receipts/, so a regression here names this crate alone."""
    crate = CRATES / "alpha_engine"
    entries = sorted(path.name for path in crate.iterdir())
    assert entries == ["Cargo.toml", "src"]
    assert (CRATES / "tests" / "alpha_engine" / "crosscheck.rs").is_file()
    assert (crate / "src" / "receipts" / "alpha_engine_receipt.json").is_file()
