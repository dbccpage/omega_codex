"""An antibody id is validated before it is joined into a path."""

import pytest

from omega_engine_epistemic_immune_system.domain.pharmacy_catalog import PharmacyCatalogRepository
from omega_engine_epistemic_immune_system.domain.pharmacy_models import Antibody
from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
    filesystem_byte_writer,
    filesystem_catalog_bytes,
)


def _repo(tmp_path):
    return PharmacyCatalogRepository(
        tmp_path, byte_writer=filesystem_byte_writer, byte_source=filesystem_catalog_bytes
    )


def _antibody(identifier):
    return Antibody.farm(
        antibody_id=identifier, failure_class="scope", target_pattern="bad",
        constraint_type="ProjectOut", operatorizability="repairable", action="repair",
        severity="P1", description="finite check", negative_fixture="bad", positive_fixture="good",
    )


@pytest.mark.parametrize("bad", ["../x", "a/b", "..", "", "A_upper", "x\x00y", "a.b", "a\\b"])
def test_get_antibody_path_refuses_unsafe_id(tmp_path, bad):
    with pytest.raises(ValueError, match="PHARMACY_ID_INVALID"):
        _repo(tmp_path).get_antibody_path(bad)


@pytest.mark.parametrize("bad", ["../x", "a/b", ".."])
def test_save_antibody_refuses_unsafe_id_and_writes_nothing(tmp_path, bad):
    repo = _repo(tmp_path)
    with pytest.raises(ValueError, match="PHARMACY_ID_INVALID"):
        repo.save_antibody(_antibody(bad))
    assert not list(tmp_path.rglob("x.json"))


def test_plain_id_still_resolves(tmp_path):
    repo = _repo(tmp_path)
    path = repo.save_antibody(_antibody("ab_plain-1"))
    assert path.name == "ab_plain-1.json"
    assert path.is_file()
    assert repo.get_antibody_path("ab_plain-1") == path or repo.get_antibody_path("ab_plain-1").name == path.name
