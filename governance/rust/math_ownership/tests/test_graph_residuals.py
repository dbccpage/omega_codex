"""Regressions adapted from the PR604 review of head 645a753dd.

Raw-identifier fixtures compile before route assertions. Readable non-UTF8
source must retain its byte record and produce an explicit encoding issue.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from governance.rust.math_ownership import census as c


class ResidualGraphRegressions(unittest.TestCase):
    def compile_and_scan(self, files):
        compiler = os.environ.get('RUSTC_FOR_REVIEW')
        if not compiler:
            self.fail('Set RUSTC_FOR_REVIEW to run the compiler-backed regressions')
        with tempfile.TemporaryDirectory(prefix='pr604_literal_routes_') as tmp:
            root = Path(tmp).resolve()
            inputs = {}
            for rel, source in files.items():
                name = 'code/rust/' + rel
                destination = root / name
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_text(source, encoding='utf-8')
                inputs[name] = destination.read_bytes()
            result = subprocess.run(
                [compiler, '--edition=2021', '--crate-type=lib',
                 str(root / 'code/rust/lib.rs'), '-o', str(root / 'fixture.rlib')],
                capture_output=True, text=True,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            target = {'path': 'code/rust/lib.rs', 'package': 'fixture',
                      'manifest': 'code/rust/Cargo.toml', 'target': 'lib:fixture',
                      'kind': ['lib'], 'required_features': []}
            refs = c.References(root, inputs)
            memberships = refs.memberships([target])
            edges, issues = refs.records()
            return set(memberships), edges, issues

    def test_raw_include_is_a_literal_source_reference(self):
        members, edges, issues = self.compile_and_scan({
            'lib.rs': 'r#include!("actual.rs"); pub fn f()->u8{VALUE}',
            'actual.rs': 'pub const VALUE:u8=1;',
        })
        self.assertIn('code/rust/actual.rs', members)
        self.assertEqual(edges[0]['kind'], 'include')
        self.assertEqual(issues, [])

    def test_raw_path_attribute_avoids_the_default_decoy(self):
        members, edges, issues = self.compile_and_scan({
            'lib.rs': '#[r#path="actual.rs"] mod child; pub fn f()->u8{child::VALUE}',
            'actual.rs': 'pub const VALUE:u8=1;',
            'child.rs': 'compile_error!("wrong scanner-only route");',
        })
        self.assertEqual(members, {'code/rust/lib.rs', 'code/rust/actual.rs'})
        self.assertEqual(edges[0]['destination'], 'code/rust/actual.rs')
        self.assertEqual(issues, [])

    def test_invalid_utf8_becomes_an_issue_without_losing_the_byte_record(self):
        with tempfile.TemporaryDirectory(prefix='pr604_invalid_utf8_') as tmp:
            root = Path(tmp).resolve()
            (root / 'code/rust').mkdir(parents=True)
            out = root / 'governance/rust/math_ownership'
            out.mkdir(parents=True)
            for filename in ('census.py', 'requirements.txt', 'file_record.schema.json', 'exclusions.json'):
                (out / filename).write_bytes((c.HERE / filename).read_bytes())
            subprocess.run(['git', 'init', '-q'], cwd=root, check=True)
            source = root / 'code/rust/loose.rs'
            with patch.object(c, 'HERE', out), patch.object(c, 'cargo_targets', return_value=[]):
                source.write_bytes(b'#[path="missing.rs"] mod child;\n')
                control = c.collect(root, out, 'fixture', 'fixture')
                control_rows = [json.loads(line) for line in control['files.jsonl'].splitlines()]
                self.assertEqual([row['path'] for row in control_rows], ['code/rust/loose.rs'])
                self.assertTrue(control['membership_issues.jsonl'])
                c.publish(out, control, None)
                original_id = control_rows[0]['file_id']

                raw = b'#[path="bad\xff.rs"] mod child;\n'
                source.write_bytes(raw)
                artifacts = c.collect(root, out, 'fixture', 'fixture')
                rows = [json.loads(line) for line in artifacts['files.jsonl'].splitlines()]
                self.assertEqual([row['path'] for row in rows], ['code/rust/loose.rs'])
                self.assertEqual(rows[0]['sha256'], c.digest(raw))
                self.assertEqual(rows[0]['bytes'], len(raw))
                self.assertEqual(rows[0]['file_id'], original_id)
                self.assertEqual(artifacts['cargo_references.jsonl'], b'')
                issues = [json.loads(line) for line in artifacts['membership_issues.jsonl'].splitlines()]
                self.assertEqual(issues, [{'path': 'code/rust/loose.rs', 'line': 1,
                                           'reason': 'invalid_utf8', 'status': 'unresolved'}])

    def test_qualified_raw_include_normalizes_the_final_segment(self):
        for spelling in ("::std::r#include", "::std :: r#include",
                         "::std::/* path comment */r#include"):
            with self.subTest(spelling=spelling):
                members, edges, issues = self.compile_and_scan({
                    'lib.rs': spelling + '!("actual.rs"); pub fn f()->u8{VALUE}',
                    'actual.rs': 'pub const VALUE:u8=1;',
                })
                self.assertEqual(members, {'code/rust/lib.rs', 'code/rust/actual.rs'})
                self.assertEqual(edges[0]['kind'], 'include')
                self.assertEqual(issues, [])

    def test_invalid_utf8_root_has_no_replacement_decoded_routes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            inputs = {
                'code/rust/lib.rs': b'// valid first line\ninclude!("bad\xff.rs");\n',
                'code/rust/bad\ufffd.rs': b'pub const VALUE:u8=1;',
            }
            refs = c.References(root, inputs)
            target = {'path': 'code/rust/lib.rs', 'package': 'fixture',
                      'manifest': 'code/rust/Cargo.toml', 'target': 'lib:fixture'}
            members = refs.memberships([target])
            self.assertEqual(set(members), {'code/rust/lib.rs'})
            # This is a declared target root, not a claim of successful compilation.
            self.assertEqual(members['code/rust/lib.rs'][0]['status'], 'resolved')
            self.assertEqual(refs.scan('code/rust/lib.rs', 'code/rust/alternate'), [])
            edges, issues = refs.records()
            self.assertEqual(edges, [])
            self.assertEqual(issues, [{'path': 'code/rust/lib.rs', 'line': 2,
                                       'reason': 'invalid_utf8', 'status': 'unresolved'}])


if __name__ == '__main__':
    unittest.main(verbosity=2)
