"""Refresh the embedded snapshot in atlas/reconstruction_map.html from the working tree.
Run from the repository root with Python 3 and PyYAML:
    python ops/atlas/build_reconstruction_map.py
The historical claim-map revision supplies the claim links and line numbers.
To rebuild that snapshot using the source checkout from PR 426 (6dab29ed3),
pass that checkout as --root and the edited reconstruction_map.html as --page.
To reproduce the later native and TFQM graph edition, use
build_reconstruction_edition.py --root PATH with its pinned Git revision.

After editing the map, run python ops/atlas/export_reconstruction.py to save
the SVG and TSV downloads. Pass --check to compare without writing. Then run
python ops/atlas/build_wall_map.py (requires Inkscape) to rebuild the 36 × 24 inch posters (SVG and PDF).
"""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import zlib

import yaml


def read_sources(root):
    files = ('dag/derivation_dag.json', 'dag/codex_spine.json', 'atlas/atlas_claim_map.yaml',
             'atlas/atlas.md', 'atlas/atlas_claim_ledger.md')
    contents = {name: (root / name).read_bytes() for name in files}
    digest = {name: hashlib.sha256(data).hexdigest() for name, data in contents.items()}
    dag = json.loads(contents[files[0]])
    spine = json.loads(contents[files[1]])
    ledger = yaml.safe_load(contents[files[2]])
    nodes = {node['id']: node for node in dag['nodes']}
    claims = {row['claim_id']: row for row in ledger['claims']}
    if len(nodes) != len(dag['nodes']) or len(claims) != len(ledger['claims']):
        raise ValueError('Duplicate claim or node identifier')
    if set(nodes) != set(ledger['dag_to_ledger']):
        raise ValueError('Refresh the claim map against the current DAG before rendering.')
    revision = ledger['revision']
    for name in (files[0], files[1], files[3], files[4]):
        at_revision = subprocess.check_output(['git', '-C', str(root), 'show', revision + ':' + name])
        if at_revision.replace(b'\r\n', b'\n') != contents[name].replace(b'\r\n', b'\n'):
            raise ValueError(f'{name} differs from the claim-map revision. Refresh the crosswalk first.')
    if any(edge[k] not in nodes for edge in dag['edges'] for k in ('from', 'to')):
        raise ValueError('DAG edge references an unknown node')
    if set(spine['assignments']) - nodes.keys():
        raise ValueError('Spine assigns a missing DAG node')
    reverse = ledger['dag_to_ledger']
    forward_pairs = set()
    for key, row in claims.items():
        for link in row['dag']:
            n = nodes[link['dag_id']]
            if (n['title'], n['code']) != (link['title'], link['code']):
                raise ValueError(f'Stale node metadata at {key}, {n["id"]}')
            pair = (key, n['id'])
            if pair in forward_pairs:
                raise ValueError(f'Duplicate claim-to-node link: {pair}')
            forward_pairs.add(pair)
    for node, groups in reverse.items():
        for strength, ids in groups.items():
            if strength not in ('primary', 'claim_specific', 'context'):
                raise ValueError(f'Unknown claim link strength at {node}: {strength}')
            for claim in ids:
                if (claim, node) not in forward_pairs:
                    raise ValueError(f'Unmatched reverse claim link: {claim}, {node}')
                forward_pairs.remove((claim, node))
    if forward_pairs:
        raise ValueError(f'Claim links missing from reverse index: {min(forward_pairs)}')
    evidence = set()
    path_keys = {'lean_file', 'lean_files', 'receipt_json', 'rust_checks', 'rust_modules',
                 'rust_receipt_json', 'rust_diagnostics', 'rust_adapters', 'agda_files',
                 'doc_refs', 'legacy_audit_scripts', 'receipt_checker_after_registration'}
    for n in nodes.values():
        for key, value in n['artifacts'].items():
            if key not in path_keys:
                continue
            for item in (value if isinstance(value, list) else [value]):
                if isinstance(item, str) and '/' in item and not any(c in item for c in '\n\r'):
                    evidence.add(item)
    available = {}
    for path in sorted(evidence):
        candidate = (root / path).resolve()
        available[path] = candidate.is_relative_to(root) and candidate.is_file()
    return dict(revision=revision, hashes=digest, nodes=nodes, claims=claims,
                reverse=reverse, passages=ledger['atlas_passages'],
                node_prose={row['dag_id']: row['atlas_prose']
                            for row in ledger['dag_nodes_without_ledger_entries'] if row.get('atlas_prose')},
                terms=dag['terms_catalog'], edges=dag['edges'], spine=spine,
                paths=available)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path.cwd())
    parser.add_argument('--page', type=Path)
    args = parser.parse_args()
    root = args.root.resolve()
    page = args.page or root / 'atlas/reconstruction_map.html'
    data = read_sources(root)
    raw = json.dumps(data, ensure_ascii=False, separators=(',', ':')).encode()
    def refresh_snapshot(match):
        # Preserve a matching snapshot across gzip implementations and OS headers.
        try:
            if gzip.decompress(base64.b64decode(match[0], validate=True)) == raw:
                return match[0]
        except (ValueError, OSError, EOFError, zlib.error):
            pass
        return base64.b64encode(gzip.compress(raw, compresslevel=9, mtime=0)).decode()

    html, count = re.subn(r'(?<=<script type="application/octet-stream" id="snapshot">)[^<]*(?=</script>)',
                          refresh_snapshot, page.read_text(encoding='utf-8'))
    if count != 1:
        raise ValueError('Expected one embedded snapshot in ' + str(page))
    page.write_text(html, encoding='utf-8', newline='\n')
    print(f'{page.name}: {len(data["nodes"])} nodes, {len(data["claims"])} claims, {len(data["edges"])} edges')


if __name__ == '__main__':
    main()
