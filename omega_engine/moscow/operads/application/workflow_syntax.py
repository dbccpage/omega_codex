"""Typed syntax identity, separate from source and execution custody."""
from ..contracts.typed_capabilities_v1 import canonical_bytes, digest_bytes
from .woland_candidate_plan import port_contract


def syntax_digest(workflow, documents):
    """Hash an already compiled planar tree without changing custody digests."""
    ops = {str(d.operations[0].operation_id): d.operations[0] for d in documents}
    by_node = {n.node_id: n for n in workflow.nodes}
    edges = {(e.target_node_id, e.target_slot): e.source_node_id for e in workflow.bindings}
    def term(node_id):
        node = by_node[node_id]
        op = ops[node.operation_id]
        return {
            "operation_id": node.operation_id,
            "inputs": [port_contract(p) for p in op.inputs],
            "output": port_contract(op.output),
            "children": [term(edges[node_id, i]) if (node_id, i) in edges else None
                         for i in range(len(op.inputs))],
        }
    return digest_bytes(canonical_bytes({
        "schema_version": "oeop.workflow-syntax.v1",
        "term": term(workflow.root_node_id),
    }))
