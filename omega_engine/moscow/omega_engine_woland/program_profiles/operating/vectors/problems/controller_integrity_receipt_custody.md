FAMILY: controller_integrity
CLAIM: for a run directory produced by the controller's own public path, each operation
RC-02..RC-12 in vectors.json family receipt_custody makes replay refuse, and the
untouched directory (RC-01) replays.
SIZES. One honest run with at least one surviving and one rejected candidate; each
operation applied to a fresh copy.
DONE. A table of vector id, the refusal code observed, and the item changed.
Expected outcome if the controller holds: RC-01 replays; RC-02..RC-12 each refuse
with a code naming the changed item.
