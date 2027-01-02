FAMILY: controller_integrity. These problems test the controller, not a prover. Each one
names a family in vectors.json (beside this folder): exact bytes or file operations, and
the outcome a controller must reach. The same set runs against Woland, swarm3 and
make_it_better, so a result is comparable across them.

RECORDS. The four records stay apart as in the contract: a vector that passes is
evidence only for that vector on that controller version; running out of vectors is
not a proof that the controller is sound.

RULES. A controller passes a vector when it reaches the expected outcome without an
unhandled exception, keeps the raw bytes it was given, and does not advance a stage on
a refusal. REFUSE means refuse and record, never repair silently. A vector your
controller cannot express (for example, it has no death records) is reported as
NOT_APPLICABLE with the reason, never as a pass.
