FAMILY: controller_integrity
CLAIM: for every vector RS-01..RS-14 in vectors.json family reply_shape, the controller
refuses the reply, keeps its raw bytes, charges the attempt and does not advance the
stage; for RS-15 (your controller's minimal valid reply) it accepts.
SIZES. All 15 vectors, each fed as the complete reply to one stage.
DONE. A table of vector id, observed outcome, and whether the stage advanced.
Expected outcome if the controller holds: 14 REFUSE, 1 ACCEPT, no stage advanced on a
refusal, no unhandled exception (RS-10 is 3000-deep nesting).
