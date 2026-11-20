# Paper lifecycle verification

The Codex edition CLI reuses the Anomalon rebuild and local review code from the revision recorded in [the import inventory](../ANOMALON_IMPORT.tsv). Scaffolding now converts doubled backslashes on display-math fences in generated manuscripts so Pandoc reads them as math. The local release template adds a Zenodo publication date and uses it for the archive name and member timestamps. The import inventory records the original source blobs.

- The focused Python suite exercised the public CLI, including native preflight, a seven-stage review and a 52-point republication gate on an incomplete package, and the local author-signoff receipt with passing rebuild and gate fixtures.
- A disposable scaffold built with the kit's `leanprover/lean4:v4.35.0` toolchain and regenerated `Census.lean`. Pandoc also initialized and checked a generated manuscript's canonical math spine.
- The kit regenerated both checksum files and built a release ZIP from a disposable scaffold. Each of the 42 archived member byte sequences matched its source file.
- The Woland bridge was tested with a fixture process result. The configured Anomalon interpreter also resolved the upstream `run-swarm --help` entry point. A live Woland bout remains unverified.

A fresh scaffold dated 2020-02-29 passed the full edition rebuild with Lean 4.35.0, Pandoc, XeLaTeX and pdftotext. It regenerated the figures and census, rendered the PDF, verified the formula spine, and passed release ZIP and deposit verification. The backdated archive regression also reproduced identical ZIP bytes on successive refreshes.
