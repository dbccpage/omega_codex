# Math source placement

Each imported statement or implementation has one physical home. A subject describes what the mathematics concerns and can be shared by many files. A comparator configuration, an owning Lake library, or an upstream package path provides evidence for a particular file's home. Cross-disciplinary uses go in the topic index and can point to the same source.

## Finding a home

Run these commands from the repository root. The first checks the working tree, including unstaged edits and new Lean files. The second shows current paths, required paths, subject directories and supporting evidence. The third prints the full index as TSV.

```sh
python fm/code/audit_math_placements.py
python fm/code/audit_math_placements.py --find mub
python fm/code/audit_math_placements.py --list
```

| Source role | What determines its placement | What to check |
| --- | --- | --- |
| Imported comparator challenge | The published `challenge_module` determines the physical path. The paired `solution_module` determines the subject home by its published module name. | Check the pinned configuration, the challenge content, and the reviewed path and source bytes for the local solution. Keep the challenge out of the default proof aggregate. |
| Existing library entry point | The public module or default Lake target determines the root filename. | Inspect the library declaration and the imports or declarations that the entry point supplies. |
| Source of uncertain provenance | Imports, namespaces and statements can suggest a discipline. The review row records a candidate and a source anchor. Its required path stays empty until the owning project and callers are identified. | Locate an upstream module, build registration or source-bound receipt. Record the evidence, examine importers and run the owning package's relevant checks before moving it. |

The first pass covers the 453 Lean sources originally at the math root, excluding `lakefile.lean`. Five comparator inputs now occupy their required paths. The other 420 comparator inputs have known destinations and remain queued. Six files are library entry points. The remaining 22 have candidate disciplines and source evidence. The nested implementation trees retain their existing module ownership. This index does not assign a mathematical classification to every nested file.

The current register also includes `ProjectionObstruction.lean`, which the root Lake package uses to import the projection obstruction proofs. That brings the total to 454 files, including seven library entry points. [Entry module](../ProjectionObstruction.lean) · [Root Lake package](../../../../lakefile.toml)

The ownership audit for the original `lean4` tree binds its decisions to the reviewed source digests. Its move comparison verifies the 103 relocated blobs and records which subject reviews are still open. The root Lake package builds the active `MUB.*` modules from `fm/lean/Math/MUB` and the `DitaTorus` library from `fm/lean/Math`. The `mub` search topic reaches the comparator challenge and the Diţă entry point. [MUB library and source map](../MUB/README.md) · [Diţă entry point](../DitaTorus.lean) · [Native ownership checkpoint](../../../../governance/lean/math_ownership/README.md#compare-the-checkpoint-with-file-moves)

## Worked examples

| Source | Physical home | Owning implementation or reason |
| --- | --- | --- |
| `MUBSix.lean` | `ComparatorChallenges/` | The comparator asks for `OAI.MUB6.fourier_and_family_bound`. Its solution module is [Analysis/MutuallyUnbiased/Main.lean](../Analysis/MutuallyUnbiased/Main.lean). Search topic `mub`. |
| `HadamardCubeFiber.lean` | `ComparatorChallenges/` | Its solution module is [LinearAlgebra/Hadamard/Main.lean](../LinearAlgebra/Hadamard/Main.lean), which imports the cube-fiber result. The MUB source guide records the connection to the dimension-six work. [Source guide](../../../../lean4/MUB/source_guide.md) |
| `CirculantHadamard.lean` | `ComparatorChallenges/` | The statement concerns real circulant sign matrices. The configured proof lives in [LinearAlgebra/CirculantHadamard/Main.lean](../LinearAlgebra/CirculantHadamard/Main.lean). |
| `AmplitudeDamping.lean` | `ComparatorChallenges/` | The channel is also of interest in quantum information. Its configured proof lives in [InformationTheory/AmplitudeDamping/Main.lean](../InformationTheory/AmplitudeDamping/Main.lean). |
| `AbhyankarSathaye.lean` | `ComparatorChallenges/` | The counterexample lives in [AlgebraicGeometry/AbhyankarSathaye/Counterexample.lean](../AlgebraicGeometry/AbhyankarSathaye/Counterexample.lean). |
| `DitaTorus.lean` | Math root | This published Omega module imports the [Diţă library](../DitaTorus) and declares the six-seed result. The `mub` topic also finds it. |
| `Computation.lean` | Pending review at math root | The source imports `Quantumlib.Basic` and proves Pauli matrix identities. The candidate subject is `QuantumInfo`. The native `Computation/` library has a different module contract. |

## Evidence and verification

The catalog snapshot contains the exact comparator JSON text and the Git tree entries needed to check it offline. The checker reconstructs the published tree object `8e9a9d7f21bd11f470f7f97f9cc5ba04330db163`. Each of the 425 root challenges matches its upstream Git blob after line-ending normalization. For the two inputs with translated imports, the checker restores the upstream `OAI.` prefix on local module imports before comparing the blob. The snapshot stores configuration and object IDs only. [Upstream directory at the pinned revision](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges) · [Local directory map](../directory_moves.tsv)

| Challenge with translated imports | Local raw Git blob | Local LF Git blob | Upstream Git blob |
| --- | --- | --- | --- |
| [CartierChartCompactnessSupport.lean](../CartierChartCompactnessSupport.lean) | `3fbc510d8b8d3b420ec17f48a7beb7fe457cb340` | `6881bfd9c1a519a91e9aa2803f2eab33ac0358d2` | `6c79c16e103614b08895c88576d6d23f4d28c8c1` |
| [CharacterVarietiesAllSeamsSupport.lean](../CharacterVarietiesAllSeamsSupport.lean) | `c4a730e0b490651e2931c9e47065cc9bb18a28d7` | `deeaf86c91891d84b69309c193382b0520099a6a` | `ad7008eda1679969dc541623524d89867461aa92` |

The 425 configurations name 561 distinct theorems and 422 distinct solution modules. The [solution owner table](solution_owners.tsv) records the published module, its current local path and three Git blob IDs. `upstream_git_blob` identifies the exact file at `lean/OAI/<module path>.lean` in OpenAI commit `3344da59991ed94f9ba711217b29c1d760badfa6`. Remove the leading `OAI.` from the module name to obtain its path under `fm/lean/Math`. For example, `OAI.Analysis.MutuallyUnbiased.Main` maps to `Analysis/MutuallyUnbiased/Main.lean`. `local_git_blob` identifies the committed local bytes, and `local_lf_blob` identifies those bytes after normalizing CRLF to LF. The original intake is retained at commit `3e6152d11c3f3c06f2865aa267ba3e9db6918575`, tree `9e026c4f2a024b43d06ec04f7a73668bd2b5d85f`. [Pinned upstream solutions](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI) · [Original intake](https://github.com/dbccpage/omega_codex/tree/3e6152d11c3f3c06f2865aa267ba3e9db6918575/fm/lean/math)

The checker authenticates the table with SHA-256 and checks each module against its reviewed path, current LF-normalized content and immutable upstream ID. Four normalized solution files match their upstream blobs directly. The other 418 reproduce their upstream blobs after restoring `OAI.` on imports within the original subject directories. A sparse checkout can supply the file from its Git index. The historical directory map records the original subject names in `old_path` and the snake_case intake destinations in `new_path`. Looking up a theorem returns the challenge and its configured implementation. Imported proof bodies, elaborated theorem types and axiom dependencies require the owning Lean build and proof receipt.

The checker rejects a missing or misplaced catalogued source, an unexpected root or comparator file, a missing solution module, changed challenge content, or a second copy of a catalogued source. For translated sources, the import must use the module’s current local spelling. It checks root and challenge copies across LF and CRLF line endings, and checks duplicate solution files by Git content ID. The subject suggestions for unplaced sources remain review judgments. A reviewed change of owner or translation requires updating the corresponding table row and its evidence digest.

To move another queued challenge, inspect its index row and its local callers, move the file to the required path, and add a `place` decision. Then rerun the audit and query Lake for the moved module. A new topic can point to a reviewed file without creating another source or forwarding import. [Placement decisions](decisions.tsv)
