# Finding MUB proofs in a personal Lean collection

Start with names distinctive enough to survive a move between projects. Then search declarations inside every `.lean` file. Some of the strongest results live in files called `Main.lean`, `Bounds.lean` or `SourceChecks.lean`.

| Look for these files or families | Search inside files for these declarations |
| --- | --- |
| `DitaTorus.lean`, `DitaTorus/Seeds.lean`, `DitaTorus/Tiles0.lean` through `Tiles7.lean` | `six_seed_neighborhood_gap`, `six_seed_no_common_vector`, `gauge_cover_gap` |
| `MubTaoLaurent.lean`, `SzollosiLaurentPairing.lean`, `SzollosiTwoCirculant.lean`, `Conjecture2GeneralMechanization.lean` | `tao_all_balanced_masks`, `balanced_monomial_pairing`, `bottom_exponent_odd`, `tao_spectrum` |
| `MubOpenAIBridge.lean`, `MUBSix.lean`, `Bounds.lean`, `ThreeBases.lean` | `OpenAIFamilyBound`, `fourier_and_family_bound`, `family_size_le_five`, `three_mutually_unbiased_bases` |
| `HadamardCubeFiber.lean`, `CubeFibers.lean`, `QuaternionicMUB6.lean` | `rowRatio_cubeFiber_sum_zero`, `six_entry_histograms`, `within_basis_gram`, `between_basis_norm` |
| `MubPrimePowerOddCharacteristic.lean`, `FiniteQM.lean`, `SourceChecks.lean` | `MubPrimePower`, `mub_family`, `mub_line_overlap`, `tao_spectrum` |

Names also occur as Diţă, Diță, Dita, Szöllősi, Szollosi, Haagerup, Karlsson, Matolcsi, Zauner, Tao, and “mutually unbiased bases.” The [scanner](find_mub_sources.py) folds diacritics and case. It checks declarations, names, text and enclosing directories, including ZIP members if requested. It emits a UTF-8 TSV with one evidence line per hit. The local Windows tree is outside this cloud checkout.

In PowerShell, adjust the first path to your download and run this from any writable directory.

```powershell
$scanner = Join-Path $env:USERPROFILE 'Downloads\find_mub_sources.py'
$root = 'C:\Users\a343o\source\repos\_genesis_lean'
py -3 $scanner $root --archives --output .\mub-hits.tsv
```

For a quick PowerShell-only search, use the same root.

```powershell
Get-ChildItem -LiteralPath $root -Recurse -File -Filter *.lean |
  Select-String -SimpleMatch -List -Pattern 'six_seed_neighborhood_gap','balanced_monomial_pairing','rowRatio_cubeFiber_sum_zero','fourier_and_family_bound','three_mutually_unbiased_bases' |
  Select-Object Path,LineNumber
```

## Tracing the upstream solutions

At OpenAI revision `3344da59991ed94f9ba711217b29c1d760badfa6`, overview entry 266 points to the MUB project. `ComparatorChallenges/MUBSix.lean` and `ComparatorChallenges/HadamardCubeFiber.lean` are challenge statements with a final placeholder. In the same tree, the implemented proofs have different paths. The `OAI/Analysis/MutuallyUnbiased/` subtree contains 3,386 Lean sources, and `OAI/LinearAlgebra/Hadamard/` contains nine. Keep their Lean 4.34.1 and pinned Mathlib separate from Omega’s core-only 4.33.0 environment. [Overview entry](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/overview.tex#L627) · [Upstream scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/266.md)

| Implemented result | Upstream source |
| --- | --- |
| Fourier vanishing for the permuted balanced charge on non-Tao order-six complex Hadamards; every attainable family in that model has size at most five. | [Main theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/MutuallyUnbiased/Main.lean#L22-L29) · [Family bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/MutuallyUnbiased/Results/Bounds.lean#L17-L34) |
| Existence of three bases, by a tensor construction. | [ThreeBases](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/MutuallyUnbiased/Bases/ThreeBases.lean#L8) |
| Row-ratio sum on a prescribed cube fiber vanishes when both the matrix and its entrywise square are Hadamard, rows are distinct and every cube has one of two distinct values. | [Cube-fiber theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/Hadamard/CubeFibers.lean#L172-L178) |

The separate computer-assisted paper settles the maximum at three under its stated arithmetic and compiler conditions. Search by title as well as by comparator name. [Theorem 1.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/build/sections/introduction.tex#L13-L18)

The [Omega formal home](../../fm/lean/mub/README.md) lists the checked library, and the [historical inventory](inventory.tsv) includes the Diţă dependency set, the TFQM modules, solutions and historical deposits. `fm/lean/mub/Mub6.lean` has 180 direct imports. The separately registered `DitaTorus` target has its own source-bound receipt. [Diţă receipt](../../dag/derivations/integration/dita_torus_replay/DitaTorus.relocated.json)
