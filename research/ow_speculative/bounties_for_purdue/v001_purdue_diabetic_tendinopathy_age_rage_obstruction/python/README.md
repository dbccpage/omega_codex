--- yaml
title: readme
file_name: README.md
file_location: ~/anomalon_kernel/docs/research/lambdas/archive/purdue_lambda/v001_purdue_diabetic_tendinopathy_age_rage_obstruction/python/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 0ff472c5ae1195170b017d4841de5b1faab1173bbb20bc619912928ec9827c4f
version: 1
---
# Purdue-001 Crystal: Single Obstruction Theory -- Diabetic Tendinopathy

Computational model formalizing Carroll Lab (Purdue University) findings on AGE-RAGE
signaling vs. cross-linking in diabetic tendon pathology, using Single Obstruction
Theory (SOT) with presheaf state spaces.

## Files

| File | Purpose |
|------|---------|
| `purdue_001_crystal.py` | Main module: SOT models, obstruction computation, report generator |
| `test_purdue_001_crystal.py` | 47 tests covering all code paths (100% coverage) |

## Running the Tests

### Option A: On Your Computer (Windows)

You need Python 3.10+ installed. If you don't have it:

1. Download Python from <https://www.python.org/downloads/> (click the big yellow button)
2. **During install, check "Add Python to PATH"** -- this is important
3. Open a terminal (press `Win+R`, type `cmd`, press Enter)

Then run these commands once to install the test tools:

```
pip install pytest pytest-cov
```

Now navigate to this folder and run the tests:

```
cd C:\Users\a343o\source\repos\anomalon\anomalon_kernel\docs\research\lambdas\purdue_lambda\python
pytest test_purdue_001_crystal.py -v
```

To see the coverage report (which lines are tested):

```
pytest test_purdue_001_crystal.py -v --cov=purdue_001_crystal --cov-report=term-missing
```

You should see:

```
Name                    Stmts   Miss  Cover   Missing
-----------------------------------------------------
purdue_001_crystal.py     123      0   100%
-----------------------------------------------------
TOTAL                     123      0   100%
============================= 47 passed ======================
```

To generate an HTML coverage report you can open in a browser:

```
pytest test_purdue_001_crystal.py --cov=purdue_001_crystal --cov-report=html
```

Then open `htmlcov/index.html` in your browser -- it highlights every line green (covered)
or red (missed).

### Option B: In VSCode (Recommended for Beginners)

1. Install [Visual Studio Code](https://code.visualstudio.com/)
2. Install the **Python extension** (click Extensions icon on the left sidebar, search "Python", install the one by Microsoft)
3. Open this folder in VSCode: `File > Open Folder` and navigate to:
   ```
   C:\Users\a343o\source\repos\anomalon\anomalon_kernel\docs\research\lambdas\purdue_lambda\python
   ```
4. Open the built-in terminal: `Terminal > New Terminal` (or press `` Ctrl+` ``)
5. Install dependencies in the terminal:
   ```
   pip install pytest pytest-cov
   ```
6. **Run tests from the Testing panel:**
   - Click the beaker icon in the left sidebar (Testing)
   - Click "Configure Python Tests"
   - Select "pytest"
   - Select the current folder (`.`)
   - Green play buttons will appear next to each test -- click to run individually or click "Run All Tests" at the top

7. **Run tests from the terminal** (same commands as Option A):
   ```
   pytest test_purdue_001_crystal.py -v --cov=purdue_001_crystal --cov-report=term-missing
   ```

### Option C: Online (No Install Required)

If you cannot install Python locally, you can run the tests in a free online environment:

1. Go to [Google Colab](https://colab.research.google.com/)
2. Create a new notebook
3. Upload both files: click the folder icon on the left, then the upload button, and upload:
   - `purdue_001_crystal.py`
   - `test_purdue_001_crystal.py`
4. In a code cell, run:
   ```python
   !pip install pytest pytest-cov
   !cd /content && pytest test_purdue_001_crystal.py -v --cov=purdue_001_crystal --cov-report=term-missing
   ```

Alternatively, use [Replit](https://replit.com/):
1. Create a new Python Repl
2. Upload both `.py` files
3. In the Shell tab, run the same pytest command

## Running the Main Script

To generate the SOT analysis report (separate from tests):

```
python purdue_001_crystal.py
```

This produces a Markdown report at:
`content/content_academic_publications/001_single_obstruction_theory/drafts/example_4_tendon_biology.md`

## What the Tests Cover

| Test Class | Tests | What It Verifies |
|------------|-------|------------------|
| `TestStateDataclasses` | 3 | MolecularState, CellularState, TissueState construction |
| `TestSigmoidResponse` | 5 | Sigmoid dose-response: midpoint, extremes, overflow, custom range |
| `TestXLAnsatz` | 6 | Cross-linking model: molecular prediction, cell passthrough, tissue mechanics |
| `TestRAGEAnsatz` | 5 | RAGE signaling model: molecular, cell suppression, tissue mechanics |
| `TestL1Norm` | 5 | L1 norm: identity, known values, type mismatch error |
| `TestComputeObstructions` | 8 | Integration: full pipeline, key structure, core thesis (XL > RAGE obstruction) |
| `TestReportGenerator` | 7 | Report output: title, date, obstruction values, conclusion, formatting |
| `TestMain` | 2 | Entry point: file write success and OSError fallback |
| `TestConfig` | 5 | Configuration sanity: required keys, baseline values, sign constraints |
| `TestMainGuard` | 1 | `if __name__ == '__main__'` block execution |

**Total: 47 tests, 100% line coverage (123/123 statements)**
