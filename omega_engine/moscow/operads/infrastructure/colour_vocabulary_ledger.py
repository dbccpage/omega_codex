from __future__ import annotations

'An owner ledger for the operad colour vocabulary.\n\n`EPIC-OE-OEWAS-RUST-001` stage **M0** is a claim and owner ledger: freeze the\nPython and Rust surfaces, classify what is canonical against what is a\nduplicate, and "identify duplicate models, encoders, receipts, and lifecycle\nlabels." Its acceptance matrix opens with the ten colours, whose decisive\nmutation is *"reorder, omit, or add one colour"*.\n\nThe vocabulary is declared in more than one place, and the code already knows\nit. `omega_oewas/src/model.rs` carries this above `ADMITTED_COLOURS`:\n\n    This is the single vocabulary. `omega_engine_operads`\n    carries it twice more (a domain tuple and the machine registry\n    `.agents/operad/operad_signature.json`); those three drifted apart once,\n    dropping `Contract` and `Diagram`, which silently changed the arity of\n    sixteen admitted skills. Keep all four in step.\n\nThat comment records a real incident and states a real obligation. **Nothing\nenforces it.** No test compares the declarations, so the next drift would be\nfound the way the last one was.\n\nThe measurement that followed was historical: five declaration sites, a Rust\ncomment that said four, and hand agreement among those five. That tree is gone.\n\nOn 2026-10-05, `RUST_MODEL` is `MISSING` and `NONCLAIM`. `rust_model_status`\nreports that standing and does not open the file. `read_rust_colours` and\n`read_claimed_site_count` refuse with `NONCLAIM` rather than returning an empty\ncolour set. The site-count sentence in the missing comment is `UNVERIFIED`.\n`.agents/operad/` is `HISTORICAL` and absent. This module does not recreate it\nand does not create `omega_oewas`. A missing site stays on the record. The\nsites that remain are not a closed owner set.\n\nThis ledger still compares declarations it can read, so a colour drift fails a\ntest rather than sixteen skills. It counts present declarations against the\nnumber a present Rust comment claims. It does not choose an owner.\n\nA distinction the ledger keeps, because M0 asks for it: a site that *declares*\nthe vocabulary is not the same as one that *uses* it. The historical consumer\n`.agents/operad/agent_capability_slices.json` named colours and declared none\nof them. That path is now `HISTORICAL` and absent. Counting a consumer as a\ndeclaration would inflate the duplication; dropping a missing path would make\nthe remainder look consistent.\n\n**This ledger does not choose an owner.** Epic section 4 says an ADR must select\none, and section 9 lists that decision as an open obligation. Picking one here\nwould be this pipeline making a governance decision it has no standing to make.\nWhat it reports is that the decision is unmade and that five sites are\nconsequently peers.\n\n`AuthorityEffect: None`.\n'
import ast
import json
import re
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from .colour_vocabulary_ledger_support import CANONICAL_ORDER
from .colour_vocabulary_ledger_support import RUST_MODEL
from .path_claim import PathClaim
from .colour_vocabulary_ledger_support import rust_model_status
from .colour_vocabulary_ledger_support import _refuse_missing_rust_model
from .colour_vocabulary_ledger_support import PLANAR_SUBSTITUTION
from .colour_vocabulary_ledger_support import OPERAD_COLOURS_MODULE
from .colour_vocabulary_ledger_support import OPERAD_SIGNATURE
from .colour_vocabulary_ledger_support import BULK_INGEST
from .colour_vocabulary_ledger_support import CAPABILITY_SLICES
from .colour_vocabulary_ledger_support import NUMBER_WORDS
from .ledger_error import LedgerError
from .site_role import SiteRole
from .vocabulary_site import VocabularySite
from .colour_vocabulary_ledger_support import _string_constants
from .colour_vocabulary_ledger_support import _python_string_collection
from .colour_vocabulary_ledger_support import read_rust_colours
from .colour_vocabulary_ledger_support import read_claimed_site_count
from .colour_vocabulary_ledger_support import find_declaration_sites
from .colour_vocabulary_ledger_support import find_consumers
from .colour_vocabulary_ledger_support import disagreements
from .owner_ledger import OwnerLedger
from .colour_vocabulary_ledger_support import build_ledger
from .colour_vocabulary_ledger_support import _EXPORTS as __all__
