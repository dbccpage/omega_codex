from __future__ import annotations

"""Checked realization of the existing native normal form, not a second wire.

The model preserves provenance as well as the colour/schema typing projection.
It binds an actual native response to its inventory and ordered request before
host effects. The Lean decoder formalizes this JSON model; neither this check
nor its hashes constitute a proof of the Rust compiler or a remote signature.
"""
from dataclasses import dataclass, replace
import hashlib
import json
from .operad_realization_v1_support import PROFILE
from .operad_realization_v1_support import PLANAR
from .operad_realization_v1_support import REINDEXED
from .model_binding_error import ModelBindingError
from .operad_realization_v1_support import canonical
from .operad_realization_v1_support import sha
from .operad_realization_v1_support import canonical_id
from .operad_realization_v1_support import _equal
from .operad_realization_v1_support import _port
from .operad_realization_v1_support import _operation
from .operad_realization_v1_support import _request_model
from .native_model_binding import NativeModelBinding
from .operad_realization_v1_support import realize_native_result
