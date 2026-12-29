from __future__ import annotations

"""Isolated candidate checkouts and exact-commit GitHub PR delivery."""
import fnmatch
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path, PurePosixPath
from omega_engine_operations.use_cases.packaging.sync_cross_host_skills import HOST_SKILL_ROOTS
from omega_engine.moscow.operads.domain.autopoiesis.learning import LearningBlocked, artifact_text_digest
from .git_learning_support import command
from .git_learning_support import safe_path
from .git_learning_support import git_blob
from .git_learning_workspace import GitLearningWorkspace
from .git_hub_learning_publisher import GitHubLearningPublisher
