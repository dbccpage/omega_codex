"""Run the Omega Codex paper CLI through the research operations path."""

from runpy import run_module

if __name__ == "__main__":
    run_module("apps.codex_papers", run_name="__main__", alter_sys=True)
