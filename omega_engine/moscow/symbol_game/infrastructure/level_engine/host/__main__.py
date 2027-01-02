import runpy

raise SystemExit(runpy.run_module(
    "omega_engine_pfp.infrastructure.level_engine.host.ports",
    run_name="__main__",
))
