# Local CI images for omega_codex. Three small targets instead of one big one:
#
#   docker build --target py   -t omega-ci:py   scripts/local_ci   # ~ +60 MB over python:3.12-slim
#   docker build --target lean -t omega-ci:lean scripts/local_ci   # + Lean 4.33.0 (~1.2 GB)
#   docker build --target rust -t omega-ci:rust scripts/local_ci   # + Rust 1.99.0 minimal (~0.6 GB)
#
# run.ps1 builds a target only the first time a change needs it. No Mathlib, no elan,
# no GitHub runner agent: the repo pins Lean 4.33.0 and uses core Lean only.

# Same base you already have locally (python:3.12-slim, Debian bookworm), pinned by digest.
FROM python:3.12-slim@sha256:5e2bdb1b0d542d5039cffb8181c65930093949194a65c365dfb1b0fe13a4fa5b AS py
RUN apt-get update \
 && apt-get install -y --no-install-recommends git ca-certificates curl zstd \
 && rm -rf /var/lib/apt/lists/* \
 && pip install --no-cache-dir pytest numpy \
 && git config --system --add safe.directory '*' \
 && ln -s /usr/local/bin/python3 /usr/local/bin/python || true
COPY select_checks.py ci_entry.py /opt/omega-ci/
WORKDIR /work
ENTRYPOINT ["python3", "/opt/omega-ci/ci_entry.py"]

# Lean: the exact release tarball the hosted workflow unpacks, no elan.
FROM py AS lean
ARG LEAN_VERSION=4.33.0
# Fill in after the first build prints it (run.ps1 -PinLean), so later builds are byte-checked.
ARG LEAN_SHA256=""
RUN curl --retry 5 --retry-all-errors -fsSL -o /tmp/lean.tar.zst \
      "https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/lean-${LEAN_VERSION}-linux.tar.zst" \
 && echo "lean tarball sha256: $(sha256sum /tmp/lean.tar.zst | cut -d' ' -f1)" \
 && if [ -n "$LEAN_SHA256" ]; then echo "$LEAN_SHA256  /tmp/lean.tar.zst" | sha256sum -c -; fi \
 && mkdir -p /opt/lean && tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean \
 && rm /tmp/lean.tar.zst
# Possible later trim (measure first, after one green run): the static libs in
# /opt/lean/lib/lean/*.a are only needed to link native executables, which this repo does not build.
ENV PATH="/opt/lean/bin:${PATH}"

# Rust: minimal profile (rustc + cargo + std), no docs, no clippy/rustfmt.
FROM py AS rust
ARG RUST_VERSION=1.99.0
ENV RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo PATH="/opt/cargo/bin:${PATH}"
RUN curl --proto '=https' --tlsv1.2 -fsSL https://sh.rustup.rs \
      | sh -s -- -y --profile minimal --default-toolchain "${RUST_VERSION}" --no-modify-path \
 && rm -rf /opt/rustup/downloads /opt/rustup/tmp
