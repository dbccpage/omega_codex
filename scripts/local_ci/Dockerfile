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
 && pip install --no-cache-dir --no-deps \
      pytest==9.2.0 pluggy==1.7.0 iniconfig==2.3.1 packaging==26.3 numpy==2.5.4 \
 && git config --system --add safe.directory '*' \
 && ln -s /usr/local/bin/python3 /usr/local/bin/python || true
# run.ps1 mounts the checkout's scripts/local_ci over this path; the copy is only a fallback.
COPY select_checks.py ci_entry.py /opt/omega-ci/
WORKDIR /work
ENTRYPOINT ["python3", "/opt/omega-ci/ci_entry.py"]

# Lean: the exact release tarball the hosted workflow unpacks, no elan.
FROM py AS lean
ARG LEAN_VERSION=4.33.0
# Recorded from the first download (2026-11-11); later builds are byte-checked against it.
ARG LEAN_SHA256="4b3fb03c29a1e0a253fb1d11f9bae3725f19a0dc6fc09b3ea16d2c9df3349e2c"
RUN curl --retry 5 --retry-all-errors -fsSL -o /tmp/lean.tar.zst \
      "https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/lean-${LEAN_VERSION}-linux.tar.zst" \
 && echo "lean tarball sha256: $(sha256sum /tmp/lean.tar.zst | cut -d' ' -f1)" \
 && if [ -n "$LEAN_SHA256" ]; then echo "$LEAN_SHA256  /tmp/lean.tar.zst" | sha256sum -c -; fi \
 && mkdir -p /opt/lean \
 # The full release unpacks to 2.9 GB. This repo imports only Init (no `import Lean/Std/Lake`
 # anywhere under lean4/) and links no native executables, so skip, at extraction time:
 #   lib/lean/Lean, lib/lean/Std   compiler/meta and Std libraries (~1.6 GB), never imported here
 #   *.a                            static libs for native linking (~0.4 GB)
 #   *.ilean                        editor index files
 && tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean \
      --wildcards --exclude='*/lib/lean/Lean/*' --exclude='*/lib/lean/Std/*' \
      --exclude='*/lib/lean/Lean.*' --exclude='*/lib/lean/Std.*' \
      --exclude='*.a' --exclude='*.ilean' \
 && rm /tmp/lean.tar.zst \
 && lean --version
ENV PATH="/opt/lean/bin:${PATH}"

# Rust: minimal profile (rustc + cargo + std), no docs, no clippy/rustfmt. The toolchain version
# is pinned; the rustup installer script itself is fetched unpinned (rustup verifies the
# toolchain components it downloads). Not yet built on this machine.
FROM py AS rust
ARG RUST_VERSION=1.99.0
ENV RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo PATH="/opt/cargo/bin:${PATH}"
RUN curl --proto '=https' --tlsv1.2 -fsSL https://sh.rustup.rs \
      | sh -s -- -y --profile minimal --default-toolchain "${RUST_VERSION}" --no-modify-path \
 && rm -rf /opt/rustup/downloads /opt/rustup/tmp
