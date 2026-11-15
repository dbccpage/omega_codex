# Local CI images for omega_codex. RETIRED runner (see README.md): not built since the
# Python entry points were replaced by Rust binaries. Three targets:
#
#   docker build --target py   -t omega-ci:py   operations/cicd/local_ci   # base: git, curl, zstd (old stage name)
#   docker build --target lean -t omega-ci:lean operations/cicd/local_ci   # + Lean 4.33.0 (~1.2 GB)
#   docker build --target rust -t omega-ci:rust operations/cicd/local_ci   # + Rust 1.99.0 minimal (~0.6 GB)
#
# run.ps1 builds a target only the first time a change needs it. No Mathlib, no elan,
# no GitHub runner agent: the repo pins Lean 4.33.0 and uses core Lean only.

# Debian bookworm, no Python. Not pinned by digest yet: pin it on the first build.
FROM debian:bookworm-slim AS py
RUN apt-get update \
 && apt-get install -y --no-install-recommends git ca-certificates curl zstd \
 && rm -rf /var/lib/apt/lists/* \
 && git config --system --add safe.directory /work/repo
# The entry point and the selector are the Rust binaries ci_entry (crate checks_g06) and
# select_checks (crate checks_g07), built on the host with
#   cargo build --release --manifest-path code/rust/Cargo.toml -p checks_g06 -p checks_g07
# and expected under /opt/omega-ci/bin.
WORKDIR /work
ENTRYPOINT ["/opt/omega-ci/bin/ci_entry"]

# Lean: the exact release tarball the hosted workflow unpacks, no elan.
FROM py AS lean
ARG LEAN_VERSION=4.33.0
# Recorded from the first download (2026-11-11); later builds are byte-checked against it.
ARG LEAN_SHA256="4b3fb03c29a1e0a253fb1d11f9bae3725f19a0dc6fc09b3ea16d2c9df3349e2c"
ENV PATH="/opt/lean/bin:${PATH}"
RUN curl --retry 5 --retry-all-errors -fsSL -o /tmp/lean.tar.zst \
      "https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/lean-${LEAN_VERSION}-linux.tar.zst" \
 && echo "lean tarball sha256: $(sha256sum /tmp/lean.tar.zst | cut -d' ' -f1)" \
 && echo "$LEAN_SHA256  /tmp/lean.tar.zst" | sha256sum -c - \
 && mkdir -p /opt/lean \
 && tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean \
 && rm /tmp/lean.tar.zst \
 && lean --version \
 && lake --version

# Rust: minimal profile (rustc + cargo + std), no docs, no clippy/rustfmt. The toolchain version
# is pinned; the rustup installer script itself is fetched unpinned (rustup verifies the
# toolchain components it downloads). Not yet built on this machine.
FROM py AS rust
ARG RUST_VERSION=1.99.0
ENV RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo PATH="/opt/cargo/bin:${PATH}"
RUN curl --proto '=https' --tlsv1.2 -fsSL https://sh.rustup.rs -o /tmp/rustup.sh \
 && sh /tmp/rustup.sh -y --profile minimal --default-toolchain "${RUST_VERSION}" --no-modify-path \
 && rm -rf /tmp/rustup.sh /opt/rustup/downloads /opt/rustup/tmp
