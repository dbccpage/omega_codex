# Upstream OpenAI Lean sources

The graph draws on 216 OpenAI sources. The flat package keeps 214 of them. The two import-only relays, `Common.lean` and `Foundations.lean`, are recorded under `retired` in the source map. Their former consumers now import Mathlib directly. The checkpoint also uses [BinaryCoordinates.lean](../../BinaryCoordinates.lean) for its pack/unpack round trip.

The 217 originals come from revision `3344da59991ed94f9ba711217b29c1d760badfa6`. The source map gives the current filename, original and current SHA-256, and upstream location. [Upstream Lean tree](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean) · [Apache License 2.0](LICENSE) · [Source map](../../flat_sources.json)

The math package also retains OpenAI’s comparator inputs, dependency patches and adapted modules. Individual files can credit other authors and specify terms for particular portions. The parent register links those notices and the separately maintained placement review. [Third-party attributions](../README.md) · [Math package provenance](../../math/README.md) · [Comparator placement review](../../math/placement/README.md)
