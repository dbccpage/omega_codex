--- yaml
title: prompt_l010
file_name: prompt_l010.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 176ef7b2aa79992daa8b6da2b359cc968c9cae79c9b371260a0b39efc760773f
version: 2
---
# Lambda 010: Linear Impulse

## Problem Statement

Write a Rust function that computes the 1D impulse delivered to an object, given the constant average force applied over a specified time duration. The formula is `J = F * Delta_t`.

The function signature should be:

```rust
pub fn calculate_impulse(average_force: f64, time_duration: f64) -> f64
```

## Constraints
- Time duration must be non-negative.
- Do not use external libraries.
