--- yaml
title: prompt_l018
file_name: prompt_l018.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 181887f9554fdc2556ab6ae6fa9705fae9a669892b6260cd077f66859c067ee5
version: 2
---
# Lambda 018: Hooke's Law (Spring Restoring Force)

## Problem Statement

Write a Rust function that computes the 1D restoring force of an ideal spring according to Hooke's Law: `F_x = -k * x`.

The function signature should be:

```rust
pub fn calculate_spring_force(spring_constant: f64, displacement: f64) -> Result<f64, &'static str>
```

## Constraints
- The spring constant `k` must be strictly non-negative (`>= 0.0`).
- If `k < 0.0`, return an `Err("Spring constant cannot be negative.")`.
- Otherwise return `Ok(F_x)`. Note the negative sign representing the restoring direction.
