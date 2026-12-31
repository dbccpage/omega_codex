--- yaml
title: prompt_l006
file_name: prompt_l006.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 5775040218ca864af4a2c662b34292f4d963c01ece1b54f05501b99f10a34869
version: 2
---
# Lambda 006: Vector Component Resolution

## Problem Statement

Write a Rust function that resolves a 2D vector's magnitude and angle (in radians) into its Cartesian `x` and `y` components.

The function signature should be:

```rust
pub fn resolve_vector(magnitude: f64, angle_radians: f64) -> (f64, f64)
```

## Constraints
- Return a tuple `(x, y)`.
- Use the standard `f64::cos` and `f64::sin` methods.
- The magnitude is always non-negative.
