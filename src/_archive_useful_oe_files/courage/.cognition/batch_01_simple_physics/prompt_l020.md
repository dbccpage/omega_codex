--- yaml
title: prompt_l020
file_name: prompt_l020.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: ebac3a61ce6ea72aa706e6f93e36e23df56f6256f47ffb6d85121b4a4850d2df
version: 2
---
# Lambda 020: Mass-Energy Equivalence

## Problem Statement

Write a Rust function that calculates the rest mass energy given a particle's mass in kilograms using Einstein's relation: `E = mc^2`.

The function signature should be:

```rust
pub fn calculate_rest_energy(mass_kg: f64) -> Result<f64, &'static str>
```

## Constraints
- Use the speed of light `c = 299792458.0` (m/s).
- Mass must be strictly non-negative (`>= 0.0`).
- If `mass_kg < 0.0`, return an `Err("Mass cannot be negative.")`.
- Otherwise return `Ok(E)` in Joules.
