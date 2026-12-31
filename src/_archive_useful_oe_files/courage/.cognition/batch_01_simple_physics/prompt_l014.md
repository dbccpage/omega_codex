--- yaml
title: prompt_l014
file_name: prompt_l014.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 32f1e7f8de943036bc20968c69e3193c90dddea0ea95a86c1cc0a603a563784f
version: 2
---
# Lambda 014: Newton's Law of Universal Gravitation

## Problem Statement

Write a Rust function that computes the magnitude of the gravitational force between two point masses using Newton's law: `F = G * (m1 * m2) / r^2`.

The function signature should be:

```rust
pub fn calculate_gravitational_force(mass1: f64, mass2: f64, distance: f64) -> Result<f64, &'static str>
```

## Constraints
- Use the gravitational constant `G = 6.67430e-11`.
- Masses are strictly positive `> 0.0`.
- If `distance` is `0.0`, return an `Err("Distance cannot be zero.")`.
- Otherwise return `Ok(F)`.
