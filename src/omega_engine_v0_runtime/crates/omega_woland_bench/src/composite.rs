//! T9a composites: prompts holding marked sub-prompts, some seen before.
//!
//! AuthorityEffect: None. A composite has no key of its own; each part is an
//! instance with its own sealed key. Seen parts are byte-equal to instance
//! texts of the `reuse_from` test; fresh parts are new clean instances
//! registered under the test name `<composite test>/part`.
use crate::disguise::{render, Instance};
use crate::instance::{generate_sign, RenderPlan};
use crate::manifest::{public, Phase1Spec, PublicInstance, TestKind};
use crate::seed::SeedStream;
use crate::BenchError;

/// Seen parts per composite, then one fresh part.
pub const SEEN_PARTS: usize = 2;

pub fn part_test_name(test: &str) -> String {
    format!("{test}/part")
}

pub fn composite_text(parts: &[&str]) -> String {
    parts
        .iter()
        .enumerate()
        .map(|(i, text)| format!("Part {}:\n{}", i + 1, text))
        .collect::<Vec<_>>()
        .join("\n\n")
}

/// Split a composite text back into its marked parts (T9a: the generator
/// marks the split, so the host splits it without a model).
pub fn split_parts(text: &str, count: usize) -> Result<Vec<String>, BenchError> {
    let mut parts = Vec::with_capacity(count);
    let mut rest = text;
    for i in 1..=count {
        let header = format!("Part {i}:\n");
        rest = rest
            .strip_prefix(&header)
            .ok_or_else(|| BenchError::new("COMPOSITE_INVALID", format!("missing {header:?}")))?;
        let next = format!("\n\nPart {}:\n", i + 1);
        let end = if i == count { rest.len() } else {
            rest.find(&next).ok_or_else(|| BenchError::new("COMPOSITE_INVALID", format!("missing part {}", i + 1)))?
        };
        parts.push(rest[..end].to_string());
        rest = &rest[end..];
        if i < count {
            rest = &rest[2..];
        }
    }
    Ok(parts)
}

pub fn build_composites(
    spec: &Phase1Spec,
    built: &[(PublicInstance, Option<Instance>)],
) -> Result<Vec<(PublicInstance, Option<Instance>)>, BenchError> {
    let mut out = Vec::new();
    for test in &spec.order {
        let Some(t) = spec.tests.get(test) else { continue };
        if t.kind != TestKind::Composite {
            continue;
        }
        let source = t
            .reuse_from
            .as_ref()
            .ok_or_else(|| BenchError::new("SPEC_INVALID", format!("{test} needs reuse_from")))?;
        let seen: Vec<&PublicInstance> = built.iter().map(|(p, _)| p).filter(|p| &p.test == source).collect();
        if seen.len() < SEEN_PARTS {
            return Err(BenchError::new("SPEC_INVALID", format!("{source} has too few instances to reuse")));
        }
        for k in 0..t.count {
            let s = SeedStream::new(spec.seed, &format!("omega_woland_bench.composite:{test}:{k}")).next_u64();
            let size = spec.sizes[k as usize % spec.sizes.len()];
            let a = seen[(2 * k as usize) % seen.len()];
            let b = seen[(2 * k as usize + 1) % seen.len()];
            let plan = generate_sign(s, size, size / 2, k % 2 == 0)?;
            let fresh = render(&RenderPlan::Sign { plan, defect: None }, a.disguise, s)?;
            let fresh_public = public(&part_test_name(test), k, size, &fresh);
            let mut parts = vec![a.clone(), b.clone(), fresh_public.clone()];
            SeedStream::new(s, "omega_woland_bench.composite.order").shuffle(&mut parts);
            let texts: Vec<&str> = parts.iter().map(|p| p.text.as_str()).collect();
            let text = composite_text(&texts);
            let id = format!("cmp-{}", &crate::manifest::sha256_hex(text.as_bytes())[..16]);
            out.push((fresh_public, Some(fresh)));
            out.push((
                PublicInstance {
                    id,
                    test: test.clone(),
                    index: k,
                    disguise: a.disguise,
                    text,
                    size,
                    cycle_rank: 0,
                    parts: parts.iter().map(|p| p.id.clone()).collect(),
                },
                None,
            ));
        }
    }
    Ok(out)
}
