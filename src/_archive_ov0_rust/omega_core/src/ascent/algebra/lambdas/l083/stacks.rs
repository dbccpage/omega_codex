//! # L083 — Stacks & ∞-Stacks
//! status: Coal
//! A stack: sheaf of groupoids (= sheaf of 1-truncated ∞-groupoids).
//! ∞-stacks: sheaves of ∞-groupoids on a site.
//! Used in derived algebraic geometry and BRST/BV formalism.
//! Tower: down → l082 (sheaves), l072 (∞-groupoids), up → l171 (derived geometry)

/// A groupoid: a category where every morphism is invertible.
#[derive(Debug)]
pub struct Groupoid {
    pub objects: Vec<usize>,
    pub morphisms: Vec<(usize, usize, String)>,
}
impl Groupoid {
    pub fn has_inverse(&self, src: usize, tgt: usize) -> bool {
        self.morphisms
            .iter()
            .any(|(s, t, _)| *s == tgt && *t == src)
    }
    pub fn is_connected(&self) -> bool {
        if self.objects.is_empty() {
            return true;
        }
        let first = self.objects[0];
        self.objects.iter().all(|&o| {
            o == first
                || self
                    .morphisms
                    .iter()
                    .any(|(s, t, _)| (*s == first && *t == o) || (*s == o && *t == first))
        })
    }
}

/// BG: the classifying stack of group G. A G-torsor over X is a map X → BG.
pub fn classifying_stack_description(group_name: &str) -> String {
    format!(
        "B{}: classifying stack for {}-torsors",
        group_name, group_name
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_groupoid_connected() {
        let g = Groupoid {
            objects: vec![0, 1],
            morphisms: vec![(0, 1, "f".into()), (1, 0, "f_inv".into())],
        };
        assert!(g.is_connected());
    }
}
