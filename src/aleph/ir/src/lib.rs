//! Production Rust for the Aleph IR application in `omega_engine_one_aleph_ir`.
//!
//! AuthorityEffect: None.
//!
//! `display` joins component text with `.` and forgets quoting.
//! `parent` drops the last component and fixes the empty path.
//! The five-path witness is the finite check in
//! `atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/ComponentBoundary.lean`.
//! This crate does not score an MDL proxy and does not read Mathlib.

#![deny(unsafe_code)]

pub mod expr;
pub mod outcome;
pub mod store;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Component {
    Plain(String),
    Quoted(String),
}

impl Component {
    pub fn plain(text: impl Into<String>) -> Self {
        Self::Plain(text.into())
    }

    pub fn quoted(text: impl Into<String>) -> Self {
        Self::Quoted(text.into())
    }

    pub fn text(&self) -> &str {
        match self {
            Self::Plain(text) | Self::Quoted(text) => text,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ModulePath {
    components: Vec<Component>,
}

impl ModulePath {
    pub fn new(components: Vec<Component>) -> Self {
        Self { components }
    }

    pub fn components(&self) -> &[Component] {
        &self.components
    }

    pub fn display(&self) -> String {
        self.components
            .iter()
            .map(Component::text)
            .collect::<Vec<_>>()
            .join(".")
    }

    pub fn parent(&self) -> Self {
        let end = self.components.len().saturating_sub(1);
        Self {
            components: self.components[..end].to_vec(),
        }
    }
}

pub fn witness_paths() -> [ModulePath; 5] {
    [
        ModulePath::new(vec![]),
        ModulePath::new(vec![Component::plain("A")]),
        ModulePath::new(vec![Component::plain("A"), Component::plain("B")]),
        ModulePath::new(vec![
            Component::plain("A"),
            Component::plain("B"),
            Component::plain("C"),
        ]),
        ModulePath::new(vec![Component::plain("A"), Component::quoted("B.C")]),
    ]
}

pub fn display_class_count(paths: &[ModulePath]) -> usize {
    let mut seen = Vec::new();
    for path in paths {
        let display = path.display();
        if !seen.contains(&display) {
            seen.push(display);
        }
    }
    seen.len()
}

pub fn stable(left: &ModulePath, right: &ModulePath) -> bool {
    let bound = left.components.len().max(right.components.len());
    let mut left = left.clone();
    let mut right = right.clone();
    for _ in 0..=bound {
        if left.display() != right.display() {
            return false;
        }
        left = left.parent();
        right = right.parent();
    }
    true
}

pub fn stable_class_count(paths: &[ModulePath]) -> usize {
    let mut parent: Vec<usize> = (0..paths.len()).collect();
    fn find(parent: &mut [usize], mut index: usize) -> usize {
        while parent[index] != index {
            parent[index] = parent[parent[index]];
            index = parent[index];
        }
        index
    }
    for i in 0..paths.len() {
        for j in (i + 1)..paths.len() {
            if stable(&paths[i], &paths[j]) {
                let left = find(&mut parent, i);
                let right = find(&mut parent, j);
                parent[left] = right;
            }
        }
    }
    let mut roots = Vec::new();
    for i in 0..paths.len() {
        let root = find(&mut parent, i);
        if !roots.contains(&root) {
            roots.push(root);
        }
    }
    roots.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn five_paths_have_four_displays_and_five_stable_classes() {
        let paths = witness_paths();
        assert_eq!(display_class_count(&paths), 4);
        assert_eq!(stable_class_count(&paths), 5);
    }

    #[test]
    fn quoted_component_is_the_only_display_collision_and_parent_splits_it() {
        let paths = witness_paths();
        let abc = &paths[3];
        let quoted = &paths[4];
        assert_eq!(abc.display(), "A.B.C");
        assert_eq!(quoted.display(), abc.display());
        assert_eq!(abc.parent().display(), "A.B");
        assert_eq!(quoted.parent().display(), "A");
        assert!(!stable(abc, quoted));
        for i in 0..paths.len() {
            for j in (i + 1)..paths.len() {
                let same_display = paths[i].display() == paths[j].display();
                let collision = (i, j) == (3, 4);
                assert_eq!(same_display, collision);
                assert!(!stable(&paths[i], &paths[j]));
            }
        }
    }

    #[test]
    fn empty_path_is_fixed_by_parent() {
        let empty = &witness_paths()[0];
        assert_eq!(empty.display(), "");
        assert_eq!(empty.parent(), *empty);
    }
}
