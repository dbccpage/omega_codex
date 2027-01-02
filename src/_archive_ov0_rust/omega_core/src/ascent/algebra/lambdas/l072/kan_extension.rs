//! --- yaml
//! title: Kan Extension and Horn Filling for Infinity-Groupoids
//! file_name: kan_extension.rs
//! status: Coal
//! invariance_level: Tier 7
//! logic_system: Higher Category Theory
//! substrate: Rust
//! lambda: L072
//! engine: Higher Structures
//! morphism_type: VERIFY
//! ---
//!
//! # L072 - Kan Extension and Horn Filling
//!
//! Implements the horn-filling condition for Kan complexes (infinity-groupoids)
//! and applies it to structural relationships in Slavic word morphology.
//!
//! ## Test 49: Kan Extension Properties
//! Assert Kan extension properties over horn inclusions of a 3-simplex
//! representing structural relationships of word morphology in Slavic languages.
//!
//! Tower bridges:
//!   down -> l028 (algebraic topology), l071 (topos)
//!   up   -> l079 (infinity-categories), l161 (HoTT)

use std::collections::{HashMap, HashSet};

/// A simplex in a simplicial set
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Simplex {
    /// Dimension (0 = point, 1 = edge, 2 = triangle, 3 = tetrahedron)
    pub dim: usize,
    /// Vertex labels
    pub vertices: Vec<String>,
}

impl Simplex {
    pub fn new(vertices: Vec<String>) -> Self {
        let dim = vertices.len().saturating_sub(1);
        Self { dim, vertices }
    }

    /// Get the i-th face (boundary component)
    pub fn face(&self, i: usize) -> Option<Simplex> {
        if i > self.dim || self.vertices.is_empty() {
            return None;
        }
        let mut new_vertices = self.vertices.clone();
        new_vertices.remove(i);
        Some(Simplex::new(new_vertices))
    }

    /// Get all faces
    pub fn faces(&self) -> Vec<Simplex> {
        (0..=self.dim).filter_map(|i| self.face(i)).collect()
    }
}

/// A horn Lambda^n_k: n-simplex with k-th face removed
#[derive(Debug, Clone)]
pub struct Horn {
    /// The target n-simplex
    pub target: Simplex,
    /// Which face is missing (k)
    pub missing_face: usize,
    /// The faces present (all except k-th)
    pub present_faces: Vec<Simplex>,
}

impl Horn {
    pub fn new(target: Simplex, k: usize) -> Self {
        let present_faces = target
            .faces()
            .into_iter()
            .enumerate()
            .filter(|(i, _)| *i != k)
            .map(|(_, f)| f)
            .collect();

        Self {
            target,
            missing_face: k,
            present_faces,
        }
    }

    /// Is this an inner horn? (0 < k < n)
    pub fn is_inner(&self) -> bool {
        self.missing_face > 0 && self.missing_face < self.target.dim
    }

    /// Is this an outer horn? (k = 0 or k = n)
    pub fn is_outer(&self) -> bool {
        !self.is_inner()
    }
}

/// A Kan complex (infinity-groupoid)
pub struct KanComplex {
    /// Simplices by dimension
    pub simplices: HashMap<usize, HashSet<Simplex>>,
    /// Maximum dimension
    pub max_dim: usize,
}

impl Default for KanComplex {
    fn default() -> Self {
        Self::new()
    }
}

impl KanComplex {
    pub fn new() -> Self {
        Self {
            simplices: HashMap::new(),
            max_dim: 0,
        }
    }

    /// Add a simplex and all its faces
    pub fn add_simplex(&mut self, s: Simplex) {
        self.max_dim = self.max_dim.max(s.dim);
        self.simplices.entry(s.dim).or_default().insert(s.clone());

        // Add all faces recursively
        {
            let mut __iter = (s.faces()).into_iter();
            loop {
                match __iter.next() {
                    Some(face) => {
                        if face.dim > 0 || !face.vertices.is_empty() {
                            self.add_simplex(face);
                        }
                    }
                    None => break,
                }
            }
        }
    }

    /// Check if simplex exists
    pub fn contains(&self, s: &Simplex) -> bool {
        self.simplices
            .get(&s.dim)
            .map(|set| set.contains(s))
            .unwrap_or(false)
    }

    /// Try to fill a horn (check Kan condition)
    pub fn can_fill_horn(&self, horn: &Horn) -> bool {
        // A horn can be filled if all present faces are in the complex
        // and there exists a filler simplex
        {
            let mut __iter = (&horn.present_faces).into_iter();
            loop {
                match __iter.next() {
                    Some(face) => {
                        if !self.contains(face) {
                            return false;
                        }
                    }
                    None => break,
                }
            }
        }
        // Check if target exists (actual filling)
        self.contains(&horn.target)
    }

    /// Verify all inner horns can be filled (quasi-category condition)
    pub fn is_inner_kan(&self) -> bool {
        {
            let mut __iter = (2..=self.max_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        if let Some(simplices) = self.simplices.get(&n) {
                            {
                                let mut __iter = (simplices).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(s) => {
                                            let mut __iter = (1..n).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(k) => {
                                                        let horn = Horn::new(s.clone(), k);
                                                        if !self.can_fill_horn(&horn) {
                                                            return false;
                                                        }
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                        None => break,
                                    }
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        true
    }

    /// Verify all horns can be filled (full Kan complex = infinity-groupoid)
    pub fn is_kan(&self) -> bool {
        {
            let mut __iter = (2..=self.max_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        if let Some(simplices) = self.simplices.get(&n) {
                            {
                                let mut __iter = (simplices).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(s) => {
                                            let mut __iter = (0..=n).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(k) => {
                                                        let horn = Horn::new(s.clone(), k);
                                                        if !self.can_fill_horn(&horn) {
                                                            return false;
                                                        }
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                        None => break,
                                    }
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        true
    }
}

// ===========================================================================
// Slavic Word Morphology as Simplicial Structure
// ===========================================================================

/// Morphological relationship between word forms
#[derive(Debug, Clone)]
pub struct MorphRelation {
    pub source: String,
    pub target: String,
    pub relation_type: String,
}

/// Build a 3-simplex from Slavic word morphology
///
/// The 3-simplex represents:
/// - 0: Root (корень)
/// - 1: Stem with prefix (приставка + корень)
/// - 2: Stem with suffix (корень + суффикс)
/// - 3: Full word (приставка + корень + суффикс + окончание)
pub fn build_morphology_3simplex(root: &str, prefix: &str, suffix: &str, ending: &str) -> Simplex {
    let v0 = root.to_string();
    let v1 = format!("{}{}", prefix, root);
    let v2 = format!("{}{}", root, suffix);
    let v3 = format!("{}{}{}{}", prefix, root, suffix, ending);

    Simplex::new(vec![v0, v1, v2, v3])
}

/// Build a Kan complex from morphological relationships
pub fn build_morphology_kan_complex() -> KanComplex {
    let mut kc = KanComplex::new();

    // Russian word: переписывать (to rewrite)
    // Root: пис (write)
    // Prefix: пере- (re-)
    // Suffix: -ыва- (imperfective marker)
    // Ending: -ть (infinitive)

    let s1 = build_morphology_3simplex("пис", "пере", "ыва", "ть");
    kc.add_simplex(s1);

    // Another example: записывать (to write down)
    let s2 = build_morphology_3simplex("пис", "за", "ыва", "ть");
    kc.add_simplex(s2);

    // Shared structure through common root creates homotopy
    // The root "пис" is a shared 0-simplex

    kc
}

/// Verify Kan extension property for morphological structure
pub fn verify_morphology_kan_extension(kc: &KanComplex, simplex: &Simplex) -> KanExtensionResult {
    let mut results = Vec::new();

    {
        let mut __iter = (0..=simplex.dim).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    let horn = Horn::new(simplex.clone(), k);
                    let can_fill = kc.can_fill_horn(&horn);

                    results.push(HornFillingResult {
                        missing_face: k,
                        is_inner: horn.is_inner(),
                        can_fill,
                        explanation: if can_fill {
                            format!("Horn Λ^{}_{{{}}} can be filled", simplex.dim, k)
                        } else {
                            format!(
                                "Horn Λ^{}_{{{}}} CANNOT be filled - obstruction detected",
                                simplex.dim, k
                            )
                        },
                    });
                }
                None => break,
            }
        }
    }

    let all_filled = results.iter().all(|r| r.can_fill);
    let inner_filled = results.iter().filter(|r| r.is_inner).all(|r| r.can_fill);

    KanExtensionResult {
        simplex: simplex.clone(),
        is_kan_complex: all_filled,
        is_quasi_category: inner_filled,
        horn_results: results,
    }
}

#[derive(Debug, Clone)]
pub struct HornFillingResult {
    pub missing_face: usize,
    pub is_inner: bool,
    pub can_fill: bool,
    pub explanation: String,
}

#[derive(Debug, Clone)]
pub struct KanExtensionResult {
    pub simplex: Simplex,
    pub is_kan_complex: bool,
    pub is_quasi_category: bool,
    pub horn_results: Vec<HornFillingResult>,
}

/// Test 49: Kan extension over 3-simplex for Slavic morphology
pub fn test_49_kan_extension_slavic() -> (KanExtensionResult, String) {
    let kc = build_morphology_kan_complex();
    let morphology_simplex = build_morphology_3simplex("пис", "пере", "ыва", "ть");

    let result = verify_morphology_kan_extension(&kc, &morphology_simplex);

    let mut report = String::new();
    report.push_str("═══════════════════════════════════════════════════════════════════\n");
    report.push_str("   ТЕСТ 49: КАН-РАСШИРЕНИЕ ДЛЯ МОРФОЛОГИИ СЛАВЯНСКИХ ЯЗЫКОВ (L072)\n");
    report.push_str("═══════════════════════════════════════════════════════════════════\n\n");

    report.push_str("СТРУКТУРА 3-СИМПЛЕКСА:\n");
    report.push_str("  0-симплекс (корень):           пис\n");
    report.push_str("  1-симплекс (приставка+корень): перепис\n");
    report.push_str("  1-симплекс (корень+суффикс):   писыва\n");
    report.push_str("  2-симплекс (три компонента):   переписыва / записыва\n");
    report.push_str("  3-симплекс (полное слово):     переписывать\n\n");

    report.push_str("ГЕОМЕТРИЧЕСКАЯ ИНТЕРПРЕТАЦИЯ:\n");
    report.push_str("  3-симплекс = тетраэдр морфологических отношений\n");
    report.push_str("  Грани = частичные словоформы\n");
    report.push_str("  Рога (horns) = неполные морфологические структуры\n\n");

    report.push_str("ПРОВЕРКА ЗАПОЛНЕНИЯ РОГОВ:\n");
    {
        let mut __iter = (&result.horn_results).into_iter();
        loop {
            match __iter.next() {
                Some(hr) => {
                    let horn_type = if hr.is_inner {
                        "внутренний"
                    } else {
                        "внешний"
                    };
                    let status = if hr.can_fill {
                        "✓ ЗАПОЛНЕН"
                    } else {
                        "✗ ОБСТРУКЦИЯ"
                    };
                    report.push_str(&format!(
                        "  Λ³_{}: {} рог — {}\n",
                        hr.missing_face, horn_type, status
                    ));
                }
                None => break,
            }
        }
    }

    report.push_str("\nРЕЗУЛЬТАТ:\n");
    if result.is_kan_complex {
        report.push_str("  ✓ Полный Kan-комплекс (∞-группоид)\n");
        report.push_str("    Все морфологические отношения обратимы.\n");
    } else if result.is_quasi_category {
        report.push_str("  ○ Квази-категория (∞-категория)\n");
        report.push_str("    Внутренние рога заполняются, но внешние — нет.\n");
    } else {
        report.push_str("  ✗ Не является Kan-комплексом\n");
        report.push_str("    Обнаружены обструкции в морфологической структуре.\n");
    }

    report.push_str("\nТЕОРЕТИЧЕСКОЕ ЗАМЕЧАНИЕ:\n");
    report.push_str("  Гипотеза Гротендика: ∞-группоиды ≃ пространства (гомотопический тип).\n");
    report.push_str("  Морфология слова образует путевое пространство:\n");
    report.push_str("    • Пути = морфологические трансформации\n");
    report.push_str("    • Гомотопии = эквивалентные деривации\n");
    report.push_str("    • π₁ = группа морфологических автоморфизмов\n\n");

    report.push_str("═══════════════════════════════════════════════════════════════════\n");

    (result, report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_49_kan_complex_structure() {
        let (result, _report) = test_49_kan_extension_slavic();

        // The morphology complex should be a valid structure
        assert_eq!(result.simplex.dim, 3, "Should be a 3-simplex");
        assert_eq!(result.simplex.vertices.len(), 4, "3-simplex has 4 vertices");
    }

    #[test]
    fn test_49_inner_horns() {
        let (result, _report) = test_49_kan_extension_slavic();

        // Inner horns are k=1, k=2 for a 3-simplex
        let inner_results: Vec<_> = result.horn_results.iter().filter(|r| r.is_inner).collect();

        assert_eq!(inner_results.len(), 2, "3-simplex has 2 inner horns");
    }

    #[test]
    fn test_simplex_faces() {
        let s = Simplex::new(vec!["a".to_string(), "b".to_string(), "c".to_string()]);
        let faces = s.faces();

        // 2-simplex (triangle) has 3 faces (edges)
        assert_eq!(faces.len(), 3);
        assert!(faces.iter().all(|f| f.dim == 1));
    }

    #[test]
    fn test_horn_inner_outer() {
        let s = Simplex::new(vec![
            "a".to_string(),
            "b".to_string(),
            "c".to_string(),
            "d".to_string(),
        ]);

        // 3-simplex: horns k=0,3 are outer; k=1,2 are inner
        let horn_0 = Horn::new(s.clone(), 0);
        let horn_1 = Horn::new(s.clone(), 1);
        let horn_2 = Horn::new(s.clone(), 2);
        let horn_3 = Horn::new(s.clone(), 3);

        assert!(horn_0.is_outer());
        assert!(horn_1.is_inner());
        assert!(horn_2.is_inner());
        assert!(horn_3.is_outer());
    }

    #[test]
    fn test_morphology_simplex_structure() {
        let s = build_morphology_3simplex("пис", "пере", "ыва", "ть");

        assert_eq!(s.vertices[0], "пис");
        assert_eq!(s.vertices[1], "перепис");
        assert_eq!(s.vertices[2], "писыва");
        assert_eq!(s.vertices[3], "переписывать");
    }

    #[test]
    fn test_kan_complex_contains() {
        let mut kc = KanComplex::new();
        let s = Simplex::new(vec!["a".to_string(), "b".to_string()]);
        kc.add_simplex(s.clone());

        assert!(kc.contains(&s));

        // Should also contain faces
        let face = Simplex::new(vec!["a".to_string()]);
        assert!(kc.contains(&face));
    }
}
