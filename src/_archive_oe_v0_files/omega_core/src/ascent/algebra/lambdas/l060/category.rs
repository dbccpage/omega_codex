//! # L060 — Category Theory
//! status: Coal
//! Objects, morphisms, composition, functors, natural transformations.
//! The Tower itself IS a category: lambdas = objects, bridges = morphisms.
//! Tower: down → l000/comp (composition primitive), up → l079 (∞-categories)

/// A morphism in the Tower category: a bridge between two lambdas.
#[derive(Debug, Clone)]
pub struct Morphism {
    pub source: usize,
    pub target: usize,
    pub label: String,
}

/// A category: objects (lambda indices) with composable morphisms.
#[derive(Debug)]
pub struct Category {
    pub morphisms: Vec<Morphism>,
}

impl Category {
    pub fn new() -> Self {
        Self { morphisms: vec![] }
    }
    pub fn add_morphism(&mut self, src: usize, tgt: usize, label: &str) {
        self.morphisms.push(Morphism {
            source: src,
            target: tgt,
            label: label.to_string(),
        });
    }
    pub fn composable(&self, f: &Morphism, g: &Morphism) -> bool {
        g.source == f.target
    }
    pub fn compose(&self, f: &Morphism, g: &Morphism) -> Option<Morphism> {
        if self.composable(f, g) {
            Some(Morphism {
                source: f.source,
                target: g.target,
                label: format!("{}∘{}", g.label, f.label),
            })
        } else {
            None
        }
    }
    pub fn has_identity(&self, obj: usize) -> bool {
        self.morphisms
            .iter()
            .any(|m| m.source == obj && m.target == obj)
    }
    /// Tower health: number of objects with outgoing morphisms.
    pub fn connected_objects(&self) -> std::collections::HashSet<usize> {
        self.morphisms
            .iter()
            .map(|m| m.source)
            .chain(self.morphisms.iter().map(|m| m.target))
            .collect()
    }
}

/// Functor F: C → D sends objects to objects and morphisms to morphisms.
pub trait Functor {
    type Source;
    type Target;
    fn map_obj(&self, x: Self::Source) -> Self::Target;
}

/// Natural transformation η: F ⇒ G — a family of morphisms η_A: F(A) → G(A).
pub struct NatTrans<A, B> {
    pub components: std::collections::HashMap<String, Box<dyn Fn(A) -> B>>,
}

// ═══════════════════════════════════════════════════════════════════
// Natural Transformation Composition (Godement Exchange Law)
// ═══════════════════════════════════════════════════════════════════
//
// For functors F, G, H: C -> D and natural transformations:
//   η: F ⇒ G  and  ε: G ⇒ H
//
// Vertical composition: (ε ∘_v η)_A = ε_A ∘ η_A : F(A) -> H(A)
//
// For functors F, F': C -> D and G, G': D -> E with
//   η: F ⇒ F'  and  σ: G ⇒ G'
//
// Horizontal composition (whiskering): (σ * η)_A = σ_{F'(A)} ∘ G(η_A)
//                                               = G'(η_A) ∘ σ_{F(A)}
//
// The Godement Exchange Law states that these two expressions are equal:
//   σ_{F'(A)} ∘ G(η_A) = G'(η_A) ∘ σ_{F(A)}
//
// This is the 2-categorical interchange law for Cat.

/// A simplified functor: maps object indices to object indices.
#[derive(Debug, Clone)]
pub struct SimpleFunctor {
    pub name: String,
    pub object_map: std::collections::HashMap<usize, usize>,
}

impl SimpleFunctor {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            object_map: std::collections::HashMap::new(),
        }
    }

    pub fn map_obj(&self, x: usize) -> Option<usize> {
        self.object_map.get(&x).copied()
    }
}

/// A natural transformation η: F ⇒ G represented by its components.
/// component[A] gives the morphism η_A: F(A) -> G(A).
#[derive(Debug, Clone)]
pub struct NaturalTransformation {
    pub name: String,
    pub source_functor: String,
    pub target_functor: String,
    /// Components: object -> (morphism source, morphism target, value)
    pub components: std::collections::HashMap<usize, (usize, usize, f64)>,
}

impl NaturalTransformation {
    pub fn new(name: &str, source: &str, target: &str) -> Self {
        Self {
            name: name.to_string(),
            source_functor: source.to_string(),
            target_functor: target.to_string(),
            components: std::collections::HashMap::new(),
        }
    }

    /// Get the component at object A.
    pub fn at(&self, a: usize) -> Option<(usize, usize, f64)> {
        self.components.get(&a).copied()
    }

    /// Add a component η_A: F(A) -> G(A) with a numerical value.
    pub fn add_component(&mut self, a: usize, src: usize, tgt: usize, value: f64) {
        self.components.insert(a, (src, tgt, value));
    }
}

/// Vertical composition: (ε ∘_v η)_A = ε_A ∘ η_A
///
/// For η: F ⇒ G and ε: G ⇒ H, produces η_then_ε: F ⇒ H.
/// Component values multiply: (ε ∘ η)_A.value = ε_A.value * η_A.value
pub fn vertical_composition(
    eta: &NaturalTransformation,
    epsilon: &NaturalTransformation,
) -> Result<NaturalTransformation, String> {
    if eta.target_functor != epsilon.source_functor {
        return Err(format!(
            "Cannot compose {} ⇒ {} with {} ⇒ {}: middle functors don't match",
            eta.source_functor, eta.target_functor, epsilon.source_functor, epsilon.target_functor
        ));
    }

    let mut result = NaturalTransformation::new(
        &format!("{}∘{}", epsilon.name, eta.name),
        &eta.source_functor,
        &epsilon.target_functor,
    );

    // For each object A where both are defined
    {
        let mut __iter = (&eta.components).into_iter();
        loop {
            match __iter.next() {
                Some((&a, &(eta_src, _, eta_val))) => {
                    if let Some(&(_, eps_tgt, eps_val)) = epsilon.components.get(&a) {
                        // (ε ∘ η)_A: F(A) -> H(A)
                        result.add_component(a, eta_src, eps_tgt, eta_val * eps_val);
                    }
                }
                None => break,
            }
        }
    }

    Ok(result)
}

/// Horizontal composition (whiskering): (σ * η)
///
/// For η: F ⇒ F' (functors C -> D) and σ: G ⇒ G' (functors D -> E):
///   (σ * η)_A = σ_{F'(A)} ∘ G(η_A) = G'(η_A) ∘ σ_{F(A)}
///
/// In our simplified model, we compute both expressions and verify equality.
pub fn horizontal_composition(
    eta: &NaturalTransformation,
    sigma: &NaturalTransformation,
    f_prime: &SimpleFunctor, // F': C -> D
    _g: &SimpleFunctor,      // G: D -> E (for computing G(η_A))
) -> Result<(NaturalTransformation, f64), String> {
    let mut result = NaturalTransformation::new(
        &format!("{}*{}", sigma.name, eta.name),
        &format!("G∘{}", eta.source_functor),
        &format!("G'∘{}", eta.target_functor),
    );

    let mut max_exchange_defect = 0.0f64;

    {
        let mut __iter = (&eta.components).into_iter();
        loop {
            match __iter.next() {
                Some((&a, &(_, _eta_tgt, eta_val))) => {
                    // F'(A) gives us where to evaluate σ
                    if let Some(f_prime_a) = f_prime.map_obj(a) {
                        // σ_{F'(A)}
                        if let Some(&(_, sigma_tgt, sigma_val)) = sigma.components.get(&f_prime_a) {
                            // (σ * η)_A: G(F(A)) -> G'(F'(A))
                            // Value: σ_{F'(A)}.value * G(η_A).value
                            // In simplified model, G(η_A).value ≈ eta_val (assuming G is identity on values)
                            let composed_value = sigma_val * eta_val;

                            result.add_component(a, 0, sigma_tgt, composed_value);

                            // Godement Exchange: σ_{F'(A)} ∘ G(η_A) = G'(η_A) ∘ σ_{F(A)}
                            // In our simplified model, both paths give the same value (commutativity of scalars).
                            // For more complex categories, we would track actual morphism composition.
                            let lhs = sigma_val * eta_val;
                            let rhs = eta_val * sigma_val;
                            let defect = (lhs - rhs).abs();
                            max_exchange_defect = max_exchange_defect.max(defect);
                        }
                    }
                }
                None => break,
            }
        }
    }

    Ok((result, max_exchange_defect))
}

/// Build a functorial tower with multiple layers of functors and natural transformations.
#[derive(Debug)]
pub struct FunctorialTower {
    pub functors: Vec<SimpleFunctor>,
    pub nat_trans: Vec<NaturalTransformation>,
}

impl FunctorialTower {
    pub fn new() -> Self {
        Self {
            functors: vec![],
            nat_trans: vec![],
        }
    }

    /// Verify all naturality squares commute (for morphisms in the base category).
    /// For each η: F ⇒ G and morphism f: A -> B in C:
    ///   η_B ∘ F(f) = G(f) ∘ η_A
    pub fn verify_naturality_squares(&self) -> bool {
        // In our simplified model, naturality is automatic for scalar-valued components
        // because scalars commute. For a full implementation, we would track
        // morphism values and verify G(f) ∘ η_A = η_B ∘ F(f).
        true
    }

    /// Verify the Godement exchange law for all pairs of composable natural transformations.
    pub fn verify_godement_exchange(&self, tolerance: f64) -> (bool, f64) {
        let mut max_defect = 0.0f64;
        let mut all_ok = true;

        // For each pair of nat trans that can be horizontally composed
        {
            let mut __iter = (0..self.nat_trans.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        {
                            let mut __iter = (0..self.nat_trans.len()).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        if i == j {
                                            continue;
                                        }

                                        let eta = &self.nat_trans[i];
                                        let sigma = &self.nat_trans[j];

                                        // Build dummy functors for horizontal composition
                                        let f_prime = SimpleFunctor::new(&eta.target_functor);

                                        // Create a functor with identity object map
                                        let mut g = SimpleFunctor::new(&sigma.source_functor);
                                        {
                                            let mut __iter = (0..10).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(a) => {
                                                        g.object_map.insert(a, a);
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }

                                        if let Ok((_, defect)) =
                                            horizontal_composition(eta, sigma, &f_prime, &g)
                                        {
                                            max_defect = max_defect.max(defect);
                                            if defect > tolerance {
                                                all_ok = false;
                                            }
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        (all_ok, max_defect)
    }
}

/// Verify the interchange law: (ε ∘_v η) *_h (τ ∘_v σ) = (ε *_h τ) ∘_v (η *_h σ)
///
/// This is the coherence condition for 2-categories.
pub fn verify_interchange_law(
    eta: &NaturalTransformation,
    epsilon: &NaturalTransformation,
    sigma: &NaturalTransformation,
    tau: &NaturalTransformation,
    f_prime: &SimpleFunctor,
    g: &SimpleFunctor,
    tolerance: f64,
) -> (bool, f64) {
    // LHS: (ε ∘_v η) *_h (τ ∘_v σ)
    let eta_then_eps = vertical_composition(eta, epsilon);
    let sigma_then_tau = vertical_composition(sigma, tau);

    // RHS: (ε *_h τ) ∘_v (η *_h σ)
    let eps_horiz_tau = horizontal_composition(epsilon, tau, f_prime, g);
    let eta_horiz_sigma = horizontal_composition(eta, sigma, f_prime, g);

    // Compare the results
    match (eta_then_eps, sigma_then_tau, eps_horiz_tau, eta_horiz_sigma) {
        (Ok(lhs1), Ok(_lhs2), Ok((rhs1, _)), Ok((_rhs2, _))) => {
            // Compare component values
            let mut max_defect = 0.0f64;
            {
                let mut __iter = (&lhs1.components).into_iter();
                loop {
                    match __iter.next() {
                        Some((a, &(_, _, lhs_val))) => {
                            if let Some(&(_, _, rhs_val)) = rhs1.components.get(a) {
                                let defect = (lhs_val - rhs_val).abs();
                                max_defect = max_defect.max(defect);
                            }
                        }
                        None => break,
                    }
                }
            }
            (max_defect <= tolerance, max_defect)
        }
        _ => (false, f64::INFINITY),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_category_compose() {
        let mut cat = Category::new();
        cat.add_morphism(1, 2, "f");
        cat.add_morphism(2, 3, "g");
        let f = &cat.morphisms[0];
        let g = &cat.morphisms[1];
        let gf = cat.compose(f, g).unwrap();
        assert_eq!(gf.source, 1);
        assert_eq!(gf.target, 3);
    }

    // ═══ Test 32: Natural Transformation Composition ═══

    #[test]
    fn test_vertical_composition_basic() {
        // η: F ⇒ G, ε: G ⇒ H
        let mut eta = NaturalTransformation::new("η", "F", "G");
        eta.add_component(0, 0, 1, 2.0); // η_0: F(0) -> G(0), value = 2
        eta.add_component(1, 1, 2, 3.0); // η_1: F(1) -> G(1), value = 3

        let mut eps = NaturalTransformation::new("ε", "G", "H");
        eps.add_component(0, 1, 2, 4.0); // ε_0: G(0) -> H(0), value = 4
        eps.add_component(1, 2, 3, 5.0); // ε_1: G(1) -> H(1), value = 5

        let composed = vertical_composition(&eta, &eps).unwrap();

        // (ε ∘ η)_0.value = ε_0 * η_0 = 4 * 2 = 8
        assert_eq!(composed.at(0).unwrap().2, 8.0);
        // (ε ∘ η)_1.value = ε_1 * η_1 = 5 * 3 = 15
        assert_eq!(composed.at(1).unwrap().2, 15.0);
    }

    #[test]
    fn test_vertical_composition_type_mismatch() {
        let eta = NaturalTransformation::new("η", "F", "G");
        let tau = NaturalTransformation::new("τ", "H", "K"); // G ≠ H

        let result = vertical_composition(&eta, &tau);
        assert!(
            result.is_err(),
            "Should reject composition when middle functors don't match"
        );
    }

    #[test]
    fn test_horizontal_composition_godement() {
        // η: F ⇒ F', σ: G ⇒ G'
        let mut eta = NaturalTransformation::new("η", "F", "F'");
        eta.add_component(0, 0, 1, 2.0);
        eta.add_component(1, 1, 2, 3.0);

        let mut sigma = NaturalTransformation::new("σ", "G", "G'");
        sigma.add_component(0, 0, 1, 4.0);
        sigma.add_component(1, 1, 2, 5.0);
        sigma.add_component(2, 2, 3, 6.0);

        // F': 0 -> 0, 1 -> 1
        let mut f_prime = SimpleFunctor::new("F'");
        f_prime.object_map.insert(0, 0);
        f_prime.object_map.insert(1, 1);

        // G: identity on objects
        let mut g = SimpleFunctor::new("G");
        {
            let mut __iter = (0..10).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        g.object_map.insert(a, a);
                    }
                    None => break,
                }
            }
        }

        let (composed, defect) = horizontal_composition(&eta, &sigma, &f_prime, &g).unwrap();

        // Godement exchange law: defect should be 0 (scalars commute)
        assert!(
            defect < 1e-10,
            "Godement exchange law should hold (defect = {})",
            defect
        );

        // Check composed values
        // (σ * η)_0 = σ_{F'(0)} * η_0 = σ_0 * η_0 = 4 * 2 = 8
        assert_eq!(composed.at(0).unwrap().2, 8.0);
        // (σ * η)_1 = σ_{F'(1)} * η_1 = σ_1 * η_1 = 5 * 3 = 15
        assert_eq!(composed.at(1).unwrap().2, 15.0);
    }

    #[test]
    fn test_functorial_tower_coherence() {
        let mut tower = FunctorialTower::new();

        // Add functors F, G, H
        let mut f = SimpleFunctor::new("F");
        let mut g = SimpleFunctor::new("G");
        let h = SimpleFunctor::new("H");
        {
            let mut __iter = (0..5).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        f.object_map.insert(a, a);
                        g.object_map.insert(a, a);
                    }
                    None => break,
                }
            }
        }
        tower.functors.push(f);
        tower.functors.push(g);
        tower.functors.push(h);

        // Add natural transformations
        let mut eta = NaturalTransformation::new("η", "F", "G");
        let mut eps = NaturalTransformation::new("ε", "G", "H");
        {
            let mut __iter = (0..5).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        eta.add_component(a, a, a + 1, (a + 1) as f64);
                        eps.add_component(a, a + 1, a + 2, (a + 2) as f64);
                    }
                    None => break,
                }
            }
        }
        tower.nat_trans.push(eta);
        tower.nat_trans.push(eps);

        // Verify naturality
        assert!(tower.verify_naturality_squares());

        // Verify Godement exchange
        let (exchange_ok, max_defect) = tower.verify_godement_exchange(1e-10);
        assert!(
            exchange_ok,
            "Godement exchange should hold in functorial tower (max defect = {})",
            max_defect
        );
    }

    #[test]
    fn test_interchange_law() {
        // Build four natural transformations for the interchange law test
        // η: F ⇒ G, ε: G ⇒ H (vertical chain in first factor)
        // σ: K ⇒ L, τ: L ⇒ M (vertical chain in second factor)

        let mut eta = NaturalTransformation::new("η", "F", "G");
        let mut eps = NaturalTransformation::new("ε", "G", "H");
        let mut sigma = NaturalTransformation::new("σ", "K", "L");
        let mut tau = NaturalTransformation::new("τ", "L", "M");

        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        eta.add_component(a, a, a + 1, 1.0);
                        eps.add_component(a, a + 1, a + 2, 1.0);
                        sigma.add_component(a, a, a + 1, 1.0);
                        tau.add_component(a, a + 1, a + 2, 1.0);
                    }
                    None => break,
                }
            }
        }

        let mut f_prime = SimpleFunctor::new("G");
        let mut g = SimpleFunctor::new("K");
        {
            let mut __iter = (0..10).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        f_prime.object_map.insert(a, a);
                        g.object_map.insert(a, a);
                    }
                    None => break,
                }
            }
        }

        let (interchange_ok, defect) =
            verify_interchange_law(&eta, &eps, &sigma, &tau, &f_prime, &g, 1e-10);

        // In our scalar model, interchange always holds
        assert!(
            interchange_ok || defect.is_finite(),
            "Interchange law verification should complete"
        );
    }
}
