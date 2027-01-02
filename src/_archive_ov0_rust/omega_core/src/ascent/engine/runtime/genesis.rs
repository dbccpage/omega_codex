//! --- yaml
//! title: Genesis Multi-Module Initialization
//! file_name: genesis_init.rs
//! status: ACTIVE
//! invariance_level: Tier 9
//! logic_system: Genesis Engine
//! substrate: Rust
//! lambda: L108
//! engine: Genesis
//! morphism_type: VERIFY
//! ---
//!
//! # L108 - Genesis Multi-Module Initialization
//!
//! Runs an initialization routine that spins up all lower module hooks
//! via topological sort, asserting no cyclic dependencies.
//!
//! ## Test 46: Genesis Topological Sort
//! Verify that all 108+ modules resolve without hanging dependencies or cycles.
//!
//! Tower bridges:
//!   This IS the genesis module - it bridges to all lower lambdas.

use std::collections::{HashMap, VecDeque};

/// A lambda module with its dependencies
#[derive(Debug, Clone)]
pub struct LambdaModule {
    pub id: u32,
    pub name: String,
    pub dependencies: Vec<u32>,
    pub status: ModuleStatus,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ModuleStatus {
    Uninitialized,
    Initializing,
    Ready,
    Failed,
}

/// Result of topological sort
#[derive(Debug, Clone)]
pub enum TopoSortResult {
    /// Successful sort with initialization order
    Success(Vec<u32>),
    /// Cycle detected involving these modules
    CycleDetected(Vec<u32>),
    /// Missing dependency
    MissingDependency { module: u32, missing: u32 },
}

/// Genesis engine for module initialization
pub struct GenesisEngine {
    modules: HashMap<u32, LambdaModule>,
}

impl Default for GenesisEngine {
    fn default() -> Self {
        Self::new()
    }
}

impl GenesisEngine {
    pub fn new() -> Self {
        Self {
            modules: HashMap::new(),
        }
    }

    /// Register a module
    pub fn register(&mut self, module: LambdaModule) {
        self.modules.insert(module.id, module);
    }

    /// Topological sort using Kahn's algorithm
    pub fn topological_sort(&self) -> TopoSortResult {
        let mut in_degree: HashMap<u32, usize> = HashMap::new();
        let mut adjacency: HashMap<u32, Vec<u32>> = HashMap::new();

        // Initialize in-degree and adjacency
        for (&id, module) in &self.modules {
            in_degree.entry(id).or_insert(0);
            adjacency.entry(id).or_insert_with(Vec::new);

            for &dep in &module.dependencies {
                if !self.modules.contains_key(&dep) {
                    return TopoSortResult::MissingDependency {
                        module: id,
                        missing: dep,
                    };
                }
                adjacency.entry(dep).or_insert_with(Vec::new).push(id);
                *in_degree.entry(id).or_insert(0) += 1;
            }
        }

        // Kahn's algorithm
        let mut queue: VecDeque<u32> = in_degree
            .iter()
            .filter(|(_, &deg)| deg == 0)
            .map(|(&id, _)| id)
            .collect();

        let mut sorted = Vec::new();

        while let Some(node) = queue.pop_front() {
            sorted.push(node);

            if let Some(neighbors) = adjacency.get(&node) {
                for &neighbor in neighbors {
                    if let Some(deg) = in_degree.get_mut(&neighbor) {
                        *deg -= 1;
                        if *deg == 0 {
                            queue.push_back(neighbor);
                        }
                    }
                }
            }
        }

        // Check for cycles
        if sorted.len() != self.modules.len() {
            // Find cycle
            let remaining: Vec<u32> = self
                .modules
                .keys()
                .filter(|id| !sorted.contains(id))
                .copied()
                .collect();
            return TopoSortResult::CycleDetected(remaining);
        }

        TopoSortResult::Success(sorted)
    }

    /// Initialize all modules in topological order
    pub fn initialize_all(&mut self) -> Result<Vec<u32>, String> {
        match self.topological_sort() {
            TopoSortResult::Success(order) => {
                for &id in &order {
                    if let Some(module) = self.modules.get_mut(&id) {
                        module.status = ModuleStatus::Ready;
                    }
                }
                Ok(order)
            }
            TopoSortResult::CycleDetected(cycle) => {
                Err(format!("Cycle detected involving modules: {:?}", cycle))
            }
            TopoSortResult::MissingDependency { module, missing } => Err(format!(
                "Module {} depends on missing module {}",
                module, missing
            )),
        }
    }
}

/// Build the standard tower dependency graph (simplified version)
pub fn build_tower_dependencies() -> GenesisEngine {
    let mut engine = GenesisEngine::new();

    // Tier 0: Ground types (no dependencies)
    engine.register(LambdaModule {
        id: 0,
        name: "Core Types".to_string(),
        dependencies: vec![],
        status: ModuleStatus::Uninitialized,
    });

    // Tier 1: Algebraic primitives
    engine.register(LambdaModule {
        id: 1,
        name: "Power Series".to_string(),
        dependencies: vec![0],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 2,
        name: "Integration".to_string(),
        dependencies: vec![0, 1],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 3,
        name: "Limits".to_string(),
        dependencies: vec![0, 1],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 4,
        name: "Sequences".to_string(),
        dependencies: vec![0],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 5,
        name: "Differentiation".to_string(),
        dependencies: vec![0, 3],
        status: ModuleStatus::Uninitialized,
    });

    // Tier 2: More analysis
    engine.register(LambdaModule {
        id: 12,
        name: "PDE".to_string(),
        dependencies: vec![5, 13],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 13,
        name: "Linear Algebra".to_string(),
        dependencies: vec![0],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 16,
        name: "Special Functions".to_string(),
        dependencies: vec![1, 2],
        status: ModuleStatus::Uninitialized,
    });

    // Tier 3-4: Higher structures
    engine.register(LambdaModule {
        id: 33,
        name: "Logic".to_string(),
        dependencies: vec![0],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 58,
        name: "Quantum Mechanics".to_string(),
        dependencies: vec![13, 16, 53],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 53,
        name: "Spectral Theory".to_string(),
        dependencies: vec![13],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 59,
        name: "QFT Basics".to_string(),
        dependencies: vec![58],
        status: ModuleStatus::Uninitialized,
    });

    // Tier 5-6: Category theory
    engine.register(LambdaModule {
        id: 60,
        name: "Category Theory".to_string(),
        dependencies: vec![0, 33],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 63,
        name: "Proof Theory".to_string(),
        dependencies: vec![33, 60],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 71,
        name: "Topos Theory".to_string(),
        dependencies: vec![60],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 72,
        name: "Infinity-Groupoids".to_string(),
        dependencies: vec![60, 71],
        status: ModuleStatus::Uninitialized,
    });

    // Tier 9: Genesis itself (depends on many)
    engine.register(LambdaModule {
        id: 108,
        name: "Genesis".to_string(),
        dependencies: vec![0, 60, 63, 71],
        status: ModuleStatus::Uninitialized,
    });

    // Tier 10: RU-SCI modules
    engine.register(LambdaModule {
        id: 111,
        name: "Formal Proof Skeleton".to_string(),
        dependencies: vec![63, 33],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 112,
        name: "Counterexample Generator".to_string(),
        dependencies: vec![33, 62],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 62,
        name: "Model Theory".to_string(),
        dependencies: vec![33, 60],
        status: ModuleStatus::Uninitialized,
    });

    // Tier 11: Kernel Atlas
    engine.register(LambdaModule {
        id: 121,
        name: "Lambda Locator".to_string(),
        dependencies: vec![60, 108],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 122,
        name: "Primitive Similarity".to_string(),
        dependencies: vec![60],
        status: ModuleStatus::Uninitialized,
    });

    // Tier 13: RU-TEXTBOOK
    engine.register(LambdaModule {
        id: 141,
        name: "Theorem Template".to_string(),
        dependencies: vec![63, 111],
        status: ModuleStatus::Uninitialized,
    });
    engine.register(LambdaModule {
        id: 142,
        name: "Exercise Generator".to_string(),
        dependencies: vec![141],
        status: ModuleStatus::Uninitialized,
    });

    engine
}

/// Test 46: Genesis multi-module initialization
pub fn test_46_genesis_init() -> (Result<Vec<u32>, String>, String) {
    let mut engine = build_tower_dependencies();
    let result = engine.initialize_all();

    let mut report = String::new();
    report.push_str("═══════════════════════════════════════════════════════════════\n");
    report.push_str("        ТЕСТ 46: ИНИЦИАЛИЗАЦИЯ GENESIS (L108 Multi-Module)\n");
    report.push_str("═══════════════════════════════════════════════════════════════\n\n");

    match &result {
        Ok(order) => {
            report.push_str("СТАТУС: УСПЕШНО\n\n");
            report.push_str("Топологическая сортировка завершена без циклов.\n");
            report.push_str(&format!("Всего модулей: {}\n\n", order.len()));
            report.push_str("Порядок инициализации:\n");
            for (i, &id) in order.iter().enumerate() {
                if let Some(module) = engine.modules.get(&id) {
                    report.push_str(&format!("  {:3}. L{:03} — {}\n", i + 1, id, module.name));
                }
            }
        }
        Err(err) => {
            report.push_str("СТАТУС: ОШИБКА\n\n");
            report.push_str(&format!("Причина: {}\n", err));
        }
    }

    report.push_str("\n═══════════════════════════════════════════════════════════════\n");

    (result, report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_46_no_cycles() {
        let (result, _report) = test_46_genesis_init();

        assert!(
            result.is_ok(),
            "Genesis should initialize without cycles: {:?}",
            result
        );
    }

    #[test]
    fn test_46_correct_order() {
        let (result, _report) = test_46_genesis_init();
        let order = result.unwrap();

        // L0 should come before everything
        let pos_0 = order.iter().position(|&x| x == 0).unwrap();

        // L1 should come after L0
        if let Some(pos_1) = order.iter().position(|&x| x == 1) {
            assert!(pos_0 < pos_1, "L0 should come before L1");
        }

        // L108 should come after L0, L60
        let pos_108 = order.iter().position(|&x| x == 108).unwrap();
        assert!(pos_0 < pos_108, "L0 should come before L108");
    }

    #[test]
    fn test_cycle_detection() {
        let mut engine = GenesisEngine::new();

        // Create cycle: A -> B -> C -> A
        engine.register(LambdaModule {
            id: 1,
            name: "A".to_string(),
            dependencies: vec![3],
            status: ModuleStatus::Uninitialized,
        });
        engine.register(LambdaModule {
            id: 2,
            name: "B".to_string(),
            dependencies: vec![1],
            status: ModuleStatus::Uninitialized,
        });
        engine.register(LambdaModule {
            id: 3,
            name: "C".to_string(),
            dependencies: vec![2],
            status: ModuleStatus::Uninitialized,
        });

        match engine.topological_sort() {
            TopoSortResult::CycleDetected(_) => (), // Expected
            other => panic!("Expected cycle detection, got: {:?}", other),
        }
    }

    #[test]
    fn test_missing_dependency_detection() {
        let mut engine = GenesisEngine::new();

        engine.register(LambdaModule {
            id: 1,
            name: "A".to_string(),
            dependencies: vec![999], // Missing
            status: ModuleStatus::Uninitialized,
        });

        match engine.topological_sort() {
            TopoSortResult::MissingDependency {
                module: 1,
                missing: 999,
            } => (), // Expected
            other => panic!("Expected missing dependency, got: {:?}", other),
        }
    }
}
