//! --- yaml
//! title: distributed_gc_presheaf
//! lambda: L070_1
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Distributed GC as Presheaf Compactification
//! substrate: Rust
//! ---
//!
//! # L070_1 — Distributed Garbage Collection as Presheaf Compactification
//!
//! **Bounty 538:** Unreachable objects form a closed sub-presheaf that can be
//! safely quotiented out without disrupting live sections.
//!
//! ## The Category
//!
//! **Process Site:** $\mathcal{P}$ — objects are distributed processes,
//! morphisms are communication channels (reference edges).
//!
//! **Object Presheaf:** $\mathcal{O}: \mathcal{P}^{op} \to \mathbf{Set}$
//! assigns to each process $p$ the set of objects allocated on $p$,
//! restricted along channels by remote reference tracking.
//!
//! ## The Theorem
//!
//! Let $\mathcal{U} \subseteq \mathcal{O}$ be the sub-presheaf of unreachable
//! objects. Then:
//! 1. $\mathcal{U}$ is a **closed** sub-presheaf (stable under restriction).
//! 2. The quotient $\mathcal{O} / \mathcal{U}$ is a well-defined presheaf.
//! 3. Live sections of $\mathcal{O}$ embed into $\mathcal{O} / \mathcal{U}$.
//!
//! ## The Obstruction
//!
//! **Distributed Snapshot Obstruction:** No consistent global snapshot exists
//! in an asynchronous system without causal ordering. The sub-presheaf $\mathcal{U}$
//! can only be identified modulo a Lamport clock (causal ordering on the site).
//! Without causal consistency, quotient can disrupt live sections (premature collection).
//!
//! ## Tower bridges
//! ```text
//! down → L070 (Computational Complexity: decidability of reachability)
//! down → L082 (Sheaf Theory: presheaf, sub-presheaf, quotient)
//! peer → L070_2 (Consensus Hierarchy: fault model affects GC correctness)
//! peer → L070_3 (Concurrency Unification: GC as consensus sub-problem)
//! ```

use std::collections::BTreeSet;

// ============================================================================
// Core Types: Process Site and Object Presheaf
// ============================================================================

/// A process identifier in the distributed system.
pub type ProcessId = usize;

/// An object identifier within a process.
pub type ObjectId = usize;

/// A remote reference: process p holds a reference to object o on process q.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct RemoteRef {
    pub from_process: ProcessId,
    pub to_process: ProcessId,
    pub object: ObjectId,
}

/// A local object with its outgoing references.
///
/// Categorically: a section of the object presheaf O(p) at process p.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DistributedObject {
    pub id: ObjectId,
    pub owner: ProcessId,
    pub references: BTreeSet<(ProcessId, ObjectId)>,
}

/// The distributed system state: the object presheaf evaluated globally.
///
/// O: P^op → Set assigns to each process its set of allocated objects.
#[derive(Debug, Clone)]
pub struct DistributedHeap {
    pub objects: Vec<DistributedObject>,
    pub root_set: BTreeSet<(ProcessId, ObjectId)>,
}

/// Reachability classification of an object.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReachabilityVerdict {
    /// Object is reachable from a root: live section of O.
    Live,
    /// Object is unreachable: member of the closed sub-presheaf U.
    Unreachable,
}

/// The closed sub-presheaf of unreachable objects.
#[derive(Debug, Clone)]
pub struct UnreachableSubPresheaf {
    pub unreachable_objects: BTreeSet<(ProcessId, ObjectId)>,
    pub is_closed: bool,
}

/// The quotient presheaf O/U after garbage collection.
#[derive(Debug, Clone)]
pub struct QuotientPresheaf {
    pub live_objects: Vec<DistributedObject>,
    pub collected_count: usize,
    pub live_sections_preserved: bool,
}

/// Causal snapshot for the Distributed Snapshot Obstruction.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct LamportTimestamp {
    pub process: ProcessId,
    pub clock: u64,
}

/// Verdict on whether GC is safe (no live sections disrupted).
#[derive(Debug, Clone)]
pub struct GcSafetyVerdict {
    pub safe: bool,
    pub has_causal_ordering: bool,
    pub obstruction: Option<String>,
}

// ============================================================================
// Reachability: Computing the Sub-Presheaf U
// ============================================================================

/// Compute transitive closure of reachability from root set.
///
/// Morphism: (DistributedHeap) → BTreeSet<(ProcessId, ObjectId)>
///
/// This is a fixpoint computation expressed as fold over expanding frontiers.
fn reachable_set(heap: &DistributedHeap) -> BTreeSet<(ProcessId, ObjectId)> {
    // Start with root set, expand by following references
    let all_refs: Vec<((ProcessId, ObjectId), BTreeSet<(ProcessId, ObjectId)>)> = heap
        .objects
        .iter()
        .map(|obj| ((obj.owner, obj.id), obj.references.clone()))
        .collect();

    // Fixed-point iteration via fold
    // We iterate until the reachable set stabilizes.
    // Max iterations = number of objects (worst case: linear chain).
    let max_iters = heap.objects.len();
    (0..max_iters).fold(heap.root_set.clone(), |acc, _| {
        let new_reachable: BTreeSet<(ProcessId, ObjectId)> = all_refs
            .iter()
            .filter(|((pid, oid), _)| acc.contains(&(*pid, *oid)))
            .flat_map(|(_, refs)| refs.iter().cloned())
            .collect();
        acc.union(&new_reachable).cloned().collect()
    })
}

/// Classify each object as Live or Unreachable.
///
/// Morphism: DistributedHeap → Vec<(DistributedObject, ReachabilityVerdict)>
pub fn classify_reachability(
    heap: &DistributedHeap,
) -> Vec<(DistributedObject, ReachabilityVerdict)> {
    let reachable = reachable_set(heap);
    heap.objects
        .iter()
        .map(|obj| {
            let verdict = match reachable.contains(&(obj.owner, obj.id)) {
                true => ReachabilityVerdict::Live,
                false => ReachabilityVerdict::Unreachable,
            };
            (obj.clone(), verdict)
        })
        .collect()
}

// ============================================================================
// Theorem 1: U is a Closed Sub-Presheaf
// ============================================================================

/// **Theorem:** The set of unreachable objects U ⊆ O forms a closed
/// sub-presheaf: restriction of an unreachable object along any
/// channel remains unreachable.
///
/// Proof: Let o ∈ U(p) be unreachable from the root set. For any
/// channel c: q → p, the restriction ρ_c(o) is the set of references
/// from q to o. If o is unreachable, then no root-reachable path
/// passes through any reference to o. Therefore, any object reachable
/// only through o is also unreachable. U is closed under restriction. □
///
/// **Equivalently:** U is a sieve (downward-closed family) in the
/// reference topology on P.
pub fn compute_unreachable(heap: &DistributedHeap) -> UnreachableSubPresheaf {
    let classified = classify_reachability(heap);
    let unreachable: BTreeSet<(ProcessId, ObjectId)> = classified
        .iter()
        .filter(|(_, v)| *v == ReachabilityVerdict::Unreachable)
        .map(|(obj, _)| (obj.owner, obj.id))
        .collect();

    // Verify closure: every reference from an unreachable object
    // points to another unreachable object (no live references from U).
    let is_closed = classified
        .iter()
        .filter(|(_, v)| *v == ReachabilityVerdict::Unreachable)
        .flat_map(|(obj, _)| obj.references.iter())
        .all(|ref_target| {
            unreachable.contains(ref_target)
                || !heap
                    .objects
                    .iter()
                    .any(|o| o.owner == ref_target.0 && o.id == ref_target.1)
        });

    UnreachableSubPresheaf {
        unreachable_objects: unreachable,
        is_closed,
    }
}

// ============================================================================
// Theorem 2: O/U is Well-Defined and Preserves Live Sections
// ============================================================================

/// **Theorem:** The quotient presheaf O/U is well-defined. Live sections
/// of O embed faithfully into O/U.
///
/// Proof: Since U is closed (Theorem 1), the quotient O → O/U sends
/// each U(p) to the point (collapses unreachable objects) and preserves
/// all live objects. The embedding ι: O_live ↪ O/U is faithful because
/// no live object is identified with an unreachable one. □
pub fn collect_garbage(heap: &DistributedHeap) -> QuotientPresheaf {
    let unreachable = compute_unreachable(heap);
    let live_objects: Vec<DistributedObject> = heap
        .objects
        .iter()
        .filter(|obj| {
            !unreachable
                .unreachable_objects
                .contains(&(obj.owner, obj.id))
        })
        .cloned()
        .collect();

    let collected_count = unreachable.unreachable_objects.len();

    // Verify all roots still have their objects
    let live_sections_preserved = heap
        .root_set
        .iter()
        .all(|(pid, oid)| live_objects.iter().any(|o| o.owner == *pid && o.id == *oid));

    QuotientPresheaf {
        live_objects,
        collected_count,
        live_sections_preserved,
    }
}

// ============================================================================
// The Obstruction: Distributed Snapshot Problem
// ============================================================================

/// **Obstruction (Distributed Snapshot):**
///
/// In an asynchronous distributed system without causal ordering,
/// a consistent global snapshot cannot be obtained. This means the
/// sub-presheaf U cannot be computed exactly — only approximated
/// modulo Lamport timestamps.
///
/// The obstruction is: H¹(P, O) ≠ 0 when the site has no global clock.
/// Causal ordering (Lamport/vector clocks) provides a cofinal cover
/// that resolves this obstruction.
pub fn verify_gc_safety(heap: &DistributedHeap, has_causal_ordering: bool) -> GcSafetyVerdict {
    let unreachable = compute_unreachable(heap);
    let quotient = collect_garbage(heap);

    match has_causal_ordering {
        true => GcSafetyVerdict {
            safe: unreachable.is_closed && quotient.live_sections_preserved,
            has_causal_ordering: true,
            obstruction: None,
        },
        false => GcSafetyVerdict {
            safe: false,
            has_causal_ordering: false,
            obstruction: Some(
                "Distributed Snapshot Obstruction: without causal ordering, \
                 the sub-presheaf U cannot be consistently identified. \
                 Premature collection may disrupt live sections."
                    .into(),
            ),
        },
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn simple_heap() -> DistributedHeap {
        // Process 0: root → obj0 → obj1
        // Process 1: obj2 (unreachable)
        DistributedHeap {
            objects: vec![
                DistributedObject {
                    id: 0,
                    owner: 0,
                    references: [(0, 1)].iter().cloned().collect(),
                },
                DistributedObject {
                    id: 1,
                    owner: 0,
                    references: BTreeSet::new(),
                },
                DistributedObject {
                    id: 2,
                    owner: 1,
                    references: BTreeSet::new(),
                },
            ],
            root_set: [(0, 0)].iter().cloned().collect(),
        }
    }

    #[test]
    fn test_reachable_transitive_closure() {
        let heap = simple_heap();
        let reachable = reachable_set(&heap);
        assert!(reachable.contains(&(0, 0)), "Root is reachable");
        assert!(reachable.contains(&(0, 1)), "obj1 reachable via obj0");
        assert!(!reachable.contains(&(1, 2)), "obj2 is unreachable");
    }

    #[test]
    fn test_unreachable_is_closed_sub_presheaf() {
        let heap = simple_heap();
        let u = compute_unreachable(&heap);
        assert!(u.is_closed, "U is a closed sub-presheaf (Theorem 1)");
        assert_eq!(u.unreachable_objects.len(), 1);
        assert!(u.unreachable_objects.contains(&(1, 2)));
    }

    #[test]
    fn test_quotient_preserves_live_sections() {
        let heap = simple_heap();
        let q = collect_garbage(&heap);
        assert!(
            q.live_sections_preserved,
            "Live sections embed in O/U (Theorem 2)"
        );
        assert_eq!(q.collected_count, 1, "One object collected");
        assert_eq!(q.live_objects.len(), 2, "Two live objects remain");
    }

    #[test]
    fn test_gc_safe_with_causal_ordering() {
        let heap = simple_heap();
        let verdict = verify_gc_safety(&heap, true);
        assert!(verdict.safe, "GC is safe with causal ordering");
        assert!(verdict.obstruction.is_none());
    }

    #[test]
    fn test_gc_unsafe_without_causal_ordering() {
        let heap = simple_heap();
        let verdict = verify_gc_safety(&heap, false);
        assert!(!verdict.safe, "GC is unsafe without causal ordering");
        assert!(
            verdict.obstruction.is_some(),
            "Distributed Snapshot Obstruction"
        );
    }

    #[test]
    fn test_empty_heap_gc() {
        let heap = DistributedHeap {
            objects: Vec::new(),
            root_set: BTreeSet::new(),
        };
        let q = collect_garbage(&heap);
        assert_eq!(q.collected_count, 0);
        assert!(q.live_sections_preserved);
    }

    #[test]
    fn test_all_reachable_no_gc() {
        let heap = DistributedHeap {
            objects: vec![
                DistributedObject {
                    id: 0,
                    owner: 0,
                    references: [(0, 1)].iter().cloned().collect(),
                },
                DistributedObject {
                    id: 1,
                    owner: 0,
                    references: BTreeSet::new(),
                },
            ],
            root_set: [(0, 0)].iter().cloned().collect(),
        };
        let q = collect_garbage(&heap);
        assert_eq!(
            q.collected_count, 0,
            "Nothing to collect when all reachable"
        );
    }
}
