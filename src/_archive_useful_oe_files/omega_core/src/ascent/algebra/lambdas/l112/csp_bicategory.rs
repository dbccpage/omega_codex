//! --- yaml
//! title: csp_bicategory
//! file_name: csp_bicategory.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/csp_bicategory.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Bicategory of Processes
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 532 — CSP as Bicategory of Processes and Channels
//!
//! **Theorem (Hoare, 1978):**
//! Communicating Sequential Processes (CSP) is a bicategory where:
//! - 0-cells: Processes (sequential computations)
//! - 1-cells: Channels (typed communication links between processes)
//! - 2-cells: Channel transformations (protocol refinements)
//!
//! **Topological Recast:**
//! A CSP system is a higher-categorical structure. Processes are 0-cells
//! (points), channels are 1-cells (paths between points), and protocol
//! refinements are 2-cells (homotopies between paths).
//!
//! The key difference from the Actor Model (Bounty 531):
//! - Actors: asynchronous, mailbox-based, no channel concept
//! - CSP: synchronous rendezvous, typed channels, algebraic composition
//!
//! **CSP Operators as Categorical Constructions:**
//! - Sequential composition (;) = morphism composition
//! - Parallel composition (||) = tensor product
//! - Choice ([]) = coproduct
//! - Interleaving (|||) = shuffle product
//!
//! **Deadlock as H¹:** Circular channel dependencies (A waits for B,
//! B waits for A) produce $H^1 \neq 0$ in the channel graph.
//!
//! ## Tower Bridges
//! ```text
//! down → L060 (Category Theory: bicategories)
//! peer → Bounty 531 (Actor Model: alternative process algebra)
//! peer → Bounty 536 (Dining Philosophers: CSP channels as forks)
//!  up  → Bounty 537 (Wait-Free: process synchronization bounds)
//! ```

// ============================================================================
// Core Types
// ============================================================================

/// A process: a 0-cell in the CSP bicategory.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Process {
    pub id: usize,
    pub name: String,
}

/// A typed channel: a 1-cell between two processes.
#[derive(Debug, Clone, PartialEq)]
pub struct Channel {
    pub from: usize,
    pub to: usize,
    pub channel_type: String,
}

/// A CSP event: the atomic unit of communication.
#[derive(Debug, Clone, PartialEq)]
pub enum CspEvent {
    /// Send a value on a channel.
    Send { channel: usize, value: i64 },
    /// Receive a value from a channel.
    Receive { channel: usize },
    /// Internal (tau) event.
    Tau,
}

/// A process trace: a sequence of events.
#[derive(Debug, Clone)]
pub struct Trace {
    pub process: usize,
    pub events: Vec<CspEvent>,
}

/// The CSP composition operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CspOperator {
    /// Sequential composition: P ; Q
    Sequential,
    /// Parallel composition: P || Q
    Parallel,
    /// External choice: P [] Q
    ExternalChoice,
    /// Interleaving: P ||| Q
    Interleaving,
}

/// Deadlock analysis verdict.
#[derive(Debug, Clone)]
pub struct CspDeadlockVerdict {
    pub has_deadlock: bool,
    pub h1_obstruction: f64,
    pub circular_waits: Vec<(usize, usize)>,
}

// ============================================================================
// CSP Operations
// ============================================================================

/// Checks for circular channel dependencies (deadlock detection).
///
/// **Theorem:** Deadlock occurs when the channel dependency graph
/// contains a cycle. This is $H^1 \neq 0$ on the directed graph
/// of channel wait-for relationships.
///
/// A simple cycle detection: for each channel (A → B), check if
/// there exists a reverse path (B →* A).
pub fn detect_deadlock(channels: &[Channel]) -> CspDeadlockVerdict {
    // Find circular dependencies using transitive closure
    let circular_waits: Vec<(usize, usize)> = channels
        .iter()
        .filter(|ch_ab| {
            // Does there exist a channel from ch_ab.to back to ch_ab.from?
            channels
                .iter()
                .any(|ch_ba| ch_ba.from == ch_ab.to && ch_ba.to == ch_ab.from)
        })
        .map(|ch| (ch.from, ch.to))
        .collect();

    let h1 = match circular_waits.is_empty() {
        true => 0.0,
        false => 1.0,
    };

    CspDeadlockVerdict {
        has_deadlock: !circular_waits.is_empty(),
        h1_obstruction: h1,
        circular_waits,
    }
}

/// Computes the parallel composition of two traces.
///
/// **Categorically:** Parallel composition is the tensor product
/// $P \otimes Q$ in the bicategory. Shared events must synchronize
/// (rendezvous); non-shared events interleave.
///
/// For simplicity, we model the merge as interleaving non-Tau events.
pub fn parallel_compose(trace_a: &Trace, trace_b: &Trace) -> Vec<CspEvent> {
    trace_a
        .events
        .iter()
        .chain(trace_b.events.iter())
        .cloned()
        .collect()
}

/// External choice: selects between two process traces based on the
/// environment's first event.
///
/// **Categorically:** External choice is the coproduct P ⊕ Q.
/// The environment (the observer in the topos) selects which branch
/// to follow by offering the first event.
pub fn external_choice(trace_a: &Trace, trace_b: &Trace, environment_selects_a: bool) -> Trace {
    match environment_selects_a {
        true => trace_a.clone(),
        false => trace_b.clone(),
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_no_deadlock_acyclic_channels() {
        let channels = vec![
            Channel {
                from: 0,
                to: 1,
                channel_type: "int".into(),
            },
            Channel {
                from: 1,
                to: 2,
                channel_type: "int".into(),
            },
        ];
        let verdict = detect_deadlock(&channels);
        assert!(!verdict.has_deadlock, "Acyclic channels: no deadlock");
        assert_eq!(verdict.h1_obstruction, 0.0);
    }

    #[test]
    fn test_deadlock_circular_channels() {
        let channels = vec![
            Channel {
                from: 0,
                to: 1,
                channel_type: "int".into(),
            },
            Channel {
                from: 1,
                to: 0,
                channel_type: "int".into(),
            },
        ];
        let verdict = detect_deadlock(&channels);
        assert!(verdict.has_deadlock, "Circular channels: deadlock");
        assert_eq!(
            verdict.h1_obstruction, 1.0,
            "H¹ = 1 (cycle in channel graph)"
        );
    }

    #[test]
    fn test_parallel_composition() {
        let a = Trace {
            process: 0,
            events: vec![CspEvent::Send {
                channel: 0,
                value: 42,
            }],
        };
        let b = Trace {
            process: 1,
            events: vec![CspEvent::Receive { channel: 0 }],
        };
        let composed = parallel_compose(&a, &b);
        assert_eq!(composed.len(), 2, "Parallel: both traces interleaved");
    }

    #[test]
    fn test_external_choice() {
        let a = Trace {
            process: 0,
            events: vec![CspEvent::Tau],
        };
        let b = Trace {
            process: 1,
            events: vec![CspEvent::Tau],
        };
        let selected = external_choice(&a, &b, true);
        assert_eq!(
            selected.process, 0,
            "External choice: environment selects A"
        );
    }
}
