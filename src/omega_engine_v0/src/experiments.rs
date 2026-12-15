//! Four experiments and their negative controls.
//!
//! Workflow carries a verified generator into the next run. A disconnected
//! run receives `None`. Symmetry reduction evaluates the sign syndrome on a
//! cycle basis instead of walking every simple cycle. The large-group
//! generator average is not Burnside. Retrospective compression accepts two
//! constructions only after their values agree. Crystallization applies the
//! generator to a held-out graph. Repetition is not a law.

use crate::signed::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExperimentRefuse {
    NotBurnside(&'static str),
    NameOnlyMerge,
    ConstructionsDisagree,
    /// Odd-cycle flags and cycle rank agree, and nothing else was compared.
    ReadoutIsNotEquivalence,
    RankIsNotTheSyndrome,
    RepetitionIsNotALaw,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymmetryCut {
    pub basis_ops: u64,
    pub naive_ops: u64,
    pub basis_odd: bool,
    pub naive_odd: bool,
    pub h1_dimension: usize,
}

/// Higher representation: fundamental-basis search cost versus the simple-cycle search.
/// An acyclic graph is not a cut.
pub fn symmetry_cut(graph: &SignedGraph) -> Result<SymmetryCut, Refuse> {
    let (basis_odd, h1_dimension, basis_ops) = basis_cycle_cost(graph);
    let (naive_odd, naive_ops) = naive_cycle_cost(graph);
    if h1_dimension == 0 {
        return Err(Refuse::BadGraph("no cycle to cut"));
    }
    if basis_odd != naive_odd {
        return Err(Refuse::BadGraph("basis and simple-cycle obstructions disagree"));
    }
    if basis_ops >= naive_ops {
        return Err(Refuse::BadGraph("basis did not cut the simple-cycle search"));
    }
    Ok(SymmetryCut {
        basis_ops,
        naive_ops,
        basis_odd,
        naive_odd,
        h1_dimension,
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OrbitReport {
    Counted {
        orbits: u64,
        enumerated: u64,
        group_order: u64,
        configurations: u64,
    },
    NotBurnside {
        reason: &'static str,
    },
}

fn rotate3(mask: u8, k: u32) -> u8 {
    let mut m = mask & 0b111;
    for _ in 0..k {
        let low = m & 1;
        m = ((m >> 1) | (low << 2)) & 0b111;
    }
    m
}

/// Burnside on the full rotation group of a 3-edge signing, checked against
/// enumeration of the orbits. Every group element is listed.
pub fn triangle_rotation_burnside() -> OrbitReport {
    let configurations = 8u64;
    let group_order = 3u64;
    let mut fixed_sum = 0u64;
    for k in 0..group_order {
        let mut fixed = 0u64;
        for mask in 0..configurations {
            if rotate3(mask as u8, k as u32) == mask as u8 {
                fixed += 1;
            }
        }
        fixed_sum += fixed;
    }
    if fixed_sum % group_order != 0 {
        return OrbitReport::NotBurnside {
            reason: "Burnside sum is not divisible by the group order",
        };
    }
    let orbits = fixed_sum / group_order;
    let mut seen = [false; 8];
    let mut enumerated = 0u64;
    for mask in 0..8u8 {
        if seen[mask as usize] {
            continue;
        }
        enumerated += 1;
        for k in 0..3 {
            seen[rotate3(mask, k) as usize] = true;
        }
    }
    if orbits != enumerated {
        return OrbitReport::NotBurnside {
            reason: "Burnside count and enumeration disagree",
        };
    }
    OrbitReport::Counted {
        orbits,
        enumerated,
        group_order,
        configurations,
    }
}

/// Historical branch: `symmetry_order > 5000` averages fixed points of
/// generators only. This function returns no orbit count.
pub fn large_group_generator_average(symmetry_order: u64) -> OrbitReport {
    if symmetry_order > 5000 {
        return OrbitReport::NotBurnside {
            reason: "generator-fixed-point average divided by symmetry_order is not Burnside",
        };
    }
    OrbitReport::NotBurnside {
        reason: "a generator list is not the Burnside average over the group",
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Construction {
    pub name: &'static str,
    /// Edge-order or cycle-space correspondence. Empty when nothing was aligned.
    pub correspondence: &'static str,
    pub signs: Option<Vec<u8>>,
    pub cycle_rows: Option<Vec<Vec<u8>>>,
    pub obstruction_odd: bool,
    pub h1_dimension: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MergeCorrespondence {
    pub statement: &'static str,
}

pub fn construction_basis(name: &'static str, graph: &SignedGraph) -> Construction {
    let (odd, h1_dimension, _) = basis_cycle_cost(graph);
    Construction {
        name,
        correspondence: "ordered edge endpoints",
        signs: Some(graph.signs()),
        cycle_rows: Some(fundamental_cycle_rows(graph)),
        obstruction_odd: odd,
        h1_dimension,
    }
}

pub fn construction_simple(name: &'static str, graph: &SignedGraph) -> Construction {
    let (odd, _) = naive_cycle_cost(graph);
    Construction {
        name,
        correspondence: "ordered edge endpoints",
        signs: Some(graph.signs()),
        cycle_rows: Some(simple_cycle_edge_rows(graph)),
        obstruction_odd: odd,
        h1_dimension: euler_cycle_rank(graph),
    }
}

/// Ok only when produced signings or cycle-space rows agree under the stated
/// correspondence. Matching odd-cycle flags and cycle rank are not enough.
pub fn retrospective_merge(
    left: &Construction,
    right: &Construction,
) -> Result<MergeCorrespondence, ExperimentRefuse> {
    if left.name == right.name {
        return Err(ExperimentRefuse::NameOnlyMerge);
    }
    let spaces = match (&left.cycle_rows, &right.cycle_rows) {
        (Some(a), Some(b)) => Some(same_cycle_span(a, b)),
        (None, None) => None,
        _ => Some(false),
    };
    let signings = match (&left.signs, &right.signs) {
        (Some(a), Some(b))
            if !left.correspondence.is_empty() && left.correspondence == right.correspondence =>
        {
            Some(a == b)
        }
        (None, None) => None,
        _ => Some(false),
    };
    match (spaces, signings) {
        (None, None) => Err(ExperimentRefuse::ReadoutIsNotEquivalence),
        (Some(false), _) | (_, Some(false)) => Err(ExperimentRefuse::ConstructionsDisagree),
        (Some(true), _) => Ok(MergeCorrespondence {
            statement: "cycle spaces agree on the same ordered edges",
        }),
        (_, Some(true)) => Ok(MergeCorrespondence {
            statement: "produced signings agree under the stated edge correspondence",
        }),
    }
}

/// Euler's cycle rank and the sign syndrome are different numbers.
pub fn merge_euler_with_syndrome(graph: &SignedGraph) -> Result<(), ExperimentRefuse> {
    let rank = euler_cycle_rank(graph);
    let (odd, _, _) = basis_cycle_cost(graph);
    let syndrome_weight = if odd { 1 } else { 0 };
    if rank != syndrome_weight {
        return Err(ExperimentRefuse::ConstructionsDisagree);
    }
    Err(ExperimentRefuse::RankIsNotTheSyndrome)
}

pub const STACKED_METHOD: &str = "GF(2) stacked cycle repair";

pub const STACKED_APPLICABILITY: &str = "each protected cycle lies in the GF(2) cycle space and (B; P) x = (b_target + B s; 0) has a solution";

#[derive(Clone, Copy)]
pub struct StackedOperation {
    pub method: &'static str,
    pub applicability: &'static str,
    pub solve: fn(&SignedGraph, &[usize]) -> Result<StackedRepair, Refuse>,
}

impl PartialEq for StackedOperation {
    fn eq(&self, other: &Self) -> bool {
        self.method == other.method && self.applicability == other.applicability
    }
}

impl Eq for StackedOperation {}

impl std::fmt::Debug for StackedOperation {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("StackedOperation")
            .field("method", &self.method)
            .field("applicability", &self.applicability)
            .field("solve", &(self.solve as usize))
            .finish()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedGenerator {
    pub method: &'static str,
    pub applicability: &'static str,
    pub operation: StackedOperation,
    pub certificates: Vec<RepairCertificate>,
}

impl VerifiedGenerator {
    pub fn is_verified(&self) -> bool {
        self.certificates.len() >= 2
            && self.method == STACKED_METHOD
            && self.applicability == STACKED_APPLICABILITY
            && self.operation.method == self.method
            && self.operation.applicability == self.applicability
            && self.certificates.iter().all(|certificate| {
                certificate.target_met
                    && certificate.protected_clear
                    && certificate.evaluated == certificate.target
                    && certificate.protected_image.iter().all(|&bit| bit == 0)
            })
    }
}

pub fn discover(train: &[(&SignedGraph, &[usize])]) -> Result<VerifiedGenerator, ExperimentRefuse> {
    if train.len() < 2 {
        return Err(ExperimentRefuse::ConstructionsDisagree);
    }
    let mut certificates = Vec::new();
    for &(graph, protected) in train {
        let id = identify(graph, protected).map_err(|_| ExperimentRefuse::ConstructionsDisagree)?;
        let basis = construction_basis("spanning-tree", graph);
        let simple = construction_simple("simple-cycles", graph);
        retrospective_merge(&basis, &simple)?;
        if id.h1_dimension != basis.h1_dimension {
            return Err(ExperimentRefuse::ConstructionsDisagree);
        }
        let solved = stacked_cycle_repair(graph, protected)
            .map_err(|_| ExperimentRefuse::ConstructionsDisagree)?;
        let agreed = audit_stacked_certificate(graph, protected, &solved.certificate)
            .map_err(|_| ExperimentRefuse::ConstructionsDisagree)?;
        if !agreed {
            return Err(ExperimentRefuse::ConstructionsDisagree);
        }
        certificates.push(solved.certificate);
    }
    Ok(VerifiedGenerator {
        method: STACKED_METHOD,
        applicability: STACKED_APPLICABILITY,
        operation: StackedOperation {
            method: STACKED_METHOD,
            applicability: STACKED_APPLICABILITY,
            solve: stacked_cycle_repair,
        },
        certificates,
    })
}

pub fn repetition_as_law(_successes: u32) -> Result<VerifiedGenerator, ExperimentRefuse> {
    Err(ExperimentRefuse::RepetitionIsNotALaw)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Repair {
    pub graph: SignedGraph,
    pub ops: u64,
    pub identity: Identity,
    /// Present when the repair was the stacked solver. The mask search has none.
    pub certificate: Option<RepairCertificate>,
}

pub fn apply_generator(
    graph: &SignedGraph,
    protected: &[usize],
    generator: &VerifiedGenerator,
) -> Result<Repair, Refuse> {
    let solved = (generator.operation.solve)(graph, protected)?;
    if !audit_stacked_certificate(graph, protected, &solved.certificate)? {
        return Err(Refuse::BadGraph("independent check disagreed"));
    }
    if solved.after.phi.increases_over(solved.before.phi) {
        return Err(Refuse::IncreasesPhi);
    }
    if solved.after.protected_sign != solved.before.protected_sign {
        return Err(Refuse::ErasedDistinction);
    }
    Ok(Repair {
        graph: solved.graph,
        ops: solved.ops,
        identity: solved.after,
        certificate: Some(solved.certificate),
    })
}

fn unprotected_edges(graph: &SignedGraph, protected: &[usize]) -> Result<Vec<usize>, Refuse> {
    let mut keep = Vec::new();
    for i in 0..protected.len() {
        let u = protected[i];
        let v = protected[(i + 1) % protected.len()];
        keep.push(graph.edge_index(u, v)?);
    }
    let mut edges = Vec::new();
    for e in 0..graph.edge_count() {
        if !keep.contains(&e) {
            edges.push(e);
        }
    }
    Ok(edges)
}

fn flip_set(graph: &SignedGraph, edges: &[usize], mask: u64) -> Result<SignedGraph, Refuse> {
    let mut current = graph.clone();
    for (i, &edge) in edges.iter().enumerate() {
        if mask & (1u64 << i) != 0 {
            current = admit_flip(&current, edge)?;
        }
    }
    Ok(current)
}

fn admit_flip(graph: &SignedGraph, edge: usize) -> Result<SignedGraph, Refuse> {
    let signs = graph.signs();
    if edge >= signs.len() {
        return Err(Refuse::BadGraph("edge out of range"));
    }
    let mut raw = Vec::new();
    for e in 0..signs.len() {
        let mut sign = signs[e];
        if e == edge {
            sign ^= 1;
        }
        raw.push(sign);
    }
    SignedGraph::try_new(graph.vertex_count(), &endpoints_with_signs(graph, &raw)?)
}

fn endpoints_with_signs(graph: &SignedGraph, signs: &[u8]) -> Result<Vec<(usize, usize, u8)>, Refuse> {
    let mut raw = Vec::new();
    for e in 0..signs.len() {
        let (u, v) = endpoints(graph, e)?;
        raw.push((u, v, signs[e]));
    }
    Ok(raw)
}

fn endpoints(graph: &SignedGraph, edge: usize) -> Result<(usize, usize), Refuse> {
    for u in 0..graph.vertex_count() {
        for v in (u + 1)..graph.vertex_count() {
            if graph.edge_index(u, v).ok() == Some(edge) {
                return Ok((u, v));
            }
        }
    }
    Err(Refuse::BadGraph("edge out of range"))
}

/// Uncrystallized path: subsets of the unprotected edges, in mask order,
/// until the first mask that clears the floor. Later masks are not scored.
pub fn brute_clear(graph: &SignedGraph, protected: &[usize]) -> Result<Repair, Refuse> {
    let edges = unprotected_edges(graph, protected)?;
    if edges.len() > 12 {
        return Err(Refuse::BadGraph("brute search fence is 12 unprotected edges"));
    }
    let original = identify(graph, protected)?;
    let mut ops = 0u64;
    let mut found = None;
    let masks = 1u64 << edges.len();
    for mask in 0..masks {
        let trial = flip_set(graph, &edges, mask)?;
        let identity = identify(&trial, protected)?;
        ops += identity.ops;
        if identity.phi.floor == 0
            && identity.protected_sign == original.protected_sign
            && identity.h1_dimension == original.h1_dimension
            && !identity.phi.increases_over(original.phi)
        {
            found = Some((trial, identity));
            break;
        }
    }
    let (graph, identity) = found.ok_or(Refuse::BadGraph("no subset clears the floor"))?;
    Ok(Repair {
        graph,
        ops,
        identity,
        certificate: None,
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    pub used_prior: bool,
    pub ops: u64,
    pub obstruction: String,
    pub distinction: u8,
    pub h1_dimension: usize,
    pub phi: Phi,
}

/// `prior` is the only channel from an earlier investigation. `None` is a
/// disconnected run and does not consult any other result.
pub fn investigate(
    graph: &SignedGraph,
    protected: &[usize],
    prior: Option<&VerifiedGenerator>,
) -> Result<Run, Refuse> {
    let repair = if let Some(generator) = prior {
        apply_generator(graph, protected, generator)?
    } else {
        brute_clear(graph, protected)?
    };
    Ok(Run {
        used_prior: prior.is_some(),
        ops: repair.ops,
        obstruction: repair.identity.obstruction_id(),
        distinction: repair.identity.protected_sign,
        h1_dimension: repair.identity.h1_dimension,
        phi: repair.identity.phi,
    })
}

pub fn bowtie() -> SignedGraph {
    SignedGraph::try_new(
        5,
        &[
            (0, 1, 1),
            (1, 2, 1),
            (2, 0, 1),
            (0, 3, 0),
            (3, 4, 0),
            (4, 0, 0),
        ],
    )
    .expect("bowtie")
}

pub fn bowtie_protected() -> Vec<usize> {
    vec![0, 3, 4]
}

pub fn train_pair() -> SignedGraph {
    SignedGraph::try_new(
        6,
        &[
            (0, 1, 1),
            (1, 2, 1),
            (2, 0, 1),
            (3, 4, 0),
            (4, 5, 0),
            (5, 3, 0),
        ],
    )
    .expect("train pair")
}

pub fn train_pair_protected() -> Vec<usize> {
    vec![3, 4, 5]
}

pub fn held_out_graph() -> SignedGraph {
    SignedGraph::try_new(
        9,
        &[
            (0, 1, 1),
            (1, 2, 1),
            (2, 0, 1),
            (3, 4, 0),
            (4, 5, 0),
            (5, 3, 0),
            (6, 7, 1),
            (7, 8, 1),
            (8, 6, 1),
        ],
    )
    .expect("held out")
}

pub fn held_out_protected() -> Vec<usize> {
    vec![3, 4, 5]
}

pub fn complete_k4() -> SignedGraph {
    let mut edges = Vec::new();
    for u in 0..4 {
        for v in (u + 1)..4 {
            edges.push((u, v, 1u8));
        }
    }
    SignedGraph::try_new(4, &edges).expect("K4")
}

pub fn even_triangle() -> SignedGraph {
    SignedGraph::try_new(3, &[(0, 1, 0), (1, 2, 0), (2, 0, 0)]).expect("even triangle")
}

pub fn odd_triangle() -> SignedGraph {
    SignedGraph::try_new(3, &[(0, 1, 1), (1, 2, 1), (2, 0, 1)]).expect("odd triangle")
}

pub fn single_edge() -> SignedGraph {
    SignedGraph::try_new(2, &[(0, 1, 0)]).expect("edge")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Representative {
    pub obstruction_before: String,
    pub obstruction_after: String,
    pub distinction_before: u8,
    pub distinction_after: u8,
    pub h1_dimension: usize,
    pub phi_before: String,
    pub phi_after: String,
    pub separation: String,
    pub held_out_reuse_ops: u64,
    pub uncrystallized_ops: u64,
    pub obstruction_signs: Vec<u8>,
    pub distinction_signs: Vec<u8>,
    pub authority_effect: Option<&'static str>,
}

fn triangle_signs(graph: &SignedGraph, vertices: &[usize]) -> Result<Vec<u8>, Refuse> {
    let mut signs = Vec::new();
    for i in 0..vertices.len() {
        let e = graph.edge_index(vertices[i], vertices[(i + 1) % vertices.len()])?;
        signs.push(graph.signs()[e]);
    }
    Ok(signs)
}

/// Shipped entry used by the binary. Builds the fixtures, the grid, and both costs.
pub fn representative_report() -> Result<Representative, Refuse> {
    let graph = bowtie();
    let protected = bowtie_protected();
    let grid = square_grid(&graph, &protected)?;
    let train_g = train_pair();
    let train_p = train_pair_protected();
    let generator = discover(&[(&graph, protected.as_slice()), (&train_g, train_p.as_slice())])
        .map_err(|_| Refuse::BadGraph("training constructions disagree"))?;
    let held = held_out_graph();
    let held_p = held_out_protected();
    let reused = investigate(&held, &held_p, Some(&generator))?;
    let fresh = investigate(&held, &held_p, None)?;
    if reused.ops >= fresh.ops {
        return Err(Refuse::BadGraph("held-out reuse was not cheaper"));
    }
    if crate::authority_effect().is_some() {
        return Err(Refuse::BadGraph("authority effect is not none"));
    }
    Ok(Representative {
        obstruction_before: grid.lift.obstruction_before,
        obstruction_after: grid.lift.obstruction_after,
        distinction_before: grid.lift.distinction_before,
        distinction_after: grid.lift.distinction_after,
        h1_dimension: grid.lift.h1_before,
        phi_before: grid.levels[0].phi.label(),
        phi_after: grid.levels[1].phi.label(),
        separation: grid.levels[0]
            .separation
            .label()
            .map_err(|_| Refuse::BadGraph("level separation"))?,
        held_out_reuse_ops: reused.ops,
        uncrystallized_ops: fresh.ops,
        obstruction_signs: triangle_signs(&graph, &[0, 1, 2])?,
        distinction_signs: triangle_signs(&graph, &protected)?,
        authority_effect: crate::authority_effect(),
    })
}

pub fn representative_json() -> Result<String, Refuse> {
    let r = representative_report()?;
    let authority = match r.authority_effect {
        None => "null".to_string(),
        Some(text) => format!("\"{text}\""),
    };
    Ok(format!(
        "{{\"obstruction_before\":\"{}\",\"obstruction_after\":\"{}\",\"distinction_before\":{},\"distinction_after\":{},\"h1_dimension\":{},\"phi_before\":\"{}\",\"phi_after\":\"{}\",\"separation\":\"{}\",\"held_out_reuse_ops\":{},\"uncrystallized_ops\":{},\"obstruction_signs\":[{}],\"distinction_signs\":[{}],\"authority_effect\":{authority}}}",
        r.obstruction_before,
        r.obstruction_after,
        r.distinction_before,
        r.distinction_after,
        r.h1_dimension,
        r.phi_before,
        r.phi_after,
        r.separation,
        r.held_out_reuse_ops,
        r.uncrystallized_ops,
        r.obstruction_signs
            .iter()
            .map(|s| s.to_string())
            .collect::<Vec<_>>()
            .join(","),
        r.distinction_signs
            .iter()
            .map(|s| s.to_string())
            .collect::<Vec<_>>()
            .join(","),
    ))
}

pub fn experiment_receipts() -> Result<String, Refuse> {
    let graph = bowtie();
    let protected = bowtie_protected();
    let connected = investigate(&graph, &protected, None)?;
    let generator = discover(&[
        (&graph, protected.as_slice()),
        (&train_pair(), train_pair_protected().as_slice()),
    ])
    .map_err(|_| Refuse::BadGraph("training constructions disagree"))?;
    let next = investigate(&held_out_graph(), &held_out_protected(), Some(&generator))?;
    let disconnected = investigate(&held_out_graph(), &held_out_protected(), None)?;
    let cut = symmetry_cut(&complete_k4())?;
    let burnside = triangle_rotation_burnside();
    let large = large_group_generator_average(5001);
    let even = even_triangle();
    let vanished = vanished_class_as_h1_zero(&even, &[0, 1, 2]);
    let basis = construction_basis("spanning-tree", &graph);
    let simple = construction_simple("simple-cycles", &graph);
    let merged = retrospective_merge(&basis, &simple);
    let named = Construction {
        name: "h1",
        correspondence: "",
        signs: None,
        cycle_rows: None,
        obstruction_odd: basis.obstruction_odd,
        h1_dimension: basis.h1_dimension,
    };
    let named_other = Construction {
        name: "h1-alias",
        correspondence: "",
        signs: None,
        cycle_rows: None,
        obstruction_odd: basis.obstruction_odd,
        h1_dimension: basis.h1_dimension,
    };
    let name_only = retrospective_merge(&named, &named);
    let readout_only = retrospective_merge(&named, &named_other);
    let euler = merge_euler_with_syndrome(&even);
    let euler_odd = merge_euler_with_syndrome(&odd_triangle());
    let repeated = repetition_as_law(5);
    let burnside_line = match burnside {
        OrbitReport::Counted {
            orbits,
            enumerated,
            group_order,
            configurations,
        } => format!("counted orbits={orbits} enumerated={enumerated} group_order={group_order} configurations={configurations}"),
        OrbitReport::NotBurnside { reason } => format!("not-burnside {reason}"),
    };
    let large_line = match large {
        OrbitReport::NotBurnside { reason } => format!("not-burnside {reason}"),
        OrbitReport::Counted { .. } => "counted".to_string(),
    };
    Ok(format!(
        "workflow result used_prior_next={} ops_fresh_bowtie={} ops_next={} ops_disconnected={} negative_control=disconnected_used_prior={}\nsymmetry result basis_ops={} naive_ops={} agree={} h1={} negative_control_vanished={:?} negative_control_large_group={large_line} burnside={burnside_line}\nretrospective result constructions_correspondence={:?} negative_control_name_only={:?} negative_control_readout={:?} negative_control_euler_even={:?} negative_control_euler_odd={:?}\ncrystallization result held_out_ops={} uncrystallized_ops={} phi_after={} negative_control_repetition={:?}\n",
        next.used_prior,
        connected.ops,
        next.ops,
        disconnected.ops,
        disconnected.used_prior,
        cut.basis_ops,
        cut.naive_ops,
        cut.basis_odd == cut.naive_odd,
        cut.h1_dimension,
        vanished,
        merged,
        name_only,
        readout_only,
        euler,
        euler_odd,
        next.ops,
        disconnected.ops,
        next.phi.label(),
        repeated,
    ))
}
