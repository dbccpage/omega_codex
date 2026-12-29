use engine_finite_probability::local_deterministic::LocalVertexLimits;
use engine_number_theory::rational::ri;
use engine_quantum_physics::finite_bell_extension::BellLimits;
use engine_wdp::genesis_bell::*;
use engine_wdp::genesis_carrier::{CarrierLimits, CarrierRequest, PassageAnswer, PassageQuestion};
use engine_wdp::genesis_joint_dynamics::*;
use engine_wdp::genesis_passage::PassageEvent::*;

fn limits() -> BellLimits {
    BellLimits {
        vertices: LocalVertexLimits {
            assignments: 256,
            coordinates: 256,
            entries: 65536,
        },
        solver_cells: 1_000_000,
    }
}
pub fn token_response_experiment() -> PassageBellRequest {
    let carrier = CarrierRequest {
        seeds: (0..4)
            .map(|mask| {
                (0..2)
                    .filter(|bit| mask & (1 << bit) != 0)
                    .map(|bit| AdmitOcc(10 + 10 * bit))
                    .collect()
            })
            .collect(),
        alphabet: vec![SetBudget(0)],
        questions: vec![PassageQuestion::HasToken(10), PassageQuestion::HasToken(20)],
        limits: CarrierLimits::default(),
    };
    let settings: Vec<_> = [10, 20]
        .into_iter()
        .map(|t| PassageMeasurement {
            word: vec![0],
            question: PassageQuestion::HasToken(t),
            outcomes: vec![PassageAnswer::Bool(false), PassageAnswer::Bool(true)],
        })
        .collect();
    PassageBellRequest {
        joint: PassageJointRequest {
            left: carrier.clone(),
            right: carrier,
            pairs: (0..4).flat_map(|l| (0..4).map(move |r| (l, r))).collect(),
            interactions: vec![],
            max_cells: 100_000,
        },
        preparation_word: vec![0, 1],
        left_settings: settings.clone(),
        right_settings: settings,
        law: PreparationLaw::Shared(vec![ri(1) / ri(16); 16]),
        bell_limits: limits(),
        max_cells: 100_000,
    }
}
pub fn expose_hidden_token() -> PassageBellRequest {
    let left = CarrierRequest {
        seeds: vec![vec![AdmitOcc(10)], vec![AdmitOcc(20)]],
        alphabet: vec![],
        questions: vec![PassageQuestion::OccurrenceCount],
        limits: CarrierLimits::default(),
    };
    let right = CarrierRequest {
        seeds: vec![vec![SetLicense(false)], vec![SetLicense(true)]],
        alphabet: vec![SetLicense(false), SetLicense(true)],
        questions: vec![PassageQuestion::Licensed],
        limits: CarrierLimits::default(),
    };
    PassageBellRequest {
        joint: PassageJointRequest {
            left,
            right,
            pairs: vec![(0, 0), (0, 1), (1, 0), (1, 1)],
            interactions: vec![LicenseInteraction {
                source: Side::Left,
                question: PassageQuestion::HasToken(10),
            }],
            max_cells: 100_000,
        },
        preparation_word: vec![2],
        left_settings: vec![PassageMeasurement {
            word: vec![],
            question: PassageQuestion::OccurrenceCount,
            outcomes: vec![PassageAnswer::Count(1)],
        }],
        right_settings: vec![PassageMeasurement {
            word: vec![],
            question: PassageQuestion::Licensed,
            outcomes: vec![PassageAnswer::Bool(false), PassageAnswer::Bool(true)],
        }],
        law: PreparationLaw::Shared(vec![ri(1) / ri(4); 4]),
        bell_limits: limits(),
        max_cells: 100_000,
    }
}
pub fn setting_dependent_experiment() -> PassageBellRequest {
    let mut request = token_response_experiment();
    request.law = PreparationLaw::ByContext(
        (0..2)
            .flat_map(|x| {
                (0..2).map(move |y| {
                    (0..4)
                        .flat_map(|l| {
                            (0..4).map(move |r| {
                                let a = (l >> x) & 1;
                                let b = (r >> y) & 1;
                                if (a ^ b) == x * y {
                                    ri(1) / ri(10)
                                } else {
                                    ri(1) / ri(40)
                                }
                            })
                        })
                        .collect()
                })
            })
            .collect(),
    );
    request
}
