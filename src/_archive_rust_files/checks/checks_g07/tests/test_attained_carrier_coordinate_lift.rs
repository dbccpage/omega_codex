use num_bigint::BigInt;
use num_rational::BigRational as Q;

type Pair = (Q, Q);

fn q(numerator: i32, denominator: i32) -> Q {
    Q::new(BigInt::from(numerator), BigInt::from(denominator))
}

#[derive(Clone, Copy)]
struct Triangle {
    claims: [i32; 3],
    prices: [i32; 3],
}

impl Triangle {
    fn cost(self, z: i32, w: i32) -> i32 {
        let labels = [0, w, z, 0];
        labels
            .windows(2)
            .zip(self.claims)
            .zip(self.prices)
            .map(|((edge, claim), price)| price * (claim - (edge[1] - edge[0])).abs())
            .sum()
    }

    fn direct_minimum(self) -> i32 {
        (-2..=2)
            .flat_map(|z| (-3..=3).map(move |w| self.cost(z, w)))
            .min()
            .unwrap()
    }
}

fn triangle(claims: [i32; 3], price: i32) -> Triangle {
    Triangle {
        claims,
        prices: [price; 3],
    }
}

// Enumerate full carrier assignments. The root is zero and one z is shared
// across the three charts. The three private labels vary independently.
fn carrier_costs(charts: [Triangle; 3]) -> impl Iterator<Item = ([i32; 4], [i32; 3])> {
    (-2..=2).flat_map(move |z| {
        (-3..=3).flat_map(move |a| {
            (-3..=3).flat_map(move |b| {
                (-3..=3).map(move |c| {
                    let labels = [z, a, b, c];
                    let costs = std::array::from_fn(|i| charts[i].cost(z, labels[i + 1]));
                    (labels, costs)
                })
            })
        })
    })
}

fn mass(pair: &Pair) -> Q {
    &pair.0 * &pair.0 + &pair.1 * &pair.1
}

fn readout(costs: [i32; 3], roots: &[Q; 3], phases: [&Pair; 3]) -> Option<[Q; 3]> {
    let total: i32 = costs.iter().sum();
    if total == 0
        || (0..3).any(|i| &roots[i] * &roots[i] != q(costs[i], total) || mass(phases[i]) != q(1, 1))
    {
        return None;
    }
    Some(std::array::from_fn(|i| {
        let coordinate = (&roots[i] * &phases[i].0, &roots[i] * &phases[i].1);
        mass(&coordinate)
    }))
}

#[test]
fn exact_readout_for_every_attaining_assignment_in_the_three_carrier_fixtures() {
    let free = Triangle {
        claims: [1, -1, 0],
        prices: [0, 7, 0],
    };
    let fixed = Triangle {
        claims: [1, 0, 0],
        prices: [0, 3, 2],
    };
    let fixtures = [
        (
            [triangle([1, 0, 0], 9), triangle([-1, 0, 0], 16), free],
            [3, 4, 0],
            5,
            [0, 0, 4, 0, 0],
        ),
        (
            [triangle([2, -1, 0], 25), triangle([0, -1, 0], 144), fixed],
            [5, 12, 0],
            13,
            [0, 0, 4, 0, 0],
        ),
        (
            [free, triangle([2, -1, 0], 16), triangle([1, 0, 0], 9)],
            [0, 4, -3],
            5,
            [0, 0, 4, 1, 0],
        ),
    ];
    let phases = [
        (q(1, 1), q(0, 1)),
        (q(-1, 1), q(0, 1)),
        (q(0, 1), q(1, 1)),
        (q(0, 1), q(-1, 1)),
        (q(3, 5), q(4, 5)),
        (q(12, 13), q(-5, 13)),
    ];
    let mut comparisons = 0;
    for (charts, root_numerators, denominator, expected_at_overlap) in fixtures {
        let minima = charts.map(Triangle::direct_minimum);
        assert_eq!(minima, root_numerators.map(|a| a * a));
        let roots = root_numerators.map(|a| q(a, denominator));
        let mut witnesses_at_overlap = [0; 5];
        for (labels, observed) in carrier_costs(charts) {
            if observed != minima {
                continue;
            }
            witnesses_at_overlap[(labels[0] + 2) as usize] += 1;
            let total_cost: i32 = observed.iter().sum();
            for a in &phases {
                for b in &phases {
                    for c in &phases {
                        let report = readout(observed, &roots, [a, b, c]).unwrap();
                        assert_eq!(report, observed.map(|cost| q(cost, total_cost)));
                        assert_eq!(report.into_iter().sum::<Q>(), q(1, 1));
                        comparisons += 1;
                    }
                }
            }
        }
        assert_eq!(witnesses_at_overlap, expected_at_overlap);
    }
    assert_eq!(comparisons, 2_808);
}

#[test]
fn missing_joint_attainment_and_missing_scalar_witnesses_are_detected_separately() {
    let first = Triangle {
        claims: [0, 0, 1],
        prices: [0, 1, 1],
    };
    let second = Triangle {
        claims: [0, 0, -1],
        prices: [0, 1, 1],
    };
    let incompatible = [first, second, triangle([0, 0, 0], 0)];
    assert_eq!(incompatible.map(Triangle::direct_minimum), [0; 3]);
    assert!(carrier_costs(incompatible).all(|(_, costs)| costs != [0; 3]));

    let identity = (q(1, 1), q(0, 1));
    let zero = (q(0, 1), q(0, 1));
    let zero_root = [q(0, 1), q(0, 1), q(0, 1)];
    let roots = [q(3, 5), q(4, 5), q(0, 1)];
    assert!(readout([0; 3], &zero_root, [&identity; 3]).is_none());
    assert!(readout([9, 16, 0], &zero_root, [&identity; 3]).is_none());
    assert!(readout([9, 16, 0], &roots, [&zero, &identity, &identity]).is_none());
    assert!(readout([9, 16, 0], &roots, [&identity, &identity, &zero]).is_none());
}
