//! Direct finite checks of the ordered return and the exact rational descent controls.

use std::collections::BTreeMap;

#[derive(Clone, Copy)]
struct Cycle {
    claims: [i64; 2],
    prices: [i64; 2],
}

impl Cycle {
    fn staged(self, stage: i64) -> Self {
        Self {
            claims: self.claims.map(|claim| stage * claim),
            ..self
        }
    }

    fn charge(self) -> i64 {
        self.prices.into_iter().min().unwrap() * self.claims.into_iter().sum::<i64>()
    }
}

// Every residual with the same circulation is realized by an integer potential on
// the directed cycle. Zero potential bounds the optimum, and positive edge prices
// bound all residuals within that cost. Enumerate those residuals by partial sums.
fn minimum_cost(claims: &[i64], prices: &[i64]) -> i64 {
    assert_eq!(claims.len(), prices.len());
    assert!(prices.iter().all(|price| *price > 0));
    let budget: i64 = claims
        .iter()
        .zip(prices)
        .map(|(claim, price)| claim.abs() * price)
        .sum();
    let target = claims.iter().sum::<i64>();
    let mut costs = BTreeMap::from([(0, 0)]);
    for price in prices {
        let mut extended = BTreeMap::new();
        for (sum, cost) in costs {
            let bound = (budget - cost) / price;
            for residual in -bound..=bound {
                let candidate = cost + residual.abs() * price;
                extended
                    .entry(sum + residual)
                    .and_modify(|best: &mut i64| *best = (*best).min(candidate))
                    .or_insert(candidate);
            }
        }
        costs = extended;
    }
    costs[&target]
}

fn paired_minimum(cycle: Cycle, stage: i64) -> i64 {
    let staged = cycle.staged(stage);
    let claims: [i64; 4] =
        std::array::from_fn(|edge| staged.claims[edge / 2] * staged.claims[edge % 2]);
    let price = *cycle.prices.iter().min().unwrap();
    minimum_cost(&claims, &[price * price; 4])
}

fn paired_readout<const N: usize>(cycles: &[Cycle; N], stage: [i64; N]) -> i64 {
    cycles
        .iter()
        .zip(stage)
        .map(|(cycle, factor)| paired_minimum(*cycle, factor))
        .sum()
}

fn resolved_readout<const N: usize>(cycles: &[Cycle; N], stage: [i64; N]) -> i64 {
    cycles
        .iter()
        .zip(stage)
        .map(|(cycle, factor)| {
            let staged = cycle.staged(factor);
            let minimum = minimum_cost(&staged.claims, &staged.prices);
            minimum * minimum
        })
        .sum()
}

#[test]
fn active_coordinates_and_shared_staging() {
    let cycles = [
        Cycle {
            claims: [2, -1],
            prices: [3, 2],
        },
        Cycle {
            claims: [1, -1],
            prices: [1, 3],
        },
        Cycle {
            claims: [-1, 0],
            prices: [2, 1],
        },
    ];
    let charges = cycles.map(Cycle::charge);
    assert_eq!(charges, [2, 0, -1]);
    let staged_charges =
        |stage: [i64; 3]| std::array::from_fn::<_, 3, _>(|i| cycles[i].staged(stage[i]).charge());
    let mut count = 0;
    for a in -1..=1 {
        for b in -1..=1 {
            for c in -1..=1 {
                let u = [a, b, c];
                let v = [c, -b, a];
                assert_eq!(
                    staged_charges(u) == staged_charges(v),
                    u[0] == v[0] && u[2] == v[2]
                );
                let plus = std::array::from_fn(|i| u[i] + v[i]);
                let minus = std::array::from_fn(|i| u[i] - v[i]);
                let dot: i64 = staged_charges(u)
                    .into_iter()
                    .zip(staged_charges(v))
                    .map(|(x, y)| x * y)
                    .sum();
                let paired_plus = paired_readout(&cycles, plus);
                let paired_minus = paired_readout(&cycles, minus);
                assert_eq!(paired_plus, resolved_readout(&cycles, plus));
                assert_eq!(paired_minus, resolved_readout(&cycles, minus));
                assert_eq!(paired_plus - paired_minus, 4 * dot);
                count += 1;
            }
        }
    }
    assert_eq!(count, 27);
}

fn ordered_row(step: &[usize; 8], stages: &[i64; 8], seed: usize) -> [i64; 4] {
    let one = step[seed];
    let two = step[one];
    let three = step[two];
    assert_eq!(step[three], seed);
    [stages[seed], stages[three], stages[two], stages[one]]
}

fn odd([a, b, c, d]: [i64; 4]) -> [i64; 2] {
    [a - c, b - d]
}

fn odd_pair(cycle: Cycle, u: [i64; 4], v: [i64; 4]) -> [i64; 2] {
    let [ur, ui] = odd(u);
    let [vr, vi] = odd(v);
    let polar = |x, y| paired_minimum(cycle, x + y) - paired_minimum(cycle, x - y);
    [polar(ur, vr) + polar(ui, vi), polar(ur, vi) - polar(ui, vr)]
}

#[test]
fn attained_return_rotates_the_readout_and_the_common_anchor() {
    let a = [4, 7, 6, 5, 0, 3, 2, 1];
    let b = [5, 4, 7, 6, 1, 0, 3, 2];
    for x in 0..8 {
        assert_eq!(a[a[x]], x);
        assert_eq!(b[b[x]], x);
        assert_ne!(a[x], x);
        assert_ne!(b[x], x);
    }
    let step = a.map(|x| b[x]);
    let unit = Cycle {
        claims: [1, 0],
        prices: [1, 1],
    };
    let u = [1, 0, 0, 0, 0, 0, 0, 0];
    let v = [1, -1, 0, 0, 0, 0, 0, 0];
    let cap = |staging| paired_minimum(unit, staging);
    for seed in 0..4 {
        let row = ordered_row(&step, &u, seed);
        let shifted = ordered_row(&step, &u, step[seed]);
        let [a, b, c, d] = row;
        let [re, im] = odd(row);
        assert_eq!(shifted, [d, a, b, c]);
        assert_eq!(odd(shifted), [-im, re]);
        assert_eq!(
            4 * row.into_iter().map(cap).sum::<i64>(),
            cap(a + b + c + d) + cap(a - b + c - d) + 2 * (cap(re) + cap(im))
        );
        let other = ordered_row(&step, &v, seed);
        let other_shifted = ordered_row(&step, &v, step[seed]);
        assert_eq!(
            odd_pair(unit, shifted, other_shifted),
            odd_pair(unit, row, other)
        );
    }
    let row = ordered_row(&step, &u, 0);
    let shifted = ordered_row(&step, &u, step[0]);
    assert_eq!(odd_pair(unit, row, row), [4, 0]);
    assert_eq!(odd_pair(unit, row, shifted), [0, 4]);
}

#[derive(Clone, Copy)]
struct GaussianFraction {
    re: i64,
    im: i64,
    den: i64,
}

impl GaussianFraction {
    fn new(re: i64, im: i64, den: i64) -> Self {
        assert!(den > 0);
        Self { re, im, den }
    }

    fn add(self, other: Self) -> Self {
        Self::new(
            self.re * other.den + other.re * self.den,
            self.im * other.den + other.im * self.den,
            self.den * other.den,
        )
    }

    fn mul(self, other: Self) -> Self {
        Self::new(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
            self.den * other.den,
        )
    }

    fn equivalent(self, other: Self) -> bool {
        self.re * other.den == other.re * self.den && self.im * other.den == other.im * self.den
    }

    fn same_norm(self, other: Self) -> bool {
        (self.re * self.re + self.im * self.im) * other.den * other.den
            == (other.re * other.re + other.im * other.im) * self.den * self.den
    }
}

fn clear_pair([a, b]: [GaussianFraction; 2]) -> [GaussianFraction; 2] {
    let denominator = a.den * b.den;
    [
        GaussianFraction::new(a.re * b.den, a.im * b.den, denominator),
        GaussianFraction::new(b.re * a.den, b.im * a.den, denominator),
    ]
}

fn row_action([a, b]: [GaussianFraction; 2], [u, v]: [GaussianFraction; 2]) -> GaussianFraction {
    a.mul(u).add(b.mul(v))
}

#[test]
fn rational_clearing_preserves_the_support_obstruction() {
    let f = GaussianFraction::new;
    let entries = [
        f(0, 0, 1),
        f(0, 0, 3),
        f(1, 0, 2),
        f(0, 1, 3),
        f(1, 1, 5),
        f(-2, 3, 4),
        f(2, 0, 4),
    ];
    let tests = [
        ([f(1, 0, 2), f(1, 0, 3)], [f(2, 0, 4), f(-2, 0, 6)]),
        ([f(1, 0, 2), f(0, 1, 3)], [f(2, 0, 4), f(0, -2, 6)]),
    ];
    let mut obstructed = 0;
    for a in entries {
        for b in entries {
            let row = [a, b];
            let cleared = clear_pair(row);
            assert!(a.equivalent(cleared[0]) && b.equivalent(cleared[1]));
            let mut collision = false;
            for (u, v) in tests {
                assert!(u[0].same_norm(v[0]) && u[1].same_norm(v[1]));
                let left = row_action(row, u);
                let right = row_action(row, v);
                assert!(left.equivalent(row_action(cleared, clear_pair(u))));
                assert!(right.equivalent(row_action(cleared, clear_pair(v))));
                collision |= !left.same_norm(right);
            }
            let zero = f(0, 0, 1);
            assert_eq!(collision, !a.equivalent(zero) && !b.equivalent(zero));
            obstructed += usize::from(collision);
        }
    }
    assert_eq!(obstructed, 25);
}
