#[derive(Clone, Copy, Debug)]
struct Chart {
    claims: [i32; 3],
    prices: [i32; 3],
}

impl Chart {
    // Read the three actual edge differences from one carrier assignment.
    fn cost(self, overlap: i32, interior: i32) -> i32 {
        let differences = [interior, overlap - interior, -overlap];
        self.claims
            .into_iter()
            .zip(self.prices)
            .zip(differences)
            .map(|((claim, price), difference)| price * (claim - difference).abs())
            .sum()
    }

    // The left branch has two edges and the return branch has one edge.
    fn centers_and_rates(self) -> (i32, i32, i32, i32) {
        let [first, second, back] = self.claims;
        let [a, b, c] = self.prices;
        (first + second, -back, a.min(b), c)
    }

    fn interval(self) -> Option<(i32, i32)> {
        let (there, back, left_rate, right_rate) = self.centers_and_rates();
        match left_rate.cmp(&right_rate) {
            std::cmp::Ordering::Less => Some((back, back)),
            std::cmp::Ordering::Greater => Some((there, there)),
            std::cmp::Ordering::Equal if left_rate == 0 => None,
            std::cmp::Ordering::Equal => Some((there.min(back), there.max(back))),
        }
    }

    fn minimum(self) -> i32 {
        let (there, back, left_rate, right_rate) = self.centers_and_rates();
        left_rate.min(right_rate) * (there - back).abs()
    }

    fn interior_at(self, overlap: i32) -> i32 {
        if self.prices[0] <= self.prices[1] {
            overlap - self.claims[1]
        } else {
            self.claims[0]
        }
    }
}

fn common_value(charts: &[Chart]) -> Option<i32> {
    let mut bounds = charts.iter().filter_map(|chart| chart.interval());
    let Some((mut low, mut high)) = bounds.next() else {
        return Some(0);
    };
    for (l, h) in bounds {
        low = low.max(l);
        high = high.min(h);
    }
    (low <= high).then_some(low)
}

fn direct_minimum(chart: Chart, overlap: i32) -> i32 {
    (-3..=3).map(|w| chart.cost(overlap, w)).min().unwrap()
}

fn check_family(charts: &[Chart]) {
    let minima: Vec<_> = charts
        .iter()
        .map(|&c| (-2..=2).map(|z| direct_minimum(c, z)).min().unwrap())
        .collect();
    let direct = (-2..=2).any(|z| {
        charts
            .iter()
            .zip(&minima)
            .all(|(&chart, &minimum)| (-3..=3).any(|w| chart.cost(z, w) == minimum))
    });
    let pairs = charts.iter().enumerate().all(|(i, &a)| {
        charts.iter().enumerate().all(|(j, &b)| {
            (-2..=2).any(|z| direct_minimum(a, z) == minima[i] && direct_minimum(b, z) == minima[j])
        })
    });
    let assembled = common_value(charts);
    assert_eq!(assembled.is_some(), direct, "{charts:?}");
    assert_eq!(pairs, direct, "{charts:?}");
    for (&chart, minimum) in charts.iter().zip(minima) {
        assert_eq!(chart.minimum(), minimum, "{chart:?}");
        if let Some(z) = assembled {
            let w = chart.interior_at(z);
            assert_eq!(chart.cost(z, w), minimum, "{chart:?} at ({z}, {w})");
        }
    }
}

#[test]
fn separated_carrier_matches_direct_vertex_labels() {
    let mut palette = Vec::new();
    for a in -1..=1 {
        for b in -1..=1 {
            for c in -1..=1 {
                for prices in [[0, 2, 0], [1, 1, 1], [1, 2, 2], [2, 1, 0]] {
                    palette.push(Chart {
                        claims: [a, b, c],
                        prices,
                    });
                }
            }
        }
    }
    // Each case covers all feasible cost centers in [-2,2], and the
    // smallest interior witnesses for these centers lie in [-3,3].
    let small_palette: Vec<_> = palette.iter().copied().step_by(5).collect();
    let mut count = 1;
    check_family(&[]);
    for &a in &palette {
        check_family(&[a]);
        count += 1;
        for &b in &small_palette {
            check_family(&[a, b]);
            count += 1;
            for &c in &small_palette {
                check_family(&[a, b, c]);
                count += 1;
            }
        }
    }
    assert_eq!(count, 54_757);
}

#[test]
fn identifying_private_interiors_creates_positive_gap() {
    let a = Chart {
        claims: [0, 0, 0],
        prices: [1; 3],
    };
    let b = Chart {
        claims: [1, -1, 0],
        prices: [1; 3],
    };
    check_family(&[a, b]);
    assert_eq!(common_value(&[a, b]), Some(0));
    assert_eq!((a.interior_at(0), b.interior_at(0)), (0, 1));
    let coupled = (-2..=2)
        .flat_map(|z| (-3..=3).map(move |w| a.cost(z, w) + b.cost(z, w)))
        .min();
    assert_eq!(coupled, Some(2));
}
