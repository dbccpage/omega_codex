fn has_common_point(intervals: &[(i32, i32); 4]) -> bool {
    (-2..=2).any(|x| intervals.iter().all(|&(low, high)| low <= x && x <= high))
}

#[test]
fn every_candidate_is_falsified_or_has_survived_the_finite_domain() {
    let intervals: Vec<_> = (-2..=2)
        .flat_map(|low| (low..=2).map(move |high| (low, high)))
        .collect();
    let cross: Vec<_> = (0..4)
        .flat_map(|i| (0..4).filter(move |&j| j != i).map(move |j| (i, j)))
        .collect();
    let mut bad = [false; 4096];
    let mut configurations = 0;
    for &a in &intervals {
        for &b in &intervals {
            for &c in &intervals {
                for &d in &intervals {
                    let group = [a, b, c, d];
                    let mut mask = 0;
                    for (bit, &(i, j)) in cross.iter().enumerate() {
                        if group[i].0 <= group[j].1 {
                            mask |= 1 << bit;
                        }
                    }
                    if !has_common_point(&group) {
                        bad[mask] = true;
                    }
                    configurations += 1;
                }
            }
        }
    }
    // A counterexample to a mask also refutes every subset of that mask.
    for bit in 0..cross.len() {
        for mask in 0..bad.len() {
            if mask & (1 << bit) == 0 && bad[mask | (1 << bit)] {
                bad[mask] = true;
            }
        }
    }
    let survivors: Vec<_> = bad
        .iter()
        .enumerate()
        .filter_map(|(i, &fails)| (!fails).then_some(i))
        .collect();
    assert_eq!(
        (intervals.len(), cross.len(), configurations),
        (15, 12, 50_625)
    );
    assert_eq!(survivors, [4095]);
}

#[test]
fn independently_omitting_any_cross_condition_permits_no_common_point() {
    for i in 0..4 {
        for j in 0..4 {
            if i == j {
                continue;
            }
            let mut intervals = [(0, 1); 4];
            intervals[i] = (1, 1);
            intervals[j] = (0, 0);
            assert!(!has_common_point(&intervals));
            for k in 0..4 {
                for l in 0..4 {
                    if (k, l) != (i, j) {
                        assert!(intervals[k].0 <= intervals[l].1);
                    }
                }
            }
        }
    }
}

#[test]
fn overlapping_binary_links_can_be_pairwise_compatible_and_globally_inconsistent() {
    let mut pairwise_only = 0;
    for bits in 0..8 {
        let required = [(bits & 1) != 0, (bits & 2) != 0, (bits & 4) != 0];
        let accepts = |values: [bool; 3], link: usize| {
            let (a, b) = [(0, 1), (1, 2), (0, 2)][link];
            (values[a] ^ values[b]) == required[link]
        };
        let assignments = || (0..8).map(|n| [(n & 1) != 0, (n & 2) != 0, (n & 4) != 0]);
        let pairwise = [(0, 1), (0, 2), (1, 2)]
            .into_iter()
            .all(|(a, b)| assignments().any(|values| accepts(values, a) && accepts(values, b)));
        let global = assignments().any(|values| (0..3).all(|link| accepts(values, link)));
        assert!(pairwise);
        pairwise_only += usize::from(!global);
    }
    assert_eq!(pairwise_only, 4);
}
