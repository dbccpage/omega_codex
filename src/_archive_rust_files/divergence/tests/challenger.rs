use perception_divergence::{bhw, challenger, kuran, normalize, reclass, Dag, Descent, Edge, Kind, Local, Node, Pool};

#[test]
fn drift_matches_lean() {
    // Lean: drift
    assert_eq!(normalize(1, &challenger::FLIGHTS), vec![1, 2, 3, 4]);
}

#[test]
fn challenger_gap_is_three_orders() {
    // Lean: challenger_gap
    let r = challenger::dag().residuals().unwrap();
    let by: Vec<(&str, i64)> = r.iter().map(|x| (x.node.as_str(), x.residual)).collect();
    assert_eq!(
        by,
        vec![
            ("thiokol_engineering", 0),
            ("thiokol_management", 3),
            ("msfc_srb_project", 3),
            ("level_i_ii", 3)
        ]
    );
    let top = r.last().unwrap();
    assert_eq!((top.institutional_exp, top.pooled_exp), (5, 2));
}

#[test]
fn local_green_global_red() {
    let d = challenger::dag();
    assert!(d.local_checks().unwrap().iter().all(|(_, _, v)| *v == Local::Green));
    let top = d.index("level_i_ii").unwrap();
    match d.descent(top).unwrap() {
        Descent::Collision { report, exps, .. } => {
            assert_eq!(report, 0);
            assert_ne!(exps.0, exps.1);
        }
        other => panic!("expected collision, got {other:?}"),
    }
    // Lean: collision_lower_bound; spread 5-2 = 3 -> ceil(3/2) = 2
    assert_eq!(d.irreducible(top).unwrap(), 2);
    // Engineering level has no collision under Max pooling.
    let eng = d.index("thiokol_engineering").unwrap();
    assert!(matches!(d.descent(eng).unwrap(), Descent::Decoder(_)));
    assert_eq!(d.irreducible(eng).unwrap(), 0);
}

#[test]
fn gap_by_prefix_matches_lean() {
    // Lean: gap_by_prefix — the gap for level 3 opens only on the third flight.
    let gaps: Vec<i64> = normalize(1, &challenger::FLIGHTS)
        .iter()
        .map(|&t| challenger::BELIEF[reclass(t, 3) as usize] - challenger::BELIEF[3])
        .collect();
    assert_eq!(gaps, vec![0, 0, 0, 3]);
}

#[test]
fn no_drift_no_gap() {
    // Lean: no_drift_no_gap — with theta = 1 everywhere, residual is zero for all 64 assignments.
    let mut d = challenger::dag();
    for n in d.nodes.iter_mut() {
        if let Kind::Institution { theta, history, .. } = &mut n.kind {
            *theta = 1;
            history.clear();
        }
    }
    let top = d.index("level_i_ii").unwrap();
    assert!(matches!(d.descent(top).unwrap(), Descent::Decoder(_)));
    assert_eq!(d.irreducible(top).unwrap(), 0);
}

#[test]
fn unjustified_theta_is_locally_red() {
    let mut d = challenger::dag();
    if let Kind::Institution { theta, .. } = &mut d.nodes[4].kind {
        *theta = 3;
    }
    let reds = d.local_checks().unwrap().into_iter().filter(|(_, _, v)| *v != Local::Green).count();
    assert_eq!(reds, 1);
}

#[test]
fn biased_channel_without_reclassification() {
    // Crawford–Sobel style coarsening on a single edge: {0,1}->0, {2,3}->2.
    let d = Dag {
        k: 4,
        belief: vec![5, 4, 3, 2],
        evidence_pool: Pool::Max,
        nodes: vec![
            Node { id: "a".into(), kind: Kind::Actor { signal: 3 } },
            Node {
                id: "i".into(),
                kind: Kind::Institution { pool: Pool::Max, theta: 0, theta0: 0, history: vec![] },
            },
        ],
        edges: vec![Edge { from: 0, to: 1, map: vec![0, 0, 2, 2] }],
    };
    assert_eq!(d.residuals().unwrap()[0].residual, 1);
    assert_eq!(d.irreducible(1).unwrap(), 1);
}

#[test]
fn cycle_rejected() {
    let mut d = challenger::dag();
    d.edges.push(Edge::identity(6, 4, 4));
    assert!(d.validate().unwrap_err().contains("cycle"));
}

#[test]
fn kuran_matches_lean() {
    // Lean: room_stalls, room_tips, falsification_gap
    let room = [0, 0, 3, 3, 4];
    assert_eq!(kuran::cascade(&room), vec![0, 2]);
    let mut tipped = vec![2];
    tipped.extend_from_slice(&room);
    assert_eq!(kuran::outcome(&tipped), 6);
    assert_eq!(kuran::falsification_gap(&room, 5), 3);
    assert_eq!(kuran::tipping_gap(&room), 1);
}

#[test]
fn bhw_cascade_hides_evidence() {
    // Two early +1 signals start an up-cascade; four later -1 signals are never revealed.
    let r = bhw::run(&[1, 1, -1, -1, -1, -1]);
    assert_eq!(r.cascade_at, Some(2));
    assert_eq!(r.actions, vec![1, 1, 1, 1, 1, 1]);
    assert_eq!(r.residual, -4); // pooled -2 minus public +2
}

#[test]
fn enumeration_is_bounded() {
    // 12 actors at k = 4 is 4^12 = 2^24 > ENUM_LIMIT: refused, not attempted.
    let mut nodes: Vec<Node> =
        (0..12).map(|i| Node { id: format!("a{i}"), kind: Kind::Actor { signal: 0 } }).collect();
    nodes.push(Node {
        id: "i".into(),
        kind: Kind::Institution { pool: Pool::Max, theta: 1, theta0: 1, history: vec![] },
    });
    let edges = (0..12).map(|i| Edge::identity(i, 12, 4)).collect();
    let d = Dag { k: 4, belief: vec![5, 4, 3, 2], evidence_pool: Pool::Max, nodes, edges };
    assert!(d.descent(12).unwrap_err().contains("ENUM_LIMIT"));
    assert!(d.irreducible(12).unwrap_err().contains("ENUM_LIMIT"));
}

#[test]
fn local_checks_reject_invalid_structure() {
    let mut d = challenger::dag();
    d.edges.push(Edge::identity(6, 4, 4));
    assert!(d.local_checks().is_err());
}
