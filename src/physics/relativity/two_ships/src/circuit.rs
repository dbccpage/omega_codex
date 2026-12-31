//! Four-amplitude reference simulator of the two-clock experiment.
//!
//! State: `½ Σ e^{i(aj + bk + χjk)} |jk⟩`, Alice's bit first. Conventions:
//! `Z|0⟩ = |0⟩`, `X` real, `Y|0⟩ = i|1⟩`. Analyzers stay with the named ships:
//! `A₀ = −X`, `A₁ = Z`, `B₀ = (Z+X)/√2`, `B₁ = (Z−X)/√2`, and
//! `S = E₀₀ + E₀₁ + E₁₀ − E₁₁`.

use crate::field::{rat, Cx, Surd, R};

pub type Mat2 = [[Cx; 2]; 2];
pub type Rho = [[Cx; 4]; 4];

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Ship {
    Alice,
    Bob,
}

/// Which ship makes the detour, i.e. which fine hand gets the extra half turn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Itinerary {
    AliceTravels,
    BobTravels,
    NobodyTravels,
}

/// A local phase pulse fired by a ship's own pointer. It names a pointer tick and
/// nothing about the fine hand, so no energy is read to decide when to fire.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pulse {
    pub ship: Ship,
    pub pointer_tick: u32,
    pub phase: Cx,
}

/// What the ships keep before the analyzers are used: itinerary-level facts only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RetainedLog {
    pub fired: Vec<(Ship, u32)>,
    pub gate_complete: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CircuitError {
    NotUnitPhase,
    CoherenceOutOfRange,
}

/// Local pulses of an itinerary: the traveller's hand gains `π`.
pub fn itinerary_pulses(it: Itinerary) -> Vec<Pulse> {
    let half = Cx::int(-1);
    let p = |ship| Pulse { ship, pointer_tick: 1, phase: half.clone() };
    match it {
        Itinerary::AliceTravels => vec![p(Ship::Alice)],
        Itinerary::BobTravels => vec![p(Ship::Bob)],
        Itinerary::NobodyTravels => vec![],
    }
}

/// Pure two-clock state, amplitudes in the order `00, 01, 10, 11`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State(pub [Cx; 4]);

/// Runs the pulses and the joint phase `e^{iχ}` on `|+⟩|+⟩`.
pub fn run(pulses: &[Pulse], joint: &Cx) -> Result<(State, RetainedLog), CircuitError> {
    if !joint.is_unit() || pulses.iter().any(|p| !p.phase.is_unit()) {
        return Err(CircuitError::NotUnitPhase);
    }
    let half = Cx::real(Surd::from(rat(1, 2)));
    let mut c = [half.clone(), half.clone(), half.clone(), half];
    let mut order: Vec<&Pulse> = pulses.iter().collect();
    order.sort_by_key(|p| (p.pointer_tick, p.ship));
    for p in &order {
        let hit = match p.ship {
            Ship::Alice => [2, 3],
            Ship::Bob => [1, 3],
        };
        for h in hit {
            c[h] = &c[h] * &p.phase;
        }
    }
    c[3] = &c[3] * joint;
    let fired = order.iter().map(|p| (p.ship, p.pointer_tick)).collect();
    Ok((State(c), RetainedLog { fired, gate_complete: true }))
}

impl State {
    pub fn rho(&self) -> Rho {
        std::array::from_fn(|i| std::array::from_fn(|j| &self.0[i] * &self.0[j].conj()))
    }
    /// Probabilities of an energy-basis photograph.
    pub fn energy_photograph(&self) -> [Surd; 4] {
        std::array::from_fn(|i| self.0[i].norm2())
    }
    /// Squared concurrence `4|c₀₀c₁₁ − c₀₁c₁₀|²`.
    pub fn concurrence2(&self) -> Surd {
        let c = &self.0;
        (&(&c[0] * &c[3]) - &(&c[1] * &c[2])).norm2().scale(&rat(4, 1))
    }
    /// `c₀₀ c₁₁ c̄₀₁ c̄₁₀`: unchanged by any local phase on either ship.
    pub fn mixed_product(&self) -> Cx {
        let c = &self.0;
        &(&c[0] * &c[3]) * &(&c[1].conj() * &c[2].conj())
    }
}

/// Multiplies each ship's coherence by a real factor in `[0, 1]`. A pointer that
/// logs which branch the fine hand took lowers that ship's factor.
pub fn dephase(rho: &Rho, alice: &R, bob: &R) -> Result<Rho, CircuitError> {
    let ok = |q: &R| *q >= rat(0, 1) && *q <= rat(1, 1);
    if !ok(alice) || !ok(bob) {
        return Err(CircuitError::CoherenceOutOfRange);
    }
    Ok(std::array::from_fn(|i| {
        std::array::from_fn(|j| {
            let mut f = rat(1, 1);
            if i >> 1 != j >> 1 {
                f *= alice;
            }
            if i & 1 != j & 1 {
                f *= bob;
            }
            rho[i][j].scale(&f)
        })
    }))
}

pub fn pauli(c: char) -> Mat2 {
    let (z, o) = (Cx::int(0), Cx::int(1));
    let m = Cx::int(-1);
    let i = Cx::i();
    match c {
        'I' => [[o.clone(), z.clone()], [z, o]],
        'X' => [[z.clone(), o.clone()], [o, z]],
        'Y' => [[z.clone(), &m * &i], [i, z]],
        'Z' => [[o, z.clone()], [z, m]],
        _ => panic!("unknown Pauli label {c}"),
    }
}

/// `p·Z + q·X`.
pub fn zx(p: &Surd, q: &Surd) -> Mat2 {
    let r = |s: &Surd| Cx::real(s.clone());
    [[r(p), r(q)], [r(q), r(&-p)]]
}

pub fn alice_analyzer(x: bool) -> Mat2 {
    if x {
        zx(&Surd::one(), &Surd::zero())
    } else {
        zx(&Surd::zero(), &Surd::int(-1))
    }
}

pub fn bob_analyzer(y: bool) -> Mat2 {
    let h = Surd::root2(1, 2);
    if y {
        zx(&h, &-&h)
    } else {
        zx(&h, &h)
    }
}

/// `tr(ρ · A⊗B)`; the imaginary part is zero for Hermitian inputs.
pub fn expect(rho: &Rho, a: &Mat2, b: &Mat2) -> Surd {
    let mut t = Cx::int(0);
    for i in 0..4 {
        for j in 0..4 {
            let o = &a[j >> 1][i >> 1] * &b[j & 1][i & 1];
            t = &t + &(&rho[i][j] * &o);
        }
    }
    t.re
}

pub fn correlator(rho: &Rho, a: char, b: char) -> Surd {
    expect(rho, &pauli(a), &pauli(b))
}

/// `p(a, b | x, y)` with outcome bit `0` for `+1`.
pub fn outcome_table(rho: &Rho, x: bool, y: bool) -> [[Surd; 2]; 2] {
    let (ma, mb) = (alice_analyzer(x), bob_analyzer(y));
    let (id, q) = (pauli('I'), rat(1, 4));
    let e = expect(rho, &ma, &mb);
    let ea = expect(rho, &ma, &id);
    let eb = expect(rho, &id, &mb);
    std::array::from_fn(|a| {
        std::array::from_fn(|b| {
            let (sa, sb) = (1 - 2 * a as i64, 1 - 2 * b as i64);
            let s = &(&Surd::one() + &ea.scale(&rat(sa, 1))) + &eb.scale(&rat(sb, 1));
            (&s + &e.scale(&rat(sa * sb, 1))).scale(&q)
        })
    })
}

pub fn score(rho: &Rho) -> Surd {
    let mut s = Surd::zero();
    for (x, y) in [(false, false), (false, true), (true, false), (true, true)] {
        let e = expect(rho, &alice_analyzer(x), &bob_analyzer(y));
        s = if x && y { &s - &e } else { &s + &e };
    }
    s
}

/// Squared fringe visibility of one ship read alone: `⟨X⟩² + ⟨Y⟩²`.
pub fn visibility2(rho: &Rho, ship: Ship) -> Surd {
    let id = pauli('I');
    let v = |p: char| match ship {
        Ship::Alice => expect(rho, &pauli(p), &id),
        Ship::Bob => expect(rho, &id, &pauli(p)),
    };
    let (x, y) = (v('X'), v('Y'));
    &(&x * &x) + &(&y * &y)
}

/// `(1 − cos χ)/2` from the joint phase.
pub fn u_of(joint: &Cx) -> Surd {
    (&Surd::one() - &joint.re).scale(&rat(1, 2))
}
