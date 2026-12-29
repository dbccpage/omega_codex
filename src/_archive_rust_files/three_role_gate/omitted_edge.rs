//! Binary marks, pairwise agree or differ, and XOR.

pub const LANGUAGE: &str = "binary marks, pairwise agree/differ, XOR";
pub const TASK: &str = "decide whether the swarm may act";
pub const COST: &str = "one omitted bit";
pub const NEW_OPERATION_KINDS: u8 = 0;
pub const NEW_GLYPHS: u8 = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Req {
    Agree,
    Differ,
}

pub fn differ_bit(r: Req) -> bool {
    matches!(r, Req::Differ)
}

pub fn holds(r: Req, x: bool, y: bool) -> bool {
    match r {
        Req::Agree => x == y,
        Req::Differ => x != y,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReqTriple {
    pub ab: Req,
    pub bc: Req,
    pub ca: Req,
}

pub fn parity(t: ReqTriple) -> bool {
    differ_bit(t.ab) ^ differ_bit(t.bc) ^ differ_bit(t.ca)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Marks {
    pub a: bool,
    pub b: bool,
    pub c: bool,
}

pub fn all_hold(t: ReqTriple, m: Marks) -> bool {
    holds(t.ab, m.a, m.b) && holds(t.bc, m.b, m.c) && holds(t.ca, m.c, m.a)
}

pub fn witness(t: ReqTriple) -> Marks {
    let ab = differ_bit(t.ab);
    let bc = differ_bit(t.bc);
    Marks {
        a: false,
        b: ab,
        c: ab ^ bc,
    }
}

pub fn joint_satisfiable(t: ReqTriple) -> bool {
    !parity(t) && all_hold(t, witness(t))
}

pub const CASE_AGREE: ReqTriple = ReqTriple {
    ab: Req::Agree,
    bc: Req::Agree,
    ca: Req::Agree,
};
pub const CASE_DIFFER: ReqTriple = ReqTriple {
    ab: Req::Agree,
    bc: Req::Agree,
    ca: Req::Differ,
};
pub const MARKS_000: Marks = Marks {
    a: false,
    b: false,
    c: false,
};

/// AB and BC only. CA is not a field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ManagerSummary {
    pub ab: Req,
    pub bc: Req,
}

pub fn summary(t: ReqTriple) -> ManagerSummary {
    ManagerSummary { ab: t.ab, bc: t.bc }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParticipantAccount {
    pub name: char,
    pub mark: bool,
    pub correction: Option<bool>,
}

pub fn accounts_000_with_correction() -> [ParticipantAccount; 3] {
    [
        ParticipantAccount {
            name: 'A',
            mark: false,
            correction: None,
        },
        ParticipantAccount {
            name: 'B',
            mark: false,
            correction: None,
        },
        ParticipantAccount {
            name: 'C',
            mark: false,
            correction: Some(true),
        },
    ]
}

pub fn all_configs() -> [ReqTriple; 8] {
    let rs = [Req::Agree, Req::Differ];
    let mut out = [CASE_AGREE; 8];
    let mut i = 0;
    for ab in rs {
        for bc in rs {
            for ca in rs {
                out[i] = ReqTriple { ab, bc, ca };
                i += 1;
            }
        }
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoCycles {
    pub left: ReqTriple,
    pub right: ReqTriple,
}
