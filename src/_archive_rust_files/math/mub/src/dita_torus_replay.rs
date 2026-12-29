//! Exact replay of the six Diţă common-unbiased-vector covers in dimension six.
//! Closed vector boxes and outward-rounded coefficients share fixed denominators.
use crate::native::campaign::mub6_dita_seed_cover::{
    dita_seed_triple_columns, dita_seed_triple_is_pairwise_mu, resolve_genuine_dita_qa,
};
use crate::native::exact::mub6_cover::{box_touches_torus, EnclosedTriple};
use crate::native::exact::mub6_cover_run::{gauge_fixed_torus_region, presplit_region};
use crate::native::exact::mub6_cyclotomic_enclosure::{cyc24_real_imag_enclosure, SqrtBox};
use engine_kernel::interval::Interval;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::ToPrimitive;
use serde::Deserialize;

const DIM: usize = 6;
const AXES: usize = 2 * DIM;
const COLUMNS: usize = 2 * DIM; // The standard basis is checked by the torus test.
const PRESPLIT: u32 = 6;
pub const CHUNKS: usize = 1 << PRESPLIT;
const LOCAL_DEPTH: usize = 32;
const GRID: i64 = 160_000;
const COEFF: i64 = 1_000_000_000_000;
const UNIT: i128 = GRID as i128 * COEFF as i128;
const TICKS: i128 = 1_000_000_000_000;
// Squared-overlap gap numerator is divided by 6 * UNIT². The division is exact here.
const GAP_DEN_PER_TICK: i128 = 6 * UNIT * UNIT / TICKS;
const _: () = assert!(6 * UNIT * UNIT % TICKS == 0);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Scope {
    Point,
    Neighborhood,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Claim {
    pub dx: i64,
    pub dy: i64,
    pub qa: i64,
    pub scope: Scope,
    pub certified: usize,
    pub off_torus: usize,
    pub max_local_depth: usize,
    /// Lower bound on max_j | |<c_j,v>|² - 1/6 | in units of 10^-12.
    pub min_gap_ticks: u64,
}

#[derive(Default, Debug, Clone, Copy, PartialEq, Eq)]
struct Span {
    lo: i64,
    hi: i64,
}

impl Span {
    fn vector(iv: &Interval) -> Self {
        let endpoint = |q: &BigRational| {
            let n = q * BigInt::from(GRID);
            assert!(n.is_integer());
            n.to_integer().to_i64().unwrap()
        };
        let span = Self {
            lo: endpoint(iv.lo()),
            hi: endpoint(iv.hi()),
        };
        assert!(span.lo >= -GRID && span.hi <= GRID);
        span
    }

    fn coefficient(iv: &Interval, padding: i64) -> Self {
        let scale = BigInt::from(COEFF);
        let lo = (iv.lo() * &scale).floor().to_integer().to_i64().unwrap() - padding;
        let hi = (iv.hi() * &scale).ceil().to_integer().to_i64().unwrap() + padding;
        assert!(lo >= -COEFF && hi <= COEFF);
        Self { lo, hi }
    }

    fn bisect(self) -> [Self; 2] {
        assert!(self.hi > self.lo && (self.lo + self.hi) % 2 == 0);
        let mid = (self.lo + self.hi) / 2;
        [Self { hi: mid, ..self }, Self { lo: mid, ..self }]
    }

    fn product(self, other: Self) -> Self {
        let p = [
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        ];
        Self {
            lo: *p.iter().min().unwrap(),
            hi: *p.iter().max().unwrap(),
        }
    }

    fn neg(self) -> Self {
        Self {
            lo: -self.hi,
            hi: -self.lo,
        }
    }

    fn squares(self) -> (i128, i128) {
        let far = self.hi.abs().max(self.lo.abs()) as i128;
        let near = self.lo.max(-self.hi).max(0) as i128;
        (near * near, far * far)
    }
}

#[derive(Default, Clone, Copy)]
struct Image {
    re: Span,
    im: Span,
}

impl Image {
    fn scaled(self, x: Span) -> Self {
        Self {
            re: self.re.product(x),
            im: self.im.product(x),
        }
    }

    // Changes to the four endpoint sums when replacing one axis's contribution.
    fn change_from(self, old: Self) -> Self {
        Self {
            re: Span {
                lo: self.re.lo - old.re.lo,
                hi: self.re.hi - old.re.hi,
            },
            im: Span {
                lo: self.im.lo - old.im.lo,
                hi: self.im.hi - old.im.hi,
            },
        }
    }

    fn add(self, delta: Self) -> Self {
        Self {
            re: Span {
                lo: self.re.lo + delta.re.lo,
                hi: self.re.hi + delta.re.hi,
            },
            im: Span {
                lo: self.im.lo + delta.im.lo,
                hi: self.im.hi + delta.im.hi,
            },
        }
    }

    // Distance from 1/6 to the interval for re²+im², times 6 * scale².
    fn gap(self, scale: i128) -> i128 {
        let (rlo, rhi) = self.re.squares();
        let (ilo, ihi) = self.im.squares();
        let target = scale * scale;
        (6 * (rlo + ilo) - target)
            .max(target - 6 * (rhi + ihi))
            .max(0)
    }
}

type Images = [Image; COLUMNS];
type BoxOnGrid = [Span; AXES];

struct Tree {
    axes: Vec<usize>,
    // Per-axis heap (1 is the root). Both closed children meet at the exact midpoint.
    spans: [Vec<Span>; AXES],
    changes: [Vec<Images>; AXES],
    root: Images,
}

impl Tree {
    fn new(dx: i64, dy: i64, scope: Scope) -> Self {
        let root = gauge_fixed_torus_region().each_ref().map(Span::vector);
        let mut widths = root.map(|s| s.hi - s.lo);
        let mut spans = root.map(|s| vec![Span::default(), s]);
        let mut axes = Vec::new();
        for _ in 0..PRESPLIT as usize + LOCAL_DEPTH {
            let widest = widths.iter().max().unwrap();
            let axis = widths.iter().position(|w| w == widest).unwrap();
            let intervals = &mut spans[axis];
            for parent in intervals.len() / 2..intervals.len() {
                let [left, right] = intervals[parent].bisect();
                intervals.extend([left, right]);
            }
            widths[axis] /= 2;
            axes.push(axis);
        }

        let columns = dita_seed_triple_columns(dx, dy);
        assert_eq!(columns.len(), 3 * DIM);
        let radicals = SqrtBox::standard();
        let padding = match scope {
            Scope::Point => 0,
            Scope::Neighborhood => COEFF / 1000,
        };
        let mut factors = [[Image::default(); COLUMNS]; AXES];
        for (j, column) in columns[DIM..].iter().enumerate() {
            for (k, entry) in column.iter().enumerate() {
                let (a, b) = cyc24_real_imag_enclosure(&entry.conj(), &radicals);
                let re = Span::coefficient(&a, padding);
                let im = Span::coefficient(&b, padding);
                factors[2 * k][j] = Image { re, im };
                factors[2 * k + 1][j] = Image {
                    re: im.neg(),
                    im: re,
                };
            }
        }
        let mut root_images = Images::default();
        let changes = std::array::from_fn(|axis| {
            let terms: Vec<Images> = spans[axis]
                .iter()
                .map(|s| factors[axis].map(|c| c.scaled(*s)))
                .collect();
            for (sum, term) in root_images.iter_mut().zip(terms[1]) {
                *sum = sum.add(term);
            }
            (0..terms.len())
                .map(|i| std::array::from_fn(|j| terms[i][j].change_from(terms[i / 2][j])))
                .collect()
        });
        Self {
            axes,
            spans,
            changes,
            root: root_images,
        }
    }

    fn child(&self, axis: usize, index: usize, parent: &Images) -> Images {
        std::array::from_fn(|j| parent[j].add(self.changes[axis][index][j]))
    }

    fn visit(
        &self,
        depth: usize,
        indices: &mut [usize; AXES],
        images: &Images,
        report: &mut Summary,
    ) {
        let local = depth - PRESPLIT as usize;
        report.max_local_depth = report.max_local_depth.max(local);
        for k in 0..DIM {
            let (a, b) = (2 * k, 2 * k + 1);
            let component = Image {
                re: self.spans[a][indices[a]],
                im: self.spans[b][indices[b]],
            };
            if component.gap(GRID as i128) > 0 {
                report.off_torus += 1;
                return;
            }
        }
        let mut best = 0;
        let mut column = 0;
        let mut sum_sq = 0;
        for (j, image) in images.iter().enumerate() {
            let ticks = image.gap(UNIT) / GAP_DEN_PER_TICK;
            sum_sq += ticks * ticks;
            if ticks > best {
                best = ticks;
                column = j;
            }
        }
        // Same 10^-9 subdivision threshold as the historical prefilter, rounded down
        // to integer ticks. At the depth limit any strictly positive witness suffices.
        if best > 0 && (sum_sq > TICKS * TICKS / 1_000_000_000 || local == LOCAL_DEPTH) {
            report.certified += 1;
            let best = u64::try_from(best).unwrap();
            if best < report.min_gap_ticks {
                report.min_gap_ticks = best;
                report.witness = Some((column, std::array::from_fn(|a| self.spans[a][indices[a]])));
            }
            return;
        }
        if local == LOCAL_DEPTH {
            report.unresolved += 1;
            return;
        }
        let axis = self.axes[depth];
        let parent = indices[axis];
        for child in [2 * parent, 2 * parent + 1] {
            indices[axis] = child;
            self.visit(depth + 1, indices, &self.child(axis, child, images), report);
        }
        indices[axis] = parent;
    }

    fn chunk(&self, id: usize, original: &BoxOnGrid) -> Summary {
        let mut indices = [1; AXES];
        let mut images = self.root;
        for depth in 0..PRESPLIT as usize {
            let axis = self.axes[depth];
            let side = (id >> (PRESPLIT as usize - 1 - depth)) & 1;
            indices[axis] = 2 * indices[axis] + side;
            images = self.child(axis, indices[axis], &images);
        }
        let derived: BoxOnGrid = std::array::from_fn(|a| self.spans[a][indices[a]]);
        assert_eq!(
            &derived, original,
            "chunk {id} disagrees with the rational partition"
        );
        let mut report = Summary::empty();
        self.visit(PRESPLIT as usize, &mut indices, &images, &mut report);
        report
    }
}

#[derive(Debug)]
pub struct Summary {
    pub certified: usize,
    pub off_torus: usize,
    pub unresolved: usize,
    pub max_local_depth: usize,
    pub min_gap_ticks: u64,
    witness: Option<(usize, BoxOnGrid)>,
}

impl Summary {
    fn empty() -> Self {
        Self {
            certified: 0,
            off_torus: 0,
            unresolved: 0,
            max_local_depth: 0,
            min_gap_ticks: u64::MAX,
            witness: None,
        }
    }

    fn accumulate(&mut self, chunk: Self) {
        self.certified += chunk.certified;
        self.off_torus += chunk.off_torus;
        self.unresolved += chunk.unresolved;
        self.max_local_depth = self.max_local_depth.max(chunk.max_local_depth);
        if chunk.min_gap_ticks < self.min_gap_ticks {
            self.min_gap_ticks = chunk.min_gap_ticks;
            self.witness = chunk.witness;
        }
    }
}

/// Rebuild each requested chunk from the basis entries. Accept a claim only after the
/// entire canonical partition and its strictly positive lower bound have been checked.
pub fn verify(claim: &Claim, chunk_ids: &[usize]) -> Result<Summary, String> {
    if resolve_genuine_dita_qa(claim.dx, claim.dy)? != claim.qa {
        return Err("incorrect product basis".into());
    }
    if claim.min_gap_ticks == 0 {
        return Err("the claimed gap must be positive".into());
    }
    if chunk_ids.len() != CHUNKS {
        return Err(format!("expected {CHUNKS} chunks"));
    }
    let mut seen = [false; CHUNKS];
    for &id in chunk_ids {
        if id >= CHUNKS || std::mem::replace(&mut seen[id], true) {
            return Err(format!("invalid or duplicate chunk {id}"));
        }
    }
    if !dita_seed_triple_is_pairwise_mu(claim.dx, claim.dy) {
        return Err("the seed failed the exact basis checks".into());
    }
    let tree = Tree::new(claim.dx, claim.dy, claim.scope);
    let chunks = presplit_region(gauge_fixed_torus_region(), PRESPLIT);
    assert_eq!(chunks.len(), CHUNKS);
    let mut summary = Summary::empty();
    for &id in chunk_ids {
        summary.accumulate(tree.chunk(id, &chunks[id].each_ref().map(Span::vector)));
    }
    if summary.unresolved != 0 || summary.certified == 0 {
        return Err(format!("incomplete cover: {summary:?}"));
    }
    if (
        summary.certified,
        summary.off_torus,
        summary.max_local_depth,
    ) != (claim.certified, claim.off_torus, claim.max_local_depth)
    {
        return Err(format!("cover counts disagree: {summary:?}"));
    }
    if summary.min_gap_ticks < claim.min_gap_ticks {
        return Err(format!("claimed gap exceeds replay: {summary:?}"));
    }
    // Cross-check the weakest leaf's named column with the original rational
    // interval implementation. The standard-basis residual vanishes on this box.
    let (j, cell) = summary.witness.as_ref().ok_or("no certified leaf")?;
    let rational = cell.map(|s| {
        let endpoint = |v: i64| BigRational::new(v.into(), GRID.into());
        Interval::new(endpoint(s.lo), endpoint(s.hi))
    });
    let cols = dita_seed_triple_columns(claim.dx, claim.dy);
    let mut selected = cols[..DIM].to_vec();
    selected.push(cols[DIM + *j].clone());
    let delta = match claim.scope {
        Scope::Point => BigRational::from_integer(0.into()),
        Scope::Neighborhood => BigRational::new(1.into(), 1000.into()),
    };
    let exact = EnclosedTriple::widened_from_exact_columns(&selected, &delta);
    let gap = BigRational::new(summary.min_gap_ticks.into(), TICKS.into());
    if !box_touches_torus(&rational) || exact.residual_sq_lower(&rational) < &gap * &gap {
        return Err("rational cross-check of the weakest leaf failed".into());
    }
    Ok(summary)
}
