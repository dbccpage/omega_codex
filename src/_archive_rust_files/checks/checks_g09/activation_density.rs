//! Published LGGR I activation-density numerical helpers (binary64).
//! Powers use platform powf; this is a grid search, not a continuous optimizer.
#[derive(Clone, Copy, Debug)]
pub struct Parameters {
    pub c_base: f64,
    pub gamma_c: f64,
    pub d_base: f64,
    pub kappa: f64,
    pub gamma_d: f64,
}
impl Default for Parameters {
    fn default() -> Self {
        Self {
            c_base: 0.5,
            gamma_c: 0.5,
            d_base: 0.0,
            kappa: 0.8,
            gamma_d: 1.5,
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub struct Point {
    pub capability: f64,
    pub defect: f64,
    pub score: f64,
}
pub const GRID_POINTS: usize = 1001;
/// Scalar element of the source ndarray expression. Capability is not clipped.
// NumPy 2.4.2 ndarray ** Python float 0.5 dispatches to sqrt.
fn array_power(alpha: f64, exponent: f64) -> f64 {
    if exponent == 0.5 {
        alpha.sqrt()
    } else {
        alpha.powf(exponent)
    }
}
pub fn point(alpha: f64, p: Parameters) -> Point {
    let capability = p.c_base + (1.0 - p.c_base) * array_power(alpha, p.gamma_c);
    let raw = p.d_base + p.kappa * array_power(alpha, p.gamma_d);
    // Comparison-based clipping preserves NaNs; f64::min/max would suppress them.
    let defect = if raw < 0.0 {
        0.0
    } else if raw > 1.0 {
        1.0
    } else {
        raw
    };
    let score = capability * (1.0 - defect);
    Point {
        capability,
        defect,
        score,
    }
}
/// One-dimensional float64 array interface. Input order and length are preserved.
pub fn activation_density_curve(alpha: &[f64], p: Parameters) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let mut c = Vec::with_capacity(alpha.len());
    let mut d = Vec::with_capacity(alpha.len());
    let mut s = Vec::with_capacity(alpha.len());
    for &a in alpha {
        let q = point(a, p);
        c.push(q.capability);
        d.push(q.defect);
        s.push(q.score);
    }
    (c, d, s)
}
/// np.linspace(0,1,1001): multiply the rounded step, not divide each index.
pub fn activation_grid() -> [f64; GRID_POINTS] {
    std::array::from_fn(|i| {
        if i == GRID_POINTS - 1 {
            1.0
        } else {
            (i as f64) * (1.0 / 1000.0)
        }
    })
}
/// First maximum, with the first NaN selected as in NumPy argmax.
/// An empty slice has no maximum. Equal values retain their first index.
pub fn first_argmax(values: &[f64]) -> Option<usize> {
    if values.is_empty() {
        return None;
    }
    let mut best = 0;
    for i in 1..values.len() {
        if values[best].is_nan() {
            break;
        }
        if values[i].is_nan() || values[i] > values[best] {
            best = i;
        }
    }
    Some(best)
}
pub fn find_optimal_activation_density(p: Parameters) -> (f64, f64) {
    let alphas = activation_grid();
    let (_, _, scores) = activation_density_curve(&alphas, p);
    let best = first_argmax(&scores).expect("nonempty fixed grid");
    (alphas[best], scores[best])
}
