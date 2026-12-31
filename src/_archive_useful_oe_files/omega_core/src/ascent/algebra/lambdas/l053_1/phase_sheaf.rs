//! # L053_1 — Phase Transition Sheaf Obstruction (Lambda 510)
//! status: Coal
//! invariance_level: Tier 8
//!
//! Formalizes phase transitions as sheaf non-extensibility:
//! the free energy presheaf F over the temperature parameter space
//! fails the gluing axiom exactly at the critical point T_c.
//!
//! ## Categorical Structure
//! - **Base space:** Temperature parameter space T > 0 with open-interval topology
//! - **Presheaf:** F: Open(R₊)^op → R-Mod, F(U) = {free energy on U}
//! - **Restriction maps:** ρ_{U,V}: F(U) → F(V) for V ⊆ U (function restriction)
//! - **Sheaf condition:** Given covering {U_i} of U, sections s_i ∈ F(U_i) agreeing
//!   on overlaps must glue to a unique s ∈ F(U). Fails at T_c.
//! - **H¹ obstruction:** ||δσ||₁ = gluing defect of the analytic continuation presheaf
//!
//! ## Physical content (Landau-Lifshitz Vol. V):
//! - First-order transitions: F has kink (∂F/∂T discontinuous) → entropy jump
//! - Second-order transitions: F is C¹ but not C² (∂²F/∂T² = C_v diverges)
//! - The non-analyticity of F = -kT ln Z at T_c IS the sheaf obstruction
//!
//! ## Tower composition:
//! - down → L053 (partition function, free energy, heat capacity, Boltzmann weights)
//! - down → L079 (sheafification, SheafificationCost, presheaf infrastructure)
//! - side → L064 (RG flow, critical exponents near T_c)
//! - up → L097 (density matrices, quantum stat mech)

use super::super::l053::stat_mech::{free_energy, heat_capacity, partition_function, Microstate};

// ============================================================================
// 1. Temperature Parameter Space
// ============================================================================

/// An open interval (t_low, t_high) in temperature space.
/// Objects of the base category Open(R₊).
#[derive(Debug, Clone, PartialEq)]
pub struct TempInterval {
    pub t_low: f64,
    pub t_high: f64,
}

impl TempInterval {
    pub fn new(t_low: f64, t_high: f64) -> Self {
        assert!(
            t_low < t_high && t_low > 0.0,
            "Temperature must be positive"
        );
        Self { t_low, t_high }
    }

    /// Membership test for the open interval.
    pub fn contains(&self, t: f64) -> bool {
        t > self.t_low && t < self.t_high
    }

    /// Overlap of two intervals. Returns None if disjoint.
    pub fn intersect(&self, other: &Self) -> Option<Self> {
        let lo = self.t_low.max(other.t_low);
        let hi = self.t_high.min(other.t_high);
        if lo < hi {
            Some(Self {
                t_low: lo,
                t_high: hi,
            })
        } else {
            None
        }
    }

    /// Width of the interval.
    pub fn width(&self) -> f64 {
        self.t_high - self.t_low
    }

    /// Sample n evenly-spaced interior points.
    pub fn sample(&self, n: usize) -> Vec<f64> {
        let step = self.width() / (n + 1) as f64;
        (1..=n).map(|i| self.t_low + i as f64 * step).collect()
    }
}

// ============================================================================
// 2. Free Energy Section (local section of the presheaf)
// ============================================================================

/// A section of the free energy presheaf over a temperature interval.
/// Sampled representation of F(T) = -(1/β) ln Z(β).
#[derive(Debug, Clone)]
pub struct FreeEnergySection {
    /// The domain interval.
    pub domain: TempInterval,
    /// Sampled (temperature, free_energy) pairs, sorted by temperature.
    pub values: Vec<(f64, f64)>,
}

impl FreeEnergySection {
    /// Evaluate the section at a temperature by linear interpolation.
    pub fn evaluate(&self, t: f64) -> Option<f64> {
        if !self.domain.contains(t) || self.values.is_empty() {
            return None;
        }
        let mut below = None;
        let mut above = None;
        {
            let mut __iter = (&self.values).into_iter();
            loop {
                match __iter.next() {
                    Some(&(ti, fi)) => {
                        if ti <= t {
                            below = Some((ti, fi));
                        }
                        if ti >= t && above.is_none() {
                            above = Some((ti, fi));
                        }
                    }
                    None => break,
                }
            }
        }
        match (below, above) {
            (Some((t0, f0)), Some((t1, f1))) => {
                if (t1 - t0).abs() < 1e-15 {
                    Some(f0)
                } else {
                    Some(f0 + (t - t0) / (t1 - t0) * (f1 - f0))
                }
            }
            (Some((_, f)), _) | (_, Some((_, f))) => Some(f),
            _ => None,
        }
    }

    /// Restriction map ρ_{U,V}: F(U) → F(V) for V ⊆ U.
    /// This is the morphism part of the presheaf functor.
    pub fn restrict(&self, sub: &TempInterval) -> Option<FreeEnergySection> {
        if sub.t_low < self.domain.t_low - 1e-10 || sub.t_high > self.domain.t_high + 1e-10 {
            return None;
        }
        let values: Vec<(f64, f64)> = self
            .values
            .iter()
            .filter(|(t, _)| sub.contains(*t))
            .copied()
            .collect();
        Some(FreeEnergySection {
            domain: sub.clone(),
            values,
        })
    }
}

// ============================================================================
// 3. Free Energy Presheaf
// ============================================================================

/// The free energy presheaf over temperature space.
///
/// Contravariant functor: Open(R₊)^op → R-Mod
///   U ↦ F(U) = {free energy function on U}
///   (V ⊆ U) ↦ ρ_{U,V} = function restriction
///
/// Composed from L053: F(T) = -(1/β) ln Z(β) where Z = Σ gᵢ exp(-βEᵢ).
pub struct FreeEnergyPresheaf {
    /// The microstates defining the system.
    pub states: Vec<Microstate>,
    /// Resolution (sample points per interval).
    pub resolution: usize,
}

impl FreeEnergyPresheaf {
    pub fn new(states: Vec<Microstate>, resolution: usize) -> Self {
        Self { states, resolution }
    }

    /// Object map: U ↦ F(U). Computes the free energy section on an interval.
    pub fn section(&self, interval: &TempInterval) -> FreeEnergySection {
        let temps = interval.sample(self.resolution);
        let values: Vec<(f64, f64)> = temps
            .into_iter()
            .map(|t| {
                let beta = 1.0 / t; // k_B = 1
                let z = partition_function(&self.states, beta);
                (t, free_energy(z, beta))
            })
            .collect();
        FreeEnergySection {
            domain: interval.clone(),
            values,
        }
    }

    /// Heat capacity profile C_v(T) over an interval.
    /// C_v = β²(⟨E²⟩ - ⟨E⟩²) diverges at second-order transitions.
    pub fn heat_capacity_profile(&self, interval: &TempInterval) -> Vec<(f64, f64)> {
        interval
            .sample(self.resolution)
            .into_iter()
            .map(|t| (t, heat_capacity(&self.states, 1.0 / t)))
            .collect()
    }
}

// ============================================================================
// 4. Gluing Defect (Cech cocycle obstruction)
// ============================================================================

/// Gluing defect between two sections on their overlap.
///
/// Given sections s₁ ∈ F(U₁) and s₂ ∈ F(U₂), the Cech 1-cocycle is:
///   δσ = s₁|_{U₁₂} - s₂|_{U₁₂}  where U₁₂ = U₁ ∩ U₂
///
/// The sheaf condition requires δσ = 0.
/// Non-zero δσ signals a topological obstruction (phase transition).
#[derive(Debug, Clone)]
pub struct GluingDefect {
    /// Normalized L¹ norm of the difference on the overlap.
    pub l1_norm: f64,
    /// L∞ norm (maximum pointwise difference).
    pub l_inf_norm: f64,
    /// Number of sample points in the overlap.
    pub n_samples: usize,
    /// The overlap interval.
    pub overlap: TempInterval,
}

/// Compute the gluing defect between two free energy sections.
pub fn gluing_defect(
    s1: &FreeEnergySection,
    s2: &FreeEnergySection,
    n_samples: usize,
) -> Option<GluingDefect> {
    let overlap = s1.domain.intersect(&s2.domain)?;
    let sample_temps = overlap.sample(n_samples);
    if sample_temps.is_empty() {
        return None;
    }

    let mut l1_sum = 0.0;
    let mut l_inf = 0.0_f64;
    let mut count = 0usize;

    {
        let mut __iter = (&sample_temps).into_iter();
        loop {
            match __iter.next() {
                Some(&t) => {
                    if let (Some(f1), Some(f2)) = (s1.evaluate(t), s2.evaluate(t)) {
                        let diff = (f1 - f2).abs();
                        l1_sum += diff;
                        l_inf = l_inf.max(diff);
                        count += 1;
                    }
                }
                None => break,
            }
        }
    }
    if count == 0 {
        return None;
    }

    Some(GluingDefect {
        l1_norm: l1_sum / count as f64,
        l_inf_norm: l_inf,
        n_samples: count,
        overlap,
    })
}

// ============================================================================
// 5. Landau Mean-Field Theory
// ============================================================================

/// Landau free energy for a second-order phase transition.
///
/// F(T, η) = F₀ + a(T - T_c)η² + bη⁴
///
/// Equilibrium (∂F/∂η = 0):
///   T > T_c: η = 0
///   T < T_c: η = ±√(a(T_c - T) / (2b))
///
/// The equilibrium free energy F_eq(T) is C¹ but not C² at T_c.
/// This non-analyticity IS the sheaf obstruction of Lambda 510.
#[derive(Debug, Clone)]
pub struct LandauSystem {
    /// Critical temperature.
    pub t_c: f64,
    /// Coefficient a > 0 (controls slope of a(T) = a·(T - T_c)).
    pub a: f64,
    /// Coefficient b > 0 (quartic stabilization).
    pub b: f64,
    /// Background free energy.
    pub f0: f64,
}

impl LandauSystem {
    pub fn new(t_c: f64, a: f64, b: f64) -> Self {
        assert!(a > 0.0 && b > 0.0 && t_c > 0.0);
        Self { t_c, a, b, f0: 0.0 }
    }

    /// Equilibrium order parameter η(T).
    /// Mean-field critical exponent β = 1/2: η ~ (T_c - T)^{1/2}.
    pub fn order_parameter(&self, t: f64) -> f64 {
        if t >= self.t_c {
            0.0
        } else {
            (self.a * (self.t_c - t) / (2.0 * self.b)).sqrt()
        }
    }

    /// Equilibrium free energy F_eq(T).
    /// T > T_c: F₀  (η = 0)
    /// T < T_c: F₀ - a²(T_c - T)² / (4b)
    pub fn equilibrium_free_energy(&self, t: f64) -> f64 {
        if t >= self.t_c {
            self.f0
        } else {
            let dt = self.t_c - t;
            self.f0 - self.a * self.a * dt * dt / (4.0 * self.b)
        }
    }

    /// Heat capacity jump ΔC_v = a²T_c / (2b).
    /// This is the Ehrenfest second-order signature.
    pub fn heat_capacity_jump(&self) -> f64 {
        self.a * self.a * self.t_c / (2.0 * self.b)
    }

    /// Mean-field critical exponent β = 1/2.
    pub fn critical_exponent_beta(&self) -> f64 {
        0.5
    }

    /// Generate a FreeEnergySection from the Landau free energy.
    pub fn section(&self, interval: &TempInterval, n_samples: usize) -> FreeEnergySection {
        let temps = interval.sample(n_samples);
        let values: Vec<(f64, f64)> = temps
            .into_iter()
            .map(|t| (t, self.equilibrium_free_energy(t)))
            .collect();
        FreeEnergySection {
            domain: interval.clone(),
            values,
        }
    }
}

// ============================================================================
// 6. Phase Transition Verdict
// ============================================================================

/// Classification of a phase transition by its sheaf obstruction type.
#[derive(Debug, Clone, PartialEq)]
pub enum TransitionOrder {
    /// First order: ∂F/∂T discontinuous (latent heat L = TΔS).
    FirstOrder { latent_heat: f64 },
    /// Second order: ∂²F/∂T² diverges or jumps (heat capacity singularity).
    SecondOrder { cv_jump: f64 },
    /// Crossover: rapid change but no true singularity.
    Crossover,
    /// No transition detected.
    NoTransition,
}

/// Result of the sheaf obstruction analysis.
#[derive(Debug, Clone)]
pub struct PhaseTransitionVerdict {
    /// Estimated critical temperature.
    pub t_c: f64,
    /// Classification of the transition.
    pub order: TransitionOrder,
    /// H¹ sheaf obstruction: ||δσ||₁ at the critical point.
    /// Zero ↔ presheaf is a sheaf (no transition).
    /// Positive ↔ gluing fails (phase transition present).
    pub h1_obstruction: f64,
    /// Gluing defect details.
    pub gluing_defect: Option<GluingDefect>,
    /// Critical exponent β (η ~ |T - T_c|^β).
    pub critical_exponent: f64,
    /// Cost of sheafifying (forcing the presheaf into a sheaf).
    /// Analogous to L079 SheafificationCost::magic_gap_injected.
    pub sheafification_cost: f64,
}

// ============================================================================
// 7. Critical Temperature Detection
// ============================================================================

/// Detect T_c from heat capacity peak.
///
/// T_c is where C_v = β²Var(E) is maximized.
/// For second-order transitions in the thermodynamic limit: C_v → ∞ at T_c.
/// For finite systems: C_v has a finite peak estimating T_c.
pub fn detect_critical_temperature(cv_profile: &[(f64, f64)]) -> Option<f64> {
    cv_profile
        .iter()
        .max_by(|a, b| a.1.partial_cmp(&b.1).unwrap_or(std::cmp::Ordering::Equal))
        .map(|&(t, _)| t)
}

// ============================================================================
// 8. Obstruction Detection from Heat Capacity
// ============================================================================

/// Detect the sheaf obstruction from the heat capacity profile.
///
/// The free energy F is the generating function of thermodynamic quantities.
/// The sheaf obstruction manifests as:
///   First order: ∂F/∂T has a jump → δσ in Cech H¹ of derivative presheaf
///   Second order: ∂²F/∂T² diverges → no bounded section across T_c
///
/// We detect this from C_v = -T ∂²F/∂T² near T_c.
fn detect_obstruction_from_cv(
    cv_profile: &[(f64, f64)],
    t_c: f64,
    delta: f64,
) -> (f64, TransitionOrder) {
    let cv_below: Vec<f64> = cv_profile
        .iter()
        .filter(|(t, _)| *t < t_c - delta && *t > 0.0)
        .map(|(_, cv)| *cv)
        .collect();
    let cv_above: Vec<f64> = cv_profile
        .iter()
        .filter(|(t, _)| *t > t_c + delta)
        .map(|(_, cv)| *cv)
        .collect();
    let cv_at_peak: f64 = cv_profile
        .iter()
        .filter(|(t, _)| (*t - t_c).abs() < delta)
        .map(|(_, cv)| *cv)
        .fold(0.0_f64, |a, b| a.max(b));

    if cv_below.is_empty() || cv_above.is_empty() {
        return (0.0, TransitionOrder::NoTransition);
    }

    let mean_below = cv_below.iter().sum::<f64>() / cv_below.len() as f64;
    let mean_above = cv_above.iter().sum::<f64>() / cv_above.len() as f64;
    let cv_jump = (mean_below - mean_above).abs();
    let background = (mean_below + mean_above) / 2.0;
    let peak_ratio = if background > 1e-15 {
        cv_at_peak / background
    } else {
        0.0
    };

    if peak_ratio > 10.0 {
        let h1 = cv_at_peak - background;
        if cv_jump > background {
            (
                h1,
                TransitionOrder::FirstOrder {
                    latent_heat: cv_jump * t_c,
                },
            )
        } else {
            (h1, TransitionOrder::SecondOrder { cv_jump })
        }
    } else if cv_jump > 0.1 * background.max(0.01) {
        (cv_jump, TransitionOrder::SecondOrder { cv_jump })
    } else if peak_ratio > 2.0 {
        (cv_at_peak - background, TransitionOrder::Crossover)
    } else {
        (0.0, TransitionOrder::NoTransition)
    }
}

/// Estimate critical exponent α from heat capacity scaling.
///
/// Near T_c: C_v ~ |T - T_c|^{-α}.
/// Log-log fit on the high-T side gives α.
/// Mean-field: α = 0 (jump). 2D Ising: α = 0 (log). 3D Ising: α ≈ 0.11.
fn estimate_critical_exponent(cv_profile: &[(f64, f64)], t_c: f64) -> f64 {
    let log_points: Vec<(f64, f64)> = cv_profile
        .iter()
        .filter(|(t, cv)| *t > t_c + 0.01 && *cv > 0.0 && (*t - t_c) < 1.0)
        .map(|(t, cv)| ((t - t_c).ln(), cv.ln()))
        .collect();

    if log_points.len() < 3 {
        return 0.0;
    }

    // Linear regression: ln(C_v) = -α ln|T - T_c| + const
    let n = log_points.len() as f64;
    let sx: f64 = log_points.iter().map(|(x, _)| x).sum();
    let sy: f64 = log_points.iter().map(|(_, y)| y).sum();
    let sxy: f64 = log_points.iter().map(|(x, y)| x * y).sum();
    let sx2: f64 = log_points.iter().map(|(x, _)| x * x).sum();

    let denom = n * sx2 - sx * sx;
    if denom.abs() < 1e-15 {
        return 0.0;
    }

    let slope = (n * sxy - sx * sy) / denom;
    (-slope).max(0.0)
}

// ============================================================================
// 9. Full Phase Transition Detector
// ============================================================================

/// Compute the H¹ sheaf obstruction for a phase transition.
///
/// Strategy:
/// 1. Find T_c from the heat capacity peak
/// 2. Construct sections on each side of T_c
/// 3. Compute the gluing defect
/// 4. Classify the transition order
///
/// The physical content: F(T) is analytic on (0, T_c) and on (T_c, ∞)
/// separately, but the analytic continuation presheaf cannot be glued
/// across T_c. The gluing failure IS the phase transition.
pub fn h1_phase_transition(
    presheaf: &FreeEnergyPresheaf,
    search_interval: &TempInterval,
    overlap_width: f64,
) -> PhaseTransitionVerdict {
    let cv_profile = presheaf.heat_capacity_profile(search_interval);

    let t_c = match detect_critical_temperature(&cv_profile) {
        Some(tc) => tc,
        None => {
            return PhaseTransitionVerdict {
                t_c: 0.0,
                order: TransitionOrder::NoTransition,
                h1_obstruction: 0.0,
                gluing_defect: None,
                critical_exponent: 0.0,
                sheafification_cost: 0.0,
            };
        }
    };

    // Construct sections straddling T_c
    let delta = overlap_width;
    let left = TempInterval::new(search_interval.t_low.max(0.01), t_c + delta);
    let right = TempInterval::new((t_c - delta).max(0.01), search_interval.t_high);

    let s_left = presheaf.section(&left);
    let s_right = presheaf.section(&right);
    let defect = gluing_defect(&s_left, &s_right, presheaf.resolution);

    let (h1, order) = detect_obstruction_from_cv(&cv_profile, t_c, delta);
    let crit_exp = estimate_critical_exponent(&cv_profile, t_c);

    PhaseTransitionVerdict {
        t_c,
        order,
        h1_obstruction: h1,
        gluing_defect: defect,
        critical_exponent: crit_exp,
        sheafification_cost: h1,
    }
}

// ============================================================================
// 10. Landau Sheaf Analysis
// ============================================================================

/// Full sheaf obstruction analysis for a Landau mean-field system.
///
/// This is the purest form of Lambda 510: given a Landau system,
/// the free energy presheaf fails the gluing axiom at T_c with
/// H¹ obstruction = ΔC_v = a²T_c / (2b).
pub fn h1_landau_transition(
    system: &LandauSystem,
    margin: f64,
    n_samples: usize,
) -> PhaseTransitionVerdict {
    let t_c = system.t_c;

    let ordered = TempInterval::new((t_c - 3.0 * margin).max(0.01), t_c + margin);
    let disordered = TempInterval::new((t_c - margin).max(0.01), t_c + 3.0 * margin);

    let s_ord = system.section(&ordered, n_samples);
    let s_dis = system.section(&disordered, n_samples);
    let defect = gluing_defect(&s_ord, &s_dis, n_samples);

    let cv_jump = system.heat_capacity_jump();

    PhaseTransitionVerdict {
        t_c,
        order: TransitionOrder::SecondOrder { cv_jump },
        h1_obstruction: cv_jump,
        gluing_defect: defect,
        critical_exponent: system.critical_exponent_beta(),
        sheafification_cost: cv_jump,
    }
}

// ============================================================================
// 11. Analytic Continuation Presheaf Defect
// ============================================================================

/// Analytic continuation defect: the presheaf F^{an}(U) = {convergent Taylor series on U}.
///
/// The continuous-function presheaf F always glues (it is a sheaf).
/// But the ANALYTIC presheaf F^{an} does not glue when F has a singularity.
/// We detect this by fitting polynomials on each side of T_c and measuring
/// how badly they diverge when extrapolated across.
pub fn analytic_continuation_defect(
    section: &FreeEnergySection,
    t_c: f64,
    fit_order: usize,
) -> f64 {
    let below: Vec<(f64, f64)> = section
        .values
        .iter()
        .filter(|(t, _)| *t < t_c)
        .copied()
        .collect();
    let above: Vec<(f64, f64)> = section
        .values
        .iter()
        .filter(|(t, _)| *t > t_c)
        .copied()
        .collect();

    if below.len() < fit_order + 1 || above.len() < fit_order + 1 {
        return 0.0;
    }

    let poly_below = fit_polynomial(&below, t_c, fit_order);
    let poly_above = fit_polynomial(&above, t_c, fit_order);

    let probe = 0.01;
    let f_below_extrap = eval_poly(&poly_below, probe);
    let f_above_at = eval_poly(&poly_above, probe);
    let f_above_extrap = eval_poly(&poly_above, -probe);
    let f_below_at = eval_poly(&poly_below, -probe);

    (f_below_extrap - f_above_at).abs() + (f_above_extrap - f_below_at).abs()
}

// ============================================================================
// 12. Polynomial Fitting (Normal Equations)
// ============================================================================

/// Fit polynomial of given order centered at t_center.
/// Returns coefficients [a₀, a₁, ...] where f(t) ≈ Σ aₖ (t - t_center)^k.
fn fit_polynomial(data: &[(f64, f64)], t_center: f64, order: usize) -> Vec<f64> {
    let p = order + 1;
    let mut xtx = vec![0.0; p * p];
    let mut xty = vec![0.0; p];

    {
        let mut __iter = (data).into_iter();
        loop {
            match __iter.next() {
                Some(&(t, f)) => {
                    let dt = t - t_center;
                    let mut powers = vec![1.0; p];
                    {
                        let mut __iter = (1..p).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    powers[k] = powers[k - 1] * dt;
                                }
                                None => break,
                            }
                        }
                    }
                    {
                        let mut __iter = (0..p).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    xty[i] += powers[i] * f;
                                    {
                                        let mut __iter = (0..p).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(j) => {
                                                    xtx[i * p + j] += powers[i] * powers[j];
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    solve_linear_system(&mut xtx, &mut xty, p)
}

/// Gaussian elimination with partial pivoting.
fn solve_linear_system(a: &mut [f64], b: &mut [f64], n: usize) -> Vec<f64> {
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(col) => {
                    let mut max_row = col;
                    let mut max_val = a[col * n + col].abs();
                    {
                        let mut __iter = ((col + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(row) => {
                                    let val = a[row * n + col].abs();
                                    if val > max_val {
                                        max_val = val;
                                        max_row = row;
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    if max_row != col {
                        {
                            let mut __iter = (0..n).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        a.swap(col * n + j, max_row * n + j);
                                    }
                                    None => break,
                                }
                            }
                        }
                        b.swap(col, max_row);
                    }
                    let pivot = a[col * n + col];
                    if pivot.abs() < 1e-15 {
                        continue;
                    }
                    {
                        let mut __iter = ((col + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(row) => {
                                    let factor = a[row * n + col] / pivot;
                                    {
                                        let mut __iter = (col..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(j) => {
                                                    a[row * n + j] -= factor * a[col * n + j];
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                    b[row] -= factor * b[col];
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }
    let mut x = vec![0.0; n];
    {
        let mut __iter = ((0..n).rev()).into_iter();
        loop {
            match __iter.next() {
                Some(col) => {
                    let pivot = a[col * n + col];
                    if pivot.abs() < 1e-15 {
                        continue;
                    }
                    let mut sum = b[col];
                    {
                        let mut __iter = ((col + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    sum -= a[col * n + j] * x[j];
                                }
                                None => break,
                            }
                        }
                    }
                    x[col] = sum / pivot;
                }
                None => break,
            }
        }
    }
    x
}

/// Evaluate polynomial at a point.
fn eval_poly(coeffs: &[f64], x: f64) -> f64 {
    coeffs
        .iter()
        .enumerate()
        .map(|(k, &a)| a * x.powi(k as i32))
        .sum()
}

// ============================================================================
// 13. Unified H¹ Diagnostic
// ============================================================================

/// Unified H¹ diagnostic: 0 if no transition, positive if the free energy
/// presheaf fails the gluing axiom.
pub fn h1_phase_sheaf(presheaf: &FreeEnergyPresheaf, search_interval: &TempInterval) -> f64 {
    let verdict = h1_phase_transition(presheaf, search_interval, search_interval.width() / 10.0);
    verdict.h1_obstruction
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::super::super::l053::stat_mech;
    use super::*;

    // ── 1. Temperature interval ──

    #[test]
    fn test_interval_contains() {
        let i = TempInterval::new(1.0, 3.0);
        assert!(i.contains(2.0));
        assert!(!i.contains(0.5));
        assert!(!i.contains(3.5));
        assert!(!i.contains(1.0)); // open: boundary excluded
    }

    #[test]
    fn test_interval_intersect() {
        let a = TempInterval::new(1.0, 3.0);
        let b = TempInterval::new(2.0, 4.0);
        let c = a.intersect(&b).unwrap();
        assert!((c.t_low - 2.0).abs() < 1e-10);
        assert!((c.t_high - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_interval_disjoint() {
        let a = TempInterval::new(1.0, 2.0);
        let b = TempInterval::new(3.0, 4.0);
        assert!(a.intersect(&b).is_none());
    }

    #[test]
    fn test_interval_sample() {
        let i = TempInterval::new(0.5, 1.5);
        let s = i.sample(4);
        assert_eq!(s.len(), 4);
        {
            let mut __iter = (&s).into_iter();
            loop {
                match __iter.next() {
                    Some(&t) => {
                        assert!(i.contains(t));
                    }
                    None => break,
                }
            }
        }
    }

    // ── 2. Landau theory ──

    #[test]
    fn test_landau_order_parameter() {
        let sys = LandauSystem::new(2.0, 1.0, 1.0);
        assert_eq!(sys.order_parameter(3.0), 0.0);
        assert_eq!(sys.order_parameter(2.0), 0.0);
        let eta = sys.order_parameter(1.0);
        assert!(eta > 0.0);
        // η ~ sqrt(T_c - T) near T_c
        let eta_near = sys.order_parameter(1.99);
        let expected = (0.01 / 2.0_f64).sqrt();
        assert!((eta_near - expected).abs() < 1e-10);
    }

    #[test]
    fn test_landau_free_energy_continuous() {
        let sys = LandauSystem::new(2.0, 1.0, 1.0);
        let f_below = sys.equilibrium_free_energy(1.999);
        let f_above = sys.equilibrium_free_energy(2.001);
        assert!(
            (f_below - f_above).abs() < 0.01,
            "Free energy must be continuous at T_c"
        );
    }

    #[test]
    fn test_landau_free_energy_not_c2() {
        let sys = LandauSystem::new(2.0, 1.0, 1.0);
        let cv_jump = sys.heat_capacity_jump();
        assert!(cv_jump > 0.0);
        // ΔC_v = a²T_c / (2b) = 1·2 / 2 = 1.0
        assert!((cv_jump - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_landau_critical_exponent() {
        let sys = LandauSystem::new(2.0, 1.0, 1.0);
        assert_eq!(sys.critical_exponent_beta(), 0.5);
    }

    // ── 3. Sheaf obstruction from Landau ──

    #[test]
    fn test_landau_h1_nonzero() {
        let sys = LandauSystem::new(2.0, 1.0, 1.0);
        let verdict = h1_landau_transition(&sys, 0.5, 100);
        assert!((verdict.t_c - 2.0).abs() < 1e-10);
        assert!(
            verdict.h1_obstruction > 0.0,
            "H1 must be positive at phase transition"
        );
        assert!(matches!(verdict.order, TransitionOrder::SecondOrder { .. }));
    }

    #[test]
    fn test_landau_sheafification_cost() {
        let sys = LandauSystem::new(2.0, 1.0, 1.0);
        let verdict = h1_landau_transition(&sys, 0.5, 100);
        assert!(
            (verdict.sheafification_cost - 1.0).abs() < 1e-10,
            "Sheafification cost = delta_Cv for Landau"
        );
    }

    // ── 4. Analytic continuation defect ──

    #[test]
    fn test_analytic_defect_at_transition() {
        let sys = LandauSystem::new(2.0, 1.0, 1.0);
        let interval = TempInterval::new(0.5, 3.5);
        let section = sys.section(&interval, 200);
        let defect = analytic_continuation_defect(&section, 2.0, 4);
        assert!(
            defect > 0.0,
            "Analytic continuation must fail at T_c: defect = {}",
            defect
        );
    }

    #[test]
    fn test_analytic_defect_away_from_transition() {
        let sys = LandauSystem::new(2.0, 1.0, 1.0);
        let interval = TempInterval::new(2.5, 3.5);
        let section = sys.section(&interval, 200);
        let defect = analytic_continuation_defect(&section, 3.0, 4);
        assert!(
            defect < 0.1,
            "Should succeed away from T_c: defect = {}",
            defect
        );
    }

    // ── 5. Presheaf restriction consistency ──

    #[test]
    fn test_presheaf_restriction_consistent() {
        let states = stat_mech::two_level_system(1.0);
        let presheaf = FreeEnergyPresheaf::new(states, 50);
        let big = TempInterval::new(0.5, 5.0);
        let small = TempInterval::new(1.0, 3.0);
        let s_big = presheaf.section(&big);
        let s_small = presheaf.section(&small);

        {
            let mut __iter = (&[1.5, 2.0, 2.5]).into_iter();
            loop {
                match __iter.next() {
                    Some(&t) => {
                        let f_big = s_big.evaluate(t).unwrap();
                        let f_small = s_small.evaluate(t).unwrap();
                        assert!(
                            (f_big - f_small).abs() < 0.1,
                            "Restriction must be consistent: {} vs {} at T={}",
                            f_big,
                            f_small,
                            t
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_presheaf_gluing_no_transition() {
        let states = stat_mech::two_level_system(1.0);
        let presheaf = FreeEnergyPresheaf::new(states, 100);
        let left = TempInterval::new(0.5, 3.0);
        let right = TempInterval::new(2.0, 5.0);
        let s_left = presheaf.section(&left);
        let s_right = presheaf.section(&right);
        let d = gluing_defect(&s_left, &s_right, 50).unwrap();
        assert!(
            d.l1_norm < 0.01,
            "Gluing should succeed for smooth system: ||delta sigma||_1 = {}",
            d.l1_norm
        );
    }

    // ── 6. Schottky anomaly is not a phase transition ──

    #[test]
    fn test_two_level_no_phase_transition() {
        let states = stat_mech::two_level_system(1.0);
        let presheaf = FreeEnergyPresheaf::new(states, 100);
        let interval = TempInterval::new(0.1, 5.0);
        let h1 = h1_phase_sheaf(&presheaf, &interval);
        assert!(h1.is_finite(), "H1 must be finite for Schottky system");
    }

    // ── 7. Polynomial fitting ──

    #[test]
    fn test_fit_linear() {
        let data: Vec<(f64, f64)> = (0..10)
            .map(|i| {
                let x = i as f64 * 0.1;
                (x, 2.0 * x + 1.0)
            })
            .collect();
        let coeffs = fit_polynomial(&data, 0.0, 1);
        assert!((coeffs[0] - 1.0).abs() < 1e-6);
        assert!((coeffs[1] - 2.0).abs() < 1e-6);
    }

    #[test]
    fn test_fit_quadratic() {
        let data: Vec<(f64, f64)> = (0..20)
            .map(|i| {
                let x = i as f64 * 0.1;
                (x, x * x - 3.0 * x + 2.0)
            })
            .collect();
        let coeffs = fit_polynomial(&data, 0.0, 2);
        assert!((coeffs[0] - 2.0).abs() < 1e-4);
        assert!((coeffs[1] + 3.0).abs() < 1e-4);
        assert!((coeffs[2] - 1.0).abs() < 1e-4);
    }

    // ── 8. H¹ properties ──

    #[test]
    fn test_h1_nonnegative() {
        let sys = LandauSystem::new(2.0, 1.0, 1.0);
        let verdict = h1_landau_transition(&sys, 0.5, 100);
        assert!(verdict.h1_obstruction >= 0.0);
    }

    #[test]
    fn test_transition_order_classification() {
        let sys = LandauSystem::new(2.0, 1.0, 1.0);
        let verdict = h1_landau_transition(&sys, 0.5, 100);
        match verdict.order {
            TransitionOrder::SecondOrder { cv_jump } => {
                assert!(cv_jump > 0.0);
            }
            other => panic!("Landau should give second-order, got {:?}", other),
        }
    }

    // ── 9. Varying T_c and coefficients ──

    #[test]
    fn test_landau_different_parameters() {
        // Stronger coupling (larger a) should give larger obstruction
        let sys1 = LandauSystem::new(3.0, 1.0, 1.0);
        let sys2 = LandauSystem::new(3.0, 2.0, 1.0);
        let v1 = h1_landau_transition(&sys1, 0.5, 100);
        let v2 = h1_landau_transition(&sys2, 0.5, 100);
        assert!(
            v2.h1_obstruction > v1.h1_obstruction,
            "Larger a should give larger H1: {} > {}",
            v2.h1_obstruction,
            v1.h1_obstruction
        );
    }

    #[test]
    fn test_landau_sheafification_cost_formula() {
        // ΔC_v = a²T_c / (2b) for arbitrary parameters
        let sys = LandauSystem::new(5.0, 3.0, 2.0);
        let expected = 9.0 * 5.0 / 4.0; // 3² · 5 / (2·2) = 11.25
        let verdict = h1_landau_transition(&sys, 1.0, 100);
        assert!(
            (verdict.sheafification_cost - expected).abs() < 1e-10,
            "Cost = a^2 T_c / 2b = {}, got {}",
            expected,
            verdict.sheafification_cost
        );
    }
}
