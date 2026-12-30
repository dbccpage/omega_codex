import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.SumOverModuli
import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Coefficients
import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.PoincareRecurrence

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Finset MeasureTheory Filter Topology
open Automorphic (pnorm_pos)
open scoped Real

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {B : ℝ} {c : Place F → ℕ → ℂ} {f g : ℝ → Hecke F → ℝ → Circle}

def IsEquicontinuousInComponents (S : Finset (Place F)) (f : ℝ → Hecke F → ℝ → Circle) : Prop := ∀ B, ∀ η > 0, ∃ δ > 0, ∀ Q ψ φ, InFamily S B Q ψ → InFamily S B Q φ →
  (∀ w, |ψ.t w - φ.t w| ≤ δ) → (∀ v ∈ S, ‖ψ.χ v.asIdeal - φ.χ v.asIdeal‖ ≤ δ) → ∀ t, |t| ≤ B → dist (f Q ψ t) (f Q φ t) ≤ η

theorem IsEquicontinuousInComponents.div (a : IsEquicontinuousInComponents S f) (b : IsEquicontinuousInComponents S g) : IsEquicontinuousInComponents S (f / g) := fun B η p => by
  obtain ⟨δ, d, a⟩ := a B _ (half_pos p)
  obtain ⟨ε, e, b⟩ := b B _ (half_pos p)
  refine ⟨_, lt_min d e, fun Q ψ φ m n x y t l => ?_⟩
  simp only [le_min_iff, forall_and] at x y
  exact (dist_div_le ..).trans (by linarith [a Q ψ φ m n x.1 y.1 t l, b Q ψ φ m n x.2 y.2 t l])

theorem IsEquicontinuousInComponents.diff (a : IsEquicontinuousInComponents S f) (h) : IsEquicontinuousInComponents S (diff h f) := by
  have {B Q ψ} (m : InFamily S B Q ψ) : InFamily S (B + |h|) Q ψ :=
    { m with ge := m.ge.trans (by gcongr; simp), frequency w := (m.frequency w).trans (by simp) }
  exact IsEquicontinuousInComponents.div (fun B η p => (a (B + |h|) η p).imp fun δ k => ⟨k.1, fun Q ψ φ m n x y t l => k.2 Q ψ φ (this m) (this n) x y _ (by grw [abs_add_le, l])⟩) a

def turn (t : ℝ) (v : Place F) : Circle := Circle.exp (t * -Real.log (pnorm v))

def product (c : Place F → ℕ → ℂ) (Q : ℝ) (ψ : Hecke F) (t : ℝ) : Circle := Circle.exp (full (twist c (turn t)) (Q ^ 2) ψ).im

structure HasInfinitelyManyNonconstantTerms (c : Place F → ℕ → ℂ) : Prop where
  small : Small c
  zero (v) : c v 0 = 0
  ne : ∃ᶠ v in cofinite, c v ≠ 0

theorem HasInfinitelyManyNonconstantTerms.diff (a : HasInfinitelyManyNonconstantTerms c) : ∀ᵐ h, ∃ d, HasInfinitelyManyNonconstantTerms d ∧ diff h (product c) = product d := by
  have : ∀ᵐ h : ℝ, ∀ (v : Place F) (k : ℕ) (n : ℤ), h ≠ n * (2 * π) / k / -Real.log (pnorm v) := by simp only [ae_all_iff, Measure.ae_ne, implies_true]
  refine this.mono fun h g => ⟨fun v k => (turn h v ^ k - 1) * c v k,
    ⟨a.small.mul (C := 1 + 1) fun v k => (norm_sub_le ..).trans (by simp), by simp [a.zero], a.ne.mono fun v n => ?_⟩, ?_⟩
  · obtain ⟨k, n⟩ := Function.ne_iff.1 n
    have : k ≠ 0 := fun e => n (e ▸ a.zero v)
    refine Function.ne_iff.2 ⟨k, mul_ne_zero (sub_ne_zero.2 fun e => ?_) n⟩
    rw [← Circle.coe_pow, Circle.coe_eq_one, turn, ← Circle.exp_natCast_mul, Circle.exp_eq_one] at e
    obtain ⟨n, e⟩ := e
    exact g v k n (by rw [← e]; field_simp [(Real.log_pos (one_lt_two.trans_le (Automorphic.two_le_pnorm v))).ne'])
  funext Q ψ t
  simp only [Phase.diff, product, ← Circle.exp_sub, ← Complex.sub_im, full, ← sum_sub_distrib]
  congr! 3
  simp only [twist, turn, add_mul, Circle.exp_add, Circle.coe_mul]
  ring

theorem diff_mul (h) : diff h (f * g) = diff h f * diff h g := by funext; exact mul_div_mul_comm ..

theorem HasInfinitelyManyNonconstantTerms.rare [HasSieve F] [Sieve.HasExpansion F] (a : HasInfinitelyManyNonconstantTerms c) (e : IsEquicontinuousInComponents S g) (cont : Cont (g * product c)) (pB : 0 < B) : Rare S B (g * product c) := by
  intro η p
  obtain ⟨ε, q, H⟩ := a.small.count a.zero a.ne S (η := η / (B + B)) (by positivity) pB
  obtain ⟨δ, d, e⟩ := e B (ε / 3) (by positivity)
  filter_upwards [eventually_le_nhds (by positivity : 0 < ε / 3)] with τ l
  filter_upwards [H δ d, eventually_gt_atTop 0] with Q H pQ
  refine (cont.share_le pQ fun t b => H (turn t) _ (filter_subset _ _) fun ψ m φ n x y => ?_).trans_eq (by simp [pB.le]; field_simp)
  rw [mem_filter] at m n
  have := dist_div_le ((g * product c) Q ψ t) (g Q ψ t) ((g * product c) Q φ t) (g Q φ t)
  grw [dist_triangle_right ((g * product c) Q ψ t) _ 1, m.2, n.2, e Q ψ φ (inFamily_of_mem m.1) (inFamily_of_mem n.1) x y t b, l] at this
  simpa [product, add_thirds] using this

theorem log_eq (A : Series S) (Z ψ t) : A.log Z ψ t = full (twist (fun v k => (∑ i, A.α v i ^ k) / (√(pnorm v) : ℂ) ^ k / k) (turn t)) Z ψ := by
  rw [full, powers, sum_sigma]
  refine sum_congr rfl fun v _ => sum_congr rfl fun k _ => ?_
  have p := pnorm_pos v
  have : (pnorm v : ℂ) ^ (1 / 2 + t * Complex.I) = √(pnorm v) / turn t v := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne'), Real.sqrt_eq_rpow, Real.rpow_def_of_pos p, turn, Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_sub]
    push_cast; ring_nf
  simp only [this, twist, div_div_eq_mul_div]
  ring

theorem continuous_phase (A : Series S) (Z) {ψ : Hecke F} (p : ψ.Primitive) : Continuous (A.phase Z ψ) := by
  obtain ⟨C, h⟩ := A.lipschitz 1 one_pos
  have : Continuous (A.γ ψ) := continuous_iff_continuousAt.2 fun u => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun t => (dist_circle ..).trans_le (h ψ p t u)) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  unfold Series.phase
  simp only [log_eq, full, twist, turn]
  fun_prop

theorem phase_div (A A' : Series S) : (fun Q ψ t => A.phase (Q ^ 2) ψ t / A'.phase (Q ^ 2) ψ t) =
    (fun _ ψ t => A.ε ψ / A'.ε ψ * Circle.exp ((A'.κ ψ - A.κ ψ) * t)) * ((fun _ => A.γ) / fun _ => A'.γ) * product fun v k => -2 * gap A A' v k := by
  funext Q ψ t
  have : full (twist (fun v k => -2 * gap A A' v k) (turn t)) (Q ^ 2) ψ = 2 * (A'.log (Q ^ 2) ψ t - A.log (Q ^ 2) ψ t) := by
    simp only [log_eq, full, ← sum_sub_distrib (s := powers _ _), mul_sum, twist, gap]
    exact sum_congr rfl fun _ _ => by ring
  simp only [Pi.mul_apply, Pi.div_apply, product, this, Series.phase, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
    Complex.sub_im, mul_sub, sub_mul, Circle.exp_sub, Circle.exp_neg, div_eq_mul_inv, mul_inv, inv_inv, Pi.inv_apply]
  ext
  simp only [Circle.coe_mul]
  ring

instance hasPhase [HasSieve F] [Sieve.HasExpansion F] [HasRankin F] : HasPhase F where
  out {S A A'} cover near := by
    rintro ⟨B, η, p, H⟩
    have pB : 0 < B := by
      obtain ⟨Q, h, q⟩ := ((H 1 one_pos).and (eventually_gt_atTop 0)).exists
      obtain ⟨ψ, m⟩ := nonempty_of_sum_ne_zero (div_ne_zero_iff.1 (p.trans_le h).ne').1
      exact pos_of_mul_pos_left (q.trans_le (inFamily_of_mem m).ge) (by positivity)
    by_contra ne
    have alive : HasInfinitelyManyNonconstantTerms fun v k => -2 * gap A A' v k := ⟨(small_gap cover near).mul fun _ _ => le_rfl, by simp [gap], (not_eventually.1 ne).mono fun v =>
      mt fun e k => by
        obtain rfl | n := eq_or_ne k 0
        · simp
        · simpa [gap, n, sub_eq_zero, Nat.cast_ne_zero.1 (pnorm_pos v).ne'] using congr_fun e k⟩
    have cont : Cont fun Q ψ t => A.phase (Q ^ 2) ψ t / A'.phase (Q ^ 2) ψ t := fun _ _ p => (continuous_phase A _ p).div' (continuous_phase A' _ p)
    have equi (A : Series S) : IsEquicontinuousInComponents S fun _ => A.γ := by simpa only [IsEquicontinuousInComponents, dist_circle] using A.equicontinuous
    have rare := cont.rare (S := S) (B := B) <| alive.diff.mono fun h ⟨c, a, e⟩ => (cont.diff h).rare <| a.diff.mono fun k ⟨d, a, f⟩ => by
      have one : diff k (diff h fun _ ψ t => A.ε ψ / A'.ε ψ * Circle.exp ((A'.κ ψ - A.κ ψ) * t)) = 1 := by
        funext Q ψ t
        simp only [diff, mul_div_mul_left_eq_div, ← Circle.exp_sub]
        ring_nf; exact Circle.exp_zero
      have := (cont.diff h).diff k
      simp only [phase_div, diff_mul, one, e, f, one_mul] at this ⊢
      exact a.rare ((((equi A).div (equi A')).diff h).diff k) this pB
    obtain ⟨δ, d, rare⟩ := (rare _ (half_pos p)).exists_gt
    obtain ⟨Q, a, b⟩ := (rare.and (H δ d)).exists
    have (a b : Circle) : dist (a / b) 1 = ‖(a - b : ℂ)‖ := by rw [← dist_mul_left b, ← dist_circle]; simp
    simp only [this] at a
    linarith

end SteinbergRankThree.Analysis.Phase
