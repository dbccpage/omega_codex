import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic

noncomputable section
namespace Automorphic
open Complex Filter Topology ComplexConjugate
variable {F : Type} [Field F] [NumberField F] {g h : Place F → ℂ} {t : ℝ} {r q : ℂ}

def primeWeight (v : Place F) : ℝ := if (pnorm v).Prime then Real.log (pnorm v) / pnorm v else 0

theorem primeWeight_nonneg (v : Place F) : 0 ≤ primeWeight v := by unfold primeWeight; positivity

def Residue (g : Place F → ℂ) (t : ℝ) (r : ℂ) : Prop := ∃ (B : ℂ → ℂ) (l : ℂ), Tendsto B (𝓝[{s | 0 < s.re}] (t * I)) (𝓝 l) ∧
  ∀ s : ℂ, 0 < s.re → HasSum (fun v => primeWeight v * exp (-s * Real.log (pnorm v)) * g v) (r / (s - t * I) + B s)

namespace Residue

theorem add : Residue g t r → Residue h t q → Residue (fun p => g p + h p) t (r + q)
  | ⟨_, _, a, b⟩, ⟨_, _, c, d⟩ => ⟨_, _, a.add c, fun s l => by simpa only [mul_add, add_div, add_add_add_comm] using (b s l).add (d s l)⟩

theorem mul (c : ℂ) : Residue g t r → Residue (c * g ·) t (c * r)
  | ⟨_, _, a, b⟩ => ⟨_, _, a.const_mul c, fun s l => by simpa only [mul_add, mul_div_assoc, mul_left_comm c] using (b s l).mul_left c⟩

theorem congr (e : ∀ p, (pnorm p).Prime → g p = h p) : Residue g t r → Residue h t r
  | ⟨_, _, a, b⟩ => ⟨_, _, a, fun s l => (b s l).congr_fun fun n => by by_cases P : (pnorm n).Prime <;> simp [primeWeight, P, e]⟩

theorem star : Residue g (-t) r → Residue (conj <| g ·) t (conj r)
  | ⟨_, _, a, b⟩ => ⟨_, _, (a.comp (f := conj) ((continuous_conj.tendsto' (t * I) _ (by simp)).inf (by simp))).star,
    fun s l => by simpa [← exp_conj, -natCast_log, sub_eq_add_neg] using (b (conj s) l).star⟩

theorem twist : Residue g t r → Residue (fun p => exp ((-t * Real.log (pnorm p) : ℝ) * I) * g p) 0 r
  | ⟨_, _, a, b⟩ => ⟨_, _, a.comp (((continuous_add_const (t * I)).tendsto' ((0 : ℝ) * I) _ (by simp)).inf (by simp)), fun s l => by
    convert b (s + t * I) (by simpa) using 2
    · rw [← mul_assoc, mul_assoc _ (exp _) (exp _), ← exp_add]; congr 3; simp [-natCast_log]; ring
    all_goals simp⟩

theorem nonneg (k : Residue g 0 r) (p : ∀ p, 0 ≤ (g p).re) : 0 ≤ r.re := by
  obtain ⟨B, l, a, b⟩ := k
  have t := continuous_ofReal.tendsto' 0 ((0 : ℝ) * I) (by simp)
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun x : ℝ => r.re + x * (B x).re) ?_ (eventually_nhdsWithin_of_forall fun x (z : 0 < x) => ?_)
  · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).mul ((continuous_re.tendsto _).comp
      (a.comp (x := 𝓝[>] 0) (t.inf (by simp))))).const_add r.re
  have := mul_nonneg z.le ((hasSum_re (b x z)).nonneg fun n => by
    norm_cast; rw [re_ofReal_mul]; exact mul_nonneg (mul_nonneg (primeWeight_nonneg n) (Real.exp_nonneg _)) (p n))
  simpa [mul_add, mul_div_cancel₀ _ z.ne'] using this

end Residue

def Mean (g : Place F → ℂ) (r : ℂ) : Prop := ∀ t, Residue g t (if t = 0 then r else 0)

namespace Mean

theorem add (a : Mean g r) (b : Mean h q) : Mean (fun p => g p + h p) (r + q) := fun t => by simpa [ite_add_ite] using (a t).add (b t)

theorem mul (a : Mean g r) (c : ℂ) : Mean (c * g ·) (c * r) := fun t => by simpa using (a t).mul c

theorem star (a : Mean g r) : Mean (conj <| g ·) (conj r) := fun t => by simpa [apply_ite conj] using (a (-t)).star

theorem congr (a : Mean g r) (e : ∀ p, (pnorm p).Prime → g p = h p) (k : r = q) : Mean h q := fun t => k ▸ (a t).congr e

theorem re (a : Mean g r) : Mean (fun p => (g p).re) r.re :=
  ((a.add a.star).mul 2⁻¹).congr (by simp [add_conj]) (by simp [add_conj])

end Mean

theorem norm_div_cpow {s : ℂ} (h : s.re ≠ 0) (a : ℂ) (n : ℕ) : ‖a / n ^ s‖ = ‖a‖ / n ^ s.re := by rw [norm_div, norm_natCast_cpow_of_re_ne_zero _ h]

theorem div_rpow_le {a σ τ : ℝ} (h : 0 ≤ a) (z : 0 < σ) (l : σ ≤ τ) (n : ℕ) : a / (n : ℝ) ^ τ ≤ a / (n : ℝ) ^ σ := by
  obtain rfl | p := n.eq_zero_or_pos
  · simp [z.ne', (z.trans_le l).ne']
  gcongr; exact mod_cast p

theorem hasDerivAt_div_cpow {s : ℂ} (h : 0 < s.re) (a : ℂ) (n : ℕ) : HasDerivAt (fun s : ℂ => a / n ^ s) (-(Real.log n * (a / n ^ s))) s := by
  simp only [div_eq_mul_inv, ← cpow_neg]
  exact (((hasDerivAt_neg s).const_cpow (c := n) (.inr (neg_ne_zero.2 (ne_zero_of_re_pos h)))).const_mul a).congr_deriv (by simp; ring)

theorem dirichlet_deriv {ι : Type} {a : ι → ℂ} {N : ι → ℕ} {σ : ℝ} {s : ℂ} (h : Summable fun i => ‖a i‖ / (N i : ℝ) ^ σ) (z : 0 < σ) (l : σ < s.re) :
    AnalyticAt ℂ (fun s : ℂ => ∑' i, a i / N i ^ s) s ∧
      HasSum (fun i => Real.log (N i) * (a i / N i ^ s)) (-deriv (fun s : ℂ => ∑' i, a i / N i ^ s) s) := by
  have o := isOpen_lt (continuous_const (y := σ)) continuous_re
  have d (i) : DifferentiableOn ℂ (fun s : ℂ => a i / N i ^ s) {s | σ < s.re} := fun s l =>
    (hasDerivAt_div_cpow (z.trans l) ..).differentiableAt.differentiableWithinAt
  have b (i) (s : ℂ) (l : σ < s.re) := (norm_div_cpow (z.trans l).ne' (a i) (N i)).trans_le (div_rpow_le (norm_nonneg _) z l.le _)
  exact ⟨(differentiableOn_tsum_of_summable_norm h d o b).analyticAt (o.mem_nhds l),
    (hasSum_deriv_of_summable_norm h d o b l).neg.congr_fun fun i => by rw [(hasDerivAt_div_cpow (z.trans l) ..).deriv, neg_neg]⟩

def onPrimes (g : Place F → ℂ) (v : Place F) : ℂ := if (pnorm v).Prime then g v else 0

def primeSeries (g : Place F → ℂ) (s : ℂ) : ℂ := ∑' v, onPrimes g v / pnorm v ^ s

structure Euler (g : Place F → ℂ) (D : ℂ → ℂ) : Prop where
  summable : ∀ σ > (1 : ℝ), Summable fun v => ‖onPrimes g v‖ / (pnorm v : ℝ) ^ σ
  eq : ∃ H : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ H s ∧ H s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re → D s = H s * exp (primeSeries g s)

theorem eventually_re {σ : ℝ} {ρ : ℂ} (h : σ < ρ.re) : ∀ᶠ s in 𝓝 ρ, σ < s.re := (continuous_re.tendsto ρ).eventually_const_lt h

theorem frequently_re (ρ : ℂ) : ∃ᶠ s in 𝓝 ρ, ρ.re < s.re :=
  mem_closure_iff_frequently.1 (show ρ ∈ closure {s | ρ.re < s.re} by simp)

theorem Euler.of_factors {D : ℂ → ℂ} {E : Place F → ℂ → ℂ} {σ : ℝ} {y : Place F → ℝ} (pos : 0 < σ) (l : σ < 1)
    (S : ∀ σ > (1 : ℝ), Summable fun v => ‖onPrimes g v‖ / (pnorm v : ℝ) ^ σ) (Y : Summable y) (d : ∀ p s, σ < s.re → DifferentiableAt ℂ (E p) s ∧ E p s ≠ 0)
    (b : ∀ᶠ p : Place F in cofinite, ∀ s : ℂ, σ < s.re → ‖E p s - 1 - onPrimes g p / pnorm p ^ s‖ ≤ y p ∧ ‖onPrimes g p / pnorm p ^ s‖ ^ 2 ≤ y p)
    (e : ∀ s, 1 < s.re → HasProd (E · s) (D s)) : Euler g D := by
  let u (p s) := E p s * exp (-(onPrimes g p / pnorm p ^ s)) - 1
  have k : ∀ᶠ p in cofinite, ∀ s ∈ {s : ℂ | σ < s.re}, ‖u p s‖ ≤ (y p + y p) * Real.exp 1 := by
    filter_upwards [b, Y.tendsto_cofinite_zero.eventually_le_const one_pos] with p b o s m
    obtain ⟨v, w⟩ := b s m
    unfold u
    generalize onPrimes g p / pnorm p ^ s = z at *
    have o := (sq_le_one_iff₀ (norm_nonneg z)).1 (w.trans o)
    convert norm_mul_le_of_le (norm_sub_le_of_le v ((norm_exp_sub_one_sub_id_le o).trans w))
      ((norm_exp_le_exp_norm (-z)).trans (Real.exp_le_exp.2 (norm_neg z ▸ o))) using 2
    simp [sub_mul, ← exp_add]
  have o := isOpen_lt (continuous_const (y := σ)) continuous_re
  have c (p) : DifferentiableOn ℂ (u p) {s | σ < s.re} := fun s m =>
    (((d p s m).1.mul (hasDerivAt_div_cpow (pos.trans m) ..).differentiableAt.neg.cexp).sub_const 1).differentiableWithinAt
  have Y := (Y.add Y).mul_right (Real.exp 1)
  have t := Y.hasProdLocallyUniformlyOn_one_add o k fun p => (c p).continuousOn
  refine ⟨S, fun s => ∏' p, (1 + u p s), fun s m => ?_, fun s m => (e s m).unique ?_⟩
  · replace m := l.trans_le m
    exact ⟨(TendstoLocallyUniformlyOn.differentiableOn t (.of_forall fun _ => .fun_finsetProd fun p _ => (c p).const_add 1) o).analyticAt (o.mem_nhds m),
      tprod_one_add_ne_zero_of_summable (fun p => by simp [u, (d p s m).2]) (Y.of_norm_bounded_eventually (k.mono fun _ k => by simpa using k s m))⟩
  have x := Summable.of_norm ((S _ m).congr fun v => (norm_div_cpow (one_pos.trans m).ne' ..).symm)
  exact ((t.hasProd (l.trans m)).mul x.hasSum.cexp).congr_fun fun p => by simp [u, mul_assoc, ← exp_add]

theorem Euler.residue {D A G : ℂ → ℂ} (k : Euler g D) (a : AnalyticAt ℂ A (1 + t * I)) (n : analyticOrderAt A (1 + t * I) ≠ ⊤)
    (f : AnalyticAt ℂ G (1 + t * I)) (e : ∀ s : ℂ, 1 < s.re → G s = A s * D s) :
    Residue g t (analyticOrderNatAt A (1 + t * I) - analyticOrderNatAt G (1 + t * I)) := by
  obtain ⟨S, H, h, d⟩ := k
  obtain ⟨u, v⟩ := h (1 + t * I) (by simp)
  have m : analyticOrderAt G (1 + t * I) ≠ ⊤ := fun z => by
    obtain ⟨s, l, z, w⟩ := ((frequently_re _).and_eventually ((analyticOrderAt_eq_top.1 z).and (eventually_nhdsWithin_iff.1
      (a.eventually_eq_zero_or_eventually_ne_zero.resolve_left (mt analyticOrderAt_eq_top.2 n))))).exists
    have o : 1 < s.re := by simpa using l
    simp [e s o, d s o, (h s o.le).2, w (ne_of_apply_ne _ l.ne')] at z
  obtain ⟨A', a', b, x⟩ := a.analyticOrderAt_ne_top.1 n
  obtain ⟨F', f', c, y⟩ := f.analyticOrderAt_ne_top.1 m
  generalize analyticOrderNatAt A _ = i, analyticOrderNatAt G _ = j at *
  have sum {s : ℂ} (l : 0 < s.re) := dirichlet_deriv (s := 1 + s) (S (1 + s.re / 2) (by simpa)) (by positivity) (by simpa)
  let Q s := F' s / (A' s * H s)
  have q : AnalyticAt ℂ Q _ := f'.div (a'.mul u) (mul_ne_zero b v)
  have z : Q _ ≠ 0 := div_ne_zero c (mul_ne_zero b v)
  have T := ((continuous_const_add 1).tendsto (t * I)).mono_left (nhdsWithin_le_nhds (s := {s | 0 < s.re}))
  refine ⟨fun s => -deriv (primeSeries g) (1 + s) - (i - j) / (s - t * I), _,
    ((q.deriv.div q z).continuousAt.tendsto.comp T).neg.congr' ?_, fun s l => ?_⟩
  · filter_upwards [T.eventually (x.and (y.and (q.continuousAt.eventually_ne z))).eventually_nhds, T.eventually q.eventually_analyticAt,
      self_mem_nhdsWithin] with s w q (l : 0 < s.re)
    have p : (fun s => (s - (1 + t * I)) ^ j * Q s) =ᶠ[𝓝 (1 + s)] fun s => (s - (1 + t * I)) ^ i * exp (primeSeries g s) := by
      filter_upwards [w, eventually_re (σ := 1) (by simpa)] with s ⟨x, y, z⟩ l
      rw [← mul_div_assoc, div_eq_iff (div_ne_zero_iff.1 z).2, ← smul_eq_mul, ← y, e s l, d s l, x, smul_eq_mul]; ring
    have o : s - t * I ≠ 0 := ne_of_apply_ne re (by simp [l.ne'])
    have r := (DifferentiableAt.hasDerivAt (f := primeSeries g) (sum l).1.differentiableAt).cexp
    have : logDeriv _ _ = logDeriv _ _ := congrArg₂ (· / ·) p.deriv_eq p.eq_of_nhds
    rw [logDeriv_fun_mul _ (by simp [o]) w.self_of_nhds.2.2 (by fun_prop) q.differentiableAt,
      logDeriv_fun_mul _ (by simp [o]) (by simp) (by fun_prop) r.differentiableAt, logDeriv_fun_pow (by fun_prop), logDeriv_fun_pow (by fun_prop)] at this
    simp [logDeriv_apply, r.deriv, neg_div] at this ⊢
    linear_combination -this
  rw [add_sub_cancel]
  refine (sum l).2.congr_fun fun p => ?_
  by_cases P : (pnorm p).Prime
  · have z : (pnorm p : ℂ) ≠ 0 := mod_cast P.ne_zero
    rw [cpow_add _ _ z, cpow_one, cpow_def_of_ne_zero z]
    simp [primeWeight, onPrimes, P, exp_neg]; ring_nf
  · simp [primeWeight, onPrimes, P]

end Automorphic
