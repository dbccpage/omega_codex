import Gln.GaussianModel.Ramanujan.Labels.Mixtures.Basic
import Gln.GaussianModel.Foundations.Flag.Subquotient
import Gln.GaussianModel.Foundations.Flag.Steps

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Maass MeasureTheory Real Finset
open GaussianFoundations.Flag (Integrates)

variable {L : Lin} [Ranked L] {U : Type} [Fintype U]

variable (L) in
structure Whole where
  step : ℕ → L.Sub Unit
  antitone : Antitone step
  N : ℕ
  last : step N = ⊥

def Whole.mass (α : Whole L) (Z : L.Sub Unit) : ℝ := ∑ r ∈ range α.N, rk (α.step r ⊓ Z)

theorem Whole.isMass (α : Whole L) : IsMass α.mass := .sum _ fun _ => .meet _

theorem Whole.integrates (α : Whole L) (y : GaussianFoundations.Flag (L.Sub Unit)) :
    Integrates (fun s => α.mass (y s) - if s ≤ 0 then α.mass ⊤ else 0) (∑ r ∈ range α.N, y.meanOn (α.step r)) :=
  (Integrates.sum _ fun r => y.integrates_meanOn (α.step r)).congr (fun s => by split_ifs <;> simp [mass, inf_comm]) rfl

theorem integrates_density {τ : GaussianFoundations.Flag (L.Sub Unit)} (h : ∀ t ≤ 0, τ t = ⊤) : Integrates (fun s => exp s * rk (τ (exp s))) τ.mean := by
  have := τ.integrates_mean.on (g := fun t => rk (τ t)) (measurableSet_Ioi (a := 0)) fun t => by
    by_cases l : t ≤ 0
    · simp [l, h]
    · simp [l, not_le.1 l]
  exact this.2 ▸ integrates_comp_exp this.1

theorem integrates_family (α : U → Whole L) (p : U → ℝ) (y : GaussianFoundations.Flag (L.Sub Unit)) :
    Integrates (fun s => ∑ u, p u * (α u).mass (y s) - if s ≤ 0 then ∑ u, p u * (α u).mass ⊤ else 0)
      (∑ u, p u * ∑ r ∈ range (α u).N, y.meanOn ((α u).step r)) :=
  (Integrates.sum _ fun u => ((α u).integrates y).mul (p u)).congr (fun s => by split_ifs <;> simp [mul_sub]) rfl

theorem isMass_family (α : U → Whole L) {p : U → ℝ} (l : 0 ≤ p) : IsMass fun Z => ∑ u, p u * (α u).mass Z := .sum _ fun u => (α u).isMass.mul (l u)

variable [Complete L] (α : U → Whole L) {p p' : U → ℝ}

theorem exists_gibbs (l : 0 ≤ p) {ε : ℝ} (pos : 0 < ε) : ∃ y τ : GaussianFoundations.Flag (L.Sub Unit), (∀ t ≤ 0, τ t = ⊤) ∧ (∀ s, τ (exp s) = y s) ∧
    gibbs (fun Z => ∑ u, p u * (α u).mass Z) ≤ ∑ u, p u * ∑ r ∈ range (α u).N, y.meanOn ((α u).step r) - τ.mean + ε := by
  have h := isMass_family α l
  obtain ⟨B, big, e⟩ := ((Filter.eventually_gt_atTop (log ε)).and (tendsto_exp_atTop.eventually h.eventually_bot)).exists
  let Y (s : ℝ) := if s ≤ log ε then ⊤ else mixture (fun Z => ∑ u, p u * (α u).mass Z) (exp s)
  have bot : Y B = ⊥ := by simp [Y, big.not_ge, e]
  have tame : GaussianFoundations.Flag.Tame Y := .of_bounded (a := log ε) (fun s t l => by
    simp only [Y]; split_ifs; exacts [le_top, by linarith, le_top, h.antitone (exp_le_exp.2 l)]) (by simp [Y]) bot
  have score : GaussianFoundations.Flag.Score fun x => exp (min x B) := .of_continuous (fun _ _ _ => by gcongr) (by fun_prop) 0 (exp B) (by simp)
  let y := GaussianFoundations.Flag.reg Y tame
  have top (t) (l : t ≤ 0) : y.comp _ score t = ⊤ := y.comp_apply_top _ fun _ => l.trans (exp_pos _).le
  have step (s) : y.comp _ score (exp s) = y s := by
    obtain l | l := le_or_gt s B
    · exact y.comp_apply _ (by simp [l])
    · rw [y.comp_apply_bot _ (by simp [l]), eq_comm, ← le_bot_iff, ← bot]; exact GaussianFoundations.Flag.reg_le tame l
  refine ⟨y, _, top, step, ?_⟩
  have i := ((integrates_family α p y).sub (integrates_density top)).add (integrates_exp (log ε))
  rw [exp_log pos] at i
  refine (integral_mono_ae h.integrates.integrable i.integrable ((GaussianFoundations.Flag.reg_ae tame).mono fun s (e : y s = _) => ?_)).trans_eq i.eq
  simp only [step, e, Y]
  by_cases k : s ≤ log ε
  · have := h.peak_le (exp_pos s).le; simpa [k]
  · simp only [k, ite_false, peak]; linarith

theorem exists_below_log {y z σ τ : GaussianFoundations.Flag (L.Sub Unit)} (top : ∀ t ≤ 0, σ t = ⊤) (top' : ∀ t ≤ 0, τ t = ⊤) (e : ∀ s, σ (exp s) = y s)
    (e' : ∀ s, τ (exp s) = z s) {q : ℝ} (l : 0 ≤ q) (l' : q ≤ 1) : ∃ v : GaussianFoundations.Flag (L.Sub Unit), (∀ s, v s ≤ (σ + τ) (exp s)) ∧
      ∀ X, q * y.meanOn X + (1 - q) * z.meanOn X + (negMulLog q + negMulLog (1 - q)) * rk X ≤ v.meanOn X := by
  obtain rfl | l := l.eq_or_lt
  · exact ⟨z, fun s => by simpa [top, e'] using σ.inf_le_add τ (zero_add (exp s)).ge, by simp⟩
  obtain rfl | l' := l'.eq_or_lt
  · exact ⟨y, fun s => by simpa [top', e] using σ.inf_le_add τ (add_zero (exp s)).ge, by simp⟩
  rw [← sub_pos] at l'
  refine ⟨(q • y + (1 - q) • z).shift (negMulLog q + negMulLog (1 - q)), fun s => ?_, fun X => ?_⟩
  · rw [GaussianFoundations.Flag.add_apply σ τ, GaussianFoundations.Flag.shift_apply]
    refine GaussianFoundations.Flag.le_glb fun a => ?_
    generalize (a : ℝ) = a
    obtain p | p := le_or_gt a 0; · simp [top a p]
    obtain p' | p' := le_or_gt (exp s - a) 0; · simp [top' _ p']
    have key {q a : ℝ} (l : 0 < q) (p : 0 < a) : q * (log a - (log q + s)) ≤ a / exp s - q := by
      have := log_le_sub_one_of_pos (show 0 < a / (q * exp s) by positivity)
      rw [log_div p.ne' (by positivity), log_mul l.ne' (exp_pos s).ne', log_exp] at this
      exact (mul_le_mul_of_nonneg_left this l.le).trans_eq (by field_simp)
    refine (GaussianFoundations.Flag.add_le_sup _ _ (a := q * log a) (b := (1 - q) * log (exp s - a)) ?_).trans ?_
    · unfold negMulLog; linear_combination key l p + key l' p' + div_self (exp_pos s).ne'
    · simp [GaussianFoundations.Flag.smul_apply _ l, GaussianFoundations.Flag.smul_apply _ l', l.ne', l'.ne', ← e, ← e', exp_log p, exp_log p']
  · have := GaussianFoundations.Flag.le_pair_add_left (q • y) ((1 - q) • z) (.ind X)
    rw [GaussianFoundations.Flag.pair_smul_left _ _ l.le, GaussianFoundations.Flag.pair_smul_left _ _ l'.le] at this
    simp only [← GaussianFoundations.Flag.pair_ind, GaussianFoundations.Flag.pair_shift_left, GaussianFoundations.Flag.mean_ind]; linarith

def deficiency (p : U → ℝ) : ℝ := gibbs (fun Z => ∑ u, p u * (α u).mass Z) - ∑ u, gibbs fun Z => p u * (α u).mass Z

theorem deficiency_nonneg (l : 0 ≤ p) : 0 ≤ deficiency α p := sub_nonneg.2 (sum_gibbs_le (fun u => (α u).isMass.mul (l u)) _)

theorem deficiency_mul (l : 0 ≤ p) {c : ℝ} (h : 0 ≤ c) : deficiency α (fun u => c * p u) = c * deficiency α p := by
  simp only [deficiency, mul_assoc, ← mul_sum, (isMass_family α l).gibbs_mul h, fun u => ((α u).isMass.mul (l u)).gibbs_mul h, sum_sub_distrib]; ring

theorem deficiency_add (l : 0 ≤ p) (l' : 0 ≤ p') : deficiency α p + deficiency α p' ≤ deficiency α (p + p') := by
  have this (u) : ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ p u = q * (p + p') u ∧ p' u = (1 - q) * (p + p') u := by
    have a : 0 ≤ p u := l u; have b : 0 ≤ p' u := l' u
    have e : p u / (p u + p' u) * (p u + p' u) = p u := div_mul_cancel_of_imp fun _ => by linarith
    exact ⟨_, by positivity, div_le_one_of_le₀ (by linarith) (by linarith), e.symm, by rw [Pi.add_apply]; linarith⟩
  choose q lo hi e e' using this
  have w := add_nonneg l l'
  generalize p + p' = P at *
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨y, σ, top, step, near⟩ := exists_gibbs α l (half_pos pos)
  obtain ⟨z, τ, top', step', near'⟩ := exists_gibbs α l' (half_pos pos)
  choose v below mean using fun u => exists_below_log top top' step step' (lo u) (hi u)
  have key := (Integrates.sum univ fun u => ((α u).integrates (v u)).mul (P u)).le ((isMass_family α w).integrates.add
    (integrates_density (τ := σ + τ) fun t l => by simpa [top, top'] using σ.inf_le_add τ (l.trans (add_zero 0).ge))) fun s => by
      have := (isMass_family α w).le_peak (exp s) ((σ + τ) (exp s))
      have := sum_le_sum (s := univ) fun u _ => mul_le_mul_of_nonneg_left ((α u).isMass.mono (below u s)) (w u)
      split_ifs <;> simp only [mul_sub, sum_sub_distrib, sub_zero] <;> linarith
  have this (u) : p u * ∑ r ∈ range (α u).N, y.meanOn ((α u).step r) + p' u * ∑ r ∈ range (α u).N, z.meanOn ((α u).step r) +
      gibbs (fun Z => P u * (α u).mass Z) ≤ P u * ∑ r ∈ range (α u).N, (v u).meanOn ((α u).step r) + gibbs (fun Z => p u * (α u).mass Z) +
        gibbs fun Z => p' u * (α u).mass Z := by
    have := mul_le_mul_of_nonneg_left (sum_le_sum (s := range (α u).N) fun r _ => mean u ((α u).step r)) (w u)
    have m := (α u).isMass.mul (w u)
    simp only [sum_add_distrib, ← mul_sum, show ∑ r ∈ range (α u).N, rk ((α u).step r) = (α u).mass ⊤ by simp [Whole.mass]] at this
    simp only [e u, e' u, mul_assoc, m.gibbs_mul (lo u), m.gibbs_mul (sub_nonneg.2 (hi u))]; linarith
  have := sum_le_sum (s := univ) fun u _ => this u
  simp only [sum_add_distrib, GaussianFoundations.Flag.mean_add, deficiency] at this key ⊢; linarith

theorem deficiency_mono (l : 0 ≤ p) (l' : p ≤ p') : deficiency α p ≤ deficiency α p' :=
  (le_add_of_nonneg_right (deficiency_nonneg α (sub_nonneg.2 l'))).trans ((deficiency_add α l (sub_nonneg.2 l')).trans_eq (by simp))

end RamanujanBound.Labels
