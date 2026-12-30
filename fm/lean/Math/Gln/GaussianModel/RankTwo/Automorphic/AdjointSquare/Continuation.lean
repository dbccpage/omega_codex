import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.AnalyticConductor
import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.PoleClearing
import Gln.GaussianModel.Foundations.Assembly.CriticalLine

noncomputable section
namespace Automorphic.Adjoint
open NumberField Finset Filter Topology ComplexConjugate Twists GaussianFoundations.HeckeCharacters₂
open Complex (I ne_zero_of_re_pos re_le_norm)
open scoped Real
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {S : Finset (Place F)} {j : ℕ} (Q : Quartic f S)

theorem tame_quartic (ψ a b) : Tame (Q.R ψ) a b := by
  obtain ⟨A, ⟨C, le⟩, l⟩ := ((Q.growth 1 one_pos).and (eventually_ge_atTop (max |a| |b|))).exists
  exact .of_slow (slow_of_size ψ (C := C) (Q.entire ψ).differentiableOn (fun _ => (4 + 1) * A) continuous_const fun s m =>
    conductor_rpow ψ .. ▸ le ψ s ((abs_le_max_abs_abs m.1 m.2).trans l))

variable [HasSaving] [HasUnitarity] (h : ∀ v ∉ S, ¬v.asIdeal ∣ f.level)
include h

theorem delay_quartic {ε : ℝ} (pos : 0 < ε) : Delay (fun ψ : Prim F => Q.R ψ) fun ψ t => (4 + ε) * size ψ.1 t := by
  obtain ⟨n, l, c, p, div⟩ := Q.divides
  choose u div using fun ψ : Prim F => div ψ ψ.2
  refine (Clears.prod univ fun i => .shift (p i) (u · i) (c i)).delay (fun _ => Q.entire _) (fun _ => tame_quartic Q _) ?_ div ((steady_size _).mul _) ?_
  · obtain ⟨δ, p, ge⟩ := omitted_ge S
    filter_upwards [twisted_ge (moment_adjoint h) adjoint_top, eventually_gt_atTop 3] with c low l
    refine ⟨1 / 2 * δ * (1 * 1), by positivity, fun ψ s e => ?_⟩
    rw [quartic_eq h Q _ (e ▸ l), norm_mul, norm_mul, norm_mul (s - _)]
    gcongr ?_ * ?_ * (?_ * ?_)
    exacts [low _ _ e, ge _ _ (by linarith), (re_le_norm _).trans' (by simp; linarith), (re_le_norm _).trans' (by simp; linarith)]
  · refine (tendsto_atTop_add_const_right _ 1 tendsto_id).frequently (((Q.growth ε pos).and (eventually_ge_atTop 0)).frequently.mono ?_)
    refine fun A ⟨⟨C, le⟩, l⟩ => ⟨|C|, fun ψ s e => ?_⟩
    grw [norm_mirror, le _ _ (by simp [e, abs_of_nonneg l]), conductor_rpow]
    gcongr ?_ * rexp ?_; exacts [le_abs_self C, by simp; nlinarith [size_nonneg ψ.1 s.im]]

variable (rh : GaussianFoundations.Statement.RiemannHypothesis) (none : ∀ (ψ : Hecke F) (L : ℂ → ℂ), MeromorphicOn L .univ →
  (∀ s : ℂ, 3 < s.re → L s = twisted (adjoint f S) ψ s) → ∀ s : ℂ, s.re = 1 / 2 → 0 ≤ meromorphicOrderAt (fun s => (s - drift ψ * I - 1 / 2) ^ j * L s) s)
include rh none

theorem exists_adjoint (ψ : Hecke F) (prim : Known.IsPrimitive ψ) : ∃ M Y : ℂ → ℂ, DifferentiableOn ℂ M {s | 0 < s.re} ∧ (∀ a b, 0 < a → Tame M a b) ∧
    (∀ s : ℂ, 1 < s.re → M s = damping j (s - drift ψ * I) * twisted (adjoint f S) ψ s) ∧ (∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ s, mirror Y s = c * Y s) ∧
      ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → M s = Q.R ψ s * ψ.factor s * (omitted S ψ s)⁻¹ * Y s * ∏ _ ∈ range (j + 2), (s - drift ψ * I)⁻¹ := by
  obtain ⟨m, τ, ξ, xi⟩ := ψ.exists_xi fun 𝔫 l H => by
    obtain ⟨φ, rfl, -, -, e⟩ := ψ.exists_extension l H
    exact (prim φ (Ideal.dvd_iff_le.2 l) e).le
  obtain ⟨E, isE, link⟩ := xi.exists_E
  have ξ_eq {s : ℂ} (p : 0 < s.re) := (eq_div_iff (ψ.factor_ne_zero p)).1 (link s)
  have E_ne {s : ℂ} (p : 0 < s.re) (o : s.re ≠ 1 / 2) : E s ≠ 0 := fun z => o (xi.re_eq (rh F ψ) (by simp [← ξ_eq p, z]))
  have ne {s : ℂ} (p : 0 < s.re) (τ : ℝ) : s - τ * I ≠ 0 := ne_zero_of_re_pos (by simpa)
  have ne' {s : ℂ} (p : 1 < s.re) (τ : ℝ) : s - τ * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa)
  have mild (a b : ℂ) (k : ℕ) : Mild fun s => (s - a - b) ^ k := by simpa using Mild.prod (range k) fun _ => (Mild.id.sub (.const a)).sub (.const b)
  have Z := (mild_omitted ψ S).mul isE.mild
  have Z_ne {s : ℂ} (p : 0 < s.re) (o) := mul_ne_zero (omitted_ne_zero ψ S p) (E_ne p o)
  have den : Mild fun s => (s - drift ψ * I) ^ (j + 2) * (omitted S ψ s * E s) := by simpa using (mild (drift ψ * I) 0 (j + 2)).mul Z
  have dR := Q.entire ψ
  obtain ⟨M, diff, eq⟩ := exists_quotient (g := fun s => (s - drift ψ * I - 1 / 2) ^ j * ((s - τ * I - 1) ^ m * Q.R ψ s)) (w := 2)
    den.entire (Differentiable.continuous (𝕜 := ℂ) (by fun_prop)) (mul_ne_zero (pow_ne_zero _ (ne (by simp) _)) (Z_ne (by simp) (by norm_num))) fun s p => by
    obtain o | o := em' (s.re = 1 / 2)
    · exact .of_ne den.entire (by fun_prop) (mul_ne_zero (pow_ne_zero _ (ne p _)) (Z_ne p o))
    have d : Differentiable ℂ fun s => (s - drift ψ * I) * (s - drift ψ * I - 1) := by fun_prop
    have L (s) : MeromorphicAt (fun s => (s - τ * I - 1) ^ m * Q.R ψ s / ((s - drift ψ * I) * (s - drift ψ * I - 1) * (omitted S ψ s * E s))) s :=
      .fun_div (Differentiable.analyticAt (by fun_prop) s).meromorphicAt ((d.fun_mul Z.entire).analyticAt s).meromorphicAt
    obtain ⟨g, a, e⟩ := (MeromorphicAt.fun_mul (by fun_prop) (L s)).meromorphicOrderAt_nonneg_iff.1 <| none ψ _ (fun s _ => L s) (fun s l => by
      have one : 1 < s.re := by linarith
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero (ne (by linarith) _) (ne' one _)) (Z_ne (by linarith) (by linarith))), quartic_eq h Q ψ l, isE.eq one]
      ring) s o
    refine ((Divides.of_ne (f := fun s => (s - drift ψ * I) ^ (j + 2)) (s := s) (by fun_prop) d (pow_ne_zero _ (ne p _))).mul .rfl).trans ⟨g, a, ?_⟩
    filter_upwards [e, eventually_ne (w := 2) (d.fun_mul Z.entire)
      (mul_ne_zero (mul_ne_zero (ne (by simp) _) (ne' (by simp) _)) (Z_ne (by simp) (by norm_num))) s] with z e n
    rw [← e, mul_assoc (_ ^ j), div_mul_cancel₀ _ n]
  refine ⟨M, fun s => (s - drift ψ * I - 1 / 2) ^ j * ((s - τ * I) * (s - τ * I - 1)) ^ m / ξ s, diff, fun a b => .quotient diff eq (fun _ => .of_mild den)
    (fun _ => (Tame.of_mild (mild ..)).mul ((Tame.of_mild (mild ..)).mul (tame_quartic ..))) ?_, fun s l => ?_, ?_, fun s p o => ?_⟩
  · obtain ⟨δ, p, ge⟩ := omitted_ge S
    refine (eventually_ge_atTop 2).frequently.mono fun c l => ⟨δ, p, fun s e => ?_⟩
    grw [isE.eq (by linarith), mul_left_comm (omitted ..), norm_mul, norm_mul, norm_pow, norm_pow, ← ge ψ s (by linarith),
      ← show 1 ≤ ‖s - τ * I - 1‖ from (re_le_norm _).trans' (by simp; linarith), ← show 1 ≤ ‖s - drift ψ * I‖ from (re_le_norm _).trans' (by simp; linarith)]
    simp
  · have sub : {s : ℂ | 1 < s.re} ⊆ {s | 0 < s.re} := fun _ l => one_pos.trans l.out
    refine ((diff.mono sub).analyticOnNhd (isOpen_re 1)).eqOn_of_preconnected_of_eventuallyEq (z₀ := 4)
      ((((differentiableOn_damping _ j).mono sub).fun_mul (differentiableOn_twisted (moment_adjoint h) ψ)).analyticOnNhd (isOpen_re 1))
      (convex_halfSpace_re_gt 1).isPreconnected (by simp) ?_ l
    filter_upwards [(isOpen_re 3).mem_nhds (x := 4) (by norm_num)] with s (l : 3 < s.re)
    have n := ne (s := s) (by linarith) (drift ψ)
    rw [← mul_left_inj' (mul_ne_zero (pow_ne_zero (j + 2) n) (Z_ne (s := s) (by linarith) (by linarith))), ← eq s (by linarith),
      quartic_eq h Q ψ l, isE.eq (by linarith), damping, div_pow]
    generalize s - drift ψ * I = u at n
    field_simp; ring
  · obtain ⟨ε, symm⟩ := xi.symm
    have unit : ‖ε‖ = 1 := by
      have e := congr(‖$(symm 2)‖)
      rw [norm_mul, Complex.norm_conj, ← xi.norm_symm] at e
      exact (mul_eq_right₀ (norm_ne_zero_iff.2 (mt (xi.re_eq (rh F ψ)) (by norm_num)))).1 e.symm
    refine ⟨(-1) ^ j * ε, by simp [unit], fun s => ?_⟩
    dsimp only [mirror]
    rw [symm s, mul_assoc ((-1) ^ j), ← mul_div_assoc ε, mul_div_mul_left _ _ (by rintro rfl; simp at unit), ← mul_div_assoc, ← mul_assoc, ← mul_pow,
      map_div₀, map_mul, map_pow, map_pow]
    congr 3 <;> simp [map_ofNat] <;> ring
  · have a := ne p (drift ψ); have b := ne p τ; have := E_ne p o; have := omitted_ne_zero ψ S p; have := ψ.factor_ne_zero p
    rw [← mul_left_inj' (mul_ne_zero (pow_ne_zero (j + 2) a) (Z_ne p o)), ← eq s p]
    simp only [← ξ_eq p, prod_const, card_range, inv_pow, mul_pow]
    generalize s - drift ψ * I = u at a; generalize s - τ * I = w at b
    field_simp

theorem exists_continuation : ∃ C : Continuation (adjoint f S) j, ∀ ψ (s : ℂ), s.re = 1 → C.M ψ s ≠ 0 → Q.R ψ s ≠ 0 := by
  choose M Y diff tame eq symm split using fun ψ : Prim F => exists_adjoint Q h rh none ψ ψ.2
  refine ⟨⟨M, moment_adjoint h, diff, fun ψ => tame ψ _ _, fun ψ => eq ψ _, fun d l => ?_⟩, fun ψ s e (n : M ψ s ≠ 0) z => n ?_⟩
  · have := ((((delay_quartic Q h (sub_pos.2 l)).mul (delay_factor fun ψ : Prim F => ψ.1)).mul (delay_omitted (fun ψ : Prim F => ψ.1) S)).mul
      (Delay.of_symm symm)).mul (Delay.prod (range (j + 2)) fun _ => Delay.pole fun ψ : Prim F => drift ψ.1)
    exact this.mono (a := 0) (fun ψ s m => split ψ s m.1) fun ψ t => by simp; linarith
  · rw [split ψ s (by linarith) (by linarith), z]; simp only [zero_mul]

end Automorphic.Adjoint
