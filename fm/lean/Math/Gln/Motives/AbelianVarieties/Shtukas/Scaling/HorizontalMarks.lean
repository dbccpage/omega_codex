import Gln.Motives.AbelianVarieties.Shtukas.Scaling.Averages
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Scaling
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Finset
open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false

variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω] {G : Type} [Group G] [Fintype G] {r : GalQ →* G} {A A₀ : Finset ℕ}
  {cost ε δ t h β H Δ s M : ℝ} {p : Nat.Primes} {ω : W.Place} {w : Weight} {C : AlgebraicPrime → W.Flag Ω}

def orbit (r : GalQ →* G) (v : AlgebraicPrime) : Set AlgebraicPrime := {v' | ∃ g, r g = 1 ∧ g • v = v'}

theorem mem_orbit {v v' : AlgebraicPrime} : v' ∈ orbit r v ↔ orbit r v' = orbit r v := by
  refine ⟨?_, fun h => h ▸ ⟨1, by simp⟩⟩
  rintro ⟨g, hg, rfl⟩
  ext x
  exact ⟨fun ⟨k, a, b⟩ => ⟨k * g, by simp [a, hg, mul_smul, b]⟩, fun ⟨k, a, b⟩ => ⟨k * g⁻¹, by simp [a, hg, mul_smul, b]⟩⟩

theorem p_of_orbit {v v' : AlgebraicPrime} (h : v' ∈ orbit r v) : v'.p = v.p := by obtain ⟨_, _, rfl⟩ := h; rfl

namespace Colouring
variable (c : Colouring r)
include c

theorem locConst_orbit : AlgebraicPrime.LocConst (orbit r) := c.locConst fun g hg _ => mem_orbit.1 ⟨g, hg, rfl⟩

theorem locConst_mem (v : AlgebraicPrime) : AlgebraicPrime.LocConst (· ∈ orbit r v) := by
  simpa only [mem_orbit] using c.locConst_orbit.map (· = orbit r v)

open Classical in
theorem simple_orbit (v : AlgebraicPrime) (a : ℝ) : AlgebraicPrime.Simple ((orbit r v).indicator fun _ => a) :=
  ⟨(c.locConst_mem v).map fun P => if P then a else 0, {v.p}, fun _ n => Set.indicator_of_notMem (fun h => n (by simp [p_of_orbit h])) _⟩

theorem integral_orbit (v : AlgebraicPrime) (a : ℝ) : ∫ x, (orbit r v).indicator (fun _ => a) x = localDegree r v * a :=
  integral_indicator_const a (c.locConst_mem v).measurableSet

theorem exists_primes (A : Finset ℕ) : ∃ s : Finset AlgebraicPrime, (∀ v ∈ s, v.p ∈ A) ∧ (∀ v : AlgebraicPrime, v.p ∈ A → ∃ g, r g = 1 ∧ g • v ∈ s) ∧
    ∀ f : AlgebraicPrime → ℝ, (∀ g, r g = 1 → ∀ v, f (g • v) = f v) → (∀ v, v.p ∉ A → f v = 0) →
      ∫ v, f v = ∑ v ∈ s, localDegree r v * f v := by
  obtain ⟨s, sub, bij⟩ := Set.exists_subset_bijOn {v : AlgebraicPrime | v.p ∈ A} (orbit r)
  lift s to Finset AlgebraicPrime using bij.finite_iff_finite.2 (c.locConst_orbit.finite_image A)
  refine ⟨s, fun v h => sub h, fun v h => ?_, fun f inv supp => ?_⟩
  · obtain ⟨x, hx, e⟩ := bij.surjOn ⟨v, h, rfl⟩
    obtain ⟨g, hg, rfl⟩ := mem_orbit.2 e
    exact ⟨g, hg, hx⟩
  simp only [← c.integral_orbit]
  rw [← integral_finsetSum _ fun v _ => (c.simple_orbit v _).integrable]
  congr 1; ext v
  by_cases h : v.p ∈ A
  · obtain ⟨x, hx, e⟩ := bij.surjOn ⟨v, h, rfl⟩
    rw [sum_eq_single_of_mem x hx fun y hy ne => Set.indicator_of_notMem
      (fun m => ne (bij.injOn hy hx (e.trans (mem_orbit.1 m)).symm)) _, Set.indicator_of_mem (mem_orbit.2 e.symm)]
    obtain ⟨g, hg, rfl⟩ := mem_orbit.2 e
    exact (inv g hg v).symm
  · rw [supp v h, sum_eq_zero fun y hy => Set.indicator_of_notMem (fun (m : v ∈ orbit r y) => h (p_of_orbit m ▸ sub hy)) _]

end Colouring

structure IsHorizontalMarking (W : HeightedPlaceSystem) (r : GalQ →* G) (A : Finset ℕ) (H : ℝ) (w : Weight) (C : AlgebraicPrime → W.Flag Ω) : Prop where
  col : Colouring r
  prime : ∀ q ∈ A, q.Prime
  sees_d : ∀ g, r g = 1 → ∀ v, w.d (g • v) = w.d v
  sees : ∀ g, r g = 1 → ∀ v, C (g • v) = C v
  supp : ∀ v : AlgebraicPrime, v.p ∉ A → w.d v = 0
  cap (v) : C v ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)
  H0 : 0 ≤ H
  height (v) : W.height (C v) ≤ .ofReal H

structure Stage.HorizontalSections (S : Stage W Ω r A cost) (H δ : ℝ) (w : Weight) (C : AlgebraicPrime → W.Flag Ω) (N : S.V) : Prop where
  ht : S.ht N ≤ .ofReal (2 * H / δ ^ 2)
  mean : ∫ v, w.d v * GaussianFoundations.Flag.mean (C v) ≤ GaussianFoundations.rk N - 1
  le (v) : w.d v ≠ 0 → ∃ g, r g = 1 ∧ ∀ u > 0, N ≤ cond S.right ⊤ (S.curve (g • v) (w.d v * u)) (step (C v) (u + 4 * δ))

theorem locConst_smul {α : Sort*} {f : AlgebraicPrime → α} (h : AlgebraicPrime.LocConst f) (σ : GalQ) : AlgebraicPrime.LocConst fun v => f (σ • v) := by
  obtain ⟨K, h⟩ := h
  exact ⟨K.comap (MulAut.conj σ).toMonoidHom (show Continuous fun g => σ * g * σ⁻¹ by fun_prop),
    fun g hg v => by simpa [mul_smul] using h (σ * g * σ⁻¹) hg (σ • v)⟩

theorem simple_smul {α : Type*} [Zero α] {f : AlgebraicPrime → α} (h : AlgebraicPrime.Simple f) (σ : GalQ) : AlgebraicPrime.Simple fun v => f (σ • v) :=
  ⟨locConst_smul h.loc σ, h.supp.imp fun _ h _ n => h _ n⟩

theorem marked_smul (w : Weight) (h : AlgebraicPrime.LocConst C) (σ : GalQ) : Marked W (fun v => w.d (σ⁻¹ • v)) fun v => C (σ⁻¹ • v) :=
  ⟨fun _ => w.nonneg _, simple_smul w.simple _, (integral_smul_eq_self _).trans w.total, locConst_smul h _⟩

theorem coloured_horizontal (hd : ∀ g, r g = 1 → ∀ v, w.d (g • v) = w.d v) (hC : ∀ g, r g = 1 → ∀ v, C (g • v) = C v) (s : ℝ) :
    Coloured r (horizontal W w C s) := fun σ τ h => by
  have e (v : AlgebraicPrime) : σ⁻¹ • v = (σ⁻¹ * τ) • τ⁻¹ • v := by simp [mul_smul]
  have one : r (σ⁻¹ * τ) = 1 := by simp [h]
  simp only [horizontal, e, hd _ one, hC _ one]

namespace IsHorizontalMarking
variable (k : IsHorizontalMarking W r A₀ H w C)
include k

theorem marked (σ : GalQ) : Marked W (fun v => w.d (σ⁻¹ • v)) fun v => C (σ⁻¹ • v) := marked_smul w (k.col.locConst k.sees) σ

theorem coloured (s : ℝ) : Coloured r (horizontal W w C s) := coloured_horizontal k.sees_d k.sees s

theorem cap' (u : ℝ) (σ) : horizontal W w C (exp u) σ ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := (k.marked σ).cap_mean (fun _ => k.cap _) (exp_pos u)

theorem len_eq (u : ℝ) (σ) : GaussianFoundations.Flag.mean (horizontal W w C (exp u) σ) = ∫ v, w.d v * GaussianFoundations.Flag.mean (C v) :=
  ((k.marked σ).len_mean (exp_pos u)).trans (integral_smul_eq_self fun v => w.d v * GaussianFoundations.Flag.mean (C v))

theorem lip (u u' : ℝ) (σ) : dist₁ (horizontal W w C (exp u) σ) (horizontal W w C (exp u') σ) ≤ 2 * |u - u'| := by
  wlog l : u' ≤ u generalizing u u'
  · rw [d1_comm, abs_sub_comm]; exact this _ _ (le_of_not_ge l)
  refine ((k.marked σ).d1_mean (fun _ => k.cap _) (k.marked σ) (exp_pos u) (exp_pos u')).trans ?_
  rw [← exp_sub, abs_of_nonpos (a := exp _ - 1) (by simpa), abs_of_nonneg (sub_nonneg.2 l)]
  simp; linarith [add_one_le_exp (u' - u)]

variable (S : Stage W Ω r A cost) (sub : A₀ ⊆ A)
include sub

theorem exists_sections {m : ℕ} (hδ : 0 < δ) (hm : m * δ = 1) (M : ℝ) :
    ∃ N N', S.HorizontalSections H δ w C N ∧ S.HorizontalSections H δ w C N' ∧ ∀ (p : Nat.Primes), ∀ Δ > 0,
    2 * H / δ ^ 2 ≤ Δ * δ * M⁻¹ → Mostly W p M H fun ω => ∀ (γ : Ω ≃ Ω) (g : GaussianFoundations.Flag.Map S.V S.V), GaussianFoundations.Flag.Map.IsEmb g →
      (∀ T, S.Left T → g T = T) → (∀ X, g (S.right X) = S.right (W.map γ X)) →
      (∀ X Y, GaussianFoundations.rk (S.sp ω Δ (g X) ⊓ S.sp ω Δ (g Y)) = GaussianFoundations.rk (S.sp ω Δ X ⊓ S.sp ω Δ Y)) →
      GaussianFoundations.exc (S.sp ω Δ N) (S.sp ω Δ (g N')) ≤ (∫ v, w.d v * distOneAt W ω Δ (C v) (W.move γ (C v))) / δ ^ 2 + δ := by
  obtain ⟨s, mem, all, int⟩ := k.col.exists_primes A₀
  have sum (φ : W.Flag Ω → ℝ) : ∫ v, w.d v * φ (C v) = ∑ v ∈ s, localDegree r v * w.d v * φ (C v) := by
    rw [int _ (fun g hg v => by rw [k.sees_d g hg, k.sees g hg]) fun v n => by simp [k.supp v n]]
    simp only [mul_assoc]
  have cu : S.Curves s (fun v => localDegree r v * w.d v) (fun v u => S.curve v (w.d v * u)) C H :=
    ⟨k.H0, fun v _ => mul_nonneg measureReal_nonneg (w.nonneg v), (int _ k.sees_d k.supp).symm.trans w.total,
      fun v h _ => S.left_curve _ (sub (mem v h)),
      fun v h _ _ l => S.curve_anti (sub (mem v h)) (mul_le_mul_of_nonneg_left l (w.nonneg v)),
      fun v h u hu => by rw [mul_assoc]; exact S.len_curve (sub (mem v h)) (mul_nonneg (w.nonneg v) hu),
      fun v h _ _ => by simp [S.ht_curve _ (sub (mem v h))], k.cap, k.height⟩
  have up {N} (h : S.Sections s (fun v => localDegree r v * w.d v) (fun v u => S.curve v (w.d v * u)) C H δ N) :
      S.HorizontalSections H δ w C N := by
    refine ⟨h.ht, ?_, fun v n => ?_⟩
    · have := h.corank
      simp only [mul_neg, sum_neg_distrib] at this
      linarith [sum GaussianFoundations.Flag.mean]
    · obtain ⟨g, hg, m⟩ := all v (not_imp_comm.1 (k.supp v) n)
      exact ⟨g, hg, by simpa only [k.sees_d g hg, k.sees g hg] using h.le _ m⟩
  obtain ⟨N, N', a, b, c⟩ := cu.exists_sections (M := M) hδ hm
  refine ⟨N, N', up a, up b, fun p Δ hΔ l => (c p Δ hΔ l).imp fun E h => ⟨h.1, h.2.1, h.2.2.1, fun ω n e γ => ?_⟩⟩
  rw [sum fun y => distOneAt W ω Δ y (W.move γ y)]
  exact h.2.2.2 ω n e γ

variable {S} {N : S.V} (hN : S.HorizontalSections H δ w C N) (f : Fine A cost p ε) (logs : ε * ∑ q ∈ A₀, log q ≤ 1)
  (out : ∀ v : AlgebraicPrime, v.p = p → w.d v = 0)
include hN f logs out

theorem obeys {q : Nat.Primes} (f' : Fine A cost q ε) (th : Thick ε h) {N' : S.V} (le : N' ≤ N) {v₀ : AlgebraicPrime} {a : ℝ}
    (extra : a ≠ 0 → v₀.p ∈ A₀ ∧ v₀.p ≠ p ∧ w.d v₀ = 0 ∧ N' ≤ S.curve v₀ a) (n : ℕ) (σ : GalQ) :
    S.Obeys N' p ε (probe q ε t h (n, r σ)) (horizontal W w C (exp (t + n * mesh q ε)) σ)
      (3 * ε + 4 * δ - localDegree r v₀ * a) := by
  have b1 := simple_map w.simple (· * (4 * δ)) (zero_mul _)
  have b2 := simple_over A₀ fun q => h * log q
  have b3 := simple_both b1 b2 (· + ·) (add_zero _)
  have b4 := k.col.simple_orbit v₀ a
  have each (q) (hq : q ∈ A₀) : ε * log q ≤ 1 :=
    (mul_le_mul_of_nonneg_left (single_le_sum (fun q _ => log_natCast_nonneg q) hq) f.pos.le).trans logs
  refine Stage.obeys f f' th sub (fun q hq => ⟨k.prime q hq, each q hq⟩) (n, r σ) (k.marked σ) (fun _ => k.cap _)
    (fun _ => k.height _) (simple_smul (simple_both b3 b4 (· - ·) (sub_zero _)) σ⁻¹) ?_ fun ω Δ u hΔ _ l => ?_
  · rw [integral_smul_eq_self fun v : AlgebraicPrime => w.d v * (4 * δ) + (if v.p ∈ A₀ then h * log v.p else 0) -
      (orbit r v₀).indicator (fun _ => a) v, integral_sub b3.integrable b4.integrable, integral_add b1.integrable b2.integrable,
      integral_mul_const, w.total, integral_over k.prime fun q => h * log q, k.col.integral_orbit, ← mul_sum]
    linarith [f.h_mul' th logs]
  have eq : σ • σ⁻¹ • W.pri ω = W.pri ω := smul_inv_smul _ _
  rw [← place_underlyingPrime_p_eq_char, ← AlgebraicPrime.smul_p σ⁻¹]
  generalize σ⁻¹ • W.pri ω = v at l eq
  have ok := f'.ok (t := t) th (n, r σ)
  by_cases z : (orbit r v₀).indicator (fun _ => a) v = 0
  · rw [z, sub_zero] at l
    have pos : 0 < w.d v * (u - 4 * δ) := by
      have : 0 ≤ if v.p ∈ A₀ then h * log v.p else 0 := by have := f.h_pos th; split_ifs <;> positivity
      linarith [pos_of_mul_pos_left (hΔ.trans_le l) (exp_pos _).le]
    have ne := left_ne_zero_of_mul pos.ne'
    have mem := not_imp_comm.1 (k.supp v) ne
    obtain ⟨g, hg, sec⟩ := hN.le v ne
    have sec := sec _ (pos_of_mul_pos_right pos (w.nonneg v))
    refine ⟨mem, mt (out v) ne, ((S.sp ω Δ).mono (le.trans sec)).trans ?_⟩
    rw [sub_add_cancel, S.sp_cond_right_eq_cond_rightAt ω hΔ S.left_top (S.left_curve (v := g • v) _ (sub mem)) le_top,
      S.sp_cond_right_eq_cond_rightAt ω hΔ S.left_top (S.left_ker ok) le_top]
    exact cond_mono (S.curve_vanish (v := g • v) (g := σ * g⁻¹) (sub mem) ok (by simp [hg, probe]) (by simpa [mul_smul])
      ((f.h_mul' th (each _ mem)).trans (by linarith [f.small])) hΔ (l.trans_eq (by simp only [mem, ↓reduceIte, AlgebraicPrime.smul_p, probe]; ring))) le_rfl
  · obtain ⟨o, a0⟩ := Set.indicator_apply_ne_zero.1 z
    obtain ⟨mem, ne, z0, le⟩ := extra a0
    rw [Set.indicator_of_mem o] at l
    obtain ⟨g, hg, rfl⟩ := o
    refine ⟨mem, ne, ((S.sp ω Δ).mono le).trans (le_trans ?_ ((S.sp ω Δ).mono le_cond))⟩
    exact S.curve_vanish (g := σ * g) (sub mem) ok (by simp [hg, probe]) (by simpa [mul_smul])
      ((f.h_mul' th (each _ mem)).trans (by linarith [f.small])) hΔ
      (l.trans_eq (by simp only [k.sees_d g hg, z0, mem, ↓reduceIte, AlgebraicPrime.smul_p, probe]; ring))

theorem family (t : ℝ) : S.Family N p ε t (3 * ε + 4 * δ) fun u => horizontal W w C (exp (t + u)) :=
  ⟨fun _ => k.coloured _, fun _ _ => k.cap' _, fun u _ => by simpa [k.len_eq] using hN.mean, fun th n _ σ => by
    simpa using k.obeys sub hN f logs out f th le_rfl (v₀ := .base 0) (a := 0) (by simp) n σ⟩

end IsHorizontalMarking

theorem Fine.riemann (f : Fine A cost p ε) {g : ℝ → ℝ} {K : ℝ} (K0 : 0 ≤ K) (lip : ∀ u v, g u ≤ g v + K * |u - v|) (t : ℝ) :
    |(∫ u in t..t + logPrime p, g u) - logPrime p * 𝔼 k ∈ range (bands p ε), g (t + k * mesh p ε)| ≤ logPrime p * (K * ε) := by
  have m := f.mesh_pos
  have c := (LipschitzWith.of_le_add_mul' K lip).continuous
  have e := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := fun k => t + k * mesh p ε) (n := bands p ε)
    fun _ _ => c.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_mul, add_zero] at e
  rw [← f.bands_mul, ← e, mul_right_comm, show (bands p ε : ℝ) = #(range (bands p ε)) by simp, card_mul_expect, sum_mul,
    ← sum_sub_distrib, mul_assoc, ← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ fun k _ => ?_)
  rw [Nat.cast_succ, add_one_mul, ← add_assoc]
  generalize t + k * mesh p ε = x
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + mesh p ε) (f := fun u => g u - g x) (C := K * ε)
    fun u hu => by
      rw [Set.uIoc_of_le (by linarith)] at hu
      have : K * |u - x| ≤ K * ε := mul_le_mul_of_nonneg_left
        (abs_le.2 ⟨by linarith [hu.1, f.pos], by linarith [hu.2, f.mesh_le, f.pow_le (a := 2) (b := 1)]⟩) K0
      exact abs_le.2 ⟨by rw [abs_sub_comm] at this; linarith [lip x u], by linarith [lip u x]⟩
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (by simp)] at this
  simpa [mul_comm, abs_of_pos m] using this

structure Precision (c M : ℝ) (κ : ℕ) (η ε : ℝ) : Prop where
  η0 : 0 < η
  pos : 0 < ε
  le : ε ≤ η
  half : η ≤ 1 / 4
  int : ∃ m : ℕ, m * ε = 1
  small : 10000 * η ≤ M⁻¹
  mul {x} : x ≤ c * M → ε * x ≤ 1
  div {x} : x ≤ M → ε * x / η ≤ η
  pow {x s} : 0 ≤ s → x ≤ s / M ^ κ → x ≤ ε ^ 30 * s

theorem eventually_prec (c : ℝ) : ∀ᶠ κ : ℕ in Filter.atTop, ∀ M : ℝ, 2 ≤ M → ∃ η ε, Precision c M κ η ε := by
  filter_upwards [eventually_precision (max c 10000) 90] with κ h M hM
  obtain ⟨η, m, η0, hm, a, b⟩ := h M hM
  have M0 : 0 < M := by linarith
  have a1 : c * (η * M) ≤ 1 := le_trans (by gcongr; simp) a
  have a2 : 10000 * (η * M) ≤ 1 := le_trans (by gcongr; simp) a
  have half : η ≤ 1 / 4 := by nlinarith
  have le : η ^ 3 ≤ η := pow_le_of_le_one η0.le (by linarith) three_ne_zero
  refine ⟨η, η ^ 3, η0, by positivity, le, half, ⟨m ^ 3, by simp [← mul_pow, hm]⟩, by rw [← one_div, le_div_iff₀ M0]; linarith,
    fun {x} l => ?_, fun l => ?_, fun s0 l => l.trans ((div_le_iff₀ (by positivity)).2 ?_)⟩
  · rcases le_total x 0 with n | n
    · nlinarith [pow_pos η0 3]
    · grw [le, l]; linarith
  · grw [l, div_le_iff₀ η0]; nlinarith [pow_pos η0 2]
  · linarith [mul_le_mul_of_nonneg_left b s0]

structure Level.Staged (K : Level) (W : HeightedPlaceSystem) (Ω : Type) (A : Finset ℕ) (bound : ℝ) where
  G : Type
  [group : Group G]
  [fintype : Fintype G]
  r : GalQ →* G
  cost : ℝ
  col : Colouring r
  ker (g) : r g = 1 ↔ g ∈ K.H
  bound_nonneg₂_cost : 0 ≤ cost
  cost_le : cost ≤ bound
  S : Stage W Ω r A cost

attribute [instance] Level.Staged.group Level.Staged.fintype

theorem HasStages.staged (h : HasStages W) : ∃ c : ℝ, 3 ≤ c ∧ ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] {K : Level} (A : Finset ℕ) {M : ℝ},
    (∀ q ∈ A, K.Good q) → 2 ≤ M → K.cost ≤ M → Nonempty (K.Staged W Ω A (c * M)) := by
  obtain ⟨c, h⟩ := h
  refine ⟨2 * |c| + 3, by simp, fun Ω _ _ K A M good two le => ?_⟩
  obtain ⟨G, _, _, r, cost, onto, ker, c0, c1, ⟨S⟩⟩ := h K A good Ω
  have : 0 ≤ K.cost := by unfold Level.cost; positivity
  refine ⟨G, r, cost, ⟨onto, by convert K.H.isOpen; exact Set.ext ker⟩, ker, c0, c1.trans ?_, S⟩
  nlinarith [le_abs_self c, abs_nonneg c]

theorem Precision.fine {c η : ℝ} {κ : ℕ} (P : Precision c M κ η ε) {K : Level} (T : K.Staged W Ω A (c * M)) (c3 : 3 ≤ c)
    (mem : p.val ∈ A) (l : logPrime p ≤ M) : Fine A T.cost p ε :=
  ⟨mem, P.pos, P.le.trans P.half, P.mul (by nlinarith [logPrime_pos p]), T.bound_nonneg₂_cost, P.mul T.cost_le⟩

theorem Marks.hor {K : Level} {p : ℕ} {x : ℝ} (m : Marks W K p M H w C) (T : K.Staged W Ω A x) (good : ∀ q ∈ A₀, K.Good q)
    (supp : ∀ v : AlgebraicPrime, v.p ∉ A₀ → w.d v = 0) : IsHorizontalMarking W T.r A₀ (max H 0) w C :=
  ⟨T.col, fun q h => (good q h).1, fun g h => m.sees_d g ((T.ker g).1 h), fun g h => m.sees g ((T.ker g).1 h), supp, m.cap,
    le_max_right _ _, fun v => (m.height v).trans (by simp)⟩

theorem Fine.height_le (f : Fine A cost p ε) (s0 : 0 ≤ s) (h : H ≤ ε ^ 23 * s) (hδ : ε ≤ δ) : 2 * H / δ ^ 2 ≤ ε ^ 20 * s := by
  have := f.pos
  rw [div_le_iff₀ (pow_pos (f.pos.trans_le hδ) 2)]
  grw [← hδ, h]
  nlinarith [f.pow_lt (a := 23) (b := 22), show 0 ≤ ε ^ 23 * s by positivity]

theorem exp_log_add (hs : 0 < s) (j : ℕ) : exp (log s + j * logPrime p) = p.val ^ j * s := by
  rw [exp_add, exp_nat_mul, logPrime, exp_log hs, exp_log (mod_cast p.2.pos), mul_comm]

theorem HasStages.hor (h : HasStages W) : ∀ᶠ κ : ℕ in Filter.atTop,
    ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {K p M H w} {C : AlgebraicPrime → W.Flag Ω} {s : ℝ},
    Marks W K p M H w C → 0 < s → H ≤ s / M ^ κ → Mostly W p M H fun ω => ∀ (j : ℕ), ∀ Δ ≤ s / M ^ κ,
      ∫ σ, distOneAt W ω Δ (horizontal W w C s σ) (horizontal W w C (p ^ j * s) ((W.frob ω ^ j)⁻¹ * σ)) ∂haar ≤ M⁻¹ := by
  obtain ⟨c, c3, h⟩ := h.staged
  filter_upwards [eventually_prec c] with κ prec Ω _ _ K p M H w C s m hs hH
  obtain ⟨η, ε, P⟩ := prec M m.two
  obtain ⟨p, rfl⟩ : ∃ q : Nat.Primes, q.val = p := ⟨⟨p, m.good.1⟩, rfl⟩
  obtain ⟨A, supp, good, out, logs⟩ := m.supp
  obtain ⟨T⟩ := h Ω (insert p.val A) (by simpa using ⟨m.good, good⟩) m.two m.cost
  have f := P.fine T c3 (mem_insert_self _ _) m.log_le
  have k := m.hor T good supp
  have := P.pos; have := m.two
  obtain ⟨N, -, hN, -⟩ := k.exists_sections T.S (subset_insert _ _) P.pos P.int.choose_spec 1
  have fam := k.family (subset_insert _ _) hN f (P.mul (by nlinarith)) fun v e => supp v (e ▸ out)
  have ht := hN.ht.trans (ENNReal.ofReal_le_ofReal (f.height_le hs.le
    (max_le ((P.pow hs.le hH).trans (by grw [f.pow_le (a := 30) (b := 23)])) (by positivity)) le_rfl))
  refine (Stage.mostly_tight (H := H) (Δ := ε ^ 7 * exp (log s)) f (by positivity) (ht.trans_eq (by rw [exp_log hs]; ring_nf))
    fun z => by simpa [z] using hN.ht).mono (by linarith) (le_inv_of_le_inv₀ P.pos (by linarith [P.le, P.small])) id
    fun ω hω ti j Δ hΔ => ?_
  have near (t u) (u0 : 0 ≤ u) (u1 : u ≤ η) (σ) := (k.lip (t + 0) (t + u) σ).trans (show _ ≤ 2 * η by simpa [abs_of_nonneg u0])
  have := (fam (log s)).scale T.col f (fam (log s + j * logPrime p)) hω (by positivity) ti
    (by grw [ht, exp_log hs, f.pow_le (a := 20) (b := 11)]) (Δ := Δ) (by grw [P.pow hs.le hΔ, exp_log hs, f.pow_le (a := 30) (b := 7)])
    P.η0 (by linarith [P.half]) fun u u0 u1 σ => ⟨near _ u u0 u1 σ, near _ u u0 u1 σ⟩
  simp only [add_zero, exp_log_add hs, exp_log hs] at this
  refine this.trans ?_
  rw [show (2 * (3 * ε + 4 * ε) + 98 * ε) * logPrime p / η = 112 * (ε * logPrime p / η) by ring]
  linarith [P.div (x := logPrime p) m.log_le, P.small, P.η0]

theorem d1_le_one {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (one : GaussianFoundations.rk (⊤ : L) = 1) {Y Z : GaussianFoundations.Flag L} (hY : Y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (hZ : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) : dist₁ Y Z ≤ 1 := by
  have := len_mono (FiniteCoverTheory.Flags.InCap.sup hY hZ).2
  rw [GaussianFoundations.Flag.const_zero, GaussianFoundations.Flag.mean_zero] at this
  linarith [d1_eq_sub Y Z, neg_one_le_len one (FiniteCoverTheory.Flags.InCap.inf hY hZ)]

theorem HasStages.locality (h : HasStages W) : ∀ᶠ κ : ℕ in Filter.atTop,
    ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {K p M H w} {C : AlgebraicPrime → W.Flag Ω} {s Δ δ : ℝ},
    Marks W K p M H w C → 0 < Δ → H ≤ Δ / M ^ κ → Δ ≤ s / M ^ κ → M⁻¹ ≤ δ → Mostly W p M H fun ω => ∀ γ : Ω ≃ Ω,
      ∫ t in log s..log s + log p,
          ∫ σ, distOneAt W ω Δ (horizontal W w C (exp t) σ) (W.move γ (horizontal W w C (exp t) σ)) ∂haar ≤
        log p * κ * (δ + (∫ v, w.d v * distOneAt W ω Δ (C v) (W.move γ (C v))) / δ ^ 2) := by
  obtain ⟨c, c3, h⟩ := h.staged
  filter_upwards [eventually_prec c, Filter.eventually_ge_atTop 200] with κ prec big Ω _ _ K p M H w C s Δ δ m hΔ hH hs hδ
  obtain ⟨η, ε, P⟩ := prec M m.two
  obtain ⟨p, rfl⟩ : ∃ q : Nat.Primes, q.val = p := ⟨⟨p, m.good.1⟩, rfl⟩
  obtain ⟨A, supp, good, out, logs⟩ := m.supp
  obtain ⟨T⟩ := h Ω (insert p.val A) (by simpa using ⟨m.good, good⟩) m.two m.cost
  have f := P.fine T c3 (mem_insert_self _ _) m.log_le
  have k := m.hor T good supp
  have ε0 := P.pos
  have M0 : 0 < M := by linarith [m.two]
  have s0 : 0 < s := (div_pos_iff_of_pos_right (by positivity)).1 (hΔ.trans_le hs)
  have εδ : ε ≤ δ := by linarith [P.le, P.small]
  have δ0 := ε0.trans_le εδ
  obtain ⟨θ, n, hn, εθ, θδ, δθ⟩ : ∃ (θ : ℝ) (n : ℕ), n * θ = 1 ∧ ε ≤ θ ∧ θ ≤ 2 * δ ∧ (δ ≤ 1 → δ ≤ θ) := by
    rcases lt_or_ge 1 δ with l | l
    · exact ⟨1, 1, by simp, by linarith [f.small], by linarith, id⟩
    have one : (1 : ℝ) ≤ ⌊δ⁻¹⌋₊ := mod_cast Nat.floor_pos.2 ((one_le_inv₀ δ0).2 l)
    have le := le_inv_of_le_inv₀ (by linarith) (Nat.floor_le (inv_pos.2 δ0).le)
    refine ⟨_, _, mul_inv_cancel₀ (by linarith), εδ.trans le, inv_le_of_inv_le₀ (by positivity) ?_, fun _ => le⟩
    rw [mul_inv]; linarith [Nat.lt_floor_add_one δ⁻¹]
  have θ0 := ε0.trans_le εθ
  obtain ⟨N, N', hN, hN', near⟩ := k.exists_sections T.S (subset_insert _ _) θ0 hn ε⁻¹
  have fam {N} (hN : T.S.HorizontalSections _ θ w C N) :=
    k.family (subset_insert _ _) hN f (P.mul (by nlinarith)) (fun v e => supp v (e ▸ out)) (log s)
  have low : 2 * max H 0 / θ ^ 2 ≤ ε ^ 20 * Δ := f.height_le hΔ.le
    (max_le ((P.pow hΔ.le hH).trans (by grw [f.pow_le (a := 30) (b := 23)])) (by positivity)) εθ
  have le : Δ ≤ ε ^ 7 * exp (log s) := by grw [P.pow s0.le hs, exp_log s0, f.pow_le (a := 30) (b := 7)]
  have ht {N} (hN : T.S.HorizontalSections (max H 0) θ w C N) : T.S.ht N ≤ .ofReal (ε ^ 11 * exp (log s)) := by
    grw [hN.ht, low, le, ← mul_assoc, ← pow_add, f.pow_le (a := 27) (b := 11)]
  have tight {N} (hN : T.S.HorizontalSections (max H 0) θ w C N) := Stage.mostly_tight (H := H) (N := N) f hΔ
    (by grw [hN.ht, low, f.pow_le (a := 20) (b := 13), mul_comm]) fun z => by simpa [z] using hN.ht
  have near := (near p Δ hΔ (by grw [low, ← εθ, inv_inv, f.pow_le (a := 20) (b := 2)]; linarith)).mono (M' := ε⁻¹ / 2) (H' := H)
    (by positivity) (half_le_self (by positivity)) (fun z => by simp [z]) fun _ _ => id
  refine ((((tight hN).and (tight hN') (by positivity))).and near (by positivity)).mono M0
    ((le_inv_of_le_inv₀ (a := ε * 4) (by positivity) (by linarith [P.le, P.small])).trans_eq (by ring)) id ?_
  rintro ω hω ⟨⟨ti, ti'⟩, near⟩ γ
  obtain ⟨g, hg, fix, right, keep⟩ := T.S.sym γ
  replace near := near γ g hg fix right (keep ω Δ hΔ)
  have D0 : 0 ≤ ∫ v, w.d v * distOneAt W ω Δ (C v) (W.move γ (C v)) := integral_nonneg fun v => mul_nonneg (w.nonneg v) (distOneAt_nonneg _ _)
  generalize ∫ v, w.d v * distOneAt W ω Δ (C v) (W.move γ (C v)) = D at near D0
  have gr := (W.red ω Δ).grade Ω
  have mv := (W.embed_map γ).toIsSpec
  have cg {Z : W.Flag Ω} (h : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) :
      (W.red ω Δ).flag Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := by
    rw [System.Hom.flag_eq_map]; exact cap_push gr h
  have cm {Z : W.Flag Ω} (h : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) :
      W.move γ Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := by
    rw [W.move_eq]; exact cap_push mv h
  have dm (Y Z : W.Flag Ω) : dist₁ (W.move γ Y) (W.move γ Z) ≤ dist₁ Y Z := by
    rw [W.move_eq, W.move_eq]; exact dist1_map_le mv Y Z
  have col (s) : Coloured T.r fun σ => distOneAt W ω Δ (horizontal W w C s σ) (W.move γ (horizontal W w C s σ)) :=
    fun σ τ e => by simp only [k.coloured s e]
  have tg : T.S.Tight ω Δ p ε 1 (g N') := fun i x e x0 x1 => by
    rw [← fix _ (T.S.left_fil f.mem (ε0.le.trans x0) x1), Stage.loss, keep ω Δ hΔ, ← hg.inf, hg.rk_eq]
    exact ti' i x e x0 x1
  have u' := tg.under' (Z' := fun e => W.move γ (horizontal W w C (exp (log s + e.1 * mesh p ε)) (T.col.lift e.2))) f f.thin hΔ
    (ht hN') ((fam hN').obeys' T.col f f.thin) fun x x0 x1 => by
      have F := T.S.left_fil f.mem (ε0.le.trans x0) x1
      refine le_of_le_of_eq ?_ (hg.excess_map₃ _ _)
      rw [hg.inf, fix _ F]
      refine FiniteCoverTheory.Flags.excess_anti_right _ (Finset.le_inf fun e he => (g.mono (inf_le he)).trans_eq ?_)
      simp only [Stage.val, cond, hg.sup, hg.inf, fix _ F, fix _ (T.S.left_ker (f.ok f.thin e)), right, W.move_eq γ, step_push mv,
        System.coe_mapM]
  have a := (ti.under f f.thin hΔ (ht hN) ((fam hN).obeys' T.col f f.thin)).close f f.thin u' hω hΔ le (by positivity)
    (fun _ => cg (k.cap' ..)) (fun _ => cg (cm (k.cap' ..)))
    (by simpa only [System.Hom.flag_eq_map, gr.mean, T.S.rk_sp_of_pos hΔ] using (fam hN).mean' T.col f)
    (by simpa only [System.Hom.flag_eq_map, W.move_eq γ, gr.mean, mv.mean, T.S.rk_sp_of_pos hΔ] using (fam hN).mean' T.col f)
  have b := (abs_le.1 (f.riemann (K := 4) (by norm_num) (fun u v => T.col.integral_le_add (col (exp u)) (col (exp v)) fun σ =>
    (distOneAt_near _ _ _ _).trans (add_le_add le_rfl (by
      have := k.lip u v σ
      exact (add_le_add this ((dm _ _).trans this)).trans_eq (by ring)))) (log s))).2
  rw [← T.col.expect fun n => col (exp (log s + n * mesh p ε)), sub_le_iff_le_add, ← mul_add] at b
  rw [mul_assoc]
  refine b.trans (mul_le_mul_of_nonneg_left ?_ (logPrime_pos p).le)
  have : 0 ≤ D / δ ^ 2 := by positivity
  grw [← big]
  push_cast
  rcases le_total δ 1 with l | l
  · have : D / θ ^ 2 ≤ D / δ ^ 2 := by grw [← δθ l]
    unfold distOneAt
    linarith
  · refine (add_le_add le_rfl (expect_le f.nonempty fun e _ => (distOneAt_le _ _).trans
      (d1_le_one (W.total_eq Ω) (k.cap' ..) (cm (k.cap' ..))))).trans ?_
    linarith

end ShtukaTheory.Scaling
