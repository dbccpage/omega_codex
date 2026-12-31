import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.NormalForm
import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.ClassSemicontinuity
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightConvergence

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y Z : ∀ n, Sys (Ω n)} {b τ θ κ : ℝ} {ξ η : 𝓕.Cl}

theorem Rational.of_cheaper (y : 𝓕.Rational Y) (x : 𝓕.Over X) (h : ∀ᶠ n in 𝓕.𝒰, Sys.Cheaper (𝓕.const n) (𝓕.field n) (X n) (Y n)) :
    𝓕.Rational X ∧ 𝓕.cls X ≤ 𝓕.cls Y :=
  have x := (x.rational fun i m => le_trans (le_of_tendsto_of_tendsto (x.tendsto_tilt i m.cast_nonneg) (y.over.tendsto_tilt i m.cast_nonneg)
    (h.mono fun n h => div_le_div_of_nonneg_right (h.tilt _ (𝓕.mul_unit_nonneg_for_price m.cast_nonneg n)) (𝓕.unit_pos n).le)) (y.tilt_le i m)).1
  ⟨x, (covers_of_zero (h.mono fun _ h => h.covers)).cls_le y x⟩

theorem Rational.of_alike (y : 𝓕.Rational Y) (x : 𝓕.Over X) (h : ∀ᶠ n in 𝓕.𝒰, Sys.Alike (𝓕.const n) (𝓕.field n) (X n) (Y n)) :
    𝓕.Rational X ∧ 𝓕.cls X = 𝓕.cls Y ∧ 𝓕.deg X = 𝓕.deg Y ∧ ∀ u, 0 ≤ u → 𝓕.tail X u = 𝓕.tail Y u := by
  have ⟨x, le⟩ := y.of_cheaper x (h.mono fun _ h => h.1)
  have e := le.antisymm (x.of_cheaper y.over (h.mono fun _ h => h.2)).2
  have d : 𝓕.deg X = 𝓕.deg Y := funext fun i => by rw [← degree_cls x, e, degree_cls y]
  refine ⟨x, e, d, fun u p => Finset.sum_congr rfl fun i _ => congrArg₂ _ (congrFun d i) (𝓕.lim_congr (h.mono fun n h => ?_))⟩
  rw [(h.1.tilt _ (𝓕.mul_unit_nonneg_for_price p n)).antisymm (h.2.tilt _ (𝓕.mul_unit_nonneg_for_price p n))]

theorem Converges.of_alike (y : 𝓕.Converges Y) (x : 𝓕.Over X) (h : ∀ᶠ n in 𝓕.𝒰, Sys.Alike (𝓕.const n) (𝓕.field n) (X n) (Y n)) : 𝓕.Converges X := by
  have ⟨r, _, d, _⟩ := y.rational.of_alike x h
  have : ∀ᶠ n in 𝓕.𝒰, letI 𝓖 := (𝓕.term n).family; 𝓖.Rational (fun _ => X n) ∧ 𝓖.deg (fun _ => X n) = 𝓖.deg fun _ => Y n := by
    filter_upwards [y.term, h, x] with n y h x
    have := Rational.of_alike (𝓕 := (𝓕.term n).family) (X := fun _ => X n) y (Eventually.of_forall fun _ => x) (Eventually.of_forall fun _ => h)
    exact ⟨this.1, this.2.2.1⟩
  refine ⟨r, this.mono fun _ h => h.1, fun i => ?_⟩
  rw [d]
  exact (y.tendsto i).congr' (this.mono fun n h => congrArg (· i / 𝓕.unit n) h.2.symm)

theorem NormLe.of_alike (y : 𝓕.NormLe Y b) (b0 : 0 ≤ b) (x : 𝓕.Over X) (h : ∀ᶠ n in 𝓕.𝒰, Sys.Alike (𝓕.const n) (𝓕.field n) (X n) (Y n)) : 𝓕.NormLe X (2 * b) := by
  have ⟨r, _, _, e⟩ := y.rational.of_alike x h
  refine r.normLe (by positivity) fun R p => ?_
  rw [intervalIntegral.integral_congr fun u m => e u (Set.uIcc_of_le p ▸ m).1]
  exact (y.squaresLe_tail R p).trans (by nlinarith)

theorem Subsheaf.exists_trim {Y : ∀ n, (Ω n).Sub Unit} (y : 𝓕.Subsheaf Y) (c0 : 0 < 𝓕.corank Y) (t0 : 0 < τ) (e0 : 0 ≤ θ) (e1 : θ ≤ 1)
    (deg : ∀ i, 𝓕.deg (quot Y) i ≤ τ) (tail : 𝓕.tail (quot Y) τ ≤ θ ^ 2 * τ) : ∃ Z, 𝓕.Converges (quot Z) ∧ 𝓕.NormLe (quot Z) (√(32 * heightsConst) * τ) ∧
      𝓕.gap Z Y ≤ θ ^ 2 * 𝓕.corank Y / 2 ∧ 𝓕.cls (quot Y) ≼ 𝓕.cls (quot Z) + (2 * (gapConst + 1) * θ * τ) • 𝓕.rulings := by
  have total : 𝓕.dot 𝓕.rulings (𝓕.cls (quot Y)) ≤ 2 * τ := by linear_combination dot_rulings_cls (y.rational c0) + deg 0 + deg 1
  have ht : 𝓕.dot 𝓕.rulings (𝓕.chern Y) ≤ 𝓕.corank Y * (2 * τ) := by rw [chern, map_smul]; exact mul_le_mul_of_nonneg_left total c0.le
  have slack := (y.slack_le_tail t0.le).trans (mul_le_mul_of_nonneg_left tail c0.le)
  have near {Z} (z : 𝓕.Tames (4 * τ) Z Y) : 𝓕.gap Z Y ≤ θ ^ 2 * 𝓕.corank Y / 2 := le_of_mul_le_mul_left (by
    linear_combination (z.gap_le (σ := 2 * τ) (by positivity) + slack + Move.slack_nonneg y z.nonneg) / 2) t0
  have sq : θ ^ 2 ≤ θ := by nlinarith
  have half {Z} (z : 𝓕.Tames (4 * τ) Z Y) : 𝓕.corank Y / 2 ≤ 𝓕.corank Z := by
    linear_combination neg_le_of_abs_le (abs_corank_sub_le (𝓕 := 𝓕) Z Y) + near z + 𝓕.corank Y / 2 * (sq + e1)
  obtain ⟨Z, z, conv⟩ : ∃ Z, 𝓕.Tames (4 * τ) Z Y ∧ 𝓕.Converges (quot Z) := by
    obtain ⟨Z, z⟩ := exists_tames 𝓕 (τ := 4 * τ) (by positivity) Y
    obtain ⟨X, x, gap, conv⟩ := z.subsheaf.exists_converges (by linarith [half z])
    have : 𝓕.chern X ≼ 𝓕.chern Z := .of_forall _ fun _ e => have ⟨_, p, h⟩ := x.exists_chern_le e; h Z z.subsheaf ((gap_comm ..).trans_le (gap.trans_le p.le))
    refine ⟨X, ⟨z.nonneg, x, le_antisymm ?_ (x.trunc_le (nef_rulings _) z.nonneg Y)⟩, conv⟩
    linear_combination z.eq + this (nef_rulings _) + 4 * τ * (gap_triangle (𝓕 := 𝓕) X Z Y + gap)
  have ⟨h0, g0⟩ := And.intro heightsConst_pos gapConst_pos
  refine ⟨Z, conv, z.subsheaf.normLe_of_slack (by linarith [half z]) (z.squaresLe y) (by positivity) ?_, near z, numLe_add_rulings.2 fun α a => ?_⟩
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    linear_combination 8 * heightsConst * τ * ht + 32 * heightsConst * τ ^ 2 * half z
  have h := numLe_add_rulings.1 ((y.chern_le z.subsheaf (τ := 2 * τ) (by positivity)).weaken (ε := gapConst * (2 * 𝓕.corank Y * θ * τ))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, by
      have := (nef_chern (𝓕 := 𝓕) Y).total_nonneg
      linear_combination 𝓕.dot 𝓕.rulings (𝓕.chern Y) * (slack + 2 * τ * near z) + 2 * 𝓕.corank Y * θ ^ 2 * τ * ht⟩) g0.le)) α a
  have top := (Nef.cls (𝓕 := 𝓕) (quot Y)).numLe_rulings a
  simp only [chern, map_smul, smul_eq_mul, dot_comm α 𝓕.rulings] at h top
  have ⟨a0, z0⟩ := And.intro a.total_nonneg (a.dot_nonneg (.cls (quot Z)))
  obtain l | l := le_total (𝓕.dot α (𝓕.cls (quot Y))) (𝓕.dot α (𝓕.cls (quot Z)))
  · exact le_add_of_le_of_nonneg l (by positivity)
  refine le_of_mul_le_mul_left ?_ c0
  linear_combination h + 𝓕.dot α (𝓕.cls (quot Z)) * (le_of_abs_le (abs_corank_sub_le (𝓕 := 𝓕) Z Y) + near z + 𝓕.corank Y / 2 * (sq + e0)) +
    𝓕.corank Y * θ * (l + top + 𝓕.dot 𝓕.rulings α * total)

theorem Nef.length_le_of_sq (x : Nef ξ) (y : Nef η) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (t0 : 0 ≤ τ) (deg : 𝓕.dot 𝓕.rulings ξ ≤ 2 * τ)
    (h : ξ ≼ η + (κ ^ 2 / 10 * τ) • 𝓕.rulings) (h' : η ≼ ξ + (κ ^ 2 / 10 * τ) • 𝓕.rulings) : ‖ξ - η‖ ≤ κ * τ := by
  have := numLe_add_rulings.1 h' _ (nef_rulings _)
  rw [dot_rulings_self] at this
  refine le_of_sq_le_sq ?_ (by positivity)
  linear_combination x.length_sq_le y h h' + κ ^ 2 / 10 * τ * (this + 2 * deg) + 6 / 100 * (κ * τ) ^ 2 * pow_le_one₀ k0 k1 (n := 2) + 54 / 100 * sq_nonneg (κ * τ)

@[irreducible] noncomputable def trimConst : ℝ := 20 * (gapConst + 1) + (40 * moveConst + 2) * √(32 * heightsConst)

theorem two_le_trimConst : 2 ≤ trimConst := by
  have := moveConst_pos
  unfold trimConst; exact le_add_of_le_of_nonneg (by linarith [gapConst_pos]) (by positivity)

variable (𝓕) in
structure Mild (X : ∀ n, Sys (Ω n)) (τ κ : ℝ) : Prop where
  rational : 𝓕.Rational X
  size : ∃ r, ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ r * (X n).rank
  pos : 0 < τ
  mem : κ ∈ Set.Ioc 0 1
  deg (i) : 𝓕.deg X i ≤ τ
  tail : 𝓕.tail X τ ≤ (κ ^ 2 / trimConst) ^ 2 * τ

namespace Mild
variable (x : 𝓕.Mild X τ κ)
include x

theorem exists_near : letI θ := κ ^ 2 / trimConst; ∃ (Q : ∀ n, (Ω n).Sub Unit) (G : _), 𝓕.Converges G ∧ 𝓕.NormLe G (trimConst * τ) ∧
    (∀ᶠ n in 𝓕.𝒰, (𝓕.const n (Q n) ∧ Q n ≠ ⊥) ∧ Sys.Near (κ * (G n).rank) (G n) (X n * sys (Q n) ⊥)) ∧ 𝓕.cls X ≼ 𝓕.cls G + (κ ^ 2 / 10 * τ) • 𝓕.rulings ∧
    ∀ Y, 𝓕.Rational Y → (∀ᶠ n in 𝓕.𝒰, Sys.Near (θ ^ 2 * (X n).rank) (X n) (Y n)) → 𝓕.cls G ≼ 𝓕.cls Y + (κ ^ 2 / 10 * τ) • 𝓕.rulings := by
  obtain ⟨x, ⟨r, size⟩, t0, ⟨k0, k1⟩, deg, tail⟩ := x
  have c2 := two_le_trimConst
  have eq : κ ^ 2 = κ ^ 2 / trimConst * trimConst := by field_simp
  have e0 : 0 < κ ^ 2 / trimConst := by positivity
  generalize κ ^ 2 / trimConst = θ at *
  have e1 : θ ≤ κ / 2 := by nlinarith
  have sq : θ ^ 2 ≤ κ / 4 := by nlinarith
  obtain ⟨Q, h⟩ := Filter.skolem.1 (Eventually.mono x.over fun n => Sys.exists_normal' (𝓕.term n).rich (𝓕.term n).packings (𝓕.term n).le)
  obtain ⟨Y, h⟩ := Filter.skolem.1 h
  have low : ∀ᶠ n in 𝓕.𝒰, 1 ≤ r * (1 - rk (Y n)) := by
    filter_upwards [h, size, x.over] with n h s o using le_of_mul_le_mul_right (by linear_combination s - r * h.2.2.1) (o.pos.trans_le (X n).rank_le_size)
  have c0 : 0 < 𝓕.corank Y := (corank_nonneg Y).lt_of_ne' fun e => by have := ge_of_tendsto ((tendsto_corank (𝓕 := 𝓕) Y).const_mul r) low; norm_num [e] at this
  have o : 𝓕.Over (quot Y) := (h.and ((tendsto_corank Y).eventually_const_lt c0)).mono fun n h => Sys.over_sys.2 ⟨Class.top _, h.1.2.1, by simpa [exc] using h.2⟩
  have const {Z} (z : 𝓕.Rational Z) := z.of_alike (X := fun n => Z n * sys (Q n) ⊥) ((h.and z.over).mono fun n h => h.2.mul (Sys.over_const h.1.1.1 h.1.1.2))
    ((h.and z.over).mono fun n h => Sys.alike_mul_const (𝓕.term n).rich h.2 h.1.1.1 h.1.1.2)
  obtain ⟨y, cls, d, t⟩ := (const x).1.of_alike o <| by
    filter_upwards [h, o, (const x).1.over] with n h o x
    obtain ⟨G, g, -, a, near⟩ := h.2.2.2 _ o
    exact a.symm.trans ((near.mono (by simp)).alike g x)
  obtain ⟨Z, z, norm, gap, le⟩ := Subsheaf.exists_trim ⟨h.mono fun _ h => h.2.1, fun _ => y⟩ c0 t0 e0.le (by linarith) (by rwa [d, (const x).2.2.1])
    (by rwa [t _ t0.le, (const x).2.2.2 _ t0.le])
  obtain ⟨G, g⟩ := Filter.skolem.1 ((h.and z.rational.over).mono fun n h => h.1.2.2.2 _ h.2)
  have ⟨o, like⟩ := And.intro (g.mono fun _ h => h.1) (g.mono fun _ h => h.2.2.1)
  replace norm := norm.of_alike (by positivity) o like
  rw [cls, (const x).2.1, ← (z.rational.of_alike o like).2.1] at le
  have near : ∀ᶠ n in 𝓕.𝒰, Sys.Near (2 * θ ^ 2 * (G n).rank) (G n) (X n * sys (Q n) ⊥) ∧ (X n).rank * rk (Q n) ≤ 2 * (G n).rank := by
    filter_upwards [g, h, (tendsto_gap Z Y).eventually_lt ((tendsto_corank Y).const_mul (θ ^ 2)) (gap.trans_lt (half_lt_self (by positivity)))] with n g h lt
    have p := mul_nonneg (X n).rank_nonneg (rk_nonneg (Q n))
    have near := g.2.2.2.mono (d := θ ^ 2 * ((X n).rank * rk (Q n))) <| by
      have := mul_nonneg ((X n).rank_nonneg.trans (X n).rank_le_size) (rk_nonneg (Q n))
      linear_combination (X n).size * rk (Q n) * lt.le + θ ^ 2 * rk (Q n) * h.2.2.1
    have rank := near.symm.rank_le
    rw [Sys.rank_mul, Sys.rank_sys, excess_bot₂] at rank
    have two : (X n).rank * rk (Q n) ≤ 2 * (G n).rank := by linear_combination 2 * rank + 2 * ((X n).rank * rk (Q n)) * (sq + k1 / 4) + p / 2
    exact ⟨near.mono (by linear_combination θ ^ 2 * two), two⟩
  have ⟨m0, g0, s0⟩ := And.intro moveConst_pos (And.intro gapConst_pos (Real.sqrt_nonneg (32 * heightsConst)))
  unfold trimConst at eq ⊢
  generalize √(32 * heightsConst) = s at *
  refine ⟨Q, G, z.of_alike o like, norm.mono (by linear_combination 20 * τ * (g0.le + zero_le_one' ℝ) + 40 * moveConst * τ * s0),
    (h.and near).mono fun n h => ⟨h.1.1, h.2.1.mono (mul_le_mul_of_nonneg_right (by linarith) (G n).rank_nonneg)⟩,
    le.weaken (by linear_combination -τ / 10 * eq + (4 * moveConst + 1 / 5) * θ * τ * s0), fun W w close => ?_⟩
  obtain ⟨A, a⟩ := Filter.skolem.1 (show ∀ᶠ n in 𝓕.𝒰, ∃ A, sys (G n).source A = W n * sys (Q n) ⊥ ∧
      dist ((G n).source ⊓ (G n).kernel) ((G n).source ⊓ A) ≤ (2 * θ) ^ 2 * (G n).rank by
    filter_upwards [near, close] with n h c
    refine Sys.Near.exists_kernel ?_
    rw [Sys.sys_source]
    exact (h.1.trans (c.mul_right _)).mono (by rw [Sys.rank_sys, excess_bot₂]; linear_combination θ ^ 2 * h.2))
  have := NormLe.cls_le_move (N := fun n => (G n).source) (A := fun n => (G n).kernel) (by simpa using norm) ((const w).1.congr (a.mono fun _ h => h.1.symm))
    (a.mono fun _ h => h.2)
  simp only [Sys.sys_source] at this
  rw [cls_congr (a.mono fun _ h => h.1), (const w).2.1, Real.sqrt_sq (by positivity)] at this
  exact this.weaken (by linear_combination -τ / 10 * eq + θ * τ / 5 * s0 + 2 * θ * τ * (g0.le + zero_le_one' ℝ))

theorem length_le (n : Nef η) (h : 𝓕.cls X ≼ η + (κ ^ 2 / 10 * τ) • 𝓕.rulings) (h' : η ≼ 𝓕.cls X + (κ ^ 2 / 10 * τ) • 𝓕.rulings) : ‖𝓕.cls X - η‖ ≤ κ * τ :=
  (Nef.cls X).length_le_of_sq n x.mem.1.le x.mem.2 x.pos.le (by linear_combination dot_rulings_cls x.rational + x.deg 0 + x.deg 1) h h'

end Mild
end Maass.Varieties
