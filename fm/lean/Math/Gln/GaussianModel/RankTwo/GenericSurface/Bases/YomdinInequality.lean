import Gln.GaussianModel.MaassForms.Variety.Degree.Boxes
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Layers

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Real Finset Filter Topology
open Maass.Yomdin hiding Fine

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Fin 2 → Height k F} {X Y B V : Sys Ω} {G : Sys Ω → ℝ} {q Λ b ρ ε η θ ν : ℝ} {a u d : Fin 2 → ℝ}

def deg (h : Fin 2 → Height k F) (X : Sys Ω) (i : Fin 2) : ℝ := ⨆ Λ : ℕ, (h i).tilt X Λ

structure Rat (h : Fin 2 → Height k F) (X : Sys Ω) : Prop where
  «over» : X.Over k F
  bdd (i) : BddAbove (Set.range fun Λ : ℕ => (h i).tilt X Λ)

theorem deg_nonneg (h : Fin 2 → Height k F) (X i) : 0 ≤ deg h X i := iSup_nonneg fun Λ => Height.tilt_nonneg _ _ Λ.cast_nonneg

theorem rat_of_tilt (x : X.Over k F) (t : ∀ i, ∀ Λ ≥ 0, (h i).tilt X Λ ≤ d i) : Rat h X ∧ ∀ i, deg h X i ≤ d i :=
  ⟨⟨x, fun i => ⟨d i, Set.forall_mem_range.2 fun Λ => t i _ Λ.cast_nonneg⟩⟩, fun i => ciSup_le fun Λ => t i _ Λ.cast_nonneg⟩

namespace Rat
variable (x : Rat h X)
include x

theorem tilt_le (i) (l : 0 ≤ Λ) : (h i).tilt X Λ ≤ deg h X i := (Height.tilt_mono _ _ l (Nat.le_ceil Λ)).trans (le_ciSup (x.bdd i) _)

theorem mul_deg (y : Rat h Y) : Rat h (X * Y) ∧ ∀ i, deg h (X * Y) i ≤ deg h X i + deg h Y i := rat_of_tilt (x.1.mul y.1) fun i Λ l => by
  refine ge_of_tendsto (by simpa using (tendsto_id.const_div_atTop (deg h X i * deg h Y i)).const_add (deg h X i + deg h Y i)) ?_
  filter_upwards [eventually_ge_atTop Λ] with L le
  have z := l.trans le
  have := deg_nonneg h X i; have := (h i).tilt_nonneg Y z; have := x.tilt_le i z; have := y.tilt_le i z
  grw [Height.tilt_mono _ _ l le, Height.tilt_mul_le _ x.1 y.1 z]; gcongr

theorem mul (y : Rat h Y) : Rat h (X * Y) := (x.mul_deg y).1
theorem deg_mul (y : Rat h Y) (i) : deg h (X * Y) i ≤ deg h X i + deg h Y i := (x.mul_deg y).2 i

variable [Complete Ω] (L : Chain k F X q)

theorem piece_deg {l} (m : l ∈ L.all) (p : 0 < L.w l) : Rat h (L.piece l) ∧ ∀ i, deg h (L.piece l) i ≤ deg h X i / L.w l :=
  rat_of_tilt (L.over_piece p) fun i _ z => (le_div_iff₀' p).2 <|
    (single_le_sum (fun l _ => mul_nonneg (L.w_nonneg l) ((h i).tilt_nonneg (L.piece l) z)) m).trans ((L.sum_le (.tilt (h i) z)).trans (x.tilt_le i z))

theorem piece {l} (m : l ∈ L.all) (p : 0 < L.w l) : Rat h (L.piece l) := (x.piece_deg L m p).1

theorem sum_deg (i) : ∑ l ∈ L.all, L.w l * deg h (L.piece l) i ≤ deg h X i := by
  refine le_of_tendsto' (x := atTop) (tendsto_finsetSum _ fun l m => ?_)
    fun Λ : ℕ => (L.sum_le (.tilt (h i) Λ.cast_nonneg)).trans (x.tilt_le i Λ.cast_nonneg)
  obtain z | p := (L.w_nonneg l).eq_or_lt
  · simp [← z]
  exact (tendsto_atTop_ciSup (fun a b l => Height.tilt_mono _ _ a.cast_nonneg (by simpa)) ((x.piece L m p).bdd i)).const_mul _

end Rat

structure Fine (h : Fin 2 → Height k F) (B : Sys Ω) (a : Fin 2 → ℝ) (b ρ ε : ℝ) : Prop where
  box : ∃ V, Height.IsBox h V a (ε ^ 3 / (9 * ρ) * b) (ε ^ 3 / (9 * ρ)) ∧ V 0 * V 1 = B
  b0 : 0 < b
  ε0 : 0 < ε
  ε1 : ε ≤ 1 / 2
  le (i) : a i ≤ ρ * b

theorem Fine.over (f : Fine h B a b ρ ε) : B.Over k F := by obtain ⟨V, v, rfl⟩ := f.box; exact (v.over 0).mul (v.over 1)

theorem log_add_le {z : ℝ} (z0 : 0 < z) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    (1 + θ) * (log z - log (1 - ε)) ≤ z - 1 + θ ^ 2 + 4 * ε := by
  have p : 0 < 1 - ε := by linarith
  have a := log_le_sub_one_of_pos (x := z / (1 + θ)) (by positivity)
  have b := log_le_sub_one_of_pos (x := 1 + θ) (by positivity)
  have c : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by rw [inv_le_iff_one_le_mul₀ p]; nlinarith
  rw [log_div z0.ne' (by positivity)] at a
  linear_combination (1 + θ) * (a + b + c + one_sub_inv_le_log_of_pos p) + 2 * ε * t1 + mul_div_cancel₀ z (show 1 + θ ≠ 0 by positivity)

variable [Complete Ω]

theorem harmonic_step {A L D u α : ℝ} (g : IsSuperadditive k F G) (r : k.Rich) (f : Yomdin.Fine A ε η L) {h : Height k F} (v : V.Over k F)
    (e : h.Even V D (η * u) η) (u0 : 0 < u) (hi : ε * u ≤ D) (ν0 : 0 < ν) (le : α ≤ A)
    (H : ∀ z > 0, ∀ β ≥ 0, β ≤ α - z → Low k F G (ν * ((1 - ε) * D / u) / z) β) :
    Low k F (fun X => G (X * V) / V.rank + X.rank * h.tilt X (L * u) / u + 4 * ε * X.rank) ν α := fun X x => by
  have L0 := f.L0; have ε0 := f.ε0; have ε1 := f.ε1; have v0 := v.pos; have r0 := X.rank_nonneg
  have D0 := (mul_pos ε0 u0).trans_le hi
  have xv := x.mul (in_of_over v)
  have w0 : 0 ≤ X.raw k ν / ν := div_nonneg (Sys.unnormalised_nonneg ν0.le) ν0.le
  have w1 : X.raw k ν / ν ≤ X.rank := (div_le_iff₀' ν0).2 (Sys.raw_le_mul_rank x.1 ν0.le)
  have t0 : 0 ≤ X.rank * h.tilt X (L * u) / u := ((IsSuperadditive.tilt h (by positivity)).div u0.le).1 x
  have g0 := div_nonneg (g.1 xv) v0.le
  beta_reduce
  obtain lo | lo := le_total α (2 * ε)
  · linear_combination X.raw k ν / ν * lo + 2 * ε * (w1 + r0) + t0 + g0
  obtain z | r0 := r0.eq_or_lt
  · rw [← z] at w1 ⊢; simpa [w1.antisymm w0] using g0
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, m * ε ≤ α - 2 * ε ∧ α - 2 * ε ≤ (m + 1) * ε := ⟨⌊(α - 2 * ε) / ε⌋₊,
    (le_div_iff₀ ε0).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 lo) ε0.le)), (div_le_iff₀ ε0).1 (Nat.lt_floor_add_one _).le⟩
  have lay := g.layers (Λ := ν * ((1 - ε) * D / u) / ε) (m := m) h.le xv (by positivity) ε0.le fun l lt => by
    rw [div_div]; exact H _ (by positivity) _ (mul_nonneg (by simpa using lt.le) ε0.le) (by linarith)
  linear_combination f.cuts (m := m) r v e u0 hi ν0 x r0 (by linarith only [m₁, le, ε0]) + lay / V.rank + X.raw k ν / ν * m₂ + 3 * ε * w1

theorem low_mean {φ} {m m' β : ℝ} (p : IsMonotoneSubidentityPrice φ) (o : 1 ≤ ν) (m0 : 0 < m) (m1 : 0 < m') (e : ∀ u, min m' u = min m (φ u)) (b : β ≤ 1 + log m' - log ν) :
    Low k F (fun X => X.rank * mean k X (cutoff ν φ)) m β := fun X x => by
  have c : 0 ≤ X.hull k m / m := div_nonneg (Sys.hull_nonneg m0.le) m0.le
  have := X.rank_nonneg
  rw [← Sys.rank_mul_hull x.1 m0.le]
  linear_combination X.rank * (le_mean x.1 p o m1 c (fun u z => e u ▸ mul_min_le m0 (p.2 z)) + X.hull k m / m * b)

omit [Complete Ω] in
theorem mean_cutoff_le {φ} (x : k X.source) (p : IsMonotoneSubidentityPrice φ) (o : 1 ≤ ν) (e : ∀ u ≤ ν, φ u = u) : mean k X (cutoff ν φ) ≤ mean k X φ - cap k X ν := by
  have z := zero_le_one.trans o
  have := area_le [(-1, fun u => X.hull k (cutoff ν φ u)), (1, fun u => X.hull k (φ u)), (-1, fun u => X.hull k (min ν u)), (1, jump ν)] (fun u _ => by
    obtain a | a := le_or_gt ν u
    · simpa [cutoff, jump, a] using Sys.hull_le x z
    · simp [cutoff, jump, a.not_ge, a.le, e]) (by simp [p.profile, (p.cutoff ν).profile, (IsMonotoneSubidentityPrice.min z).profile, profile x, profile_jump z])
  simp [area_jump o] at this
  unfold cap mean; linarith

namespace Fine
variable (f : Fine h B a b ρ ε) (r : k.Rich) (x : Rat h X) (lo : ∀ i, b ≤ u i) (hi : ∀ i, u i ≤ a i)
include f r x lo hi

theorem yomdin {μ : ℝ} (o : 1 ≤ ν) (e : ν * (a 0 / u 0) * (a 1 / u 1) = μ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    (1 + θ) * log μ + 2 ≤ ent k (X * B) + θ * cap k (X * B) μ + (deg h X 0 / u 0 + deg h X 1 / u 1) + 2 * θ ^ 2 + 17 * ε + 6 * ρ * (log ν - cap k X ν) := by
  have ob := f.over
  obtain ⟨⟨V, v, rfl⟩, b0, ε0, ε1, le⟩ := f
  have u0 (i) := b0.trans_le (lo i)
  have a0 (i) := (u0 i).trans_le (hi i)
  have r1 (i) := (one_le_div (u0 i)).2 (hi i)
  have ρ1 : 1 ≤ ρ := le_of_mul_le_mul_right (by linarith [lo 0, hi 0, le 0]) b0
  have r2 (i) : log (a i / u i) ≤ ρ - 1 := by
    grw [log_le_sub_one_of_pos (div_pos (a0 i) (u0 i)), (div_le_iff₀ (u0 i)).2 ((le i).trans (by gcongr; exact lo i))]
  have := u0 0; have := u0 1; have := a0 0; have := a0 1
  have ε2 : 0 < 1 - ε := by linarith
  have νμ : ν ≤ μ := by grw [← e, ← r1 0, ← r1 1]; simp
  have μ0 : 0 < μ := by linarith
  have R : log μ - log ν ≤ 2 * ρ - 2 := by rw [← e, log_mul, log_mul] <;> first | positivity | linarith [r2 0, r2 1]
  have η1 : ε ^ 3 / (9 * ρ) ≤ ε / 36 := by grw [← ρ1, pow_succ, pow_le_pow_left₀ ε0.le ε1 2]; linarith
  have f : Yomdin.Fine (4 * ρ) ε (ε ^ 3 / (9 * ρ)) (4 * ρ / ε + ε) := ⟨by positivity, ε0, ε2, by positivity, by
    rw [show 4 * ρ / ε * (ε ^ 3 / (9 * ρ) + ε ^ 3 / (9 * ρ) / ε) = 4 / 9 * (ε ^ 2 + ε) by field]; nlinarith only [η1, ε0, ε1], le_rfl⟩
  have small : (1 + (4 * ρ / ε + ε)) * (ε ^ 3 / (9 * ρ)) ≤ ε / 2 := by
    have : 4 * ρ / ε * (ε ^ 3 / (9 * ρ)) = 4 / 9 * ε ^ 2 := by field
    nlinarith only [this, η1, ε0, ε1]
  generalize ε ^ 3 / (9 * ρ) = η at *
  generalize 4 * ρ / ε + ε = L at *
  have L0 := f.L0; have η0 := f.η0
  have w (i) := v.mono (mul_le_mul_of_nonneg_left (lo i) η0.le) le_rfl
  have g {Y : Sys Ω} (y : k Y.source) := (isSuperadditive_mean (F := F) (IsMonotoneSubidentityPrice.id.cutoff ν) y).add ((isSuperadditive_mean ((IsMonotoneSubidentityPrice.min μ0.le).cutoff ν) y).mul t0)
  have g₁ := g (Y := 1) (Sys.Over.one (F := F)).1
  simp only [mul_one] at g₁
  obtain ⟨α, eα⟩ : ∃ α, α = (1 + θ) * (1 + log μ - log ν) + 2 - 2 * θ ^ 2 - 8 * ε := ⟨_, rfl⟩
  have A : α ≤ 4 * ρ := by nlinarith only [eα, R, t0, t1, ρ1, ε0]
  have st := harmonic_step (ν := ν) ((((g (v.over 1).1).div (v.over 1).pos.le).add ((IsSuperadditive.tilt (h 1) (mul_pos L0 (u0 1)).le).div (u0 1).le)).add
    (IsSuperadditive.rank.mul (c := 4 * ε) (by positivity))) r f (v.over 0) ((w 0).same 0) (u0 0) (by nlinarith only [hi 0, u0 0, ε1]) (by positivity) A
    (fun y y0 β _ l => harmonic_step g₁ r f (v.over 1) ((w 1).same 1) (u0 1) (by nlinarith only [hi 1, u0 1, ε1]) (by positivity) (by linarith)
      fun z z0 γ _ l' Y m => by
        rw [show ν * ((1 - ε) * a 0 / u 0) / y * ((1 - ε) * a 1 / u 1) / z = μ * (1 - ε) ^ 2 / y / z by rw [← e]; ring]
        have p : 0 < μ * (1 - ε) ^ 2 / y / z := by positivity
        have e : log (μ * (1 - ε) ^ 2 / y / z) = log μ + 2 * log (1 - ε) - log y - log z := by simp (disch := positivity) [log_div, log_mul]
        generalize μ * (1 - ε) ^ 2 / y / z = n at p e
        have c : 0 ≤ Y.raw k n / n := div_nonneg (Sys.unnormalised_nonneg p.le) p.le
        have key : γ ≤ 1 + log n - log ν + θ * (1 + log (min n μ) - log ν) := by
          obtain c | c := min_choice n μ <;> rw [c, e]
          · linarith only [l, l', eα, log_add_le y0 ε0 ε1 t0 t1, log_add_le z0 ε0 ε1 t0 t1]
          · linarith only [l, l', eα, log_add_le y0 ε0 ε1 le_rfl zero_le_one, log_add_le z0 ε0 ε1 le_rfl zero_le_one, sq_nonneg θ]
        linear_combination Y.raw k n / n * key + low_mean .id o p p (fun _ => rfl) le_rfl m +
          θ * low_mean (.min μ0.le) o p (lt_min p μ0) (min_assoc _ _) le_rfl m) (in_of_over x.1)
  have v0 := (v.over 0).pos; have v1 := (v.over 1).pos; have x0 := x.1.pos
  replace st : α * (X.hull k ν / ν) ≤ mean k (X * V 0 * V 1) (cutoff ν fun u => u) + θ * mean k (X * V 0 * V 1) (cutoff ν (min μ)) +
      (h 1).tilt (X * V 0) (L * u 1) / u 1 + (h 0).tilt X (L * u 0) / u 0 + 8 * ε := by
    refine le_of_mul_le_mul_left ?_ x0
    convert st using 1 <;> simp only [x.1.raw_eq_rank_mul_hull, Sys.rank_mul] <;> field
  have t : (h 1).tilt (X * V 0) (L * u 1) ≤ deg h X 1 + ε * u 1 := by
    have l := (mul_pos L0 (u0 1)).le
    grw [Height.tilt_mul_le_two _ x.1 (v.over 0) l, x.tilt_le 1 l, ((w 1).other one_ne_zero).tilt_le (v.over 0) l, abs_zero]
    linear_combination 2 * u 1 * small
  have s := (x.1.mul ob).1
  have c : 0 ≤ 1 - X.hull k ν / ν := sub_nonneg.2 (div_le_one_of_le₀ (x.1.hull_le (by positivity)) (by positivity))
  have d := sub_nonneg.2 (cap_le x.1.1 o)
  grw [mul_assoc X, mean_cutoff_le s .id o fun _ _ => rfl, mean_cutoff_le s (.min μ0.le) o fun _ l => min_eq_right (l.trans νμ),
    ← cap_le_mul r x.1.1 ob (by positivity), t, x.tilt_le 0 (by positivity), add_div, mul_div_cancel_right₀ _ (u0 1).ne'] at st
  rw [ent, cap]
  linear_combination st + (1 - X.hull k ν / ν) * A + 4 * ρ * cap_le_log x.1.1 o - eα + (log ν - cap k X ν) * (t1 + 2 * ρ1)

theorem sum_ent (L : Layers k F X q) : ent k X + ∑ i, (log (a i / u i) + 1 - deg h X i / u i) ≤
    ∑ l ∈ L.all, L.w l * ent k (L.piece l * B) + 17 * ε + 2 * log q := by
  have u0 (i) := f.b0.trans_le (lo i)
  have a0 (i) := (div_pos ((u0 i).trans_le (hi i)) (u0 i)).ne'
  have s := L.mean_le (s := L.all) (f := fun l => log (q ^ l) + (log (a 0 / u 0) + log (a 1 / u 1) + 2 - 17 * ε))
    (g := fun l => ent k (L.piece l * B) + (deg h (L.piece l) 0 / u 0 + deg h (L.piece l) 1 / u 1)) fun l m p => by
      have o := one_le_pow₀ (n := l) L.ratio.le
      have := f.yomdin r (x.piece _ m p) lo hi o rfl le_rfl zero_le_one
      rw [cap_eq (L.over_piece p).1 o (L.full m p), log_mul (mul_ne_zero (by positivity) (a0 0)) (a0 1), log_mul (by positivity) (a0 0)] at this
      linarith
  simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, L.sum_all] at s
  have := u0 0; have := u0 1
  rw [Fin.sum_univ_two]
  linear_combination s + L.entropy + x.sum_deg L.toChain 0 / u 0 + x.sum_deg L.toChain 1 / u 1

theorem ent_le : ent k X + ∑ i, (log (a i / u i) + 1 - deg h X i / u i) ≤ ent k (X * B) + 17 * ε := le_of_forall_pos_le_add fun δ p => by
  obtain ⟨L⟩ := nonempty_layers x.1 (h 0).le (one_lt_exp_iff.2 (half_pos p))
  linarith [f.sum_ent r x lo hi L, L.sum_ent f.over, log_exp (δ / 2)]

theorem ent_add_le (d : ∀ i, deg h X i ≤ u i) : ent k X + ∑ i, log (a i) ≤ ent k (X * B) + ∑ i, log (u i) + 17 * ε := by
  have u0 (i) := f.b0.trans_le (lo i)
  have e (i) := log_div ((u0 i).trans_le (hi i)).ne' (u0 i).ne'
  have l (i) := (div_le_one (u0 i)).2 (d i)
  have := f.ent_le r x lo hi
  simp only [Fin.sum_univ_two, e] at this ⊢
  linarith [l 0, l 1]

end Fine
end RankTwoForms.Bases
