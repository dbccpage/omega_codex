import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags ProbabilityTheory

variable (R : Type) [CommRing R] [Adic R] (n t : ℕ)

namespace Chart

abbrev low : Setoid (Res R R n) := Setoid.ker fun x => Res.val x % Adic.L R ^ t

abbrev high : Setoid (Res R R n) := Setoid.ker fun x => Res.val x / Adic.L R ^ t

theorem isChart_digits : IsChart ![low R n t, high R n t] := by
  refine isChart_iff.2 ⟨fun x y h => Res.val_injective ?_, fun a => ?_⟩
  · have a : Res.val x % Adic.L R ^ t = Res.val y % Adic.L R ^ t := h 0
    have b : Res.val x / Adic.L R ^ t = Res.val y / Adic.L R ^ t := h 1
    rw [← Nat.mod_add_div (Res.val x) (Adic.L R ^ t), a, b, Nat.mod_add_div]
  have p := Adic.pow_pos R t
  have m := Nat.mod_lt (Res.val (a 0)) p
  have lt : Res.val (a 0) % Adic.L R ^ t + Adic.L R ^ t * (Res.val (a 1) / Adic.L R ^ t) < Adic.L R ^ n := by
    rcases le_total t n with le | le
    · obtain ⟨c, e⟩ := pow_dvd_pow (Adic.L R) le
      have := Nat.div_lt_of_lt_mul (e ▸ Res.val_lt (a 1))
      rw [e]; nlinarith
    · rw [Nat.div_eq_of_lt ((Res.val_lt _).trans_le (Nat.pow_le_pow_right (Adic.L_pos R) le))]
      exact (Nat.mod_le _ _).trans_lt (Res.val_lt _)
  obtain ⟨x, e⟩ := (Res.fin R n).surjective ⟨_, lt⟩
  have e : Res.val x = _ + _ := congrArg Fin.val e
  refine ⟨x, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · show Res.val x % _ = _ % _; simp [e]
  · show Res.val x / _ = _ / _; rw [e, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt m, zero_add]

theorem isReading_low_part : IsEquipartitionReading₂ (low R n t) := (isChart_digits R n t).isReading 0
theorem isReading_high_part : IsEquipartitionReading₂ (high R n t) := (isChart_digits R n t).isReading 1

variable {n t} (h : t ≤ n)
include h

theorem low_eq : low R n t = QuotientAddGroup.leftRel (Res.down R R n t).ker := Setoid.ext fun x y => by
  rw [QuotientAddGroup.leftRel_apply, AddMonoidHom.mem_ker, map_add, map_neg, neg_add_eq_zero, ← Res.val_injective.eq_iff,
    Res.val_down h, Res.val_down h]
  rfl

theorem ent_low : ent (low R n t) = t * Real.log (Adic.L R) := by
  rw [low_eq R h, ent_leftRel, Res.index_ker_down R R h]; simp

theorem ent_high : ent (high R n t) = (n - t) * Real.log (Adic.L R) := by
  have := (isChart_digits R n t).sum_ent
  rw [Res.card_self] at this
  simp [ent_low R h] at this
  linarith

end Chart

namespace System
open Chart
variable (S : System)

theorem β_eq_chart : S.β R n t = S.chart ![low R n t, high R n t] ![-1, 0] := rfl

@[simp] theorem len_β : GaussianFoundations.Flag.mean (S.β R n t) = 0 := S.len_chart (isChart_digits R n t) _

theorem displ_β : (S.β R n t).law = gaussianReal 0 (‖S.β R n t‖ ^ 2).toNNReal :=
  S.displ_zero_chart (isChart_digits R n t) _

@[simp] theorem Hom.flag_β {S T : System} (f : S.Hom T) : f.flag (S.β R n t) = T.β R n t :=
  f.flag_chart (isChart_digits R n t) _

theorem read_high : S.read (high R n t) = S.chart ![low R n t, high R n t] ![0, 1] :=
  (S.read_eq_chart (isChart_digits R n t) 1).trans (congrArg _ (by ext k; fin_cases k <;> simp))

theorem beta_eq_read_add_whole : S.β R n t = (S.read (high R n t) + S.whole _ (-1)) := by
  rw [read_high, S.whole_eq_chart (isChart_digits R n t), S.chart_add_chart₂ (isChart_digits R n t), β_eq_chart]
  congr 1; ext k; fin_cases k <;> simp

theorem beta_add_whole : (S.β R n t + S.whole _ 1) = S.read (high R n t) := by
  rw [read_high, β_eq_chart, S.whole_eq_chart (isChart_digits R n t), S.chart_add_chart₂ (isChart_digits R n t)]
  congr 1; ext k; fin_cases k <;> simp

section
variable {n t} (h : t ≤ n)
include h

theorem quot_ker_down : S.quot (Res.down R R n t).ker = S.chart ![low R n t, high R n t] ![1, 0] :=
  ((congrArg S.read (low_eq R h).symm).trans (S.read_eq_chart (isChart_digits R n t) 0)).trans
    (congrArg _ (by ext k; fin_cases k <;> simp))

theorem beta_add_quot : (S.β R n t + S.quot (Res.down R R n t).ker) = 0 := by
  rw [S.quot_ker_down R h, β_eq_chart, S.chart_add_chart₂ (isChart_digits R n t), ← S.chart_zero (isChart_digits R n t)]
  congr 1; ext k; fin_cases k <;> simp

theorem size_β_sq : ‖S.β R n t‖ ^ 2 = t * Real.log (Adic.L R) := by
  rw [β_eq_chart, S.size_chart_sq (isChart_digits R n t)]; simp [ent_low R h]

theorem pair_β_quot : GaussianFoundations.Flag.pair (S.β R n t) (S.quot (Res.down R R n t).ker) = -(t * Real.log (Adic.L R)) := by
  rw [S.quot_ker_down R h, β_eq_chart, S.pair_chart (isChart_digits R n t)]; simp [ent_low R h]

theorem pair_β_whole (b : ℝ) : GaussianFoundations.Flag.pair (S.β R n t) (S.whole _ b) = -(b * (t * Real.log (Adic.L R))) := by
  rw [S.whole_eq_chart (isChart_digits R n t), β_eq_chart, S.pair_chart (isChart_digits R n t)]; simp [ent_low R h]

end

@[simp] theorem β_zero : S.β R n 0 = 0 :=
  GaussianFoundations.Flag.norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ((S.size_β_sq R n.zero_le).trans (by simp)))

@[simp] theorem β_self : S.β R n n = S.whole _ (-1) := by
  have : S.read (high R n n) = 0 := GaussianFoundations.Flag.norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
    ((S.size_read_sq (isReading_high_part R n n)).trans (by simp [ent_high R le_rfl])))
  rw [beta_eq_read_add_whole, this, FiniteCoverTheory.Flags.flag_zero_add]

end System
end ShtukaTheory
