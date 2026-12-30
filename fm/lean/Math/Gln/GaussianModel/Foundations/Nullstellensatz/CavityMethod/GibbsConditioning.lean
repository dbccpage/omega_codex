import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Cavity
open GaussianFoundations.Flag MeasureTheory Set

variable {α J : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z σ : Flag α} {X X' Y Z : α} {b t ε : ℝ}

def Mass (y : Flag α) : Prop := ∃ b, y.LawSupportedIn (Icc 0 b)

theorem meanOn_le_add_dist (y z : Flag α) (Z : α) : y.meanOn Z ≤ z.meanOn Z + dist y z :=
  (y.integrates_meanOn Z).le ((z.integrates_meanOn Z).add (integrates_dist y z)) fun t => by
    linarith [rk_le_rk_add_excess (y t ⊓ Z) (z t ⊓ Z), excess_inf_right_le (y t) (z t) Z, excess_le_dist₂ (y t) (z t)]

theorem supermodular (y : Flag α) (X Z : α) : y.meanOn X + y.meanOn Z ≤ y.meanOn (X ⊔ Z) + y.meanOn (X ⊓ Z) :=
  ((y.integrates_meanOn X).add (y.integrates_meanOn Z)).le ((y.integrates_meanOn _).add (y.integrates_meanOn _)) fun t => by
    have := rk_sup_add_inf (y t ⊓ X) (y t ⊓ Z)
    rw [← inf_inf_distrib_left] at this
    split_ifs <;> linarith [rk_mono (le_inf_sup (a := y t) (b := X) (c := Z)), rk_sup_add_inf X Z]

namespace Mass
variable (h : Mass y)
include h

theorem top (l : t ≤ 0) : y t = ⊤ := let ⟨_, s⟩ := h; top_unique ((lawSupportedIn_Icc_iff.1 s).1 ▸ y.step_le l)

theorem integrates (Z : α) : Integrates (fun t => if t ≤ 0 then 0 else rk (y t ⊓ Z)) (y.meanOn Z) :=
  (y.integrates_meanOn Z).congr (fun t => by split_ifs with l <;> simp [h.top, l]) rfl

theorem mono (l : X ≤ Z) : y.meanOn X ≤ y.meanOn Z := (h.integrates X).le (h.integrates Z) fun t => by split_ifs; exacts [le_rfl, by gcongr]

theorem nonneg (Z : α) : 0 ≤ y.meanOn Z := by simpa using h.mono (bot_le (a := Z))

theorem le_mean (Z : α) : y.meanOn Z ≤ y.mean := by simpa using h.mono (le_top (a := Z))

protected theorem smul (l : 0 ≤ t) : Mass (t • y) :=
  let ⟨b, s⟩ := h; ⟨t * b, y.smul_eq l ▸ s.comp _ measurableSet_Icc fun _ m => ⟨mul_nonneg l m.1, mul_le_mul_of_nonneg_left m.2 l⟩⟩

theorem integrable : Integrable Real.negMulLog y.law := let ⟨_, s⟩ := h; s.integrable Real.continuous_negMulLog

theorem entropy_smul (l : 0 ≤ t) : entropy (t • y) = y.mean * Real.negMulLog t + t * entropy y := by
  simp only [entropy, y.smul_eq l, y.integral_comp _ _ Real.continuous_negMulLog.measurable, Real.negMulLog_mul]
  rw [integral_add (y.integrable.mul_const _) (h.integrable.const_mul _), integral_mul_const, integral_const_mul, mean]

end Mass

structure IsCut (y : Flag α) (X : α) (z : Flag α) : Prop where
  source : Mass y
  mass : Mass z
  eq {t : ℝ} : 0 < t → z t = y t ⊓ X

theorem Mass.exists_cut (h : Mass y) (X : α) : ∃ z, IsCut y X z := by
  obtain ⟨b, s⟩ := id h
  have p : 0 < max b 1 := by positivity
  rw [lawSupportedIn_Icc_iff] at s
  refine ⟨y ⊓ max b 1 • ind X, h, ⟨b, lawSupportedIn_Icc_iff.2 ⟨by simp [s.1, Flag.smul_apply _ p, ind_apply], fun t l => by simp [s.2 t l]⟩⟩, fun {t} l => ?_⟩
  obtain k | k := le_or_gt t b
  · simp [Flag.smul_apply _ p, ind_apply, (div_pos l p).not_ge, div_le_one p, k]
  · simp [s.2 t k]

theorem IsCut.meanOn (h : IsCut y X z) (Z : α) : z.meanOn Z = y.meanOn (X ⊓ Z) :=
  (h.mass.integrates Z).unique (h.source.integrates _) fun t => by split_ifs with l; exacts [rfl, by rw [h.eq (not_le.1 l), inf_assoc]]

theorem IsCut.mean (h : IsCut y X z) : z.mean = y.meanOn X := by simpa using h.meanOn ⊤

theorem IsCut.isIn (h : IsCut y X z) {P : α → Prop} (p : IsLat P) (m : y.In P) (x : P X) : z.In P := fun t =>
  (le_or_gt t 0).elim (fun l => h.mass.top l ▸ p.top) fun l => h.eq l ▸ p.inf (m t) x

def split (X X' Z : α) : α := Z ⊓ X ⊔ Z ⊓ X'

omit [BoundedOrder α] [RankLattice α] in
theorem split_le : split X X' Z ≤ Z := sup_le inf_le_left inf_le_left

theorem rk_parts (h : IsCompl X X') (Y : α) : rk (Y ⊓ X) + rk ((Y ⊔ X) ⊓ X') = rk Y := by
  have a := rk_sup_add_inf (Y ⊔ X) X'
  have b := rk_sup_add_inf X X'
  simp only [sup_assoc, h.sup_eq_top, sup_top_eq, h.inf_eq_bot, rk_bot] at a b
  linarith [rk_sup_add_inf Y X]

theorem exists_graded (h : IsCompl X X') (y : Flag α) : ∃ z : Flag α, z.law = y.law ∧ (∀ t, z t ⊓ X = y t ⊓ X) ∧ ∀ t, z t ⊓ X' = (y t ⊔ X) ⊓ X' := by
  have := RankLattice.isModular (α := α)
  have r (Y : α) : rk (Y ⊓ X ⊔ (Y ⊔ X) ⊓ X') = rk Y := by
    rw [← rk_parts h Y, ← rk_sup_add_inf, (h.disjoint.mono inf_le_right inf_le_right).eq_bot, rk_bot, add_zero]
  refine ⟨y.map (.ofRk (fun Y => Y ⊓ X ⊔ (Y ⊔ X) ⊓ X') (fun _ _ _ => by dsimp only; gcongr) (by simp [h.sup_eq_top]) r),
    Map.IsSpec.law ⟨r⟩ y, fun t => ?_, fun t => ?_⟩
  · exact (sup_inf_assoc_of_le _ inf_le_right).trans (by simp [inf_assoc, h.symm.inf_eq_bot])
  · exact (congrArg (· ⊓ X') (sup_comm ..)).trans ((sup_inf_assoc_of_le _ inf_le_right).trans (by simp [inf_assoc, h.inf_eq_bot]))

theorem rk_inf_split (h : IsCompl X X') (Y Z : α) : rk (Y ⊓ split X X' Z) ≤ rk (Y ⊓ X ⊓ Z) + rk ((Y ⊔ X) ⊓ X' ⊓ Z) := by
  have := RankLattice.isModular (α := α)
  rw [← rk_parts h (Y ⊓ _)]
  refine add_le_add (rk_mono (le_inf (by gcongr; simp) (inf_le_left.trans (inf_le_right.trans split_le)))) (rk_mono (le_inf (by gcongr; simp) ?_))
  calc _ ≤ (Z ⊓ X' ⊔ X) ⊓ X' := inf_le_inf_right _ (sup_le (inf_le_right.trans (sup_le (inf_le_right.trans le_sup_right) le_sup_left)) le_sup_right)
    _ ≤ Z := by simp [sup_inf_assoc_of_le _ (inf_le_right (a := Z) (b := X')), h.inf_eq_bot]

def value (w : ℝ) (s : Finset J) (Z : J → α) (y : Flag α) : ℝ := entropy y - w * ∑ j ∈ s, (y.mean - y.meanOn (Z j))

variable {w : ℝ} {s : Finset J} {Z : J → α}

theorem Mass.value_normal (h : Mass y) (p : 0 < y.mean) : y.mean * value w s Z (y.mean⁻¹ • y) = value w s Z y - Real.negMulLog y.mean := by
  have l := (inv_pos.2 p).le
  simp only [value, h.entropy_smul l, ← pair_ind, pair_smul_left _ _ l, mean_smul _ l, ← mul_sub, ← Finset.mul_sum, Real.negMulLog, Real.log_inv]
  field_simp; ring

structure Optimal (w : ℝ) (s : Finset J) (Z : J → α) (σ : Flag α) : Prop where
  mass : Mass σ
  mean : σ.mean = 1
  le {ρ : Flag α} : Mass ρ → ρ.mean = 1 → value w s Z ρ ≤ value w s Z σ - dist ρ σ ^ 2 / 2

theorem Optimal.le_mass (h : Optimal w s Z σ) (m : Mass y) : value w s Z y ≤ y.mean * value w s Z σ + Real.negMulLog y.mean := by
  obtain e | p := ((m.nonneg ⊤).trans (m.le_mean ⊤)).eq_or_lt
  · obtain rfl : 0 = y := eq_of_le_of_mean_le (fun t => by show (0 : Flag α) t ≤ y t; rw [Flag.zero_apply]; split_ifs with l <;> simp [m.top, l]) (by simp [← e])
    simpa [value] using (m.entropy_smul le_rfl).le
  have := h.le (m.smul (inv_pos.2 p).le) (by rw [mean_smul _ (inv_pos.2 p).le, inv_mul_cancel₀ p.ne'])
  have e := m.value_normal (w := w) (s := s) (Z := Z) p
  nlinarith [sq_nonneg (dist (y.mean⁻¹ • y) σ)]

theorem Optimal.condition (h : Optimal w s Z σ) (w0 : 0 ≤ w) (c : IsCompl X X') (k : IsCut σ X y)
    (err : w * ∑ j ∈ s, (σ.meanOn (Z j) - σ.meanOn (split X X' (Z j))) ≤ ε) :
    1 - σ.meanOn X - σ.meanOn X' ≤ √(2 * ε) ∧ y.mean * (value w s Z σ - 1) - ε ≤ value w s Z y := by
  obtain ⟨σ', law, e, e'⟩ := exists_graded c σ
  have m : Mass σ' := by simpa only [Mass, LawSupportedIn, law] using h.mass
  obtain ⟨z, k'⟩ := m.exists_cut X'
  have x (Y : α) : σ'.meanOn (X ⊓ Y) = y.meanOn Y :=
    k.meanOn Y ▸ (m.integrates _).unique (h.mass.integrates _) fun t => by simp only [← inf_assoc, e]
  have parts (Y : α) : σ.meanOn (split X X' Y) ≤ y.meanOn Y + z.meanOn Y :=
    (h.mass.integrates _).le ((k.mass.integrates Y).add (k'.mass.integrates Y)) fun t => by
      split_ifs with l; · simp
      rw [k.eq (not_le.1 l), k'.eq (not_le.1 l), e']; exact rk_inf_split c ..
  have laws : y.law + z.law = σ.law + (0 : Flag α).law := ext_tail _ _ fun t => by
    rw [measureReal_add_apply, measureReal_add_apply]; simp only [law_Ici, Flag.zero_apply]
    split_ifs with l; · rw [k.mass.top l, k'.mass.top l, h.mass.top l]
    rw [k.eq (not_le.1 l), k'.eq (not_le.1 l), e', rk_parts c, rk_bot, add_zero]
  have zero : Mass (0 : Flag α) := by simpa using m.smul le_rfl
  have ent : entropy y + entropy z = entropy σ + entropy (0 : Flag α) := by
    simp only [entropy]; rw [← integral_add_measure k.mass.integrable k'.mass.integrable, laws, integral_add_measure h.mass.integrable zero.integrable]
  have one : y.mean + z.mean = σ.mean + (0 : Flag α).mean := by
    simp only [Flag.mean]; rw [← integral_add_measure y.integrable z.integrable, laws, integral_add_measure σ.integrable (Flag.integrable 0)]
  rw [show entropy (0 : Flag α) = 0 by simpa using m.entropy_smul le_rfl] at ent
  rw [h.mean, mean_zero] at one
  have m1 : σ'.mean = 1 := by rw [← h.mean, Flag.mean, law, Flag.mean]
  have sum {f : J → ℝ} (l : ∀ j, y.meanOn (Z j) + z.meanOn (Z j) ≤ 1 - f j) : w * ∑ j ∈ s, f j ≤ w * ∑ j ∈ s, (σ.mean - σ.meanOn (Z j)) + ε := by
    grw [← err, ← mul_add, ← Finset.sum_add_distrib]; gcongr with j; linarith [l j, parts (Z j), h.mean]
  constructor
  · have a := h.le m m1
    have b := sum (f := fun j => σ'.mean - σ'.meanOn (Z j)) fun j => by
      have := supermodular σ' (X ⊓ Z j) (X' ⊓ Z j)
      rw [(c.disjoint.mono inf_le_left inf_le_left).eq_bot, x, ← k'.meanOn, meanOn_bot] at this
      linarith [m.mono (show X ⊓ Z j ⊔ X' ⊓ Z j ≤ Z j by simp)]
    simp only [value, entropy, law] at a
    exact le_trans (by linarith [meanOn_le_add_dist σ' σ X', k.mean, k'.mean]) (Real.le_sqrt_of_sq_le (x := dist σ' σ) (by linarith))
  · have a := h.le_mass k'.mass
    have b := sum (f := fun j => (y.mean - y.meanOn (Z j)) + (z.mean - z.meanOn (Z j))) fun j => by linarith
    rw [Finset.sum_add_distrib] at b
    have d := Real.negMulLog_le_one_sub_self ((k'.mass.nonneg ⊤).trans (k'.mass.le_mean ⊤))
    have : value w s Z σ - ε ≤ value w s Z y + value w s Z z := by simp only [value]; linarith
    linear_combination this + a + d + (value w s Z σ - 1) * one

end GaussianFoundations.Nullstellensatz.Cavity
