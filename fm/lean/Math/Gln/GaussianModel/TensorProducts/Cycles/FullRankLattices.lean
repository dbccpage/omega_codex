import Gln.GaussianModel.TensorProducts.Cycles.Peaks
import Gln.GaussianModel.TensorProducts.Cycles.Lattices
import Gln.GaussianModel.TensorProducts.Cycles.Tube.AdelicLattice

noncomputable section
namespace GaussianTensorProducts.Cycle
open Grand Grand.𝔸 Real Filter Topology Metric Finset
open FormsAsCovers.Graph (spanOf)
open FormsAsCovers.Tube (ι points_mono)
open Window (IsNear)
open scoped Matrix

variable {n : ℕ} {c : Chain n} {x s s' σ ε C : ℝ} {g : GL (Fin n) ℝ}

theorem abs_mulVec_le {A : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} {k a b} (x : ∀ j, |A k j| ≤ a) (y : ∀ j, |v j| ≤ b) : |(A *ᵥ v) k| ≤ n * (a * b) :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => (abs_mul ..).trans_le (mul_le_mul (x j) (y j) (abs_nonneg _) ((abs_nonneg _).trans (x j)))).trans
    (by simp : ∑ _ : Fin n, a * b ≤ n * (a * b)))

def spanMap (A : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℤ) →+ Euc (Fin n) := .mk' (fun m => WithLp.toLp 2 (A *ᵥ ι m)) (by simp [Matrix.mulVec_add])

theorem spanMap_apply (A : Matrix (Fin n) (Fin n) ℝ) (m k) : spanMap A m k = ∑ j, A k j * m j := rfl

structure IsStandard (C : ℝ) (g : GL (Fin n) ℝ) : Prop where
  small : IsSmall C g
  le (k j) : |g.1 k j| ≤ 2
  det : |log (|g.1.det|)| ≤ 1 / 100
  sparse : ∀ v ∈ spanOf g.1, (∀ k, |v k| ≤ 2 / 3) → v = 0
  dense (v : Euc (Fin n)) : ∃ w ∈ spanOf g.1, ∀ k, |v k - w k| ≤ 3 / 5
  last (j : Fin n) : j.1 + 1 = n → 32 * n * ‖WithLp.toLp 2 (g⁻¹.1 j) - EuclideanSpace.single j 1‖ ≤ 1

variable (n) in
def Narrow (C ε : ℝ) : Prop := ∀ t : Fin n → Fin n → 𝔸, (∀ j, IsNear ε j (t j)) → ∃ g, IsStandard C g ∧ ∀ k j, g.1 k j = real (t j) k

theorem Narrow.mono (h : Narrow n C ε) (l : s ≤ ε) : Narrow n C s := fun t k => h t fun j => isNear_mono (k j) l

variable (n) in
theorem exists_narrow : ∃ C ≥ 2, ∃ ε > 0, Narrow n C ε := by
  have K := isCompact_closedBall (0 : Fin n → Fin n → ℝ) 2
  obtain ⟨A, a0, adj⟩ := (K.image (f := fun g => Matrix.of.symm (Matrix.of g).adjugate) continuous_id.matrix_adjugate).isBounded.exists_pos_norm_le
  obtain ⟨r, r0, one⟩ := Metric.eventually_nhds_iff.1 <| (eventually_ge_nhds one_half_lt_one).and <|
    (show ContinuousAt (fun d : ℝ => |log (|d|)|) 1 by fun_prop (disch := simp)).eventually_le_const (u := 1 / 100) (by simp)
  obtain ⟨d, d0, det⟩ := uniformContinuousOn_iff.1 (K.uniformContinuousOn_of_continuous (f := fun g => (Matrix.of g).det) continuous_id.matrix_det.continuousOn) r r0
  obtain ⟨C, two, hC⟩ := exists_ge_ge 2 (2 * A)
  have lim (f : ℝ → ℝ) (b : ℝ) (c : Continuous f := by fun_prop) (l : f 0 < b := by simp [*]) : ∀ᶠ ε in 𝓝 0, f ε < b := (c.tendsto 0).eventually_lt_const l
  obtain ⟨ε, pos, e1, e2, e3, e4, e5⟩ := ((lim (·) 1).and <| (gt_mem_nhds d0).and <| (lim (fun ε => n * (ε * (n * (C * 1)))) 3⁻¹).and <|
    (lim (fun ε => 7 ^ n * (n * (2 * 1) * ε)) 10⁻¹).and (lim (fun ε => 32 * n * (n * (n * (C * ε)))) 1)).exists_gt
  refine ⟨C, two, ε, pos, fun t near => ?_⟩
  have le (k j) : |real (t j) k| ≤ 2 := (lt_or_ge k j).elim ((near j).low k) fun a => by have := (near j).high k a; grind
  let u (k j) : ℝ := if k < j then real (t j) k else if k = j then 1 else 0
  have ball {g : Fin n → Fin n → ℝ} (h : ∀ k j, |g k j| ≤ 2) : g ∈ closedBall 0 2 := by simpa [pi_norm_le_iff_of_nonneg]
  have close := det _ (ball le) u (ball fun k j => by have := le k j; grind) <| (dist_pi_lt_iff d0).2 fun k => (dist_pi_lt_iff d0).2 fun j => by
    by_cases l : k < j
    · simpa [u, l]
    simpa only [u, l, ↓reduceIte, dist_eq] using ((near j).high k (not_lt.1 l)).trans_lt e2
  rw [Matrix.det_of_isUpperTriangular (M := .of u) fun k j (l : j < k) => by simp [u, l.not_gt, l.ne']] at close
  obtain ⟨half, log⟩ := @one (Matrix.of fun k j => real (t j) k).det (by simpa [u] using close)
  obtain ⟨g, e⟩ : ∃ g : GL (Fin n) ℝ, g.1 = .of fun k j => real (t j) k := ⟨.mkOfDetNeZero _ (one_half_pos.trans_le half).ne', rfl⟩
  have entry (k j) : g.1 k j = real (t j) k := congrFun₂ e k j
  rw [← e] at half log
  have inv (k j) : |g⁻¹.1 k j| ≤ C := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul (inv_le_of_inv_le₀ two_pos (by simpa using half)) (e ▸ (pi_norm_le_iff_of_nonneg a0.le).1 ((pi_norm_le_iff_of_nonneg a0.le).1 (adj _ ⟨_, ball le, rfl⟩) k) j)
      (abs_nonneg _) zero_le_two).trans hC
  have high (k j) (l : j ≤ k) : |g.1 k j - if k = j then 1 else 0| ≤ ε := entry k j ▸ (near j).high k l
  simp only [← entry] at le
  refine ⟨g, ⟨fun k j => ⟨(le k j).trans two, inv k j⟩, le, log, ?_, fun v => ?_, fun j l => le_trans ?_ e5.le⟩, entry⟩
  · rintro _ ⟨m, rfl⟩ (cube : ∀ k, |spanMap g.1 m k| ≤ _)
    suffices m = 0 by simp [this]
    have size (j) : |(m j : ℝ)| ≤ n * (C * 1) := by
      simpa only [Matrix.mulVec_mulVec, g.inv_mul, Matrix.one_mulVec, FormsAsCovers.Tube.ι_apply] using abs_mulVec_le (v := g.1 *ᵥ ι m) (inv j) fun k => (cube k).trans (by norm_num : _ ≤ (1 : ℝ))
    ext k
    induction k using WellFoundedGT.induction with | _ k ih
    have a := abs_mulVec_le (A := .of fun k j => if j ≤ k then g.1 k j - if k = j then 1 else 0 else 0) (k := k) (a := ε) (fun j => by
      rw [Matrix.of_apply]; split; exacts [high k j ‹_›, by simpa using pos.le]) size
    rw [Matrix.mulVec, dotProduct, sum_congr rfl (g := fun j => (g.1 k j - if k = j then 1 else 0) * m j) fun j _ => by
      by_cases l : j ≤ k; exacts [by simp [l], by simp [ih j (not_le.1 l)]]] at a
    simp only [sub_mul, sum_sub_distrib, ← spanMap_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte] at a
    have := cube k
    exact Int.abs_lt_one_iff.1 (mod_cast (by grind : |(m k : ℝ)| < 1))
  · let m (j) := ⌊(g⁻¹.1 *ᵥ v) j⌋
    obtain ⟨w, mem, b⟩ := exists_reduce (H := (spanMap g.1).range.comap real.toAddMonoidHom) pos.le le_rfl (fun l _ => ⟨t l, ⟨Pi.single l 1, by
      ext k; simp [spanMap_apply, Pi.single_apply, entry]⟩, near l⟩) (v := g.1 *ᵥ (g⁻¹.1 *ᵥ v - ι m)) fun k _ =>
        abs_mulVec_le (le k) fun j => Int.abs_fract.trans_le (Int.fract_lt_one ((g⁻¹.1 *ᵥ v) j)).le
    refine ⟨spanMap g.1 m + real w, (spanMap g.1).range.add_mem ⟨m, rfl⟩ mem, fun k => ?_⟩
    have b := b k (by positivity)
    simp only [k.2, ↓reduceIte, Matrix.mulVec_sub, Matrix.mulVec_mulVec, g.mul_inv, Matrix.one_mulVec, Pi.sub_apply, sub_sub] at b
    exact b.trans (by linarith)
  gcongr
  refine norm_le_of_abs fun k => ?_
  have := abs_mulVec_le (A := g⁻¹.1ᵀ) (v := g.1 j - Pi.single j 1) (b := ε) (inv · k) fun k => by simpa [Pi.single_apply, eq_comm] using high j k (by omega)
  rw [Matrix.mulVec_transpose, Matrix.sub_vecMul, ← Matrix.mul_apply_eq_vecMul, g.mul_inv, Pi.sub_apply, abs_sub_comm] at this
  simpa [Matrix.one_apply, eq_comm] using this

variable (c) in
def Std (C σ : ℝ) : Prop := ∃ g, IsStandard C g ∧ σ = -log |g.1.det| ∧ ∃ s ∈ timesAt c σ, (points c s : Set (Euc (Fin n))) = spanOf g.1

namespace Narrow
variable (h : Narrow n C ε) (k : ∀ j, ∃ u ∈ c.group 1 s, IsNear ε j u)
include h k

theorem exists_sub : ∃ g : GL (Fin n) ℝ, IsStandard C g ∧ spanOf g.1 ⊆ points c s := by
  choose t m near using k
  obtain ⟨g, a, e⟩ := h t near
  refine ⟨g, a, Set.range_subset_iff.2 fun v => ?_⟩
  rw [show WithLp.toLp 2 (g.1 *ᵥ ι v) = ∑ j, v j • real (t j) by ext; simp [Matrix.mulVec, dotProduct, e, mul_comm]]
  exact sum_mem fun j _ => (points c s).zsmul_mem ⟨_, m j, rfl, (near j).int⟩ _

theorem of_mem (m : s ∈ timesAt c σ) (l : σ ≤ 2 / 3) : Std c C σ :=
  let ⟨g, a, sub⟩ := h.exists_sub k
  have e := Tube.basis_of_det m sub g.det_ne_zero (by linarith [le_of_abs_le a.det])
  ⟨g, a, e.2, s, m, e.1⟩

theorem of_cut (z : c.z = 0) (cut : Window.IsCut c x) (l : s < x) : ∃ σ, Std c C σ ∧ Set.Ico s x ⊆ timesAt c σ := by
  obtain ⟨g, a, sub⟩ := h.exists_sub k
  have eq {t} (m : t ∈ Set.Ico s x) : (points c t : Set (Euc (Fin n))) = spanOf g.1 := .symm <| (sub.trans (points_mono c m.1)).antisymm fun v k =>
    let ⟨w, x, y⟩ := a.dense v; sub_eq_zero.1 (cut.clean m.2 (sub_mem k (points_mono c m.1 (sub x))) y) ▸ x
  have mem : Set.Ico s x ⊆ timesAt c (-log |g.1.det|) := fun t m =>
    ⟨z, cut.atomic m.2, g.1, by rw [neg_neg, exp_log (abs_pos.2 g.det_ne_zero)], eq m⟩
  exact ⟨_, ⟨g, a, rfl, s, mem ⟨le_rfl, l⟩, eq ⟨le_rfl, l⟩⟩, mem⟩

end Narrow

namespace Std

theorem abs_le : Std c C σ → |σ| ≤ 1 / 100 | ⟨_, a, e, _⟩ => by rw [e, abs_neg]; exact a.det

theorem dwell_pos : Std c C σ → 0 < densityTime c σ | ⟨_, _, _, _, m, _⟩ => by rw [timesAt_eq] at m; linarith [m.1, m.2]

theorem finish_le (h : Std c C σ) (k : s ∈ c.times 1 → ∃ v ∈ points c s, v ≠ 0 ∧ ∀ k, |v k| ≤ 2 / 3) : finish c σ ≤ s := by
  obtain ⟨g, a, -, t, m, e⟩ := h
  by_contra! l
  have m' : max s t ∈ timesAt c σ := by rw [timesAt_eq] at m ⊢; exact ⟨le_max_of_le_right m.1, max_lt l m.2⟩
  obtain ⟨v, x, z, y⟩ := k (c.isLowerSet_times 1 (le_max_left s t) m'.2.1)
  exact z (a.sparse v (e ▸ FormsAsCovers.Graph.GraphBandOrders.points_eq m' m ▸ points_mono c (le_max_left ..) x) y)

theorem finish_eq (h : Std c C σ) (cut : Window.IsCut c x) : finish c σ = x := (h.finish_le cut.dirty).eq_of_not_lt fun l => by
  obtain ⟨g, a, rfl, t, m, e⟩ := h
  have sub := e.ge.trans (points_mono c (timesAt_eq c _ ▸ m).2.le)
  refine lt_irrefl (finish c (-log |g.1.det|)) ((timesAt_eq c _).le ⟨m.1, cut.atomic l, g.1, by rw [neg_neg, exp_log (abs_pos.2 g.det_ne_zero)], ?_⟩).2
  exact .symm <| sub.antisymm fun v k => let ⟨w, x, y⟩ := a.dense v; sub_eq_zero.1 (cut.clean l (sub_mem k (sub x)) y) ▸ x

end Std
end GaussianTensorProducts.Cycle
