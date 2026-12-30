import Gln.Reciprocity.FontaineMazur.BaseCurve.Jets.RiemannRoch
import Gln.Reciprocity.FontaineMazur.BaseCurve.Defs02

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

theorem third_div_log_le {p : ℕ} (hp : p.Prime) : 1 / (3 * log p) ≤ 1 / 2 :=
  one_div_le_one_div_of_le two_pos (by linarith [two_thirds_lt_log hp])

theorem isLowStep_smul_block {s : ℝ} (h : 0 ≤ s) (le : s ≤ 1 / 2) (a b : ℝ) : IsLowStep (s • block a b) :=
  ⟨(IsStep.block a b).smul s, smul_block_nonneg h a b, fun u => by rw [smul_block_apply]; split_ifs <;> linarith⟩

namespace Span

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {S : Stairs G.toBundle P} (T : Span S)
  {X X' N : ℕ → G.Sub} {D D' : ℝ → ℝ} {s a b δ : ℝ} {p : ℕ}

structure IsJets (X : ℕ → G.Sub) (D : ℝ → ℝ) : Prop where
  le : X ≤ T.span
  has : T.Has X D
  dim_le : T.dim X ≤ deg D

theorem isJets_zero : T.IsJets ⊥ 0 := ⟨bot_le, has_zero _, by simp [deg_zero]⟩

theorem isJets_add (h : T.IsJets X D) (h' : T.IsJets X' (s • block a b)) (hD : IsStep D) (zero : ∀ u, a < u → D u = 0) :
    T.IsJets (X ⊔ X') (D + s • block a b) := by
  refine ⟨sup_le h.le h'.le, h.has.add h'.has fun u => ?_, ?_⟩
  · rw [smul_block_apply]; split_ifs with hu; exacts [.inl (zero u hu.1), .inr rfl]
  · rw [deg_add hD.regular ((IsStep.block a b).smul s).regular]
    exact (T.dim_sup_le h.le h'.le).trans (add_le_add h.dim_le h'.dim_le)

theorem exists_isJets_block (pos : 0 ≤ s) (le : s ≤ 1 / 2) (a b : ℝ) : ∃ X, T.IsJets X (s • block a b) := by
  obtain ⟨p, hp, _, one⟩ := fits_small le_rfl le_rfl
  have lp := two_thirds_lt_log hp
  have short : ∀ a b, b ≤ a + 1 / 2 → ∃ X, T.IsJets X (s • block a b) := fun a b h => by
    rcases le_or_gt b a with ab | ab
    · exact ⟨⊥, by simpa [block_eq_zero ab] using T.isJets_zero⟩
    refine ⟨_, inf_le_left, (T.has_basic T.isShare_one hp (by linarith)
      (sub_add_cancel _ s).le).of_le (T.le_span_inf _), ?_⟩
    rw [T.dim_span_inf, deg_smul, deg_block ab.le]
    exact ((T.dim_le_cap (prime_smul_pos P hp one_pos) _).trans (T.cap_two_parts hp ab
      (by linarith) one_pos T.isShare_one (by linarith) (by linarith)).2).trans_eq (by ring)
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * (b - a))
  induction k generalizing b with
  | zero => exact short a b (by push_cast at hk; linarith)
  | succ k ih =>
    rcases le_total b (a + 1 / 2) with h | h
    · exact short a b h
    obtain ⟨X, hX⟩ := ih (b - 1 / 2) (by push_cast at hk; linarith)
    obtain ⟨X', hX'⟩ := short (b - 1 / 2) b (by linarith)
    use X ⊔ X'
    convert T.isJets_add hX hX' ((IsStep.block ..).smul s) fun u hu => by
      rw [smul_block_apply, if_neg fun h => hu.not_ge h.2] using 1
    ext u
    simp only [Pi.add_apply, smul_block_apply]
    grind

theorem exists_isJets (h : IsLowStep D) : ∃ X, T.IsJets X D := by
  refine h.isStep.induction_cells (P := fun D => ∃ X, T.IsJets X D) ⟨_, T.isJets_zero⟩ ?_
  rintro E a b hE _ zero ⟨X, hX⟩
  obtain ⟨X', hX'⟩ := T.exists_isJets_block (h.nonneg b) (h.le b) a b
  exact ⟨_, T.isJets_add hX hX' hE zero⟩

open Classical in
def J (D : ℝ → ℝ) : ℕ → G.Sub := if h : IsLowStep D then (T.exists_isJets h).choose else ⊥

theorem isJets_J (h : IsLowStep D) : T.IsJets (T.J D) D := by
  rw [J, dif_pos h]; exact (T.exists_isJets h).choose_spec

theorem J_le_span (D : ℝ → ℝ) : T.J D ≤ T.span := by
  by_cases h : IsLowStep D
  · exact (T.isJets_J h).le
  · rw [J, dif_neg h]; exact bot_le

theorem dim_J (h : IsLowStep D) : T.dim (T.J D) = min 1 (deg D) :=
  le_antisymm (le_min (T.dim_le_one _) (T.isJets_J h).dim_le)
    ((T.isJets_J h).has.le_dim h.isStep.regular.integrable h.nonneg)

theorem J_le (h : IsLowStep D) (hN : T.Has N D) : T.AsymptoticallyLEInSpan (T.J D) N :=
  T.le_iff.2 ((T.dim_J h).trans_le (((T.isJets_J h).has.inf hN).le_dim h.isStep.regular.integrable h.nonneg))

theorem tendsto_J_sup (h : IsLowStep D) (h' : IsLowStep D') :
    Tendsto (fun n => dist (T.J (D ⊔ D') n) (T.J D n ⊔ T.J D' n) / val (T.span n)) (hyperfilter ℕ) (𝓝 0) := by
  have low : IsLowStep (D ⊔ D') :=
    ⟨h.isStep.sup h'.isStep, le_sup_of_le_left h.nonneg, fun u => max_le (h.le u) (h'.le u)⟩
  have h1 := T.J_le low ((T.isJets_J h).has.sup (T.isJets_J h').has)
  have h2 := (T.J_le h ((T.isJets_J low).has.anti le_sup_left)).sup (T.J_le h' ((T.isJets_J low).has.anti le_sup_right))
  simp only [inf_eq_right.2 (T.J_le_span _)] at h2
  simpa [dist_eq_relVal_add_relVal, add_div] using
    (h1.tendsto (T.J_le_span _)).add (h2.tendsto (sup_le (T.J_le_span _) (T.J_le_span _)))

theorem tendsto_J_contact (hp : p.Prime) (ab : a < b) (bc : b < a + log p) (pos : 0 < s) (le : s ≤ 1 / (3 * log p))
    (hδ : 0 < δ) : Tendsto (fun n => contact (T.κ n • δ • P p) (T.J (s • block a b) n)
      (T.J (s • block b (a + log p)) n) / (T.κ n * val (T.span n))) (hyperfilter ℕ) (𝓝 0) := by
  have low := isLowStep_smul_block pos.le (le.trans (third_div_log_le hp))
  have room : s + s ≤ 1 / log p := by rw [mul_comm, ← div_div] at le; linarith
  exact T.tendsto_contact (prime_smul_pos P hp hδ) (T.J_le_span _) (T.J_le_span _)
    (T.J_le (low ..) (T.has_basic T.isShare_one hp bc.le room))
    (T.J_le (low ..) (T.has_basic T.isShare_one hp (by linarith) room))
    (T.contact_basic hp ab bc hδ _ s s) (T.cap_two_parts hp ab bc hδ T.isShare_one pos (by linarith)).1

end Span

end FontaineMazurTheory.FirstCurve
