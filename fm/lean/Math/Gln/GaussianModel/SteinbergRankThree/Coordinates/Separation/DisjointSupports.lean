import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Mass
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Equidistribution

namespace SteinbergRankThree.Coordinates.Separate
open Filter Topology MeasureTheory Set

variable [Datum] {A B : Addr → ℝ} {η : ℝ} {U V C : Set Addr}

def Misses (A B : Addr → ℝ) : Prop := ∀ u, 0 < A u → ¬0 < B u

theorem Misses.mass_sup (h : Misses A B) (a : IsThickness A) (b : IsThickness B) : mass (A ⊔ B) = mass A + mass B := by
  rw [← mass_sup_add_inf a b, mass_of_nonpos (A := A ⊓ B), add_zero]
  exact fun u => not_lt.1 fun p => h u (lt_min_iff.1 p).1 (lt_min_iff.1 p).2

structure Under (η : ℝ) (U : Set Addr) (A : Addr → ℝ) : Prop where
  thick : IsThickness A
  le (u) : 0 < A u → u ∈ U ∧ A u ≤ η

theorem Under.zero : Under η U 0 := ⟨.zero, by simp⟩

theorem Under.mono (a : Under η U A) (l : U ⊆ V) : Under η V A := ⟨a.1, fun u p => (a.2 u p).imp_left (l ·)⟩

theorem Under.sup (a : Under η U A) (b : Under η U B) : Under η U (A ⊔ B) :=
  ⟨a.1.sup b.1, fun u => max_rec' (fun t => 0 < t → u ∈ U ∧ t ≤ η) (a.2 u) (b.2 u)⟩

theorem exists_under (p : 0 < η) (c : IsCompact C) (o : IsOpen U) (l : C ⊆ U) : ∃ A, Under η U A ∧ ∀ u ∈ C, η ≤ A u := by
  obtain ⟨f, a, b, k, d⟩ := exists_continuous_one_zero_of_isCompact c o.isClosed_compl l.disjoint_compl_right
  exact ⟨_, ⟨(IsThickness.of_support f.continuous k).const_mul p.le, fun u h =>
    ⟨by_contra fun n => by simp [b n] at h, mul_le_of_le_one_right p.le (d u).2⟩⟩, fun u m => by simp [a m]⟩

theorem le_mass (a : IsThickness A) (p : 0 ≤ η) (c : IsCompact C) (l : ∀ u ∈ C, η ≤ A u) : density * (η ^ 3 / 6) * volume.real C ≤ mass A := by
  have := a.continuous
  have i : Integrable fun u => max (A u) 0 ^ 3 / 6 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (a.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 3 / 6) (by simp))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (setIntegral_le_integral (s := C) i (.of_forall fun _ => by positivity))) density_pos.le
  exact setIntegral_ge_of_const_le_real c.measurableSet c.measure_ne_top (fun u m => by gcongr; exact le_sup_of_le_left (l u m)) i.integrableOn

theorem exists_of_narrow {Q : (Addr → ℝ) → Prop} (p : 0 < η) (v : V ∈ 𝓝 0) (c : IsCompact C) (o : IsOpen U) (l : C ⊆ U)
    (narrow : ∀ A, Under η U A → (∀ u v, 0 < A u → 0 < A v → u - v ∈ V) → Q A)
    (sup : ∀ A B, Under η U A → Under η U B → Misses A B → Q A → Q B → Q (A ⊔ B)) {t} (h : t < volume.real C) :
    ∃ A, Under η U A ∧ Q A ∧ density * (η ^ 3 / 6) * t ≤ mass A := by
  have d := density_pos
  have one {W : Set Addr} (w : IsOpen W) (s : ∀ u ∈ W, ∀ v ∈ W, u - v ∈ V) : ∀ C ⊆ W, IsCompact C → ∀ O ⊆ U, IsOpen O → C ⊆ O →
      ∀ t < volume.real C, ∃ A, Under η O A ∧ Q A ∧ density * (η ^ 3 / 6) * t ≤ mass A := fun C m c O i o l t h => by
    obtain ⟨A, a, b⟩ := exists_under p c (o.inter w) (subset_inter l m)
    exact ⟨A, a.mono inter_subset_left, narrow A (a.mono fun _ h => i h.1) fun u v x y => s u (a.2 u x).1.2 v (a.2 v y).1.2,
      le_trans (by gcongr) (le_mass a.1 p.le c b)⟩
  refine (c.induction_on (p := fun S => ∃ W, IsOpen W ∧ S ⊆ W ∧ ∀ C ⊆ W, IsCompact C → ∀ O ⊆ U, IsOpen O → C ⊆ O →
    ∀ t < volume.real C, ∃ A, Under η O A ∧ Q A ∧ density * (η ^ 3 / 6) * t ≤ mass A) ⟨∅, isOpen_empty, .rfl, one isOpen_empty (by simp)⟩
    (fun _ _ l ⟨W, a, b, c⟩ => ⟨W, a, l.trans b, c⟩) ?_ fun x _ => ?_).elim fun W k => k.2.2 C k.2.1 c U .rfl o l t h
  · rintro S S' ⟨W, w, s, a⟩ ⟨W', w', s', b⟩
    refine ⟨_, w.union w', union_subset_union s s', fun C m c O i o l t h => ?_⟩
    obtain ⟨ε, e, rfl⟩ : ∃ ε > 0, volume.real C - 3 * ε = t := ⟨(volume.real C - t) / 3, by linarith, by ring⟩
    have f : volume (C ∩ W) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left c.measure_ne_top
    obtain ⟨L, n, k, g⟩ := (c.measurableSet.inter w.measurableSet).exists_isCompact_lt_add f (ENNReal.ofReal_pos.2 e).ne'
    have g : volume.real (C ∩ W) ≤ volume.real L + ε := by
      simpa [Measure.real, e.le] using ENNReal.toReal_le_add g.le k.measure_ne_top ENNReal.ofReal_ne_top
    obtain ⟨X, Y, x, y, q, r, j⟩ := SeparatedNhds.of_isCompact_isCompact k (c.diff w) (disjoint_left.2 fun _ h k => k.2 (n h).2)
    obtain ⟨A, a, a', a''⟩ := a L (fun _ h => (n h).2) k _ (fun _ h => i h.1) (o.inter x) (fun _ h => ⟨l (n h).1, q h⟩) _ (sub_lt_self _ e)
    obtain ⟨B, b, b', b''⟩ := b _ (sdiff_subset_iff.2 m) (c.diff w) _ (fun _ h => i h.1) (o.inter y) (fun _ h => ⟨l h.1, r h⟩) _ (sub_lt_self _ e)
    have z : Misses A B := fun u p q => disjoint_left.1 j (a.2 u p).1.2 (b.2 u q).1.2
    refine ⟨_, (a.mono inter_subset_left).sup (b.mono inter_subset_left), sup A B (a.mono fun _ h => i h.1) (b.mono fun _ h => i h.1) z a' b', ?_⟩
    grw [z.mass_sup a.1 b.1, ← a'', ← b'', ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [measureReal_inter_add_sdiff (μ := volume) w.measurableSet c.measure_ne_top]) (by positivity)
  · obtain ⟨W, w, k⟩ := exists_nhds_half_neg v
    have o := (isOpen_interior (s := W)).preimage (continuous_sub_right x)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (o.mem_nhds (by simpa [mem_interior_iff_mem_nhds])), _, o, .rfl,
      one o fun u a v b => by simpa using k _ (interior_subset a) _ (interior_subset b)⟩

end SteinbergRankThree.Coordinates.Separate
