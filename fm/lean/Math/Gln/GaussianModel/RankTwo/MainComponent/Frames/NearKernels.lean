import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices

noncomputable section
namespace RankTwoForms.Component.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Points

variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {X Y Z V : Samp K P} {δ y θ Λ : ℝ}

theorem dist_factor {S : Set Site} {N A B D E : K.Sub Unit} (a : On S A) (b : On S B) (d : On Sᶜ D) (e : On Sᶜ E) :
    dist (N ⊓ D ⊓ (A ⊔ E)) (N ⊓ D ⊓ (B ⊔ E)) ≤ dist A B * exc D E := by
  have k {A B : K.Sub Unit} (a : On S A) (b : On S B) : exc (D ⊓ (A ⊔ E)) (D ⊓ (B ⊔ E)) ≤ exc A B * exc D E := by
    have i := inf_inf_sup (Class.top _) a d e
    simp only [top_inf_eq] at i
    have h := excess_sup_le₂ (A ⊓ D) (D ⊓ E) (B ⊔ E)
    rw [excess_inf_sup_of_on_compl₂ a b d e, excess_eq_zero₂.2 (inf_le_right.trans le_sup_right), add_zero] at h
    refine le_trans ?_ h
    grw [excess_inf_le₂, excess_eq_zero₂.2 inf_le_left, zero_add, ← i, inf_comm D, sup_comm A, sup_inf_assoc_of_le _ inf_le_left, sup_comm]
  grw [inf_assoc, inf_assoc, dist_inf_inf, dist_self, zero_add]
  exact (add_le_add (k a b) (k b a)).trans_eq (add_mul ..).symm

def Near (w : Weight P) (X Y : Samp K P) (δ : ℝ) : Prop :=
  ∃ (N A B : _) (_ : HasLim A) (_ : HasLim B), sampledSystem₂ N A = X ∧ sampledSystem₂ N B = Y ∧ (w fun z => dist (A z) (B z)) ≤ δ

namespace Near

protected theorem symm : Near w X Y δ → Near w Y X δ | ⟨N, A, B, a, b, x, y, h⟩ => ⟨N, B, A, b, a, y, x, by simpa only [dist_comm] using h⟩

protected theorem trans (h : Near w X Y 0) (k : Near w Y Z 0) : Near w X Z 0 := by
  obtain ⟨N, A, B, _, _, rfl, rfl, h⟩ := h
  obtain ⟨N', B', C, _, _, e, rfl, k⟩ := k
  obtain ⟨g, rfl, e⟩ := sample_eq_iff.1 e
  refine ⟨_, _, _, inferInstance, inferInstance, sampled_inf_kernel .., (sampled_perm g ..).trans (sampled_inf_kernel ..), ?_⟩
  refine (w.mono fun z => ?_).trans ((w.map_add ..).trans_le (add_nonpos h k))
  grw [dist_triangle _ (perm g (N' ⊓ B' z)), (perm g).dist_eq, e, dist_inf_inf, dist_inf_inf]; simp

protected theorem mul (h : Near w X Y δ) (r : ∀ z, V.rank z = y) (p : 0 ≤ y := by positivity) : Near w (X * V) (Y * V) (δ * y) := by
  obtain ⟨N, A, B, _, _, rfl, rfl, h⟩ := h
  obtain ⟨⟨S, c, n, a⟩, S', c', n', b⟩ := And.intro (exists_common_sites N A) (exists_common_sites N B)
  obtain ⟨D, E, T, t, j, d, e, -, rfl⟩ := V.exists_off (c.union c')
  have := HasLim.of_on t e
  simp only [Samp.rank_sampledSystem] at r
  rw [sampled_mul_of_disjoint j (On.inl n) (fun z => On.inl (a z)) d e, sampled_mul_of_disjoint j (On.inl n) (fun z => On.inr (b z)) d e]
  refine ⟨_, _, _, inferInstance, inferInstance, sampled_inf_kernel .., sampled_inf_kernel .., ?_⟩
  grw [w.mono fun z => dist_factor (On.inl (a z)) (On.inr (b z)) (On.compl d j) (On.compl (e z) j), ← h]
  simp [r]

variable [ValuedField K]

theorem hull_le (h : Near w X Y δ) (l : 0 ≤ Λ := by positivity) : X.hull w Λ ≤ Y.hull w Λ + Λ * δ := by
  obtain ⟨N, A, B, _, _, rfl, rfl, h⟩ := h
  have := le_of_abs_le (w.abs_hull_sub_le N N A B l)
  grw [dist_self, h] at this
  simp only [Samp.hull_sampled _ _ _ l]; linarith

theorem hullAt_le (h : Near w X Y δ) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) : X.hullAt w θ Λ ≤ Y.hullAt w θ Λ + Λ * δ := by
  obtain ⟨N, A, B, _, _, rfl, rfl, h⟩ := h
  rw [← sampled_inf_kernel N A, ← sampled_inf_kernel N B, Samp.hullAt_sampled, Samp.hullAt_sampled, w.hullAt_eq_hull θ Λ fun _ => inf_le_left,
    w.hullAt_eq_hull θ Λ fun _ => inf_le_left]
  refine (w.hull_le_add_kernel _ _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.trans' (w.mono fun z => ?_)) l))
  grw [← excMod_eq_excess, reducedExcess_le_excess, excess_le_dist₂, dist_inf_inf]; simp [dist_comm]

theorem exists_iso (h : Near w X Y δ) (i : X.Iso Z) : ∃ Z', Y.Iso Z' ∧ Near w Z Z' δ := by
  obtain ⟨N, A, B, _, _, rfl, rfl, h⟩ := h
  obtain ⟨N', R, r, rfl⟩ := Samp.iso_iff.1 i
  exact ⟨_, Samp.iso_sampled_relImage r B, _, _, _, inferInstance, inferInstance, rfl, rfl, h.trans' (w.mono fun z => by grw [dist_relImage]; simp)⟩

end Near

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w : Weight Q.P}
  (h : Q.IsGeneric w)
include h

theorem near_of_evaluates {X Y Y'} (e : Q.Evaluates w X Y) (e' : Q.Evaluates w X Y') : Near w Y Y' 0 := by
  obtain ⟨N, A, B, i, b, rfl, rfl⟩ := e
  obtain ⟨B', i', b', rfl⟩ := Sample.evaluates_iff.1 e'
  exact ⟨_, _, _, i, i', rfl, rfl, ((h.values_iff b').1 b).le⟩

theorem exists_dense {D : Set Member} (d : Dense D) (s : Multiset Member) (p : 0 < δ) : ∃ t : Multiset Member, (∀ u ∈ t, u ∈ D) ∧ t.card = s.card ∧
    ∀ (X : Samp K Q.P), ∀ x ≥ 0, ∀ Λ ≥ 0, (∀ z, X.rank z = x) → (X * Q.plain s).hull w Λ ≤ (X * Q.plain t).hull w Λ + Λ * x * δ := by
  induction s using Multiset.induction generalizing δ with
  | empty => exact ⟨0, by simp, rfl, fun _ x _ Λ _ _ => le_add_of_nonneg_right (by positivity)⟩
  | cons m s k =>
    obtain ⟨t, i, c, k⟩ := k p
    obtain ⟨u, j, (l : dist (S.member u) (S.member m) < _)⟩ := d.inter_nhds_nonempty (S.continuous_member.continuousAt (Metric.ball_mem_nhds _ (half_pos p)))
    have n : Near w (Q.member m) (Q.member u) (δ / 2) := ⟨_, _, _, inferInstance, inferInstance, rfl, rfl, by
      rw [h.mean_dist (Q.values_member w m) (Q.values_member w u), ← fnEmb_apply, ← fnEmb_apply]; simpa [dist_comm] using l.le⟩
    refine ⟨u ::ₘ t, by simpa [j], by simpa, fun X x x0 Λ l0 r => ?_⟩
    have a := k (X * Q.member m) (x * (1 / 2)) (by positivity) Λ l0 (by simp [r])
    have b := (n.mul (V := X * Q.plain t) (y := x * (1 / 2) ^ t.card) (by simp [r])).hull_le l0
    grw [pow_le_one₀ (by norm_num) (by norm_num)] at b
    rw [mul_left_comm, mul_left_comm (Q.member u)] at b
    simp only [Sample.plain_cons, mul_assoc] at a ⊢; linarith

end RankTwoForms.Component.Frames
