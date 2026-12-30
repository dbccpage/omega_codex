import Gln.GaussianModel.RankTwo.Lift.FixedFrame.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.Links.Basic

noncomputable section
namespace RankTwoForms
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Set Heights Lift.Fixed

namespace Lift.Fixed
variable {L : Lin} [Tensor L]

omit [Tensor L] in
theorem excess_inf_of_le [Ranked L] {N M : L.Sub Unit} (l : N ≤ M) (A) : exc N (A ⊓ M) = exc N A := by
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm A, ← inf_assoc, inf_eq_left.2 l, excess_eq_rank_sub_rank_inf₂]

theorem excess_times (N A M : L.Sub Unit) (n : Indep N M := by sites) (a : Indep A M := by sites) : exc (N ⊓ M) A = exc N A * rk M := by
  have := excess_inf_pow₃ n a
  rwa [Lin.Sub.pow_unit, excess_inf_of_le inf_le_right] at this

theorem rk_times (N M : L.Sub Unit) (n : Indep N M := by sites) : rk (N ⊓ M) = rk N * rk M := n.rk_inf

end Lift.Fixed

namespace Heights.Space
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} {θ θ₀ ξ μ Λ : ℝ} {R : K.Sub Unit} {N M Q : Space K P} {X : K.Mod Unit}

theorem len_zero_eq (x : X ≤ N.lat) (l : R ≤ N.source) (p : 0 ≤ θ) : len X (N.zero θ R) = len X (sub R ⊔ ball θ) := by
  have e : (sub R ⊔ ball θ) ⊓ N.lat = N.zero θ R := by
    rw [zero, twist_lat, Space.lat, ValuedField.lat, ← inf_assoc, sup_inf_assoc_of_le _ (sub.mono l), sup_comm,
      sup_inf_assoc_of_le _ (inf_le_of_left_le (ball_le_ball p)), inf_right_comm _ _ (sub R), inf_eq_right.2 (sub.mono l), sup_comm, inf_comm (ball θ)]
  rw [← e, len_inf_of_le x]

theorem Valid.share_times (n : N.Valid) (m : M.Valid) (v : Weight P) (R) (d : Disjoint N.sites M.sites := by sites) (o : On M.sitesᶜ R := by sites) :
    v.share (N * M).kernel (R ⊓ M.source) = v.share N.kernel R * M.rank := by
  have := v.share_inf_sup_pow (S := M.sitesᶜ) (N := R) (A := N.kernel) (M := M.source) (B := M.kernel) o (by sites) (by sites) (by sites)
  simpa [m.rank_eq, Weight.share, Weight.mul_const] using this

theorem Valid.part_le_len (n : N.Valid) (v : Weight P) [v.IsMean] (R) (t : 0 ≤ θ) (x : X ≤ N.lat) (l : R ≤ N.source) :
    N.part v θ X ≤ θ * (v.share N.kernel R / N.rank) + len X (sub R ⊔ ball θ) / N.rank := by
  have := n.rank_pos
  grw [← n.share_rel_le v R fun _ => le_refl θ, ← len_zero_eq x l t, part, share, share, ← add_div,
    v.lenShare_le_add_len (N.vanish fun _ => θ) X (N.zero θ R), Weight.IsMean.mass_eq, one_mul]

structure Tight (N : Space K P) (v : Weight P) (R : K.Sub Unit) (θ ξ μ : ℝ) : Prop extends N.IsRel v R ξ μ where
  balanced : N.toSample₂.BalancedAt v θ ξ μ
  pos : 0 < θ ∧ 0 ≤ ξ ∧ 0 ≤ μ

namespace Tight
variable (t : N.Tight v R θ₀ ξ μ)
include t

theorem deeper (l : θ₀ ≤ θ) : N.Tight v R θ ξ μ := ⟨t.1, t.balanced.mono l le_rfl t.pos.1 t.pos.2.2, t.pos.1.trans_le l, t.pos.2⟩

theorem times (q : Q.IsConst) (d : Disjoint N.sites Q.sites := by sites) : (N * Q).Tight v (R ⊓ Q.source) θ₀ ξ μ := by
  obtain ⟨r, b, p⟩ := t
  have := q.1.rank_pos
  refine ⟨⟨r.1.mul q.1 d, by sites, ?_, ?_⟩, ?_, p⟩
  · rw [mul_source, excess_inf_of_le inf_le_right, excess_times .., q.rk_source, mul_rank, ← mul_assoc]
    grw [r.exc_le]
  · grw [r.1.share_times q.1 v R, r.share_le, mul_rank, mul_assoc]
  · rw [toSample_mul r.1 q.1 d]
    exact b.mul (q.1.hasRank v) p.1 p.2.2

theorem part_zero (p : 0 ≤ θ) : N.part v θ (N.zero θ R) ≤ θ * ξ := t.share_zero fun _ => le_rfl

variable [v.IsMean] (l : θ₀ ≤ θ)
include l

theorem len_le (x : X ≤ N.lat) : len X (N.zero θ R) / N.rank ≤ μ * (N.part v θ X + 3 * (θ * ξ)) := by
  obtain ⟨r, b, p, _, _⟩ := t.deeper l
  have k := r.valid.len_le (m := fun _ => θ) b (fun _ => ⟨p.le, le_rfl⟩) (N.zero_le θ R) x
  simp only [Weight.const, Weight.IsMean.mass_eq] at k
  have := r.valid.rank_pos
  rw [div_le_iff₀ this]
  linarith [r.len_zero θ, mul_le_mul_of_nonneg_left (t.part_zero p.le) (by positivity : 0 ≤ μ * N.rank)]

theorem len_le_bulk (x : X ≤ N.lat) (m : μ ≤ Λ) : len X (N.zero θ R) / N.rank ≤ N.bulk v θ Λ X + 3 * (θ * ξ) * μ := by
  refine sub_le_iff_le_add.1 (t.valid.le_bulk fun J i w => ?_)
  have := t.valid.rank_pos
  have j := i.trans x
  grw [len_triangle X J (N.zero θ R), add_div]
  linarith [t.len_le l j, mul_le_mul_of_nonneg_right m (t.valid.share_nonneg v (fun _ => θ) J)]

end Tight
end Heights.Space

namespace Heights.Huge
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j}
  {N N' Q : Space ℋ.K ℋ.Q.P} {X : ℋ.K.Mod Unit} {R : ℋ.K.Sub Unit} {H θ θ₀ η c e κ : ℝ}

theorem Multiplier.at_depth (h : ℋ.Multiplier N N' R H η (c * H)) (p : 0 < H) (l : H ≤ θ) : ℋ.Multiplier N N' R θ η (c * θ) := by
  have q := p.trans_le l
  have f {N N' : Space ℋ.K ℋ.Q.P} (h : N.Fills N' R H (c * H)) : N.Fills N' R θ (c * θ) := by
    rw [Space.Fills, mul_right_comm, ← div_le_iff₀ ‹_›] at h ⊢
    exact (len_sup_twist_div_anti _ _ p l).trans h
  obtain ⟨A, a, s⟩ := h.link
  refine ⟨q.le, ⟨A, { a with carries := fun v m => ?_ }, s⟩, h.rel_on, f h.fills, f h.fills'⟩
  have := isMean_of_mem m
  have k {N N' : Space ℋ.K ℋ.Q.P} (n : N'.Valid) (i : ∀ z, N'.kernel z ≤ A z) (h : N.Carries N' v A H η) : N.Carries N' v A θ η := by
    rw [Space.carries_iff n i (by positivity), mul_right_comm, ← le_div_iff₀ ‹_›] at h ⊢
    exact h.trans (v.shareAt_mono l le_rfl le_sup_right A)
  exact ⟨k a.valid' (fun z => le_sup_right.trans (a.le z)) (a.carries v m).1, k a.valid (fun z => le_sup_left.trans (a.le z)) (a.carries v m).2⟩

variable (ℋ) in
def Akin (N N' : Space ℋ.K ℋ.Q.P) (θ e κ : ℝ) : Prop := ∃ R H η, θ ∈ Icc 0 H ∧ 2 * η * H ≤ e * θ ∧ ℋ.Multiplier N N' R H η (e * θ * κ)

theorem Multiplier.akin (h : ℋ.Multiplier N N' R H η (η * κ * H)) (p : θ₀ ∈ Ioc 0 H) (l : θ₀ ≤ θ) (k : 2 * η * H ≤ e * θ₀) (n : 0 ≤ η) (u : 0 ≤ κ) :
    ℋ.Akin N N' θ e κ := by
  obtain ⟨p, m⟩ := p
  have a : 2 * η ≤ e := by nlinarith
  have b : 2 * η * max H θ ≤ e * θ := by rcases max_choice H θ with h | h <;> rw [h] <;> nlinarith
  refine ⟨R, max H θ, η, ⟨by linarith, le_max_right ..⟩, b, (h.at_depth (p.trans_le m) (le_max_left ..)).mono le_rfl ?_⟩
  have : 0 ≤ η * max H θ := mul_nonneg n (le_max_of_le_left (by linarith))
  nlinarith

namespace Akin
variable (h : ℋ.Akin N N' θ e κ)
include h

protected theorem symm : ℋ.Akin N' N θ e κ := let ⟨R, H, η, a, b, m⟩ := h; ⟨R, H, η, a, b, m.symm⟩

theorem facts : N.Valid ∧ N'.Valid ∧ N'.sites = N.sites := let ⟨_, _, _, _, _, m⟩ := h; ⟨m.valid, m.valid', m.sites_eq.symm⟩

theorem transfer (q : Q.IsConst) (x : X ≤ (N * Q).lat) (d : Disjoint Q.sites N.sites := by sites) :
    ∃ Y ≤ (N' * Q).lat, (N' * Q).lat ≲ Y ∧ (∀ T, Lies T X → Lies (Q.sites ∪ N.sites ∪ T) Y) ∧
      (∀ s, ∀ Λ ≥ 0, (N * Q).bulk (ℋ.Q.w.restrict s) θ Λ X ≤ (N' * Q).bulk (ℋ.Q.w.restrict s) θ Λ Y + e * θ * (κ + Λ)) ∧
      ∀ s, ∀ V : Space ℋ.K ℋ.Q.P, V.Valid → Disjoint V.sites N.sites → Q.source ≤ V.source →
        (N' * V).part (ℋ.Q.w.restrict s) θ Y ≤ (N * V).part (ℋ.Q.w.restrict s) θ X + e * θ := by
  obtain ⟨R, H, η, t, l, h⟩ := h
  simp only [mul_comm N, mul_comm N'] at x ⊢
  have m := h.mul q.1 d
  rw [q.rk_source, div_self q.1.rank_pos.ne', one_mul] at m
  have o (s : Set ℋ.Q.P) (z) : s.indicator (fun _ => θ) z ∈ Icc 0 H := by by_cases k : z ∈ s <;> simp [k, t.1, t.2, h.nonneg]
  refine ⟨(Q * N).carry (Q * N') (Q.source ⊓ R) H X, Space.carry_le, ⟨H, Space.twist_le_carry h.nonneg⟩, fun T => m.lies_carry,
    fun s Λ p => ?_, fun s V v d i => ?_⟩
  · have k := m.symm.lenHull_le w_mem (o s) (Space.carry_le (N := Q * N) (R := Q.source ⊓ R) (H := H) (X := X)) x p
    have r := m.valid.rank_pos
    grw [Space.len_carry x, Space.null_comm, m.fills'.len_le h.nonneg x, ← m.rank_eq, l] at k
    rw [Space.bulk, Space.bulk, Space.lenHull_restrict s x, Space.lenHull_restrict s Space.carry_le, ← m.rank_eq, div_add' _ _ _ r.ne']
    gcongr ?_ / _
    linarith
  · have a (N : Space ℋ.K ℋ.Q.P) : (Q * N).lat ≤ (V * N).lat := by simpa only [mul_comm N] using N.lat_mono i
    rw [Space.part_restrict s (Space.carry_le.trans (a _)), Space.part_restrict s (x.trans (a _))]
    refine ((h.mul v d).share_le w_mem (o s) (x.trans (a _)) ?_).trans (by linarith)
    unfold Space.carry Space.null
    grw [a N, a N', i]

end Akin
end Heights.Huge
end RankTwoForms
