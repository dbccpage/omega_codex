import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.Defs
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.BezoutBound
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Decomposition.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Main
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology Points Component Descent

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {I : Type} {𝒰 : Ultrafilter I} {A b ε ξ L : ℝ}

namespace Seed
variable (x : Seed 𝓢)

@[simp] theorem scale_fst : (members x.ω x.p).1.scale 0 = x.p.1 := by simp [x.fst_pos]
@[simp] theorem scale_snd : (members x.ω x.p).2.scale 1 = x.p.1 := by simp [x.fst_pos]

theorem piece_frame (A b) : ∃ s σ, 𝓢.Piece s σ (x.frame A b) := have ⟨_, _, h⟩ := x.piece; ⟨_, _, h.mul (.plain _ _)⟩

theorem rank_frame (A b z) : (x.frame A b).rank z = 𝓢.w (x.frame A b).rank := have ⟨_, _, h⟩ := x.piece_frame A b; h.rank_eq z

theorem rank_pos (A b) : 0 < 𝓢.w (x.frame A b).rank := have ⟨_, _, h⟩ := x.piece_frame A b; h.rank_pos

end Seed

theorem seeds_mem_parameterFilter_class : IsAsymptoticFrameFilter 𝓢 (seeds 𝓢) where
  tendsto _ m := eventually_sSup.2 fun _ h => h.tendsto m
  small _ e := eventually_sSup.2 fun _ h => h.small _ e
  slight _ e := eventually_sSup.2 fun _ h => h.slight _ e
  flat _ a _ b _ e := eventually_sSup.2 fun _ h => h.flat _ a _ b _ e
  absorbs s _ a _ b _ l _ e := eventually_sSup.2 fun _ h => h.absorbs s _ a _ b _ l _ e

theorem tendsto_degree (p : 0 ≤ b) : Tendsto (fun x : Seed 𝓢 => ⌊b / x.p.1⌋₊ * x.p.1) (seeds 𝓢) (𝓝 b) :=
  (tendsto_floor_mul p).comp (tendsto_fst_nhdsGT_zero.comp seeds_mem_parameterFilter_class.tendsto)

theorem eventually_inPiece (a0 : 0 ≤ A) (b0 : 0 ≤ b) (x0 : 0 < ξ) (e : 0 < ε) : ∀ᶠ x in seeds 𝓢, InPiece Q 𝓢.w ξ (b + ε) (x.frame A b) := by
  filter_upwards [seeds_mem_parameterFilter_class.small (min ξ (ε / 3)) (by positivity), seeds_mem_parameterFilter_class.tendsto (eventually_abs_degree_turned_sub_le (max A b) (ε := ε / 3) (by positivity)),
    (tendsto_snd_eventualFilter_atTop.comp seeds_mem_parameterFilter_class.tendsto).eventually_ge_atTop 1] with x ⟨σ, _, s, σ', O, j, k, o, l, d, a, c, i⟩ h (r : 1 ≤ x.p.2)
  refine ⟨s, pair (members x.ω x.p) j k + turned x.ω x.p A b, O, σ', o.pos, o.isPiece.mono le_sup_left, .of_forall o.rank, ?_, ?_, ?_⟩
  · grw [d, min_le_left, l, mul_comm]
  · have h := le_of_abs_le (h x.ω A ⟨a0, le_max_left ..⟩ b ⟨b0, le_max_right ..⟩ 1)
    have := div_le_self (mul_nonneg j.cast_nonneg x.fst_pos.le) r
    rw [x.scale_fst] at a; rw [x.scale_snd] at c
    simp [degree_members, Descent.degree_blocks x.fst_pos x.snd_pos] at a c h ⊢; linarith
  · rw [Q.plain_add, ← mul_assoc]; exact i.mul_right _

theorem absorbs (s) (b0 : 0 < b) (l : 0 ≤ L) (e : 0 < ε) : ∀ᶠ A in atTop, ∀ᶠ x in seeds 𝓢,
    (x.frame A b * Q.plain s).hull 𝓢.w (L * (A * x.κ)) ≤ (b + Member.degree s 1 + ε) * (A * x.κ) * 𝓢.w (x.frame A b * Q.plain s).rank := by
  filter_upwards [eventually_hull_le S s b0 l (half_pos e), eventually_gt_atTop 0] with A h a0
  filter_upwards [seeds_mem_parameterFilter_class.absorbs s A a0 b b0 (A * L) (by positivity) _ (mul_pos a0 (half_pos e))] with x k
  have := x.pos; have := (x.frame A b * Q.plain s).mean_rank_nonneg 𝓢.w
  grw [← mul_assoc, mul_comm L, k, h]; ring_nf; rfl

variable {x : I → Seed 𝓢} (t : Tendsto x 𝒰 (seeds 𝓢))
include t

theorem unbounded : Unbounded (𝒰 : Filter I) := ⟨_, tendsto_nat_floor_atTop.comp (tendsto_snd_eventualFilter_atTop.comp (seeds_mem_parameterFilter_class.tendsto.comp t))⟩

theorem bases : 𝓢.Bases 𝒰 (fun i => members (x i).ω (x i).p) (fun i => (x i).M) fun i => (x i).κ := by
  have key (s) {a b c Λ μ : ℝ} (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (l : 0 ≤ Λ) (h : S.hull (S.prod s) ![b + c, a + c] Λ < μ) :
      ∀ᶠ i in 𝒰, ∃ j k : ℕ, a ≤ k * (members (x i).ω (x i).p).2.scale 1 ∧ b ≤ j * (members (x i).ω (x i).p).1.scale 0 ∧
        let X := (x i).M * Q.plain (pair (members (x i).ω (x i).p) j k + s)
        X.hull 𝓢.w (Λ * (x i).κ) ≤ μ * ((x i).κ * 𝓢.w X.rank) := by
    have le {a : ℝ} (p : 0 < a) := t.eventually ((tendsto_degree (add_pos p c0).le).eventually_const_le (lt_add_of_pos_right a c0))
    filter_upwards [t.eventually (seeds_mem_parameterFilter_class.absorbs s _ (add_pos b0 c0) _ (add_pos a0 c0) Λ l _ (sub_pos.2 h)), le a0, le b0] with i h p q
    rw [Seed.scale_fst, Seed.scale_snd]
    exact ⟨_, _, p, q, by simpa only [add_sub_cancel, Seed.frame, mul_assoc, Q.plain_add (t := s)] using! h⟩
  refine ⟨fun i => (x i).piece, fun i => (x i).pos, fun ε e => t (seeds_mem_parameterFilter_class.slight ε e), fun a a0 b b0 ε e => ?_, fun a a0 b b0 ε e => ?_,
    .univ, dense_univ, fun s _ ε e => ?_⟩
  · filter_upwards [t.eventually (seeds_mem_parameterFilter_class.flat b b0 a a0 (ε / (a * b)) (by positivity))] with i h
    rw [Seed.scale_fst, Seed.scale_snd]
    have := (x i).pos
    refine ⟨_, _, (floor_mul_mem (x i).fst_pos a0.le).2, (floor_mul_mem (x i).fst_pos b0.le).2, le_trans ?_ (Samp.hull_fibre_le_hullAt _ _ _ _)⟩
    rw [mul_comm b a] at h
    refine le_trans (le_of_eq ?_) h
    change _ * (_ * 𝓢.w ((x i).frame b a).rank) = _; field_simp
  · obtain ⟨c, h, (c0 : 0 < c)⟩ := ((Frames.small (fun c => (b + c) * (a + c)) (a * b + ε) (by simpa [mul_comm])).and self_mem_nhdsWithin).exists
    simpa only [add_zero] using key 0 a0 b0 c0 (inv_pos.2 e).le (μ := a * b + ε) <| by
      rw [S.prod_zero, ← S.variety_hull, S.variety.hull_one (by simp [add_pos, a0, b0, c0]) (inv_pos.2 e).le]; simp [h]
  · obtain ⟨η, p, h⟩ := Heights.Complete.Near.hull_le S e
    have d := Member.degree_nonneg s
    refine ⟨(1 + Member.degree s 0 + Member.degree s 1) / η, fun a a1 b b1 => ?_⟩
    rw [ge_iff_le, div_le_iff₀' p] at a1 b1
    have a0 : 0 < a := by nlinarith [d 0, d 1]
    have b0 : 0 < b := by nlinarith [d 0, d 1]
    refine key s a0 b0 one_pos (by positivity) ?_
    simpa [mul_comm] using h (a := ![b + 1, a + 1]) (c := ![b, a]) (Heights.Complete.Near.uniform_zero S p.le) (S.over_prod s)
      (by simp [add_pos, a0, b0]) (by simp [a0, b0]) (fun i => by fin_cases i <;> simp <;> linarith [d 0, d 1])
      fun i Λ l => (S.tilt_prod s i l).trans (by fin_cases i <;> simp <;> linarith [d 0, d 1])

theorem degrees (a0 : 0 ≤ A) (b0 : 0 ≤ b) : Degrees 𝒰 b A (fun i => members (x i).ω (x i).p) (fun i => ⌊A / (x i).p.1⌋₊) fun i => ⌊b / (x i).p.1⌋₊ :=
  ⟨((tendsto_degree b0).comp t).congr fun _ => by rw [Seed.scale_snd]; rfl, ((tendsto_degree a0).comp t).congr fun _ => by rw [Seed.scale_fst]; rfl⟩

theorem isFrame (F : 𝓢.Fits Q) (a0 : 0 < A) (b0 : 0 < b) : 𝓢.IsFrame 𝒰 (fun i => (x i).frame A b) (fun i => (x i).κ) b A :=
  (bases t).isFrame F (degrees t a0.le b0.le)

end RankTwoForms.Leaf.Near
