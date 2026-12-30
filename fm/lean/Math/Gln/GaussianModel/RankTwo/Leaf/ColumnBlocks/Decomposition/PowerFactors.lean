import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Decomposition.SplittingLattice
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Decomposition.KernelPerturbation
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Decomposition.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Pieces
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Points
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {w : Weight Q.P} {X Y Y' Z : Samp K Q.P} {q q' δ δ' r Θ ε ξ b : ℝ} {M : K.Mod Unit} {N N' C D : K.Sub Unit} {A B : Q.P → K.Sub Unit} {s t : Multiset Member}

theorem exists_act_eq_ball (c : core M = ⊥) (m : span M = ⊤) : ∃ a : K.Map Unit Unit, GraphIso a.graph ⊥ ⊤ ⊥ ⊤ ∧ a.act M = ball 0 := by
  obtain ⟨a, b, rfl⟩ := exists_act_lat (A := ⊤) c (by rw [m])
  refine ⟨a.inv b, ?_, by rw [← act_comp, a.inv_comp, lat_top]; exact act_one _⟩
  have e (x y) : a.inv b x = y ↔ x = a y := by rw [← b.1.eq_iff]; simp
  constructor <;> ext x <;> simp only [mem_map_fst, mem_map_snd, mem_comap_inl, mem_comap_inr, Lin.Map.rel_graph] <;> first | simp [e]; done | simp [eq_comm]

variable (w) in
def Degenerates (X Y : Samp K Q.P) (q δ : ℝ) : Prop := ∀ Θ > 0, ∀ ε > 0, ∃ (M B q' e : _) (_ : HasLim B), core M = ⊥ ∧ (sampledSystem₂ (span M) B).Iso Y ∧
  Covers X Θ q' M B e ∧ Bdd e ∧ q' ≤ q + ε ∧ w e ≤ δ + ε

theorem degenerates_zero (X Y : Samp K Q.P) : Degenerates w X Y 0 (w Y.rank) := fun Θ t ε p =>
  ⟨lat Y.source, Y.kernel, _, Y.rank, inferInstance, by simp, by simp, ⟨_, _, lat Y.source,
    .copy (S := .univ) (E := ⊥) X.sampled_source_kernel (by simp) (by simp) (Class.bot _), by simp, fun z => by simp [Tube.len_twist_values, t.le, Samp.rank]⟩,
    by fun_prop, by simpa using p.le, by linarith⟩

theorem degenerates_of_near (h : Component.Frames.Near w X Y 0) : Degenerates w X Y 1 0 := fun Θ t ε p => by
  obtain ⟨N, A, B, _, _, x, rfl, d⟩ := h
  refine ⟨lat N, B, _, fun z => dist (A z) (B z), ‹_›, by simp, by simp, ⟨_, _, ⊥, .copy (S := .univ) (E := ⊤) x (by simp) (by simp) (Class.top _), by simp,
    fun z => ?_⟩, by fun_prop, by simpa using p.le, by linarith⟩
  simp only [inf_top_eq, bot_sup_eq, lat_inf_sub]
  grw [len_mono_right (lat (N ⊓ A z)) (show twist Θ (lat (N ⊓ A z)) ⊔ sub (B z) ≤ twist Θ (lat N) ⊔ sub (B z) by gcongr; simp) (by within),
    Tube.len_twist_values _ _ t.le (by simp), span_lat, inf_le_right, excess_le_dist₂]

namespace Degenerates
variable (h : Degenerates w X Y q δ)
include h

theorem mono (a : q ≤ q') (b : δ ≤ δ') : Degenerates w X Y q' δ' := fun Θ t ε p =>
  let ⟨M, B, r, e, l, c, i, k, d, _, _⟩ := h Θ t ε p; ⟨M, B, r, e, l, c, i, k, d, by linarith, by linarith⟩

theorem iso (j : Y.Iso Y') : Degenerates w X Y' q δ := fun Θ t ε p => let ⟨M, B, r, e, l, c, i, k⟩ := h Θ t ε p; ⟨M, B, r, e, l, c, i.trans j, k⟩

theorem exists_in [HasLim A] (y : sampledSystem₂ N A = Y) (t : 0 < Θ) (p : 0 < ε) : ∃ M q' e, core M = ⊥ ∧ span M = N ∧ Covers X Θ q' M A e ∧ Bdd e ∧ q' ≤ q + ε ∧ w e ≤ δ + ε := by
  obtain ⟨M, B, r, e, _, c, i, k, l⟩ := h Θ t ε p
  obtain ⟨N', R, i, j⟩ := Samp.iso_iff.1 i
  obtain ⟨u, -, g, -⟩ := rich_top.exists_extension (R := R) trivial i.slack
  have im (D) : u.image (span M ⊓ D) = R.relImage D := by
    have e {x y} (r : R.Rel x y) : u x = y := u.rel_graph.1 (g r)
    ext y; simp only [Lin.Map.mem_image, mem_relImage, Lin.Sub.mem_inf]
    exact ⟨fun ⟨x, ⟨m, d⟩, k⟩ => let ⟨_, r⟩ := i.mem_source.1 m; ⟨x, d, by rwa [← k, e r]⟩, fun ⟨x, d, r⟩ => ⟨x, ⟨i.mem_source.2 ⟨_, r⟩, d⟩, e r⟩⟩
  have n : span (u.act M) = N' := by rw [span_act, ← inf_idem (span M), im, i.relImage_source]
  obtain ⟨g, rfl, a⟩ := sample_eq_iff.1 (j.trans y.symm)
  exact ⟨move g (u.act M), r, e, by simp [c], by rw [span_move, n], ((k.act u fun z => (im _).le).move g).congr fun z => by
    rw [span_move, n, ← Hom.map_inf, a]; simp, l⟩

theorem mul_size (Z : Samp K Q.P) : Degenerates w X (Y * Z) (q * Z.size) (δ * Z.size) := fun Θ t ε p => by
  obtain ⟨M, B, r, e, _, c, i, k, d, l, l'⟩ := h Θ t ε p
  obtain ⟨U, u, n, a⟩ := exists_common_sites (span M) B
  obtain ⟨V, v, k, j⟩ := Site.exists_large (k.mul.and (Site.eventually_subset u))
  obtain ⟨E, A, T, t, o, m, b, -, rfl⟩ := Z.exists_off v
  have := HasLim.of_on t b
  replace k := (k ∅ ⊤ E (fun _ => ⊥) (Class.top _) (fun _ => Class.bot _) (by sites)).congr (A := fun z => B z ⊔ A z) fun z => by order
  rw [← Samp.one_def, mul_one, top_inf_eq] at k
  have x := mul_le_of_le_one_right p.le (sampledSystem₂ E A).size_le_one
  have := rk_nonneg E
  rw [Samp.size_sampled] at *
  refine ⟨_, _, _, _, inferInstance, by simp [c], ?_, k, by fun_prop, by grw [l]; linarith, by rw [w.mul_const, excess_bot₂]; grw [l']; linarith⟩
  rw [Hom.map_inf, span_sub, ← sampledSystem_mul n a (by sites) (by sites)]; exact i.mul_right _

end Degenerates

variable (g : Q.IsGeneric w)
include g

theorem Degenerates.extend [HasLim A] (a : Degenerates w X (Y * sampledSystem₂ C A) q δ) (b : Degenerates w X (Y * sampledSystem₂ D fun z => A z ⊔ C) q' δ') (l : C ≤ D)
    (v : Q.IsPiece w.ae s (Y * sampledSystem₂ D A)) : Degenerates w X (Y * sampledSystem₂ D A) (q + q') (δ + δ') := fun Θ t ε p => by
  obtain ⟨U, u, c, d, o⟩ := exists_common_sites₂ C D A
  obtain ⟨N, B, T, u', i, n, o', j, rfl⟩ := Y.exists_off u
  have := HasLim.of_on u' o'
  rw [sampledSystem_mul n o' (by sites) (by sites)] at a b v ⊢
  have p : 0 < ε / 3 := by positivity
  obtain ⟨M, r, e, x, m, k, _, _, _⟩ := a.exists_in rfl t p
  obtain ⟨M', r', e', x', m', k', _, _, _⟩ := b.exists_in rfl t p
  have y (k) : span (twist k M ⊔ M') = N ⊓ D := by rw [Hom.map_sup, span_twist, m, m']; order
  have z (z) : span M' ⊓ (B z ⊔ (A z ⊔ C)) ≤ B z ⊔ A z ⊔ span M := by
    grw [m, m', inf_le_left (b := D), inf_comm, sup_inf_assoc_of_le _ (j z), Indep.sup_inf (by sites) (by sites)]; order
  obtain ⟨k, d, _, _, k⟩ := k.extend (k'.congr z) g v.exists_values.choose_spec (by simp [x, x']) (by simpa using y 0) t p
  exact ⟨_, _, _, _, inferInstance, by simp [x, x'], by rw [y], k, by fun_prop, by linarith, by simp only [w.map_add]; linarith⟩

theorem _root_.RankTwoForms.Points.Sample.IsPiece.hasRank_mean (z : Q.IsPiece w.ae s Z) : Z.HasRank w (w Z.rank) := by
  have := g.isMean
  obtain ⟨V, v⟩ := (Z.sampled_source_kernel ▸ z).exists_values
  have h := Sample.Evaluates.hasRank (Y := Z) ⟨Z.source, _, _, inferInstance, v, rfl, by simp⟩ g
  simpa [h.mean_eq] using h

theorem Degenerates.mul (h : Degenerates w X Y q δ) (y : Q.IsPiece w.ae s Y) (z : Q.IsPiece w.ae t Z) : Degenerates w X (Y * Z) (q * w Z.rank) (δ * w Z.rank) := by
  intro Θ t ε p
  have := g.isMean; have := z.old g
  obtain ⟨G, i, s, d⟩ := Z.exists_general w (Z.mean_rank_nonneg w) (by simpa using w.mono Z.rank_le_size) (half_pos p)
  have r := Samp.hasRank_iff.1 (z.hasRank_mean g)
  generalize w Z.rank = ρ at *
  induction Z using Samp.ind with | _ N A =>
  obtain ⟨C, l, rfl⟩ := Samp.isSub_iff.1 i
  have : w (Y * sampledSystem₂ N fun z => A z ⊔ C).rank ≤ w fun z => |(sampledSystem₂ N A).rank z - ρ| + |min ρ ((sampledSystem₂ N A).rank z) - (sampledSystem₂ C A).rank z| := w.mono fun z => by
    grw [Samp.rank_mul, mul_le_of_le_one_left (Samp.rank_nonneg ..) (Y.rank_le_one z)]
    have : exc N (A z ⊔ C) = exc N (A z) - exc C (A z) := by simp only [exc, sup_comm (A z), ← sup_assoc, sup_of_le_left l]; ring
    simp only [Samp.rank_sampledSystem]; grind
  rw [w.map_add] at this
  obtain ⟨M, B, r, e, l, c, i, k, d, a, b⟩ := (h.mul_size _).extend g (degenerates_zero X _) l (y.mul z) Θ t _ (half_pos p)
  rw [s] at a b
  exact ⟨M, B, r, e, l, c, i, k, d, by linarith, by linarith⟩

theorem InPiece.even (h : InPiece Q w ξ b X) : Even w X :=
  have := g.isMean
  let ⟨_, t, _, _, _, _, r, _, _, i⟩ := h; ((r.mul (.of_forall fun _ => Q.rank_plain (s := t))).congr i.rank_eq.symm).even

theorem InProduct.even (h : InProduct Q b X) : Even w X :=
  have := g.isMean
  let ⟨t, _, i⟩ := h; ((Samp.HasRank.of_forall fun _ => Q.rank_plain (s := t)).congr i.rank_eq.symm).even

theorem eventually_like (T : 0 < Θ) (p : 0 < ε) : ∀ᶠ ξ in 𝓝[>] 0, ∀ ⦃b X⦄, InPiece Q w ξ b X → ∃ X', InProduct Q (b + ε) X' ∧ Like w Θ ε X X' := by
  have := g.isMean
  filter_upwards [Ioc_mem_nhdsGT (show 0 < ε / (2 / ε + 1) by positivity)] with ξ ⟨ξ₀, ξ₁⟩ b X ⟨s, t, O, σ, pos, ⟨A, B, D, C, _, _, e, near, j, l⟩, r, d, d', i⟩
  have piece {D C} (l : C ≤ D) : Q.IsPiece w.ae s (sampledSystem₂ (f D) fun z => A z ⊔ f C) :=
    ⟨A, fun z => f D ⊓ (A z ⊔ f C), D, C, ‹_›, inferInstance, e, by simp, by simp, l⟩
  have part (D) : Q.IsPiece w.ae s (sampledSystem₂ (f D) A) := by simpa using piece (bot_le (a := D))
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := And.intro (part C) <| And.intro (part D) <| And.intro (part ⊤) <| And.intro (piece l) (piece (le_top (a := D)))
  rw [Lax.map_top] at p₃ p₅
  replace l := f.mono l
  generalize f C = C, f D = D at *
  replace near : (w fun z => dist (B z) (D ⊓ (A z ⊔ C))) = 0 := by simpa using (tendsto_ae_iff).1 near
  obtain ⟨x, x₀, hx⟩ : ∃ x > 0, (1 / 2 : ℝ) ^ s.card = x := ⟨_, by positivity, rfl⟩
  obtain ⟨y, y₀, hy⟩ : ∃ y > 0, (1 / 2 : ℝ) ^ t.card = y := ⟨_, by positivity, rfl⟩
  have quot {D C} (l : C ≤ D) : w.share (fun z => A z ⊔ C) D = w.share A D - w.share A C := w.share_quot l A
  have plain (s) : w (Q.plain s).rank = (1 / 2) ^ s.card := by simpa using (Samp.HasRank.of_forall (w := w) fun _ => Q.rank_plain (s := s)).mean_eq
  have top : w.share A ⊤ = x := by rw [← Samp.mean_rank_sampled, e, plain, hx]
  have mid : w.share A D - w.share A C = σ * x := by
    have k := (w.abs_le (f := fun z => exc D (B z) - exc D (D ⊓ (A z ⊔ C)))).trans <|
      (w.mono (g := fun z => dist (B z) (D ⊓ (A z ⊔ C))) fun z => abs_sub_le_iff.2 ⟨by linarith [excess_triangle₄ D (D ⊓ (A z ⊔ C)) (B z), excess_le_dist₂ (D ⊓ (A z ⊔ C)) (B z), dist_comm (B z) (D ⊓ (A z ⊔ C))],
        by linarith [excess_triangle₄ D (B z) (D ⊓ (A z ⊔ C)), excess_le_dist₂ (B z) (D ⊓ (A z ⊔ C))]⟩).trans_eq near
    have m := r.mean_eq
    rw [← j.rank_eq, Samp.mean_rank_sampled, hx] at m
    rw [← quot l]; simp_all [Weight.share, sub_eq_zero]
  have σ₁ : σ ≤ 1 := le_of_mul_le_mul_right (by linarith [w.share_mono (fun z => le_refl (A z)) (le_top (a := D)), w.share_nonneg A C]) x₀
  have rank (n : ℕ) : w (Q.plain (t + n • s)).rank = y * x ^ n := by rw [plain, ← hx, ← hy]; simp [pow_add, pow_mul']
  have base : Degenerates w X (sampledSystem₂ D (fun z => A z ⊔ C) * Q.plain t) 1 0 := by
    obtain ⟨Z, i, k⟩ := (Component.Frames.Near.mul ⟨D, B, _, ‹_›, inferInstance, rfl, sampled_inf_kernel D (A · ⊔ C), near.le⟩ fun _ => Q.rank_plain).exists_iso
      ((j.mul_right _).trans i)
    exact (degenerates_of_near (by simpa using k)).iso i.symm
  have all (n : ℕ) : Degenerates w X (Q.plain (t + n • s)) (x ^ n / (σ * x)) ((1 - σ) ^ n * (y * x ^ n)) := by
    induction n with
    | zero => exact (degenerates_zero X _).mono (by positivity) (by rw [rank]; simp)
    | succ n ih =>
      have b := base.mul g (p₄.mul .plain) (.plain (s := n • s))
      rw [mul_assoc, ← Q.plain_add, mul_comm] at b
      have k := ((ih.mul g .plain p₁).extend g b l (.mul .plain p₂)).extend g (ih.mul g .plain p₅) le_top (.mul .plain p₃)
      have u : w (Q.plain (n • s)).rank = x ^ n := by rw [plain, ← hx]; simp [pow_mul']
      simp only [Samp.mean_rank_sampled, quot le_top, top, u, eq_add_of_sub_eq mid] at k
      rw [succ_nsmul, ← add_assoc, Q.plain_add, ← e]
      exact k.mono (le_of_eq (by field_simp; ring)) (le_of_eq (by ring))
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, 2 / ε ≤ n * σ ∧ n * σ ≤ 2 / ε + 1 :=
    ⟨⌈2 / ε / σ⌉₊, (div_le_iff₀ pos).1 (Nat.le_ceil _), by grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ pos.ne', one_mul, σ₁]⟩
  have small : (1 - σ) ^ n ≤ ε / 2 := by
    have := sub_nonneg.2 σ₁
    grw [Real.one_sub_le_exp_neg σ, ← Real.exp_nat_mul, mul_neg, Real.exp_neg, ← inv_div 2 ε]
    gcongr; linarith [Real.add_one_le_exp (n * σ)]
  obtain ⟨M, q, e, c, m, k, b, u, v⟩ := (all n).exists_in (Q.samp_top_kernel_plain_eq _) T (ε := min (ε / 2 * (y * x ^ n)) (ε * (x ^ n / (σ * x)))) (by positivity)
  obtain ⟨a, o, h⟩ := exists_act_eq_ball c m
  have j := Q.samp_top_kernel_plain_eq _ ▸ Samp.iso_sampled_relImage o (Q.plain (t + n • s)).kernel
  replace k := k.act (A := fun z => a.graph.relImage ((Q.plain (t + n • s)).kernel z)) a fun z => a.image_mono inf_le_right
  rw [h, ← lat_top] at k
  refine ⟨_, ⟨_, ?_, j⟩, T, p.le, q, e, k.covers_of_sample_eq (Samp.sampled_source_kernel _).symm, b, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at ξ₁
    grw [Member.degree_add, Member.degree_nsmul, d, d', mul_left_comm, hi, ξ₁]
  · grw [← j.rank_eq, rank, v, min_le_left, small]; linarith
  · rw [← j.rank_eq, rank, ← i.rank_eq, (r.mul (.of_forall fun _ => Q.rank_plain)).mean_eq, hx, hy, Weight.IsMean.mass_eq]
    grw [u, min_le_right]; exact le_of_eq (by field_simp)

end RankTwoForms.Leaf.Near
