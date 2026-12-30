import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Graded.DominantSubquotient
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Graded.HullCalculus

noncomputable section
namespace SteinbergRankThree.Descent.Graded
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Pieces Filter Topology

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {N : (Fun F.k).Sub Unit} {A B Z P Q Q' : (Fun K.k).Sub Unit} {S : Set Site} {μ ν C η a w L Λ ε θ : ℝ}

theorem excess_pad (n : On S N) (a : On S A) (p : On Sᶜ P) (q : On Sᶜ Q) :
    exc (N ⊓ Fun.map e.emb P) (Fun.map e.emb (A ⊔ Q)) = exc N (Fun.map e.emb A) * exc P Q := by
  rw [Hom.map_sup, excess_inf_sup_of_on_compl₂ n ((Fun.map e.emb).on a) ((Fun.map e.emb).on p) ((Fun.map e.emb).on q), (Fun.map e.emb).excess_hom_eq]

theorem wild_pad (n : On S N) (a : On S A) (p : On Sᶜ P) (q : On Sᶜ Q) :
    e.change.toChange.sys (sys P Q) * wild e N A = wild e (N ⊓ Fun.map e.emb P) (A ⊔ Q) := by
  rw [sys_map, mul_comm, sys_mul n ((Fun.map e.emb).on a) ((Fun.map e.emb).on p) ((Fun.map e.emb).on q), ← Hom.map_sup]

theorem exists_source (p : K.S.V.const P) (b : K.S.V.field B) (n : F.S.V.const N) (le : N ≤ Fun.map e.emb P) (l : 0 < L) :
    ∃ R, K.S.V.const R ∧ R ≤ P ∧ exc R B ≤ spill (wild e (Fun.map e.emb P) B) F.S.V.const L ∧
      exc N (Fun.map e.emb R) ≤ 2 * L * exc N (Fun.map e.emb B) := by
  let j := Fun.map e.emb
  obtain ⟨R, i⟩ : ∃ R, IsMinimiser K.S.V.const (2 * L) P B R := ⟨_, isMinimiser p (by positivity) _⟩
  have i' : IsMinimiser F.S.V.const (2 * L) (j P) (j B) (j R) := ⟨i.nonneg, const_map e p, const_map e i.mem, j.mono i.le, by
    rw [j.excess_hom_eq, j.excess_hom_eq, ← i.eq, ← e.change.toChange.rawHull p b i.nonneg, ← e.change.toChange_apply, ← e.change.toChange_apply]⟩
  exact ⟨R, i.mem, i.le, (j.excess_hom_eq ..).ge.trans (excess_le_spill_of_isMinimiser i' l), (i'.excess_le_rawHull n le).trans (unnormalisedHull_le_mul n i.nonneg)⟩

theorem wide_move {k : Lin} [Tensor k] [Complete k] {S : Surf k} {N A B : (Fun k).Sub Unit} (n : S.V.const N) (f : S.V.field A) (g : S.V.field B) (p : 0 < a)
    (l : 0 ≤ Λ) (z : 0 < w) (h : w + Λ * exc (N ⊓ B) A ≤ wide S (sys N A) a Λ) : w ≤ wide S (sys N B) a Λ := by
  have e0 := exc_nonneg (N ⊓ B) A
  have u : 0 < exc N A := (exc_nonneg ..).lt_of_ne' (by simpa using left_ne_zero_of_mul (h.trans_lt' (by positivity)).ne')
  have v : 0 < exc N B := (exc_nonneg ..).lt_of_ne' fun v => by
    grw [inf_of_le_left (excess_eq_zero₂.1 v), wide, Sys.rank_sys, (hull_mem (Sys.over_sys.2 ⟨n, f, u⟩) (fun _ => p) l).2] at h
    linarith
  simpa using h.trans (by simpa using wide_le_add n f g u v .one p l : _ ≤ wide S (sys N B) a Λ + Λ * exc (N ⊓ B) A)

theorem Core.exists_pad (h : Core e N Z A B μ C η) (pos : 0 < exc N (Fun.map e.emb Z)) (c0 : 0 ≤ C) (a0 : 0 < a) (big : (a + a + C / 2) ^ 2 < L) (l : 0 ≤ Λ)
    (w0 : 0 < w) (lt : w + 2 * L * η < F.S.V.hull (wild e N Z) (fun _ => a) Λ) (e0 : 0 < ε) :
    ∃ (N' : _) (Z' A' B' R : _) (T : Sys _), Core e N' Z' A' B' (μ + 5 * a) (C + 5 * a) η ∧ T.Over F.S.V.const F.S.V.field ∧ wild e N' Z' = T * wild e N Z ∧
      K.S.V.const R ∧ exc R B' ≤ ε * exc N' (Fun.map e.emb Z') ∧ w * exc N' (Fun.map e.emb Z') ≤ wide F.S (wild e (N' ⊓ Fun.map e.emb R) Z') a Λ := by
  let j := Fun.map e.emb
  have L0 := (sq_nonneg _).trans_lt big
  have x : (wild e N Z).Over F.S.V.const F.S.V.field := Sys.over_sys.2 ⟨h.const, field_map e h.field, pos⟩
  have top : Sloped F.S (wild e ⊤ B) C := sloped_sys.2 ⟨Class.top _, h.top.map e⟩
  obtain ⟨θ, t0, small⟩ := Degree.exists_small (fun θ => max (w * (1 + θ) + Λ * θ + 2 * L * η - F.S.V.hull (wild e N Z) (fun _ => a) Λ)
    (2 * θ - ε * exc N (j Z) * (1 - θ))) (b := 0) (by simpa using ⟨lt, mul_pos e0 pos⟩)
  simp only [max_lt_iff, sub_neg] at small
  obtain ⟨T, κ, box, spare, comp⟩ := exists_computes e (fun _ : Unit => wild e ⊤ B) a0 a0
  choose P Q eq using fun n => (T n).exists_rep
  obtain rfl := funext eq
  obtain ⟨i, o, ⟨Q', g, move⟩, few, many⟩ := (box.even.over.and <| (eventually_gentle (ν := 5 * a) box.even (add_pos a0 a0) (by linarith) t0).and <|
    (((comp () top).tendsto_spill L0.le (top.wide_two_mul c0 (add_pos a0 a0) big)).eventually_le_const t0).and <|
    eventually_le_wide spare (e.change.toChange.family.over box.even.over) x a0 l (by positivity) small.1).exists
  obtain ⟨S, s, oN, oZ, oA, oB⟩ := Site.exists_large ((eventually_on N).and ((eventually_on Z).and ((eventually_on A).and (eventually_on B))))
  obtain ⟨P, Q, Q', oP, oQ, oQ', eq, g, move⟩ : ∃ U V V', On Sᶜ U ∧ On Sᶜ V ∧ On Sᶜ V' ∧ sys (P i) (Q i) = sys U V ∧ Gentle K.S V' (5 * a) ∧
      dist (U ⊓ V') (U ⊓ V) ≤ θ * exc U V := by
    obtain ⟨T, t, p, q, q'⟩ := Site.exists_large ((eventually_on (P i)).and ((eventually_on (Q i)).and (eventually_on Q')))
    obtain ⟨σ, d⟩ := Site.exists_disjoint t s
    exact ⟨_, _, _, On.compl (On.image p σ) d, On.compl (On.image q σ) d, On.compl (On.image q' σ) d, (sys_perm ..).symm, by simpa,
      by rwa [← Hom.map_inf, ← Hom.map_inf, (perm σ).dist_eq, (perm σ).excess_hom_eq]⟩
  rw [show e.change.toChange.family.sys _ i = e.change.toChange.sys (sys P Q) from congrArg _ eq] at few many
  obtain ⟨p, q, r⟩ : K.S.V.const P ∧ K.S.V.field Q ∧ _ := Sys.over_sys.1 (eq ▸ o)
  rw [wild_pad (Class.top _) oB oP oQ, top_inf_eq, sys_map, Sys.rank_sys, j.excess_hom_eq, div_le_iff₀ r] at few
  rw [wild_pad oN oZ oP oQ, Sys.rank_sys, excess_pad oN oZ oP oQ] at many
  have ⟨lo, hi⟩ : (1 - θ) * exc P Q ≤ exc P Q' ∧ exc P Q' ≤ (1 + θ) * exc P Q := by
    constructor <;> linarith [abs_le.1 (abs_rk_sub_le (P ⊓ Q') (P ⊓ Q)), excess_eq_rank_sub_rank_inf₂ P Q, excess_eq_rank_sub_rank_inf₂ P Q']
  have r' : 0 < exc P Q' := lo.trans_lt' (mul_pos (pos_of_mul_pos_right (small.2.trans' (by positivity)) (by positivity)) r)
  have move' : exc (P ⊓ Q') Q ≤ θ * exc P Q := by linarith [Hulls.dist_inf_eq P Q' Q, exc_nonneg (P ⊓ Q) Q']
  have n := F.S.V.const.inf h.const (const_map e p)
  obtain ⟨R, c, le, out, corank⟩ := exists_source p (K.S.V.field.sup h.top.1.1 q) n inf_le_right (mul_pos L0 (spare.pos i))
  have nr := F.S.V.const.inf n (const_map e c)
  refine ⟨N ⊓ j P, Z ⊔ Q', A ⊔ Q', B ⊔ Q', R, _, ⟨n, K.S.V.field.sup h.field g.1.1, sup_le_sup_right h.le _,
    by simpa using h.layer.mul g.layer oA oB oQ' (Class.top _), Layer.gentle (by simpa using h.top.layer.mul g.layer oB (Class.top _) oQ' (Class.top _)), ?_⟩,
    e.change.toChange.over_sys (Sys.over_sys.2 ⟨p, g.1.1, r'⟩), (wild_pad oN oZ oP oQ').symm, c, ?_, ?_⟩ <;> rw [excess_pad oN oZ oP oQ']
  · rw [excess_pad oN oA oP oQ', excess_pad oN oB oP oQ']
    linear_combination exc P Q' * h.share
  · have k := excess_kernel_inf_sup (M := ⊤) (B := B) oP oQ oQ' (Class.top _) (by rwa [compl_compl])
    rw [inf_top_eq, sup_comm Q, sup_comm Q'] at k
    have d : exc (P ⊓ Q) Q' ≤ θ * exc P Q := by linarith [Hulls.dist_inf_eq P Q' Q, exc_nonneg (P ⊓ Q') Q]
    have one : exc ⊤ B ≤ 1 := by simpa using (sys ⊤ B).rank_le_size
    grw [excess_mono₃ (le_refl R) (inf_le_right (a := B ⊔ Q)), Hulls.excess_inf_eq_add₂, out, few, excess_mono₃ (inf_le_inf_right _ le) le_rfl, k,
      mul_le_of_le_one_right (exc_nonneg ..) one, d, ← lo]
    linear_combination exc P Q * small.2
  refine wide_move nr (field_map e (K.S.V.field.sup h.field q)) (field_map e (K.S.V.field.sup h.field g.1.1)) a0 l (by positivity) <|
    le_trans ?_ (many _ (Sys.isSub_sys nr inf_le_left _) ?_)
  · grw [excess_mono₃ (inf_le_inf_right _ inf_le_left) le_rfl, Hom.map_sup, Hom.map_sup, inf_comm N, sup_comm (j Z), sup_comm (j Z),
      excess_kernel_inf_sup (j.on oP) (j.on oQ') (j.on oQ) (M := N) (B := j Z) (by rwa [compl_compl]) (j.on (by rwa [compl_compl])), ← Hom.map_inf, j.excess_hom_eq, move', hi]
    linarith
  · have k := spare.pos i
    have b : exc N (j B) ≤ η * exc N (j Z) := by linarith [h.share, excess_mono₃ (le_refl N) (j.mono h.le)]
    grw [Sys.size_sys, Sys.size_sys, ← excess_eq_rank_sub_rank_inf₂, corank, excess_pad oN oB oP oQ, b]
    linarith

end SteinbergRankThree.Descent.Graded
