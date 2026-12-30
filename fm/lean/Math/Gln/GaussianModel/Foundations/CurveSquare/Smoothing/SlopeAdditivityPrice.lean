import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.ImposingZeros
import Gln.GaussianModel.Foundations.Sheaves.Slopes.Product
import Gln.GaussianModel.Foundations.Sheaves.Slopes.Bundles
import Gln.GaussianModel.Foundations.Sheaves.MonoidAction
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Filter Topology
variable {L : Lin} [World L] [Sheaves L] {A N X Y Y' : L.Sub Unit} {F G G' I : L.Sheaf Unit} {b ε : ℝ}

omit [Sheaves L] in
theorem mem_closure_subbundles_on_compl {ι : Type} [Finite ι] {A : L.Sub ι} {S : Set Site} (c : S.Countable) (o : On Sᶜ A) : A ∈ closure {B | Bdl B ∧ On Sᶜ B} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨B, hB, near⟩ := Degrees.dense.exists_dist_lt A hε
  obtain ⟨T, sub, cT, oA⟩ := On.exists_countable o
  obtain ⟨U, cU, dU, oB⟩ := exists_on_union T B
  obtain ⟨g, fix, dg⟩ := exists_copy cT cU c dU
  rw [← (perm g).dist_eq, On.fixed oA fix] at near
  exact ⟨_, ⟨(subbundle_perm_iff g).2 hB, On.mono (On.copy oB fix) (Set.union_subset sub dg.subset_compl_left)⟩, near⟩

theorem exists_induced (x : Bdl X) (n : Bdl N) (i : Sheaf.Apart I (sheaf X)) (i' : Sheaf.Apart I (sheaf N)) (r : 1 - ε ≤ rk (sat I))
    (h : height I ≤ |b| + ε) : ∃ G, sheaf (X ⊓ N) ≤ G ∧ G ≤ sheaf X ∧ G ≤ sheaf N ⊔ I ∧ rk X - ε ≤ rk (sat G) ∧
      ∀ w, -ht X - |b| * exc X N + w * rk X - ε * (1 + ht N + |w|) ≤ -height G + w * rk (sat G) := by
  have y := Bdl.inf x n
  have j : Sheaf.Apart I (sheaf (X ⊓ N)) := sheaf_inf x n ▸ i.inf_right i'
  have e : sheaf (X ⊓ N) ⊓ I • sheaf X = I • sheaf (X ⊓ N) := by rw [smul_sheaf i, smul_sheaf j, sheaf_inf x n]; order
  have h₁ := height_sup_add_inf (sheaf (X ⊓ N)) (I • sheaf X)
  have h₂ := rk_sup_add_inf (sat (sheaf (X ⊓ N))) (sat (I • sheaf X))
  rw [e, height_smul i, height_smul j] at h₁; rw [← Hom.map_sup, ← Hom.map_inf, e, rk_smul i, rk_smul j] at h₂
  simp only [sat_sheaf, height_sheaf, x, y] at h₁ h₂
  have l := smul_le_self I (sheaf X); have l' := pow_unit I ▸ smul_le_pow I (sheaf X); have s := sheaf_inf x n
  refine ⟨sheaf (X ⊓ N) ⊔ I • sheaf X, le_sup_left, by order, by order, ?_⟩
  generalize sheaf (X ⊓ N) ⊔ I • sheaf X = G at *
  have r₁ := sub_nonneg.2 (rk_le_one (sat I)); have e₀ := exc_nonneg X N; have e₁ := (excess_le_rk₂ X N).trans (rk_le_one X)
  have d : rk X - rk (sat G) = (1 - rk (sat I)) * exc X N := by rw [excess_eq_rank_sub_rank_inf₂]; linarith
  have d₁ : rk X - rk (sat G) ≤ ε := by nlinarith
  refine ⟨by linarith, fun w => ?_⟩
  have d₂ := mul_le_mul (le_abs_self w) d₁ (by nlinarith) (abs_nonneg w)
  have d₃ : (1 - rk (sat I)) * (ht (X ⊓ N) - ht X) ≤ ε * ht N := by nlinarith [ht_inf_le x n, ht_nonneg n]
  have d₄ : exc X N * height I ≤ |b| * exc X N + ε := by nlinarith
  rw [excess_eq_rank_sub_rank_inf₂] at d₄ ⊢; linarith

theorem H0_layer_le {S} (h : IsSubbundlePair Y' Y) (y' : On S Y') (y : On S Y) (f : Lies Sᶜ F) (v w : ℝ) :
    H0 (sheaf Y') (sheaf Y ⊓ F ⊔ sheaf Y') (v + w) ≤ h0 Y' Y v + (rk Y - rk Y') * H0 ⊥ F w := by
  have l := sheaf_mono h.2 h.3
  have a {Y : L.Sub Unit} (y : On S Y) := Lies.apart_compl (lies_sheaf y) f
  have k := H0_quotProduct_le (G' := ⊥) (lies_sheaf y') (lies_sheaf y) (Class.bot _) f (by simpa [h.1]) (by simp) v w
  rw [product_bot, sup_bot_eq, ← H0_reindex (.punitProd Unit) (product_mono_left (a y) l), ← smul_def, ← smul_def, sheaf_smul (a y), sheaf_smul (a y')] at k
  simp [h.1, h.2, H0_sheaf h] at k
  rw [H0_sup, inf_comm _ F, inf_assoc, inf_eq_right.2 l]; nlinarith [h0_nonneg h v, rk_le_one (sat F)]

theorem mul_exc_sat_le_H0_sub_add (h : G ≤ F) (h' : G' ≤ F) (v w : ℝ) :
    (w - v) * exc (sat G) (sat G') ≤ (H0 ⊥ F v - (-height G + v * rk (sat G))) + (H0 ⊥ F w - (-height G' + w * rk (sat G'))) := by
  have h₁ := le_H0 bot_le (inf_le_of_left_le (b := G') h) v; have h₂ := le_H0 bot_le (sup_le h h') w
  simp only [height_bot, Lax.map_bot, rk_bot, Hom.map_inf, Hom.map_sup, exc] at *
  linarith [height_sup_add_inf G G', congrArg (v * ·) (rk_sup_add_inf (sat G) (sat G'))]

variable [Places L]

theorem HasManyDisjointDivisors.prices {P : Class (Core.lin L)} (s : HasManyDisjointDivisors P) : SmoothingHypothesisPrice L := by
  intro Y' Y A X₀ h i' i l' l b v w
  obtain ⟨S, T, c, -, d, o, oA⟩ := (show Indep (Y'.prod Y) A by indep).exists_countable
  have y' : On S Y' := by simpa using (On S).map (f := .fst) o
  have y : On S Y := by simpa using (On S).map (f := .snd) o
  refine h0_le' h.1 l' fun X x l' l₀ => ?_
  grw [← l₀]; replace l := l₀.trans l
  have r₀ := sub_nonneg.2 (rk_mono h.3); have r₁ := (sub_le_self _ (rk_nonneg Y')).trans (rk_le_one Y)
  suffices k : ∀ A, Bdl A → On Sᶜ A → ht Y' - ht X + (v + w) * (rk X - rk Y') ≤ h0 Y' Y v + (rk Y - rk Y') * hp b A w + |b| * exc X (Y' ⊔ A) by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hη |b|
    obtain ⟨B, hB, near⟩ := Metric.mem_closure_iff.1 (mem_closure_subbundles_on_compl c (On.compl oA d)) ε hε
    have k := k B hB.1 hB.2
    rw [dist_eq_excess_add_excess] at near
    grw [hp_le_hp_add_mul_exc b _ A, excess_triangle₄ X (Y' ⊔ A), excess_sup_sup, excess_self₃] at k
    nlinarith [abs_nonneg b, mul_nonneg (abs_nonneg b) (exc_nonneg B A)]
  clear! A
  refine fun A a oA => le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hη (2 + ht (Y' ⊔ A) + |v + w|)
  obtain ⟨I, -, r, hI, up⟩ := s.collect a b hε
  obtain ⟨U, cU, sub, oX, oN⟩ := Site.exists_large ((Site.eventually_subset c).and ((eventually_on X).and (eventually_on (Y' ⊔ A))))
  obtain ⟨V, cV, oI⟩ := exists_lies I
  obtain ⟨g, dg⟩ := Site.exists_disjoint cV cU
  replace oI := Lies.image oI g
  obtain ⟨G, g₁, g₂, g₃, -, low⟩ := exists_induced (b := b) (ε := ε) x (Bdl.sup h.1 a) (Lies.apart oI (lies_sheaf oX) dg.symm)
    (Lies.apart oI (lies_sheaf oN) dg.symm) (by simpa using r) (by simpa using hI)
  have i := On.indep_compl y' oA
  have e : sheaf (Y' ⊔ A) = sheaf Y' ⊔ sheaf A := by
    simpa [h.1, a] using (sheaf_sat_eq_iff (F := sheaf Y' ⊔ sheaf A)).2 (by simp [h.1, a, height_sheaf_sup, i.ht_sup, i.ht_inf]; linarith)
  have k := (le_H0 ((sheaf_mono (by have := h.1; in_class) (le_inf l' le_sup_left)).trans g₁) (by
    rw [inf_sup_assoc_of_le _ (sheaf_mono h.2 h.3)]; exact le_inf (g₂.trans (sheaf_mono h.2 l)) (by order)) _).trans
    (H0_layer_le h y' y (Class.sup _ (lies_sheaf oA) (Lies.compl oI (dg.mono_left sub))) v w)
  grw [up, height_sheaf h.1, sat_sheaf h.1] at k
  nlinarith [low (v + w)]

theorem HasManyDisjointDivisors.smoothing {P : Class L} (s : HasManyDisjointDivisors (images P)) (c : P.IsCopyClosedClass) (steps : P.HasSteps)
    (dense : ∀ ε > 0, ∃ B, (P B ∧ Bdl B) ∧ dist A B < ε) (b w : ℝ) : P (smoothing b A w) := by
  suffices k : ∀ A : L.Sub Unit, P A → Bdl A → ∀ w, P (Rules.smoothing b A w) by
    refine (c.closed _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨v, -, η, hη, h⟩ := ((inside ⊤).price A b).exists_dist_best w hε
    obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hη |b|
    obtain ⟨B, m, near⟩ := dense δ hδ
    refine ⟨_, k B m.1 m.2 v, (dist_comm ..).trans_lt (h _ ⟨subbundle_smoothing .., le_top⟩ ?_)⟩
    change hp b A v - (-ht _ - |b| * exc _ A + _) ≤ η
    grw [hp_le_hp_add_mul_exc b A B, excess_triangle₄ (Rules.smoothing b B v) B A, hp_eq]; nlinarith [abs_nonneg b, dist_eq_excess_add_excess A B]
  clear! A w
  refine fun A m a w => (c.closed _).closure_subset (Metric.mem_closure_iff.2 fun η hη => ?_)
  obtain ⟨u, close, (lt : w < u)⟩ := (((Metric.tendsto_nhds.1 (tendsto_smoothing_right b A w) _ (half_pos hη)).filter_mono
    (nhdsWithin_mono w Set.Ioi_subset_Ici_self)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht', rfl⟩ : ∃ t > 0, u = w + 2 * t := ⟨(u - w) / 2, by linarith, by ring⟩
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (mul_pos ht' (half_pos hη)) (4 + 2 * ht A + |w| + |w + 2 * t| + t)
  obtain ⟨I, p, r, hI, up⟩ := s.collect a b hε
  obtain ⟨U, cU, oA⟩ := exists_on A
  obtain ⟨V, cV, oI⟩ := exists_lies I
  obtain ⟨g, dg⟩ := Site.exists_disjoint cV cU
  replace oI := Lies.image oI g
  choose G _ g₁ g₂ g₃ low using fun w => exists_induced (b := b) (ε := ε) (subbundle_smoothing b A w) a
    (Lies.apart oI (lies_sheaf (on_smoothing oA ..)) dg.symm) (Lies.apart oI (lies_sheaf oA) dg.symm) (by simpa using r) (by simpa using hI)
  replace g₁ w := (le_sheaf_iff (subbundle_smoothing ..)).1 (g₁ w)
  have l := bot_le (a := sheaf A ⊔ move g I)
  refine ⟨_, sat_of_images (images_Step (a := -(w + t)) (fun h y' y => steps h y' y _) l (by simp)
    (Class.sup _ (images_sheaf m) (images_move (fun _ => c.perm g) p))), ?_⟩
  have e := H0_Step l (-(w + t)); have le := Step_le l (-(w + t))
  generalize Step ⊥ (sheaf A ⊔ move g I) (-(w + t)) = H at *
  simp only [neg_neg, height_bot, Lax.map_bot, rk_bot] at e
  grw [dist_eq_excess_add_excess, excess_triangle₄ _ (sat (G w)) (sat H), excess_triangle₄ (sat H) (sat (G (w + 2 * t))) (Rules.smoothing b A w), excess_of_ge₂ (g₁ w),
    (excess_mono₃ (g₁ _) (le_refl (Rules.smoothing b A w))).trans (excess_le_dist₂ ..)]
  refine lt_of_mul_lt_mul_left ?_ ht'.le
  linear_combination mul_exc_sat_le_H0_sub_add (g₂ w) le w (w + t) + mul_exc_sat_le_H0_sub_add le (g₂ (w + 2 * t)) (w + t) (w + 2 * t) + 2 * e + low w w +
    low (w + 2 * t) (w + 2 * t) + up g w + up g (w + 2 * t) + t * (g₃ w + close.le) + small +
    hp_eq b A w + hp_eq b A (w + 2 * t)

end GaussianFoundations.Rules
