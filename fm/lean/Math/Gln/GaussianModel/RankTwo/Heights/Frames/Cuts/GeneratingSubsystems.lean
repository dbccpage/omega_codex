import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.GeneratingCuts
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers

noncomputable section
namespace RankTwoForms.Heights.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set ValuedField Points Equiv

theorem exists_move {U V : Bool → Set Site} {W T : Set Site} (g : Bool → Perm Site) (c : ∀ k, (U k).Countable) (d : Disjoint (U true) (U false))
    (e : Disjoint (V true) (V false)) (w : W.Countable) (t : T.Countable) : ∃ π : Perm Site, (∀ s ∈ W, π s ∈ T → ∃ k, s ∈ U k ∧ π s ∈ V k) ∧
      ∀ k, ∀ s ∈ U k ∩ g k ⁻¹' V k, π s = g k s := by
  have c (k) : (U k ∩ g k ⁻¹' V k).Countable := (c k).mono inter_subset_left
  obtain ⟨h, a, b⟩ := Site.exists_glue₂ (c true) (c false) (g true) (g false) (d.mono inter_subset_left inter_subset_left)
    (e.mono (image_subset_iff.2 inter_subset_right) (image_subset_iff.2 inter_subset_right))
  have u := (c true).union (c false)
  obtain ⟨f, k⟩ := Site.exists_disjoint w (t.union (u.image h))
  obtain ⟨π, p, q⟩ := Site.exists_glue₂ u (w.mono sdiff_subset) h f disjoint_sdiff_right (k.mono subset_union_right (image_mono sdiff_subset))
  have r : ∀ k, ∀ s ∈ U k ∩ g k ⁻¹' V k, π s = g k s := Bool.forall_bool.2 ⟨fun s m => (p s (.inr m)).trans (b s m), fun s m => (p s (.inl m)).trans (a s m)⟩
  refine ⟨π, fun s m n => by_contra fun o => k.notMem_of_mem_left (.inl n) ⟨s, m, (q s ⟨m, ?_⟩).symm⟩, r⟩
  rintro (m | m) <;> exact o ⟨_, m.1, r _ s m ▸ m.2⟩

theorem perm_eq {L : Lin} [Tensor L] {X Y : L.Sub Unit} {U V : Set Site} {g π : Perm Site} (h : ∀ s ∈ U ∩ g ⁻¹' V, π s = g s) (x : On U X) (y : On V Y)
    (e : perm g X = Y) : perm π X = Y := by subst e; rw [on_perm] at y; exact On.congr (On.inter x y) h

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} {Y N Y' N' : K.Sub Unit} {A B : P → K.Sub Unit} {θ : ℝ} {T : Set Site}

theorem shareAt_le (l : Y ≤ N) (p : 0 < θ) (e : (v fun z => dist (N ⊓ B z) (N ⊓ A z)) = 0) : v.shareAt θ (lat N) A (lat Y) ≤ v.shareAt θ (lat N) B (lat Y) := by
  have l := lat_mono l
  refine div_le_div_of_nonneg_right ?_ p.le
  rw [← v.lenShare_vanish_inf (M := lat N) (l.trans inf_le_left) inf_le_left A, ← v.lenShare_vanish_inf (M := lat N) (l.trans inf_le_left) inf_le_left B]
  refine (v.lenShare_le_add_kernel _ (vanish (lat N) (fun z => N ⊓ B z) fun _ => θ) _).trans (add_le_of_nonpos_right ?_)
  rw [← mul_zero θ, ← e, ← v.const_mul]
  refine v.mono (fun z => ?_) (bdd_len_of_le (M := lat Y) (fun _ => inf_le_left) _)
  refine le_trans (len_mono (inf_le_inf_right _ l) le_rfl (by rw [vanish_apply, vanish_apply]; within)) ?_
  rw [vanish_apply, inf_comm, sup_inf_assoc_of_le _ (twist_le _ p.le), sup_comm, len_sup_of_le (by simp)]
  refine (len_le_of_sub_le p.le ((twist_le_twist le_rfl inf_le_right).trans le_sup_left) le_sup_right).trans ?_
  gcongr
  exact le_trans (by gcongr; exact span_le_iff.2 inf_le_left) (excess_le_dist₂ ..)

def miss (θ : ℝ) (Y N A : K.Sub Unit) : ℝ := len (lat N) (lat Y ⊔ twist θ (lat N) ⊔ sub A)

theorem miss_eq (l : Y ≤ N) (p : 0 < θ) (A) : miss θ Y N A = θ * exc N A - len (lat Y) (twist θ (lat N) ⊔ sub A) := by
  have l := lat_mono l
  have := len_sup_eq (lat N) (lat Y) (twist θ (lat N) ⊔ sub A)
  rw [sup_of_le_left l, len_target _ _ p.le, span_lat] at this
  rw [miss, sup_assoc]; linarith

theorem miss_mem (p : 0 < θ) (Y N A : K.Sub Unit) : miss θ Y N A ∈ Icc 0 θ :=
  ⟨len_nonneg .., (len_le_of_sub_le p.le (le_sup_right.trans le_sup_left) le_sup_right).trans (mul_le_of_le_one_right p.le ((excess_le_rk₂ ..).trans (by simpa using rk_le_card N)))⟩

theorem miss_mul_le {A A' : K.Sub Unit} (l : Y ≤ N) (y : On T Y) (n : On T N) (a : On T A) (y' : On Tᶜ Y') (n' : On Tᶜ N') (a' : On Tᶜ A') :
    miss θ (Y ⊓ Y') (N ⊓ N') (A ⊔ A') ≤ miss θ Y N A * exc N' A' + miss θ Y' N' A' * exc N A := by
  have i := lat_mono l
  have e := len_mul_target (lat N') A' (lat N) (lat Y ⊔ twist θ (lat N)) A
  have e' := len_mul_target (lat Y) A (lat N') (lat Y' ⊔ twist θ (lat N')) A'
  rw [mul_sup_eq, mul_twist, lat_mul_lat, lat_mul_lat, lat_sup_sub, mul_comm] at e e'
  rw [inf_comm N', inf_comm N', sup_comm A'] at e
  refine le_trans ?_ (add_le_add e.le (e'.le.trans (mul_le_mul_of_nonneg_left (by gcongr) (len_nonneg ..))))
  have u := lat_mono (inf_le_inf_right N' l)
  refine (len_triangle _ (lat (Y ⊓ N') ⊔ twist θ (lat (N ⊓ N')) ⊔ sub (A ⊔ A')) _).trans (add_le_add le_rfl ?_)
  rw [len_sup_of_le le_sup_right, len_sup_of_le (le_sup_right.trans le_sup_left)]
  gcongr

theorem bdd_miss (p : 0 < θ) (Y N) (A : P → K.Sub Unit) : Bdd fun z => miss θ Y N (A z) := .of_mem fun _ => miss_mem p ..

theorem mean_miss (l : Y ≤ N) (p : 0 < θ) : (v fun z => miss θ Y N (A z)) = θ * (v.share A N - v.shareAt θ (lat N) A (lat Y)) := by
  rw [mul_sub, v.mul_shareAt _ _ _ p]; simp only [miss_eq l p, v.map_sub, v.const_mul]; rfl

theorem mean_miss_mul [HasLim B] {r} (p : 0 < θ) (h : (sampledSystem₂ N' B).HasRank v r) : (v fun z => miss θ Y N (A z) * exc N' (B z)) ≤ (v fun z => miss θ Y N (A z)) * r := by
  have := bdd_miss p Y N A
  have k := v.mono (f := fun z => miss θ Y N (A z) * exc N' (B z)) (g := fun z => miss θ Y N (A z) * r + θ * |exc N' (B z) - r|) fun z => by
    have := miss_mem p Y N (A z)
    nlinarith [this.1, this.2, le_abs_self (exc N' (B z) - r), abs_nonneg (exc N' (B z) - r)]
  simp only [Samp.hasRank_iff, Samp.rank_sampledSystem] at h
  simpa [h] using k

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j}
  {N Y N' Y' : E.Sub Unit} {A A' : (Fun E).Sub Unit} {B : ℋ.Q.P → ℋ.K.Sub Unit} {η η' θ : ℝ} {u : MainLog} {T : Set Site}

theorem mean_dist {B'} (b : ℋ.Values u A B) (b' : ℋ.Values u A' B') : (ℋ.Q.w fun z => dist (B z) (B' z)) = dist A A' := by
  simpa using (ℋ.generic_points u).mean_dist b.points b'.points

theorem on_of_values (b : ℋ.Values u A B) (c : T.Countable) (o : ∀ z, On T (B z)) : On T A :=
  (on_iff c).2 fun g h => by simpa [(on_iff c).1 (o _) g h] using (mean_dist (b.perm g) b).symm

namespace Generates

protected theorem perm (h : Generates ℋ u θ η Y N A) (g) : Generates ℋ u θ η (perm g Y) (perm g N) (perm g A) := ⟨(perm g).mono h.le,
  by simpa [SitedFieldEmbedding.map_perm] using h.rank, fun {B} b => by
  have := h.share (B := fun z => perm g⁻¹ (B z)) (by simpa using b.perm g⁻¹)
  rw [Weight.shareAt, ← Weight.lenShare_move _ g] at this
  simpa [SitedFieldEmbedding.map_perm, Weight.shareAt] using this⟩

theorem of_values (l : Y ≤ N) (r : exc (Fun.const E N) A ≤ rk Y) (p : 0 < θ) (b : ℋ.Values u A B) (e : Fun.const E N ⊓ A' = Fun.const E N ⊓ A)
    (h : (1 - η) * exc (Fun.const E N) A ≤ ℋ.Q.w.shareAt θ (lat (ℋ.emb u N)) B (lat (ℋ.emb u Y))) : Generates ℋ u θ η Y N A' :=
  ⟨l, by rwa [excess_eq_rank_sub_rank_inf₂, e, ← excess_eq_rank_sub_rank_inf₂], fun b' => by
    rw [excess_eq_rank_sub_rank_inf₂, e, ← excess_eq_rank_sub_rank_inf₂]
    exact h.trans (shareAt_le ((ℋ.emb u).mono l) p ((mean_dist ((Huge.Values.const N).inf b') ((Huge.Values.const N).inf b)).trans (dist_eq_zero.2 e)))⟩

variable [Complete E] [IsRich E] (h : Generates ℋ u θ η Y N A) (p : 0 < θ) (f : (surface S j).field A)
include h p f

theorem congr (e : Fun.const E N ⊓ A' = Fun.const E N ⊓ A) : Generates ℋ u θ η Y N A' :=
  let ⟨_, b, _⟩ := ℋ.exists_values u f; of_values h.le h.rank p b e (h.share b)

theorem mul_excess_const_le : (1 - η) * exc (Fun.const E N) A ≤ exc (Fun.const E Y) A := by
  obtain ⟨B, b, -⟩ := ℋ.exists_values u f
  simpa only [span_lat, b.share_emb Huge.w_mem] using (h.share b).trans (Weight.shareAt_le_share _ θ (lat_mono ((ℋ.emb u).mono h.le)) B)

protected theorem mul (k : Generates ℋ u θ η' Y' N' A') (f' : (surface S j).field A') (T) (y : On T Y := by sites) (n : On T N := by sites) (a : On T A := by sites)
    (y' : On Tᶜ Y' := by sites) (n' : On Tᶜ N' := by sites) (a' : On Tᶜ A' := by sites) : Generates ℋ u θ (η + η') (Y ⊓ Y') (N ⊓ N') (A ⊔ A') := by
  obtain ⟨⟨B, b, o⟩, B', b', o'⟩ := And.intro (ℋ.exists_values_on u f a) (ℋ.exists_values_on u f' a')
  have := b.hasLim; have := b'.hasLim
  have l := inf_le_inf h.le k.le
  have e := excess_inf_sup_of_on_compl₂ ((Fun.const E).on n) a ((Fun.const E).on n') a'
  have r := excess_inf_sup_of_on_compl₂ y (Class.bot _) y' (Class.bot _)
  rw [← Hom.map_inf] at e
  refine of_values l (e.trans_le ((mul_le_mul h.rank k.rank (exc_nonneg ..) (rk_nonneg _)).trans (by simpa using r.ge))) p (b.sup b') rfl (le_of_mul_le_mul_left ?_ p)
  have := bdd_miss p (ℋ.emb u Y) (ℋ.emb u N) B; have := bdd_miss p (ℋ.emb u Y') (ℋ.emb u N') B'
  have m := ℋ.Q.w.mono (fun z => miss_mul_le (θ := θ) ((ℋ.emb u).mono h.le) ((ℋ.emb u).on y) ((ℋ.emb u).on n) (o z) ((ℋ.emb u).on y') ((ℋ.emb u).on n') (o' z))
    (bdd_miss p _ _ _)
  grw [Weight.map_add, mean_miss_mul p ((b'.reduces N').isLattice.hasRank Huge.w_mem), mean_miss_mul p ((b.reduces N).isLattice.hasRank Huge.w_mem), ← Hom.map_inf,
    ← Hom.map_inf, mean_miss ((ℋ.emb u).mono l) p, mean_miss ((ℋ.emb u).mono h.le) p, mean_miss ((ℋ.emb u).mono k.le) p] at m
  simp only [(b.sup b').share_emb Huge.w_mem, b.share_emb Huge.w_mem, b'.share_emb Huge.w_mem, Sys.rank_sys, e] at m ⊢
  have := exc_nonneg (Fun.const E N) A; have := exc_nonneg (Fun.const E N') A'
  linear_combination m + θ * exc (Fun.const E N') A' * h.share b + θ * exc (Fun.const E N) A * k.share b'

end RankTwoForms.Heights.Cuts.Generates
