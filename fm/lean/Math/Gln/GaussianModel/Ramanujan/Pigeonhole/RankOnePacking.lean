import Gln.GaussianModel.Ramanujan.Pigeonhole.MatrixUnits
import Gln.GaussianModel.Ramanujan.Pigeonhole.HallSubspaces

noncomputable section
namespace RamanujanBound.Pigeon
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Finset
open scoped BigOperators

variable {L : Lin} [Tensor L] [Complete L] [Products L] {J A c : Type} [Fintype A] [Fintype c]

structure Packed (S₀ : Set Site) (G : Letters (Op L) J A c) (C : ℝ) where
  S : Set Site
  countable : S.Countable
  disjoint : Disjoint S₀ S
  e : A → Op L
  Y : c → L.Sub Unit
  w : Bool → A → ℝ
  ε : ℝ
  idem : CompleteOrthogonalIdempotents e
  lies (a) : Lies S (e a)
  nonneg : 0 ≤ ε
  small : ε < C * ∑ a, |w true a - w false a|
  w_nonneg (s a) : 0 ≤ w s a
  w_le (s a) : w s a ≤ ‖e a‖
  rank (s) : 𝔼 v, rk (Y v) = ∑ a, w s a
  hall (s) (X : A → c → L.Sub Unit) (Z : c → L.Sub Unit) : (∀ a v, On Sᶜ (X a v)) → (∀ a v, X a v ≤ pre (e a) (Z v)) →
    ∑ a, (𝔼 v, rk (X a v)) * (‖e a‖ - w s a) ≤ 𝔼 v, exc (Z v) (Y v) + ε
  move (l) : 𝔼 v, exc (Y (G.τ l v)) (pre (∑ a, e a * G.u l a v) (Y v)) ≤ ε

theorem HallData.packed [DecidableEq A] [Nonempty c] {S₀ : Set Site} {G : Letters (Op L) J A c} {C : ℝ} (h : HallData S₀ G C) (c0 : S₀.Countable)
    (oG : ∀ l a v, Lies S₀ (G.u l a v)) : Nonempty (Packed S₀ G C) := by
  classical
  have : Nonempty h.β := not_isEmpty_iff.1 fun _ => by
    have z (s a) : h.w s a = 0 := le_antisymm (by simpa using h.w_le s a) (h.w_nonneg s a)
    exact h.nonneg.not_gt (by simpa [z] using h.small)
  obtain ⟨Y, eY⟩ : ∃ Y : c → L.Sub h.β, h.Y = .pi Y := by
    refine ⟨fun v => h.Y.map (.pull (v, ·)), le_antisymm (fun x m => Lin.Sub.mem_pi.2 fun v => Lin.Sub.mem_map.2 ⟨x, m, by simp⟩) fun x m => ?_⟩
    simp only [Lin.Sub.mem_pi, Lin.Sub.mem_map, Mat.pull_app] at m
    choose y m e using m
    convert h.splits.glue y m with p; exact (congrFun (e p.1) p.2).symm
  obtain ⟨R, cR, oY⟩ := exists_on_family Y
  obtain ⟨M⟩ := MatrixUnits.nonempty (Op L) h.β (c0.union cR)
  obtain ⟨d0, dR⟩ := Set.disjoint_union_left.1 M.disjoint
  replace oY (v) := On.compl (oY v) dR.symm
  inhabit h.β
  obtain ⟨e, de⟩ : ∃ e : A → Op L, ∀ a, e a = ∑ b with h.pt b = a, M.E b b := ⟨_, fun _ => rfl⟩
  have mul (o b a) : M.E o b * e a = if h.pt b = a then M.E o b else 0 := by simp [de, mul_sum, M.mul]
  have norm (a) : ‖e a‖ = #{b | h.pt b = a} / Fintype.card h.β := by
    rw [de, norm_sum_orthogonal (OrthogonalIdempotents.iff_mul_eq.2 (by simp +contextual [M.mul]))]; simp [M.norm, div_eq_mul_inv]
  have inf (X : c → L.Sub h.β) : rk (h.Y ⊓ .pi X) = ∑ v, rk (Y v ⊓ X v) := by rw [← rk_pi, eY]; congr 1; ext; simp [forall_and]
  have N0 : (0 : ℝ) < Fintype.card h.β * Fintype.card c := by positivity
  refine ⟨h.S ∪ M.T, h.countable.union M.countable, h.disjoint.union_right d0, e, fun v => M.pack default (Y v),
    fun s a => h.w s a / (Fintype.card h.β * Fintype.card c), h.ε / (Fintype.card h.β * Fintype.card c),
    ⟨OrthogonalIdempotents.iff_mul_eq.2 fun a a' => ?_, by simp only [de, sum_fiberwise, M.sum]⟩,
    fun a => de a ▸ (lying _ _).sum_mem fun b _ => (M.lies b b).mono Set.subset_union_right, div_nonneg h.nonneg N0.le, ?_,
    fun s a => div_nonneg (h.w_nonneg s a) N0.le, fun s a => ?_, fun s => ?_, fun s X Z off le => ?_, fun l => ?_⟩
  · rw [de a, sum_mul, sum_congr rfl fun b m => by rw [mul, (mem_filter.1 m).2]]; simp
  · simp only [← sub_div, abs_div, abs_of_pos N0, ← sum_div, ← mul_div_assoc]; exact div_lt_div_of_pos_right h.small N0
  · grw [h.w_le, norm, ← univ_product_univ, filter_product_right (h.pt · = a), card_product, card_univ]; push_cast; field_simp; rfl
  · simp [fun v => (M.excess_pack_and_rank_pack default (oY v) (oY v)).2, expect_eq_sum_div_card, ← sum_div, ← h.rank, eY, div_div]
  · have sub (v) : M.pack default (RamanujanBound.diag fun b => X (h.pt b) v) ≤ Z v := fun x m => M.sum_apply default x ▸ sum_mem fun b _ => by
      simpa [de, M.apply_apply] using le _ v (M.apply_mem (On.mono (off ..) (by simp)) b default (mem_diag.1 ((M.mem_pack _).1 m) b))
    have a := h.hall s X fun a v => On.mono (off a v) (by simp)
    rw [show (RamanujanBound.diag fun p : c × h.β => X (h.pt p.2) p.1) = .pi fun v => RamanujanBound.diag fun b => X (h.pt b) v by ext; simp, inf] at a
    have b : ∑ a, (𝔼 v, rk (X a v)) * #{b | h.pt b = a} = 𝔼 v, ∑ b, rk (X (h.pt b) v) := by
      rw [expect_sum_comm, ← sum_fiberwise' univ h.pt fun a => 𝔼 v, rk (X a v)]; simp [mul_comm]
    grw [← expect_le_expect fun v _ => excess_mono₃ (sub v) le_rfl]
    simp only [fun v => (M.excess_pack_and_rank_pack default (diag_mem _ fun b => On.mono (off (h.pt b) v) (by simp)) (oY v)).1]
    simp only [excess_eq_rank_sub_rank_inf₂, inf_comm _ (Y _), ← expect_div, expect_sub_distrib, rk_diag, mul_sub, sum_sub_distrib, norm, ← mul_div_assoc, ← sum_div, b]
    rw [← Fintype.card_mul_expect (ι := c)] at a
    field_simp; linarith
  · have eq (v) : pre (∑ a, e a * G.u l a v) (M.pack default (Y v)) = M.pack default (opPre (fun b => G.u l (h.pt b) v) id (Y v)) := by
      ext x; simp only [mem_pre, M.mem_pack, mem_opPre, ← Op.mul_apply, mul_sum, ← mul_assoc, mul]
      simp [fun a => M.comm ((oG l a v).mono Set.subset_union_left)]
    have a := h.move l
    rw [show opPre (fun p => G.u l (h.pt p.2) p.1) (Prod.map (G.τ l) id) h.Y = .pi fun v => opPre (fun b => G.u l (h.pt b) (G.τ l v)) id (Y (G.τ l v)) by
      ext; rw [Lin.Sub.mem_pi, (Function.Involutive.surjective (G.τ_τ l)).forall]; simp [eY, G.τ_τ], excess_eq_rank_sub_rank_inf₂, inf, eY, rk_pi, ← sum_sub_distrib,
      ← (Function.Involutive.bijective (G.τ_τ l)).sum_comp] at a
    simp only [eq, fun v => (M.excess_pack_and_rank_pack default (oY (G.τ l v))
      (opPre_mem (e := id) (fun b => On.compl (Op.lies_iff.1 (oG l (h.pt b) v)) d0.symm) (oY v))).1, expect_eq_sum_div_card, ← sum_div, div_div, card_univ]
    gcongr; simpa only [G.τ_τ, excess_eq_rank_sub_rank_inf₂] using a

end RamanujanBound.Pigeon
