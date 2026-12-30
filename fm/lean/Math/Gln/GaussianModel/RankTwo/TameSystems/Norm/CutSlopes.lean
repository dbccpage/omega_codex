import Gln.GaussianModel.RankTwo.TameSystems.Norm.Moments
import Gln.GaussianModel.MaassForms.Variety.Cut.Family

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Norms Real Finset
noncomputable section

theorem _root_.Maass.Norms.h0_cut {L : Lin} [World L] {N B C E : L.Sub Unit} {u a : ℝ} (c : IsSubbundlePair C N) (b : IsSubbundlePair B N) (e : Bdl E) (i : Indep N E) (j : Indep B E)
    (p : 0 ≤ u) (q : 0 ≤ a) : h0 (B ⊓ C) C (-u) ≤ h0 B (B ⊔ E ⊓ N) (-u) + 2 * a * exc C (B ⊔ E) + h0 E ⊤ (-a) * (rk N - rk B) + h0 B N (-a) := by
  have i := i.symm; have j := j.symm
  have k := adds_layer (isSubbundlePair_top e) b
  simp only [Cut.pow_unit, top_inf_eq, sup_eq_right.2 b.3] at k
  have g : IsSubbundlePair B (B ⊔ E ⊓ N) := ⟨b.1, k.isSubbundlePair_tensor.1, le_sup_left⟩
  have s : IsSubbundlePair ((B ⊔ E ⊓ N) ⊓ C) C := ⟨Bdl.inf g.2 c.1, c.1, inf_le_right⟩
  have x := h0_subadd ⟨Bdl.inf b.1 c.1, s.1, inf_le_inf_right _ g.3⟩ s (-u)
  have y := (h0_mono s (neg_nonpos.2 p)).trans (h0_le_add s (v := -a - a) (by linarith))
  have z := (h0_inf_le k.isSubbundlePair_tensor c.1 (-a - a)).trans (k.h0_le_add a _)
  rw [inf_eq_right.2 c.3, add_sub_cancel] at z
  have r : rk C - rk ((B ⊔ E ⊓ N) ⊓ C) = exc C (B ⊔ E) := by rw [excess_eq_rank_sub_rank_inf₂, ← sup_inf_assoc_of_le _ b.3, inf_assoc, inf_eq_right.2 c.3, inf_comm]
  rw [r] at y
  linarith [h0_inf_le g c.1 (-u), mul_le_mul_of_nonneg_right (show rk (⊤ : L.Sub Unit) - rk E ≤ 1 by simp) (h0_nonneg b (-a))]

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y C : ∀ n, Sys (Ω n)} {i : Fin 2} {j : I → ℕ} {p q σ τ : ℝ}

theorem Timed.exists_product_h0_le (time : 𝓕.Timed Y j τ) (y : 𝓕.Rational Y) (h : Norms.Above (𝓕.lower Y i) 0 q) {J : ∀ n, Fin (j n) → (Ω n).Sub Unit}
    (k : ∀ᶠ n in 𝓕.𝒰, Knife (𝓕.const n) (Y n) (J n)) : ∃ E, ∃ q' ≤ q,
      𝓕.SlopeLimit i (fun _ => ⊥) E (fun _ => 1) (exp (-τ)) (-(exp (-τ) * (τ * 𝓕.deg Y i))) (exp (-τ) * ((τ * 𝓕.deg Y i) ^ 2 + τ * q')) ∧
      (∀ᶠ n in 𝓕.𝒰, 𝓕.field n (univ.inf (J n)) ∧ ∀ {κ : Type} [Finite κ] (Z : (Ω n).Sub κ) (B : ((𝓕.term n).height i).L.Sub Unit),
        (∀ l, Indep Z (J n l)) → (∀ S, On S Z → On S B) → Indep B (E n)) ∧
      Tendsto (fun n => dist (E n) (((𝓕.term n).height i).emb (univ.inf (J n)))) 𝓕.𝒰 (𝓝 0) ∧
      ∀ a ≥ 0, ∃ f, Tendsto f 𝓕.𝒰 (𝓝 (τ * 𝓕.upper Y i a)) ∧ ∀ᶠ n in 𝓕.𝒰, h0 (E n) ⊤ (-(a * 𝓕.unit n)) ≤ f n * 𝓕.unit n := by
  obtain ⟨A, fill⟩ : ∃ A : ∀ n, (Ω n).Sub Unit, ∀ n, (Y n).fill (𝓕.const n) = sys ⊤ (A n) := ⟨_, fun _ => rfl⟩
  obtain ⟨x, deg, tail⟩ := y.of_skew_eq (X := fun n => sys ⊤ (A n)) (Eventually.mono y.over fun n o => by simpa only [fill] using over_fill (𝓕.term n).le (𝓕.term n).rich o)
    (Eventually.mono y.over fun n o i u v => fill n ▸ skew_fill _ (𝓕.term n).rich o)
  have rank : ∀ᶠ n in 𝓕.𝒰, (Y n).rank = exc ⊤ (A n) := Eventually.mono y.over fun n o => by rw [← Cut.rank_fill (𝓕.term n).rich o.1, fill, Sys.rank_sys]
  have thin := time.thin.congr' rank
  have tau : Tendsto (fun n => j n * exc ⊤ (A n)) 𝓕.𝒰 (𝓝 τ) := time.time.congr' (rank.mono fun n e => by simp only [e])
  obtain ⟨B, b⟩ := x.exists_isBest i
  obtain ⟨q', le, sq⟩ := b.exists_tendsto_sqs_cond false (h.of_le le_rfl fun u p => (tail _ i u p).le)
  obtain ⟨g, copy⟩ := Filter.skolem.1 (k.mono fun n k => Classical.skolem.1 fun l => sys_eq_iff.1 ((k.copy l).trans (fill n)).symm)
  have one : Tendsto (fun n => rk (B n)) 𝓕.𝒰 (𝓝 1) := by
    refine Tendsto.congr' (Eventually.mono x.over fun n o => ?_) (by simpa only [mul_zero, sub_zero] using ((b.mass x.over).mul thin).const_sub 1)
    simp [div_mul_cancel₀ _ (Sys.over_sys.1 o).2.2.ne']
  let E (n) := univ.inf fun l => perm (g n l) (B n)
  have field : ∀ᶠ n in 𝓕.𝒰, ∀ l, 𝓕.field n (J n l) := by
    filter_upwards [copy, x.over] with n c o l using (c l).2 ▸ (𝓕.field n).perm_mem _ (Sys.over_sys.1 o).2.1
  have sites : ∀ᶠ n in 𝓕.𝒰, ∀ l S, On S (J n l) → On S (perm (g n l) (B n)) := by
    filter_upwards [copy, b.sites] with n c s l S
    rw [← (c l).2, on_perm, on_perm]
    exact s _ (Class.top _)
  have near : Tendsto (fun n => dist (E n) (((𝓕.term n).height i).emb (univ.inf (J n)))) 𝓕.𝒰 (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (by simpa using tau.mul b.near)
    filter_upwards [copy, x.over, field] with n c o f
    obtain ⟨-, a, r⟩ := Sys.over_sys.1 o
    suffices ∀ s : Finset _, dist (s.inf fun l => perm (g n l) (B n)) (((𝓕.term n).height i).emb (s.inf (J n))) ≤ #s * dist (B n) (((𝓕.term n).height i).emb (A n)) from
      (this univ).trans_eq (by rw [card_fin]; field_simp)
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons l s m h =>
      grw [inf_cons, inf_cons, ((𝓕.term n).height i).emb.map_inf (f l) (Class.finsetInf _ fun l _ => f l), dist_inf_inf, h, ← (c l).2,
        ((𝓕.term n).height i).emb.map_perm _ a, card_cons]
      simp; linarith
  have mass : Tendsto (fun n => rk (E n)) 𝓕.𝒰 (𝓝 (exp (-τ))) := by
    refine time.tendsto_pow.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ near)
    filter_upwards [k, field] with n k f
    grw [← abs_rk_sub_le (E n), PartialRankEmbedding.rk_eq _ (Class.finsetInf _ fun l _ => f l), k.rk_inf, card_fin, Real.dist_eq, abs_sub_comm]
  have law : ∀ᶠ n in 𝓕.𝒰, letI a := ht (B n) / rk (B n)
      Sq ⊥ (E n) ∧ ht (E n) = rk (E n) * (j n * a) ∧ sqs ⊥ (E n) = rk (E n) * ((j n * a) ^ 2 + j n * (sqs ⊥ (B n) / rk (B n) - a ^ 2)) := by
    filter_upwards [k, sites, b.squares false 1 one_pos, one.eventually_ne one_ne_zero] with n k o ⟨(s : Sq ⊥ (B n)), _⟩ z
    simpa only [card_fin] using sq_inf (J := fun l => perm (g n l) (B n)) (r := rk (B n)) (a := ht (B n) / rk (B n))
      (b := sqs ⊥ (B n) / rk (B n) - (ht (B n) / rk (B n)) ^ 2) (fun l m e => Exists.imp (fun S h => ⟨o _ _ h.1, o _ _ h.2⟩) (k.indep l m e))
      (fun l => ⟨by simpa using s.perm (g n l), by simp, by rw [ht_perm _ s.1.2]; field_simp, by
        rw [add_sub_cancel, mul_div_cancel₀ _ z, sqs, sqs, ← slopes_perm (g n l) s.1]; simp⟩) univ
  have d := b.ht.div one one_ne_zero
  have s := sq.div one one_ne_zero
  rw [div_one] at d s
  rw [deg] at d
  have s := mass.mul (((tau.mul d).pow 2).add (tau.mul (s.sub (thin.mul (d.pow 2)))))
  rw [zero_mul, sub_zero] at s
  refine ⟨E, q', le, ⟨by simp, law.mono fun _ h => h.1, by simpa using mass, (mass.mul (tau.mul d)).neg.congr' ?_, s.congr' ?_⟩, ?_, near,
    fun a p => ⟨_, tau.mul (tail true i a p ▸ b.tails true p), ?_⟩⟩
  iterate 2
    filter_upwards [law, x.over] with n l o
    have r := (Sys.over_sys.1 o).2.2
    simp only [Pi.div_apply, l.2.1, l.2.2, ht_bot, zero_sub, cond]
    field_simp
  · filter_upwards [field, sites] with n f o
    exact ⟨Class.finsetInf _ fun l _ => f l, fun _ _ h z => Cut.indep_inf fun l _ => Exists.imp (fun S h => ⟨z _ h.1, o _ _ h.2⟩) (h l)⟩
  · filter_upwards [b.subq, x.over] with n s o
    have r := (Sys.over_sys.1 o).2.2
    have z := 𝓕.unit_pos n
    have e (l w) : h0 (perm (g n l) (B n)) ⊤ w = h0 (B n) ⊤ w := by simpa using h0_perm (g n l) (isSubbundlePair_top s.1) w
    refine (Cut.h0_quot (fun l => (subbundle_perm_iff (g n l)).2 s.1) _ _).trans_eq ?_
    simp [e, tailHt]
    field_simp

theorem IsCut.moments (h : 𝓕.IsCut Y j σ C X) (time : 𝓕.Timed Y j τ) (s : 0 < σ) (x : 𝓕.Rational X) (y : 𝓕.Rational Y)
    (up : Norms.Above (𝓕.upper X i) 0 (𝓕.deg X i ^ 2 + p)) (lo : Norms.Above (𝓕.lower Y i) 0 q) : letI m := 𝓕.deg X i - τ * 𝓕.deg Y i
    Moments (𝓕.upper C i) (exp (-τ) / σ) (exp (-τ) / σ * m) (exp (-τ) / σ * (m ^ 2 + p + τ * q)) := by
  obtain ⟨η, -, small, k⟩ := exists_slow_pos h.cut
  obtain ⟨J, k⟩ := Filter.skolem.1 k
  obtain ⟨K, k⟩ := Filter.skolem.1 k
  obtain ⟨N, k⟩ := Filter.skolem.1 k
  obtain ⟨A, k⟩ := Filter.skolem.1 k
  simp only [eventually_and, eq_comm (b := C _), eq_comm (b := X _)] at k
  obtain ⟨knife, cut, eC, eX⟩ := k
  have c := (h.rational s x).congr eC
  have share : Tendsto (fun n => exc (K n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ) := h.share.congr' (by filter_upwards [eC, eX] with n e f using by simp [e, f])
  replace x := x.congr eX
  rw [upper_congr eX, deg_congr eX] at up
  rw [upper_congr eC, deg_congr eX]
  obtain ⟨B, b⟩ := x.exists_isBest i
  obtain ⟨p', lp, P⟩ := b.slopeLimit x.over up
  obtain ⟨E, q', lq, Q, off, near, quot⟩ := time.exists_product_h0_le y lo knife
  have indep : ∀ᶠ n in 𝓕.𝒰, Indep (((𝓕.term n).height i).emb (N n)) (E n) ∧ Indep (B n) (E n) := by
    filter_upwards [off, cut, x.over, b.sites] with n ⟨_, off⟩ cut o s
    exact ⟨off _ _ cut.source fun _ => Height.on _ ((𝓕.term n).le (Sys.over_sys.1 o).1),
      off ((N n).prod (A n)) _ (fun l => by have := cut.source l; have := cut.kernel l; indep) fun S o => s S (by simpa using Class.map _ (f := .fst) o) (by simpa using Class.map _ (f := .snd) o)⟩
  have k := (Q.adds P (D := B) (D' := fun n => B n ⊔ E n ⊓ ((𝓕.term n).height i).emb (N n)) ?_).moments
    (f := fun u => σ * 𝓕.upper (fun n => sys (K n) (A n)) i u) fun u u0 v l => ?_
  · intro z a b c z0 a0 e f δ d m
    have := div_le_div_of_nonneg_right (k z a b c z0 a0 e f δ d m) s.le
    simp only [← riemannSum_div, mul_div_cancel_left₀ _ s.ne'] at this
    have t := time.nonneg
    linear_combination this + a * exp (-τ) / σ * (lp + τ * lq)
  · filter_upwards [indep, b.subq, Q.sq] with n ⟨a, b⟩ s e
    have a := a.symm; have b := b.symm
    simpa using adds_layer e.1 s
  have move : 𝓕.IsMove K A i fun n => B n ⊓ ((𝓕.term n).height i).emb (K n) := b.inf x.over c.over s (cut.mono fun _ h => h.le) (by simp) share
  obtain ⟨w, l, l'⟩ := exists_between ((div_lt_iff₀' s).2 l)
  obtain ⟨a, l, a0⟩ := (((((y.tendsto_upper i).const_mul τ).add (x.tendsto_upper i)).eventually_lt_const (u := w * σ - v)
    (by simpa using (div_lt_iff₀ s).1 l)).and (eventually_ge_atTop 0)).exists
  obtain ⟨f, t, quot⟩ := quot a a0
  filter_upwards [((share.const_mul w).sub (((((small.add near).add b.near).const_mul (2 * a)).add (t.mul (b.mass x.over))).add
    (b.tails true a0))).eventually_const_lt (u := v) (by rw [sideTail_true]; linarith), move.eventually_lt (s := true) c u0 l', quot, indep, off, cut,
    b.subq, Q.sq, x.over, c.over] with n l l' quot ⟨iN, iB⟩ ⟨fJ, off⟩ cut sub e o o'
  obtain ⟨c, fA, r⟩ := Sys.over_sys.1 o
  have fN := (𝓕.term n).le c
  have fK := (𝓕.term n).le cut.const
  have fI := (𝓕.field n).inf fN fA
  have z := 𝓕.unit_pos n
  have le : ((𝓕.term n).height i).emb (K n) ≤ ((𝓕.term n).height i).emb (N n) := PHom.mono _ fK fN cut.le
  have iI (l) : Indep (N n ⊓ A n) (J n l) := by have := cut.source l; have := cut.kernel l; indep
  have d := Cut.exc_sup_le_of_indep (B := B n) (E := ((𝓕.term n).height i).emb (univ.inf (J n))) (E' := E n) le (PHom.mono _ fI fN inf_le_left) (by
    have := off _ _ iI fun _ => Height.on _ fI
    have := ((𝓕.term n).height i).indep fI fJ (Cut.indep_inf fun l _ => iI l)
    have := ((𝓕.term n).height i).indep fN fJ (Cut.indep_inf fun l _ => cut.source l)
    indep)
  rw [← ((𝓕.term n).height i).emb.map_sup fI fJ, PartialRankEmbedding.exc_apply_apply _ fK (Class.sup _ fI fJ), PartialRankEmbedding.exc_apply_apply _ fN fI,
    show exc (N n) (N n ⊓ A n) = exc (N n) (A n) by simp [excess_eq_rank_sub_rank_inf₂], ((𝓕.term n).height i).emb.map_inf fN fA] at d
  grw [(cut.quot c le_rfl iI).excess_le_of_isCut, excess_le_dist₂ _ (E n), excess_le_dist₂ _ (B n), dist_comm _ (E n), dist_comm _ (B n)] at d
  have m := sub_nonneg.2 (rk_mono sub.3)
  have h := h0_cut ⟨(Height.neutral _ cut.const).1, sub.2, le⟩ sub e.1.2 iN iB (𝓕.mul_unit_nonneg_for_price u0 n) (𝓕.mul_unit_nonneg_for_price a0 n)
  grw [d, quot] at h
  simp only [tailHt, cond] at l l'
  rw [lt_div_iff₀ z, lt_div_iff₀ (Sys.over_sys.1 o').2.2] at l'
  refine l.trans_le (le_of_mul_le_mul_right ?_ (mul_pos r z))
  linear_combination (norm := (apply le_of_eq; field_simp; ring_nf)) l'.le + h

end
end Maass.Varieties
