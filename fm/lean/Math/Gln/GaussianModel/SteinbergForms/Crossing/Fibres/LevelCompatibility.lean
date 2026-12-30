import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.HolomorphicLifting
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.FarCountBounds

noncomputable section
namespace SteinbergForms.Sheets.Inside
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub Zeros
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots)
open SteinbergForms.Sheets.Lines (evalAt)
variable [SteinbergRankThree.Datum] {σ : Scale} {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {θ ε : ℝ} {I : Type} {𝒰 : Ultrafilter I}

theorem norm_one_le : ‖(1 : Bop K)‖ ≤ 1 := by simp

section
variable {α β : Type} [Fintype α] [Fintype β] {H : Matrix α (Unit ⊕ β) (Bop K)}

variable (θ H) in
def mark : (K.Red θ).Sub Unit := fibMod θ (markMod H θ)

variable (θ H) in
def size : ℝ := matLen H θ / θ + matLen H.toCols₂ θ / θ

theorem act_cols : (toMap H).act (ball 0) = (toMap H.toCols₁).act (ball 0) ⊔ (toMap H.toCols₂).act (ball 0) := by
  rw [← act_fromCols, Matrix.fromCols_toCols]

theorem dist_eq_top {L : Lin} [Ranked L] (M Y : L.Sub Unit) : dist M Y = 2 * exc Y M + 1 - exc ⊤ M - rk Y := by
  rw [dist_comm, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂ ⊤]; simp; ring

variable (h : ∀ u v, ‖H u v‖ ≤ 1) (p : 0 < θ) (Y : K.Sub Unit)
include h p

theorem exc_redMod_mark_eq_len_div : exc (redMod θ Y) (mark θ H) = len (lat Y) (markMod H θ) / θ := by
  rw [← fibMod_sub, mark, excess_fibMod _ _ p, sup_eq_left.2 (ball_le_markMod h θ)]; rfl

theorem excess_redMod_mark_eq_len_sub : exc (redMod θ Y) (mark θ H) = markLen H Y θ / θ - matLen H.toCols₂ θ / θ := by
  have a : (toMap H.toCols₁).act (lat Y) ≤ ball 0 := (Lin.Map.image_mono _ inf_le_right).trans (act_toMap_le fun _ _ => by simpa using h ..)
  have b : (toMap H.toCols₂).act (ball 0) ≤ ball 0 := act_toMap_le fun _ _ => by simpa using h ..
  rw [exc_redMod_mark_eq_len_div h p, markLen, len_sup_eq _ _ _, ← sub_div, matLen, add_sub_cancel_right, len_act_eq _ _ _ (by within)]; rfl

theorem dist_mark : dist (mark θ H) (redMod θ Y) = 2 * (markLen H Y θ / θ) + 1 - rk Y - size θ H := by
  rw [dist_eq_top, ← (redMod θ).map_top, excess_redMod_mark_eq_len_sub h p, excess_redMod_mark_eq_len_sub h p, (redMod θ).rk_eq, size,
    show markLen H ⊤ θ = matLen H θ by simp [markLen, matLen, act_cols (H := H), lat]]; ring

theorem excess_mark_eq_test_sub_test : exc (redMod θ Y) (mark θ H) = test θ (Mat.inl.comp .fst + (Mat.fst.prod (1 : Mat α α)).comp .snd) (Y.prod (toMap H).graph) -
    test θ (Mat.fst.prod (1 : Mat α α)) (toMap H).graph := by
  have k (x) : sub.onMap (toMap H) x = sub.onMap (toMap H.toCols₁) (x ∘ .inl) + sub.onMap (toMap H.toCols₂) (x ∘ .inr) := by ext; simp [onMap_toMap_apply]
  have e : ((lat (toMap H).graph).map (Mat.fst.prod (1 : Mat α α)) ⊔ ball θ).comap .inl = ball 0 ⊓ markMod H θ ⊔ ball θ := by
    have : ball 0 ⊓ markMod H θ = (ball 0 ⊓ (toMap H).submodulePreimage (ball θ)).map .fst := by
      ext x
      simp only [mem_map_fst, Lin.Sub.mem_inf, markMod, mem_preact, Lin.Sub.Rel, k, ← ball_prod, Lin.Sub.mem_prod, Sum.elim_comp_inl, Sum.elim_comp_inr, Lin.Sub.mem_sup, mem_act]
      exact ⟨fun ⟨a, _, ⟨y, b, rfl⟩, z, c, e⟩ => ⟨-y, ⟨a, neg_mem b⟩, by simpa [← e]⟩, fun ⟨y, ⟨a, b⟩, c⟩ => ⟨a, _, ⟨-y, neg_mem b, rfl⟩, _, c, by simp⟩⟩
    rw [this]; ext x
    simp only [Lin.Sub.mem_comap, Lin.Sub.mem_sup, Lin.Sub.mem_map, lat, Lin.Sub.mem_inf, Hom.map_graph, mem_preact, Lin.Map.mem_graph]
    constructor
    · rintro ⟨_, ⟨v, ⟨g, b⟩, rfl⟩, w, c, e⟩
      rw [← ball_prod, Lin.Sub.mem_prod] at b c
      refine ⟨_, ⟨_, ⟨b.1, ?_⟩, rfl⟩, _, c.1, funext fun i => by simpa using congr($e (.inl i))⟩
      convert neg_mem c.2
      exact g.trans (funext fun i => by simpa [eq_neg_iff_add_eq_zero] using congr($e (.inr i)))
    rintro ⟨_, ⟨v, ⟨b, g⟩, rfl⟩, w, c, rfl⟩
    refine ⟨_, ⟨Sum.elim v (sub.onMap (toMap H) v), ⟨rfl, ?_⟩, rfl⟩, Sum.elim w (-sub.onMap (toMap H) v), ?_, by ext (_ | _) <;> simp⟩ <;> rw [← ball_prod, Lin.Sub.mem_prod]
    exacts [⟨b, ball_le_ball p.le g⟩, ⟨c, neg_mem g⟩]
  have : (lat Y).map (.inl : Mat _ (_ ⊕ α)) ≤ ball 0 := map_le_ball _ inf_le_right
  rw [← mul_div_cancel_left₀ (_ - _) p.ne', ← Tests.len_eq _ _ _ _ p, len_map .., e, exc_redMod_mark_eq_len_div h p, ← len_inf, ← len_inf _ (_ ⊔ _),
    inf_sup_assoc_of_le _ (ball_le_ball p.le), sup_eq_left.2 (ball_le_markMod h θ), ← inf_assoc, inf_eq_left.2 (show lat Y ≤ ball 0 from inf_le_right)]

theorem dist_mark_le : dist (mark θ H) (redMod θ Y) + size θ H ≤ dist (markSub H) Y + rk (toMap H).range + rk (toMap H.toCols₂).range := by
  have a : (toMap H.toCols₁).act (lat Y) ≤ ball 0 := (Lin.Map.image_mono _ inf_le_right).trans (act_toMap_le fun _ _ => by simpa using h ..)
  have b : (toMap H.toCols₂).act (ball 0) ≤ ball 0 := act_toMap_le fun _ _ => by simpa using h ..
  have e (Y) : exc Y (markSub H) = rk ((toMap H.toCols₁).image Y ⊔ (toMap H.toCols₂).range) - rk (toMap H.toCols₂).range := by
    rw [excess_eq_rank_sub_rank_inf₂, markSub, rk_inf_preimage, sub_sub_cancel, exc]
  have r : (toMap H).range = (toMap H.toCols₁).image ⊤ ⊔ (toMap H.toCols₂).range := by simpa using congr(span $(act_cols (H := H)))
  have : markLen H Y θ / θ ≤ rk ((toMap H.toCols₁).image Y ⊔ (toMap H.toCols₂).range) := by
    rw [div_le_iff₀' p]; simpa [markLen] using len_ball_le (sup_le a b) p.le
  rw [dist_mark h p, dist_eq_top, e, e, r]; linarith

omit h Y in
theorem tendsto_dist_mark (V : ValuedPow 𝒰 1 K) (A : Matrix α (Unit ⊕ β) (terms I K)) (Y : I → K.Sub Unit) [HasLim (K := fun _ => K) Y] :
    Tendsto (fun i => dist (mark θ (A.map (·.1 i))) (redMod θ (Y i))) 𝒰 (𝓝 (dist (mark θ (A.map (limOp V))) (redMod θ (V.lim Y)))) := by
  obtain ⟨_, e⟩ := lim_toMap V A
  have k (Y : I → K.Sub Unit) [HasLim (K := fun _ => K) Y] :
      Tendsto (fun i => exc (redMod θ (Y i)) (mark θ (A.map (·.1 i)))) 𝒰 (𝓝 (exc (redMod θ (V.lim Y)) (mark θ (A.map (limOp V))))) := by
    rw [excess_mark_eq_test_sub_test (H := A.map (limOp V)) (fun _ _ => norm_limOp_le ..) p, ← e, ← V.lim_prod]
    refine ((V.tendsto_test _ _ p).sub (V.tendsto_test _ _ p)).congr fun i => ?_
    rw [excess_mark_eq_test_sub_test (H := A.map (·.1 i)) (fun _ _ => norm_term_le ..) p, mul_one]
  have := k fun _ => ⊤
  simp only [V.lim_top, Lax.map_top] at this
  simpa only [dist_eq_top, Spec.rk_eq] using ((((k Y).const_mul 2).add_const 1).sub this).sub (V.tendsto_rk Y)

end

structure Mark (R : Type) where
  {α β : Type}
  [rows : Fintype α]
  [cols : Fintype β]
  H : Matrix α (Unit ⊕ β) R

attribute [instance] Mark.rows Mark.cols

section
variable {α β : Bool → Type} [∀ b, Fintype (α b)] [∀ b, Fintype (β b)] {H : ∀ b, Matrix (α b) (Unit ⊕ β b) (Bop K)} (h : ∀ b u v, ‖H b u v‖ ≤ 1) (p : 0 < θ)
include h p

omit p in
theorem norm_big (u v) : ‖big H 1 u v‖ ≤ 1 := by obtain e | ⟨_, e | e⟩ := big_entry u v <;> simp [e, h]

theorem dist_marks : dist (mark θ (H false)) (mark θ (H true)) = 2 * (matLen (big H 1) θ / θ) - size θ (H false) - size θ (H true) := by
  have a (b) := dist_mark (h b) p ⊥
  have l : ball θ ≤ markMod (H false) θ ⊓ markMod (H true) θ := le_inf (ball_le_markMod (h _) θ) (ball_le_markMod (h _) θ)
  have e := excess_fibMod ⊤ (markMod (H false) θ ⊓ markMod (H true) θ) p
  rw [fibMod_inf (ball_le_markMod (h _) θ) _ p, sup_eq_left.2 l, Lax.map_top, top_inf_eq, excess_eq_rank_sub_rank_inf₂, top_inf_eq] at e
  have n (b) : ‖(1 : Bool → Bop K) b‖ ≤ 1 := norm_one_le
  rw [matLen_big h (s := 1) n, len_act_eq _ _ _ ((within_ball (Local.Lengths.act_tuple_le n) θ).trans (.of_le (ball_le_marks h θ))),
    show Lin.Map.submodulePreimage _ _ = markMod (H false) θ ⊓ markMod (H true) θ by ext; simp [mem_preact], Fintype.sum_bool, add_div, add_div, ← e, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]
  have z (b) : markLen (H b) ⊥ θ = matLen (H b).toCols₂ θ := by simp [markLen, matLen, lat]
  simp [z] at a ⊢
  unfold mark at *; linarith [a.1, a.2]

theorem big_le (Y : K.Sub Unit) : matLen (big H 1) θ / θ ≤ markLen (H false) Y θ / θ + markLen (H true) Y θ / θ + 1 - rk Y := by
  have e : Local.opLength (1 : Bool → Bop K) (fun _ => Y) θ / θ = exc (redMod θ ⊤) (redMod θ Y) := by
    rw [← excMod_eq_excess _ _ p, excMod, Local.opLength]; congr 2
    · simp [lat]
    · ext; simp [Local.Lengths.mem_opSol]
  grw [matLen_big_le h (s := 1) (fun _ => norm_one_le) (fun _ => Y) p.le]
  rw [Fintype.sum_bool, add_div, add_div, e, excess_eq_rank_sub_rank_inf₂]; simp; linarith

end

theorem exists_depths : ∃ D : ℕ → ℝ, ∀ n : ℕ, ∃ J : Finset ℕ, (∀ j ∈ J, n ≤ j) ∧ ∀ᶠ k in atTop, 0 < D k ∧ ∀ T ρ, HarnackProperty (4⁻¹ / ℓ ^ k) (discOf half k) (D k) T →
    (∀ j ∈ J, ∀ ζ : Cl, IsPrimitiveRoot ζ (ℓ ^ (k - j)) → ∀ z ∈ discOf half k, ‖z - ζ‖ ≤ (ℓ : ℝ) ^ (-(D k / (1 / (n + 1) * ℓ ^ j))) → T (D k) z ≤ ρ) →
      ∀ z ∈ discOf half k, T (n + 1) z ≤ (1 + 1 / (n + 1)) * ρ := by
  choose J a b using fun n : ℕ => exists_graphs 0 (δ := 4⁻¹) (by simp) n.one_div_pos_of_nat n.cast_add_one_pos n.one_div_pos_of_nat
    (div_le_one_of_le₀ (by simp) (by positivity)) pos_half (eventually_ge_atTop n).frequently
  obtain ⟨D, h⟩ := (eventually_fast fun n => (b n).mono fun _ => (eventually_gt_atTop 0).and).exists
  exact ⟨D, fun n => ⟨_, a n, (h n).mono fun k h => ⟨h.1, fun T ρ t l => h.2 T ρ t fun j m _ _ _ => l j m _⟩⟩⟩

def tiny (k : ℕ) : Set (Roots Cl) := {x | ‖x‖ ^ 2 ≤ (ℓ : ℝ)⁻¹ ∧ ∀ l ≤ k, ‖level l x - 1‖ ≤ (ℓ : ℝ) ^ (-(k * exists_depths.choose k))}

theorem tiny_mem (k) : tiny k ∈ 𝓝 0 := by
  refine Eventually.and ((Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_le_const (inv_pos.2 Leaf.ell_gt_zero))
    ((Set.finite_le_nat k).eventually_all.2 fun l _ => ?_)
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (Real.rpow_pos_of_pos Leaf.ell_gt_zero (-(k * exists_depths.choose k))) Leaf.ell_inv_lt
  filter_upwards [(tendsto_norm_zero.rpow_const_nhds_zero (p := ‖(ℓ : ℚ_[ℓ])⁻¹ ^ l‖⁻¹) (inv_pos.2 (norm_pos_iff.2 (by simp)))).eventually_le_const
    (pow_pos (inv_pos.2 Leaf.ell_gt_zero) (ℓ ^ n))] with x le
  simpa [level] using (Lines.norm_smul_apply fun _ => le).trans h.le

variable [AdicField σ K]

def Mark.Pins (M : Mark (Form K)) (Y : ℕ → K.Sub Unit) (r : ℝ) : Prop := ∀ᶠ c in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ k in atTop, ∀ {θ ζ z}, NearGraph c θ j k ζ z →
  markLen (M.H.map (evalAt k z)) (Y j) θ / θ ≤ r

abbrev Mark.at (M : Mark (Form K)) (k : ℕ) (y : Roots Cl) := M.H.map (evalAt k (level k y))

theorem quarter {y : Roots Cl} (h : ‖y‖ ^ 2 ≤ (ℓ : ℝ)⁻¹) : ‖y‖ ^ 4 ≤ (ℓ : ℝ)⁻¹ := (pow_le_pow_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le (by simp)).trans h

theorem small_add {x y : Roots Cl} (a : ‖x‖ ^ 2 ≤ (ℓ : ℝ)⁻¹) (b : ‖y‖ ^ 2 ≤ (ℓ : ℝ)⁻¹) : ‖x + y‖ ^ 2 ≤ (ℓ : ℝ)⁻¹ := by
  obtain l | l := le_max_iff.1 (IsUltrametricDist.norm_add_le_max x y) <;> grw [l] <;> assumption

theorem exists_level_near {M : Bool → Mark (Form K)} {Y : ℕ → K.Sub Unit} {r : Bool → ℝ} {t} (h : ∀ b, (M b).Pins Y (r b)) (rank : ∀ j, rk (Y j) = t) (p : 0 < θ) (q : 0 < ε) :
    ∃ n, ∀ k (l : Bool → ℕ) (x : Bool → Roots Cl) y, (∀ b, n ≤ l b ∧ l b ≤ k ∧ x b ∈ tiny k) → ‖y‖ ^ 2 ≤ (ℓ : ℝ)⁻¹ →
      dist (mark θ ((M false).at (l false) (x false + y))) (mark θ ((M true).at (l true) (x true + y))) ≤
        ∑ b, (2 * r b + 1 - t - size θ ((M b).at (l b) (x b + y))) + 2 * ε := by
  have zero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨c, h, (c0 : 0 < c)⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  obtain ⟨n, h, lc, lθ, lε⟩ := ((eventually_forall_ge_atTop.2 (eventually_all.2 h)).and ((zero.eventually_le_const c0).and
    (((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).eventually_ge_atTop θ).and
      (((zero.const_add 1).mul_const (r false + r true + 1 - t)).eventually_le_const (u := r false + r true + 1 - t + ε) (by simpa))))).exists
  obtain ⟨J, ge, main⟩ := exists_depths.choose_spec n
  obtain ⟨m, all⟩ := eventually_atTop.1 (main.and ((eventually_level_mem pos_half).and ((eventually_gt_atTop n).and
    (J.eventually_all.2 fun j m => (eventually_ge_atTop j).and (eventually_all.2 (h j (ge j m)))))))
  refine ⟨m, fun k l x y good small => ?_⟩
  obtain ⟨⟨D0, main⟩, mem, nk, -⟩ := all k ((good true).1.trans (good true).2.1)
  have tin (b) := (good b).2.2.2 _ (good b).2.1
  generalize exists_depths.choose k = D at *
  have disc (b) {z} (m : z ∈ discOf half k) := shift_mem (good b).2.1 (quarter (good b).2.2.1) (half_subset m)
  let A (b) : Matrix _ _ (holo K k) := (M b).H.map fun a => ⟨_, shift_mem_holo (good b).2.1 (quarter (good b).2.2.1) (a (l b)).2⟩
  have e (z) : (big A 1).map (·.1 z) = big (fun b => (M b).H.map (evalAt (l b) (level (l b) (x b) * z ^ ℓ ^ (k - l b)))) 1 :=
    map_big ((Pi.evalRingHom _ z).comp (holo K k).subtype) A 1
  replace mem := (mem y).2 ((le_half (norm_nonneg _)).2 small)
  specialize main _ (r false + r true + 1 - t) (harnackProperty_holo (big A 1) D) (fun j mj ζ root z m near => ?_) _ mem
  · have k (b) : NearGraph c D j (l b) (ζ ^ ℓ ^ (k - l b)) (level (l b) (x b) * z ^ ℓ ^ (k - l b)) := by
      have le := ((all _ (good b).1).2.2.2 j mj).1
      have one := norm_of_mem (half_subset m)
      have big : (1 : ℝ) ≤ ℓ ^ j := one_le_pow₀ Leaf.ell_gt.le
      refine ⟨le, D0, root.pow (NeZero.pos _) (by rw [← pow_add, Nat.sub_add_sub_cancel (good b).2.1 le]), disc b m,
        le_trans (b := (ℓ : ℝ) ^ (-(D / (1 / (n + 1) * ℓ ^ j)))) ?_ (by gcongr; exact Leaf.ell_gt.le)⟩
      rw [← sub_add_sub_cancel _ (1 * z ^ ℓ ^ (k - l b)), ← sub_mul, one_mul, ← geom_sum₂_mul]
      refine Zeros.add_le ?_ ?_
      · rw [norm_mul, norm_pow, one, one_pow, mul_one]
        refine (tin b).trans (Real.rpow_le_rpow_of_exponent_le Leaf.ell_gt.le (neg_le_neg ?_))
        grw [← big]; rw [mul_one, div_div_eq_mul_div, div_one, mul_comm]; gcongr; exact_mod_cast nk
      · grw [norm_mul, IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ => by simp [one, root.isOfFinOrder (NeZero.ne _) |>.norm_eq_one], one_mul, near]
    have a (b) := ((all _ (good b).1).2.2.2 j mj).2 b (k b)
    rw [e]; refine (big_le (H := fun b => (M b).H.map (evalAt _ _)) (fun b _ _ => Lines.norm_evalAt (disc b m) _) D0 (Y j)).trans ?_
    linarith [a false, a true, rank j]
  have int (b u v) : ‖(M b).at (l b) (x b + y) u v‖ ≤ 1 := Lines.norm_evalAt (level_mem (quarter (small_add (good b).2.2.1 small)) (l b)) ((M b).H u v)
  simp only [e, fun b => level_pow_sub (good b).2.1 y, ← level_add] at main
  replace main := ((matLen_div_mono (norm_big (H := fun b => (M b).at (l b) (x b + y)) int) p lθ).trans main).trans lε
  rw [dist_marks (H := fun b => (M b).at (l b) (x b + y)) int p, Fintype.sum_bool]; linarith

end SteinbergForms.Sheets.Inside
