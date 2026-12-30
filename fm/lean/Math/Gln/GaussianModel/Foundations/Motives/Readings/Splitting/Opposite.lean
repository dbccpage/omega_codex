import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Limits
import Gln.GaussianModel.Foundations.Sites.Packing
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry

noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology Lin.Sub Lin.Map Function
variable {L L' : Lin} [World L] [World L'] (swaps : (Neutral : Class L).HasSwaps) {X : L.Sub Unit} {ε r : ℝ}
include swaps

theorem exists_across (X Z : L.Sub Unit) (l : rk X * rk Z < r) : ∃ f : End L, Neutral.HasMap f ∧ Injective f ∧ rk (f.preimage X ⊓ Z) ≤ r := by
  obtain ⟨g, i⟩ := exists_indep Z X
  obtain ⟨θ, G, Y, n, -, e, y, d⟩ := swaps g ∅ (by simp) (by simp) X _ (sub_pos.2 l)
  let f : End L := ⟨fun x i => θ.symm (x i), G.relSymm, fun x y => by simp [Lin.Sub.Rel, relSymm, e, funext_iff, Unique.forall_iff, θ.symm_apply_eq]⟩
  have ap x : f x = fun i => θ.symm (x i) := rfl
  have gr : f.graph = G.relSymm := by ext; simp [Lin.Map.mem_graph, ap, relSymm, e, funext_iff, Unique.forall_iff, θ.symm_apply_eq]
  refine ⟨f, by rw [Class.HasMap, gr]; exact Neutral.comap n, θ.symm.injective.comp_left, ?_⟩
  rw [show f.preimage X = Y by ext; simp [ap, y]]
  have := (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl ((excess_inf_right_le Y (perm g X) Z).trans (excess_le_dist₂ ..)))
  rw [i.symm.rk_inf, Emb.rk_eq] at this; linarith

theorem exists_diagonal (l : rk X < r) (n : ℕ) : ∃ Y : L.Sub Unit, Neutral Y ∧ rk Y = 1 / (n + 1) ∧ rk (X ⊓ Y) ≤ r ^ (n + 1) * rk Y := by
  have p := (rk_nonneg X).trans_lt l
  have ex (n : ℕ) : ∃ f : Fin n → End L, (∀ j, Neutral.HasMap (f j) ∧ Injective (f j)) ∧ rk (inter fun j => (f j).preimage X) ≤ r ^ n := by
    induction n with
    | zero => exact ⟨0, by simp, by simpa using rk_le_one _⟩
    | succ n h =>
      obtain ⟨f, h, k⟩ := h
      obtain ⟨g, a, b, c⟩ := exists_across swaps (r := r ^ (n + 1)) X (inter fun j => (f j).preimage X) (by grw [k, pow_succ']; gcongr; simp)
      exact ⟨Fin.cons g f, by simp [Fin.forall_fin_succ, *], le_trans (rk_mono fun x => by simp [Fin.forall_fin_succ]) c⟩
  obtain ⟨f, h, k⟩ := ex (n + 1)
  obtain ⟨S, s, o, o'⟩ := Site.exists_large ((eventually_on X).and (eventually_on (tuple f).range))
  obtain ⟨Φ, P, b, z, φ⟩ := exists_fresh_packing L (Fin (n + 1) × Unit) s
  have e : rk (pack Φ (tuple f).range) = 1 / (n + 1) := by
    rw [P.rk_pack ⟨S, o', φ⟩, rk_image_eq _ _ fun x y e => (h 0).2 (funext fun i => congrFun e (0, i))]; simp
  refine ⟨_, Neutral.pack ⟨b, z⟩ ((Class.HasMap.tuple fun j => (h j).1).image Neutral.top), e, ?_⟩
  have i := P.packs.pack_inf_pow (On.indep_compl o φ).symm (tuple f).range
  rw [pow_unit] at i
  rw [e, inf_comm, ← i, P.rk_pack ⟨S, (On S).inf o' ((On S).pow o), φ⟩, ← image_preimage, mul_one_div]
  refine div_le_div₀ (by positivity) ((rk_image_le ..).trans (le_trans (rk_mono fun x m => ?_) k)) (by positivity) (by simp)
  exact mem_inter.2 fun j => mem_preimage.2 (mem_pow.1 (mem_preimage.1 m) (j, ()))

theorem exists_near_compl (x : Neutral X) (p : 0 < ε) : ∃ Y, Neutral Y ∧ rk (X ⊓ Y) ≤ ε ∧ 1 - ε ≤ rk (X ⊔ Y) := by
  obtain l | l := le_or_gt 1 ε; exact ⟨⊥, by simp, by simp [p.le], le_trans (by simpa) (rk_nonneg _)⟩
  have q := sub_pos.2 l
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one p (sub_lt_self 1 p)
  replace h : (1 - ε) ^ (n + 1) ≤ ε := (pow_le_pow_of_le_one q.le (by linarith) n.le_succ).trans h.le
  have ex (k : ℕ) : ∃ Y, Neutral Y ∧ rk (X ⊓ Y) ≤ ε * rk Y ∧ (1 - ε ≤ rk (X ⊔ Y) ∨ k * ((1 - ε) * (1 / (n + 1))) ≤ rk (X ⊔ Y)) := by
    induction k with
    | zero => exact ⟨⊥, by simp⟩
    | succ k ih =>
      obtain ⟨Y, y, a, b⟩ := ih
      by_cases c : 1 - ε ≤ rk (X ⊔ Y); exact ⟨Y, y, a, .inl c⟩
      obtain ⟨Z, z, e, d⟩ := exists_diagonal swaps (not_le.1 c) n
      replace d := d.trans (mul_le_mul_of_nonneg_right h (rk_nonneg Z))
      have m := rk_sup_add_inf (X ⊔ Y) Z
      rw [sup_assoc] at m
      refine ⟨Y ⊔ Z, Neutral.sup y z, ?_, .inr ?_⟩
      · linarith [rk_sup_add_inf X Y, rk_sup_add_inf X (Y ⊔ Z), mul_le_mul_of_nonneg_left (rk_sup_le Y Z) q.le]
      · rw [← e] at b ⊢; push_cast; linarith [b.resolve_left c]
  obtain ⟨k, g⟩ := exists_lt_nsmul (show 0 < (1 - ε) * (1 / (n + 1)) by positivity) 1
  obtain ⟨Y, y, a, b⟩ := ex k
  exact ⟨Y, y, a.trans (mul_le_of_le_one_right p.le (rk_le_one _)), b.resolve_right fun b => g.not_ge (by simpa using b.trans (rk_le_one _))⟩

theorem exists_near_opposite {y : L.SubspaceFlag} (h : y.In (Neutral ·)) (s : Finset ℚ) (p : 0 < ε) :
    ∃ Z : ℝ → L.Sub Unit, Monotone Z ∧ (∀ t, Neutral (Z t)) ∧ (∀ t, rk (y t ⊓ Z t) ≤ ε) ∧ ∀ t ∈ s, 1 - ε ≤ rk (y t ⊔ Z t) := by
  induction s using Finset.induction_on_max generalizing ε with
  | empty => exact ⟨⊥, monotone_const, by simp [p.le]⟩
  | insert a s lt ih =>
    obtain ⟨Z, m, n, i, u⟩ := ih (half_pos p)
    obtain ⟨C, c, i', u'⟩ := exists_near_compl swaps (Neutral.sup (h a) (n a)) (half_pos p)
    have e := rk_sup_add_inf (y a ⊔ Z a) C
    rw [sup_assoc] at e u'
    refine ⟨fun t => if t < a then Z t else Z a ⊔ C, fun s t l => ?_, fun t => ?_, fun t => ?_, Finset.forall_mem_insert .. |>.2 ⟨?_, fun t k => ?_⟩⟩ <;> dsimp only
    · split_ifs with b c; exacts [m l, le_sup_of_le_left (m b.le), by linarith, le_rfl]
    · split; exacts [n t, Neutral.sup (n a) c]
    · split_ifs with l; linarith [i t]
      grw [y.step_le (not_lt.1 l)]
      linarith [rk_sup_add_inf (y a) (Z a ⊔ C), rk_sup_add_inf (y a) (Z a), rk_sup_le (Z a) C, i a]
    · simp; linarith
    · simp [lt t k]; linarith [u t k]

theorem exists_opposite (Λ : Limit.Power L L') {y : ℕ → L.SubspaceFlag} {w} (t : (toLim Λ.toEquivariantLimit).Tends y w) (U : Flag.UnifSq (hyperfilter ℕ) y)
    (h : ∀ n, (y n).In (Neutral ·)) : ∃ z : L'.SubspaceFlag, w + z = 0 ∧ z.In (Neutral ·) ∧ ∃ S : Set Site, S.Countable ∧ z.In (On S ·) := by
  obtain ⟨Y, lim, near⟩ := t
  obtain ⟨s, ts⟩ := exists_seq_tendsto (atTop : Filter (Finset ℚ))
  choose Z m k i u using fun n => exists_near_opposite swaps (h n) (s n) (Nat.one_div_pos_of_nat (n := n))
  have ex t : ∃ V, Λ.To (Z · t) V := let ⟨_, s, o⟩ := exists_on_family (Z · t); exists_to Λ.toEquivariantLimit s o (k · t)
  choose V v using ex
  have mono : Monotone V := fun a b l => (v a).le (v b) (m · l)
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have inf t : Y t ⊓ V t = ⊥ := rk_eq_zero.1 (tendsto_nhds_unique (Λ.tendsto_rk (Λ.to_inf (lim t) (v t))) (squeeze_zero (by simp) (i · t) zero))
  have sup (t : ℚ) : Y t ⊔ V t = ⊤ := eq_of_le_of_rk_le le_top <| by
    simpa using le_of_tendsto_of_tendsto (zero.const_sub 1) (Limit.To.sup (lim t) (v t)).tendsto_rk
      (((ts.mono_left Nat.hyperfilter_le_atTop).eventually_ge_atTop {t}).mono fun n l => u n t (by simpa using l))
  have r (t : ℚ) : rk (V t) = 1 - rk (Y t) := by have := rk_sup_add_inf (Y t) (V t); simp [inf, sup] at this; linarith
  have T := Flag.Lim.tame lim U
  have n := Flag.near_reg (Y := fun t => V (-t)) ⟨fun _ _ l => mono (neg_le_neg l), T.summable.congr fun k => by
    have a := r k; have b := r (-k); push_cast at a b; simp [Flag.tails, a, b, add_comm]⟩
  refine ⟨_, Flag.add_eq_zero_iff_steps.2 ⟨fun a b l => ?_, fun a b l => ?_⟩, n.isIn (closed_neutral _) fun t => neutral_of_to (v _) (k · _), ?_⟩
  · exact le_bot_iff.1 ((inf_le_inf (near (s := -((b - a) / 2)) (by linarith)).1 (n (s := (b - a) / 2) (by linarith)).1).trans (inf _).le)
  · obtain ⟨t, c, d⟩ := exists_rat_btwn (lt_neg_iff_add_neg.2 l)
    exact top_le_iff.1 ((sup t).ge.trans (sup_le_sup (near c).2 (by simpa using (n (lt_neg.1 d)).2)))
  · exact Flag.exists_sites _

end GaussianFoundations.Motives.Split
