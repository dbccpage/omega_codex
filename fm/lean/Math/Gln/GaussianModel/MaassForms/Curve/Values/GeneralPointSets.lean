import Gln.GaussianModel.MaassForms.Curve.Values.ConstantExtension

noncomputable section

namespace Maass.Values

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Curve

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {D E : Divisor G P} {α ψ : Profile G} {A B S X Y : Ω.Sub ι} {w w' ε : ℝ} {x y : P}

variable [IsRich Ω] (v : C.Var)

theorem jets_le {μ : ℝ} : T.jets E S X ≤ ε * μ ↔ exc S (T.mark E X) ≤ T.unit * μ * ε := by
  rw [Frame.jets, div_le_iff₀' T.unit_pos, mul_assoc, mul_comm μ]

theorem jets_Γ_val_sub (a : v.field A) (p : 0 < ε) : ∀ᶠ α in thin G, ∀ T ∈ v.frames, On T.sitesᶜ A → ∀ E y,
    (T.sub E).jets (α.about y) (v.Γ T A ⊓ (T.K E).pow ι) (val v y A) ≤ ε * α.mass := by
  obtain ⟨b⟩ := exists_big C
  filter_upwards [eventually_excess_mark_rational_le b.u (b.field (b.σ v A)) p] with α h T m o E y
  rw [jets_le, ← b.e.emb.excess_hom_eq, ← b.Γ_sub m ⟨a, o⟩]
  simpa [Frame.mark, ← b.e.K_push m.1, b.val_eq a, b.e.unit_eq m.1]
    using h _ (Ground.sub_mem (b.mem m.1) (b.div E)) (b.dom m ⟨a, o⟩).2 _ (b.rational y)

theorem eventually_excess_mark_val_le (a : v.field A) (p : 0 < ε) : ∀ᶠ α in thin G, ∀ T ∈ v.frames, On T.sitesᶜ A → ∀ y,
    exc (v.Γ T A) (T.mark (α.about y) (val v y A)) ≤ T.unit * α.mass * ε := (jets_Γ_val_sub v a p).mono fun α h T m o y => by
  simpa only [T.sub_zero, inf_of_le_left (v.Γ_le T A), jets_le] using h T m o 0 y

theorem dist_Γ_val (a : v.Subbundle₃ A) (p : 0 < ε) : ∃ W, ∀ᶠ α in thin G, ∀ T ∈ v.frames, W ≤ T.width → On T.sitesᶜ A → ∀ y,
    dist (v.Γ T A ⊔ (T.K (α.about y)).pow ι) (T.mark (α.about y) (val v y A)) ≤ ε * T.unit * α.mass := by
  have q : 0 < ε / 3 := by positivity
  obtain ⟨W, s⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and (eventually_slope v a q))
  refine ⟨W, ((eventually_excess_mark_val_le v a.1 q).and (thin_Ioo one_pos)).mono fun α ⟨h, lo, hi⟩ T m w o y => ?_⟩
  have l := hi.le.trans (s _ w).1
  have c := counts v y m ⟨a.1, o⟩ α
  rw [exc, rk_pow, T.rk_K_of_le (by simpa), α.mass_about] at c
  rw [dist_eq_two_mul_excess, excess_sup_eq_of_le (le_mark ..), T.rk_mark ((val v y).on a.1 o) (by simpa), α.mass_about, (val v y).rk_eq a.1]
  have u := T.unit_pos
  linear_combination 2 * h T m o y - c + T.unit * (s _ w).2 _ ⟨lo.le, l⟩

theorem dist_solutions_sections_le (m : T ∈ v.frames) (a : v.dom T A) (p : 0 < ε) : ∃ M : ℝ, ∀ M', ∀ᶠ α in thin G, ∀ s : Finset P,
    (s : Set P).PairwiseDisjoint α.about → (s.card * α.mass : ℝ) ∈ Set.Icc M M' → dist (sol T α s (val v · A)) (v.Γ T A) ≤ ε := by
  obtain ⟨b⟩ := exists_big C
  have u := T.unit_pos
  obtain ⟨M, -, h⟩ := rk_sol_le_unit_mul_h0_add b.u (b.field (b.σ v A)) T.width (show 0 < ε / 3 / T.unit by positivity)
  refine ⟨M, fun M' => ?_⟩
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) (T.unit * M')
  filter_upwards [h, eventually_excess_mark_val_le v a.1 q] with α h k s d ⟨lo, hi⟩
  replace h := h (s.map ⟨_, b.e.injective⟩) (Finset.forall_mem_map.2 fun y _ => b.rational y) (by
    rw [Finset.coe_map]
    refine Set.Pairwise.image (d.mono' fun y z h => disjoint_iff.2 ?_)
    simpa using congrArg (Divisor.push b.e.pt b.e.injective) h.eq_bot) (by simpa) _ (b.mem m.1) (b.e.width_eq m.1) (b.dom m a).2
  rw [show sol _ α _ _ = b.e.emb (sol T α s (val v · A)) by simp [sol, comp_def, b.val_eq a.1, b.mark m.1, b.e.K_zero m.1], b.e.emb.rk_eq,
    b.e.unit_eq m.1, mul_add, b.h0_eq a.1, ← v.rk_Γ m a, mul_div_cancel₀ _ u.ne'] at h
  replace k := (excess_sol_le (v.Γ_le T A) α s _).trans (s.sum_le_card_nsmul _ _ fun y _ => k T m a.2 y)
  rw [nsmul_eq_mul] at k
  rw [dist_comm, dist_eq_two_mul_excess]
  linear_combination h + 2 * (k + small + T.unit * η * hi)

theorem excess_mark_pt_le_of_far_points {r : ℝ} (m : T ∈ v.frames) (a : v.dom T A) (c : v.const S) (h : ∃ᶠ y in far G P, exc S (T.mark (α.about y) (val v y A)) ≤ r) :
    exc S (T.mark (α.about v.pt) A) ≤ r := isClosed_Iic.mem_of_frequently_of_tendsto h (tendsto_excess_mark v m a c α)

theorem le_Γ_of_const (m : T ∈ v.frames) (a : v.dom T A) (c : v.const S) (l : S ≤ (T.K 0).pow ι)
    (h : ∀ η > 0, ∃ᶠ α in thin G, ∃ᶠ y in far G P, exc S (T.mark (α.about y) (val v y A)) ≤ T.unit * α.mass * η) : S ≤ v.Γ T A := by
  refine excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_))
  obtain ⟨η, q, k⟩ := v.excess_sections_le₂ m a p
  obtain ⟨α, h, k⟩ := ((h η q).and_eventually k).exists
  exact k S c l (jets_le.2 (excess_mark_pt_le_of_far_points v m a c h))

theorem le_Γ_of_val (m : T ∈ v.frames) (a : v.dom T A) (l : S ≤ (T.K 0).pow ι)
    (h : ∀ η > 0, ∃ᶠ α in thin G, ∃ᶠ y in far G P, T.jets (α.about y) S (val v y A) ≤ η * α.mass) : S ≤ v.Γ T A := by
  obtain ⟨b⟩ := exists_big C
  rw [← b.e.emb.le_iff, ← b.Γ_eq m a]
  refine le_Γ_of_const b.u (b.mem m.1) (b.dom m a) (b.const S) ((b.le_pow m.1).2 l) fun η q => (h η q).mono fun α h => b.tendsto.frequently ?_
  simpa only [jets_le, b.val_eq a.1, b.mark m.1, b.e.emb.excess_hom_eq, b.e.unit_eq m.1] using h

def supremumExcess (A X : Ω.Sub ι) : ℝ := ⨆ y, exc (val v y A) X

theorem excess_le_supremumExcess (A X : Ω.Sub ι) (y) : exc (val v y A) X ≤ supremumExcess v A X :=
  le_ciSup (f := fun y => exc (val v y A) X) ⟨Nat.card ι, Set.forall_mem_range.2 fun _ => (excess_le_rk₂ ..).trans (rk_le_card _)⟩ y

variable {v} in
theorem Big.tendsto_excess₂ (b : Big C) (a : v.field A) (X) : Tendsto (fun y => exc (val v y A) X) (far G P) (𝓝 (exc (b.σ v A) (b.e.emb X))) := by
  simpa only [comp_def, b.val_eq a, (isVal b.u _).1.eq (b.const X), b.e.emb.excess_hom_eq]
    using (Values.tendsto_excess₂ b.u (b.field (b.σ v A)) (b.field (b.e.emb X))).comp b.tendsto

variable {v} in
theorem Big.supremumExcess_eq (b : Big C) (a : v.field A) (X) : supremumExcess v A X = exc (b.σ v A) (b.e.emb X) := by
  have := Points.nonempty G (P := P)
  refine le_antisymm (ciSup_le fun y => ?_) (le_of_tendsto' (b.tendsto_excess₂ a X) (excess_le_supremumExcess v A X))
  simpa only [b.val_eq a, (isVal b.u _).1.eq (b.const X), b.e.emb.excess_hom_eq] using (val b.u (b.e.pt y)).exc_value_le₂ (b.field (b.σ v A)) (b.field (b.e.emb X))

theorem tendsto_farExc (a : v.field A) (X) : Tendsto (fun y => exc (val v y A) X) (far G P) (𝓝 (supremumExcess v A X)) :=
  (exists_big C).elim fun b => b.supremumExcess_eq a X ▸ b.tendsto_excess₂ a X

theorem excess_val_le_add (a : v.field A) (b : v.field B) (X y) : exc (val v y A) X ≤ exc A B + exc (val v y B) X := by
  grw [← (val v y).exc_value_le₂ a b, ← excess_triangle₄]

theorem supremumExcess_le_add (a : v.field A) (b : v.field B) (X) : supremumExcess v A X ≤ exc A B + supremumExcess v B X :=
  le_of_tendsto_of_tendsto' (tendsto_farExc v a X) ((tendsto_farExc v b X).const_add _) (excess_val_le_add v a b X)

theorem width_mul_excess_sub_sections_mem_Icc (m : T ∈ v.frames) (p : 0 ≤ T.width) (a : v.dom T A) (c : v.const X) (o : On T.sitesᶜ X) :
    T.width * exc A X - exc (v.Γ T A) X / T.unit ∈ Set.Icc 0 (T.width * rk A - v.h0 A T.width) := by
  have x : v.dom T X := ⟨v.const_le c, o⟩
  rw [← excess_inf_eq_of_le (v.Γ_le T A), ← v.Γ_const m c o, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← v.Γ_inf m a x, v.rk_Γ m a, v.rk_Γ m (Class.inf _ a x), ← mul_sub,
    mul_div_cancel_left₀ _ T.unit_pos.ne']
  have s := v.h0_sup_inf a.1 x.1 T.width
  rw [v.h0_const c, max_eq_left p] at s
  exact ⟨by linear_combination s + h0_le v (v.field.sup a.1 x.1) p + T.width * rk_sup_add_inf A X, by linarith [h0_le v (v.field.inf a.1 x.1) p]⟩

theorem supremumExcess_sub_excess_mem (m : T ∈ v.frames) (p : 0 ≤ T.width) (a : v.Subbundle₃ A) (o : On T.sitesᶜ A) (o' : On T.sitesᶜ X) :
    T.width * supremumExcess v A X - exc (v.Γ T A) X / T.unit ∈ Set.Icc 0 (v.ht A) := by
  obtain ⟨b⟩ := exists_big C
  have := width_mul_excess_sub_sections_mem_Icc b.u (b.mem m.1) (b.e.width_eq m.1 ▸ p) (b.dom m ⟨a.1, o⟩) (b.const X) (b.e.sites_eq m.1 ▸ b.e.emb.on o')
  rw [← b.supremumExcess_eq a.1, b.Γ_eq m ⟨a.1, o⟩, b.e.emb.excess_hom_eq, b.e.width_eq m.1, b.e.unit_eq m.1, b.h0_eq a.1, (b.σ v).rk_eq a.1] at this
  exact ⟨this.1, this.2.trans (v.le_ht a _)⟩

theorem sum_farExc (a : v.Subbundle₃ A) (p : 0 < ε) : ∀ᶠ α in thin G, ∀ s : Finset P, (s : Set P).PairwiseDisjoint α.about → ∀ X,
    α.mass * ∑ y ∈ s, (supremumExcess v A X - exc (val v y A) X - ε) ≤ v.ht A := (eventually_excess_mark_val_le v a.1 p).mono fun α h s d X => by
  obtain ⟨T, m, e, o, x⟩ := exists_off v.toGround (s.card * α.mass) A X
  have q : 0 ≤ T.width := e ▸ mul_nonneg s.card.cast_nonneg α.mass_nonneg
  have z : X ⊓ (T.K 0).pow ι = sol T α s fun _ => X := eq_of_le_of_rk_le (le_inf inf_le_right (Finset.le_inf fun _ _ => le_sup_right))
    ((rk_sol_le d e (fun _ _ => x) fun _ => rfl).trans_eq (by rw [rk_inf_pow (indep_K x 0), T.rk_K_of_le (by simpa)]; simp [mul_comm]))
  have k : exc (v.Γ T A) X / T.unit ≤ α.mass * ∑ y ∈ s, (exc (val v y A) X + ε) := by
    rw [div_le_iff₀' T.unit_pos, ← excess_inf_eq_of_le (v.Γ_le T A), z, ← mul_assoc, Finset.mul_sum]
    refine (excess_sol_le (v.Γ_le ..) ..).trans (Finset.sum_le_sum fun y _ => ?_)
    grw [excess_mark_le ((val v y).on a.1 o) x, h T m o y, α.mass_about]; linarith
  have := (supremumExcess_sub_excess_mem v m q a o x).2
  simp only [sub_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, e] at this ⊢
  linarith

theorem exists_sample (a : v.field A) (p : 0 < ε) {q : P → Prop} (h : ∃ᶠ y in far G P, q y) : ∃ s : Finset P, s.Nonempty ∧ (∀ y ∈ s, q y) ∧
    ∀ X, supremumExcess v A X - ε ≤ (∑ y ∈ s, exc (val v y A) X) / s.card := by
  replace p : 0 < ε / 3 := by positivity
  obtain ⟨B, b, near⟩ := v.exists_subbundle_dist_lt₃ a p
  obtain ⟨α, pos, k⟩ := (thin_mass_pos.and (sum_farExc v b p)).exists
  obtain ⟨n, big⟩ := exists_lt_nsmul (mul_pos pos p) (v.ht B)
  obtain ⟨s, rfl, h, d⟩ := exists_cells pos h n
  have n : s.Nonempty := s.eq_empty_or_nonempty.resolve_left fun e => big.not_ge (by simpa [e] using v.ht_nonneg b)
  refine ⟨s, n, h, fun X => (le_div_iff₀ (by simpa)).2 (le_of_mul_le_mul_left ?_ pos)⟩
  have l : ∑ y ∈ s, (supremumExcess v A X - 2 * (ε / 3) - exc (val v y A) X) ≤ ∑ y ∈ s, (supremumExcess v B X - exc (val v y B) X - ε / 3) :=
    Finset.sum_le_sum fun y _ => by linarith [supremumExcess_le_add v a b.1 X, excess_val_le_add v b.1 a X y, dist_eq_excess_add_excess A B]
  rw [Finset.sum_sub_distrib, Finset.sum_const] at l
  rw [nsmul_eq_mul] at l big
  linear_combination α.mass * l + k s d X + big

end Maass.Values
