import Gln.GaussianModel.MaassForms.Curve.Values.RationalPoints

noncomputable section

namespace Maass.Values

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Curve

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {D E : Divisor G P} {α ψ : Profile G} {A B S X Y : Ω.Sub ι} {w w' ε : ℝ} {x y : P}

theorem exists_cells (p : 0 < α.mass) {q : P → Prop} (h : ∃ᶠ y in far G P, q y) (n : ℕ) :
    ∃ s : Finset P, s.card = n ∧ (∀ y ∈ s, q y) ∧ (s : Set P).PairwiseDisjoint α.about := by
  obtain ⟨y, r, d⟩ := α.exists_disjoint_cells h
  have i : Injective y := fun i j e => by_contra fun n => p.ne' (by simpa using congrArg Divisor.mass (show α.about (y j) = 0 by simpa [e] using d n))
  obtain ⟨s, l, e⟩ := (Set.infinite_range_of_injective i).exists_subset_card_eq n
  exact ⟨s, e, fun _ m => (l m).elim fun n e => e ▸ r n, (Pairwise.range_pairwise (r := Disjoint on α.about) d).mono l⟩

theorem field_mark (v : C.Var) (m : T ∈ v.frames) (a : v.field A) (α : Profile G) : v.field (T.mark (α.about v.pt) A) :=
  v.field.sup (v.field.pow (v.field_K m α)) (v.field.inf a (v.field.pow (v.const_le (Ground.const_K_zero m))))

variable {v : C.Var}

theorem IsVal.mark {p} (h : IsVal v y p) (m : T ∈ v.frames) (a : v.dom T A) (α : Profile G) :
    p (T.mark (α.about v.pt) A) = T.mark (α.about y) (p A) := by
  have c := Ground.const_K_zero m
  rw [Frame.mark, p.map_layer_pow a.1 (v.const_le c) (v.field_K m α) (indep_K a.2 _) (indep_K a.2 _) (T.K_le _), h.1.eq c, h.2 T m]; rfl

theorem IsVal.excess_mark_le_mark {p} (h : IsVal v y p) (m : T ∈ v.frames) (a : v.dom T A) (c : v.const S) (α : Profile G) :
    exc S (T.mark (α.about y) (p A)) ≤ exc S (T.mark (α.about v.pt) A) := by
  simpa only [h.1.eq c, h.mark m a] using p.exc_value_le₂ (v.const_le c) (field_mark v m a.1 α)

variable (v)

theorem eventually_excess_mark_pt_le (m : T ∈ v.frames) (a : v.dom T A) (p : 0 < ε) :
    ∀ᶠ α in thin G, exc (v.Γ T A) (T.mark (α.about v.pt) A) ≤ T.unit * α.mass * ε := by
  filter_upwards [(v.tendsto_jets_Γ m a).eventually_le_const p, thin_mass_pos] with α h q
  rwa [Frame.jets, div_div, div_le_iff₀' (mul_pos T.unit_pos q)] at h

theorem cost_eventually_thin_rational_le_mass_mul (a : v.field A) (p : 0 < ε) : ∀ᶠ α in thin G, ∀ y, v.Rational y → ∀ w, cost v A (α.about y) (val v y A) w ≤ α.mass * ε := by
  have b : BddAbove (.range fun w => v.h0 A (w + 1) - v.h0 A w) :=
    ⟨rk A, Set.forall_mem_range.2 fun w => by linarith [v.h0_le_add a (lt_add_one w).le]⟩
  obtain ⟨t, near⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ w, v.h0 A (w + 1) - v.h0 A w) (half_pos p))
  obtain ⟨T, m, e, o, -⟩ := exists_off v.toGround (t + 2) A A
  filter_upwards [eventually_excess_mark_pt_le v m ⟨a, o⟩ (half_pos p), thin_Ioo one_pos] with α h ⟨q, l⟩ y r w
  replace h := ((isVal_rational r).excess_mark_le_mark m ⟨a, o⟩ (v.const_Γ T A) α).trans h
  rw [excess_sections_mark_eq_unit_mul v m ⟨a, o⟩ (r.div α) (const_val r a) ((val v y).on a o), mul_assoc, mul_le_mul_iff_right₀ T.unit_pos, e] at h
  obtain k | k := le_total w (t + 2) <;> obtain ⟨lo, hi⟩ := cost_h0_sub_mono v a (r.div α) (const_val r a) k
  · linarith [mul_pos q p]
  have s {x y z : ℝ} := (v.convexOn_h0 a).slope_mono_adjacent (x := x) (y := y) (z := z) trivial trivial
  have c := s (sub_lt_self w q) (lt_add_one w)
  have i : t + 1 < t + 2 - α.mass := by linarith
  have d := (s (lt_add_one t) i).trans (s i (sub_lt_self _ q))
  simp only [sub_sub_cancel, add_sub_cancel_left, div_one] at c d
  rw [Divisor.mass_about] at hi
  linarith [(div_le_iff₀ q).1 (c.trans (le_ciSup b w)), (le_div_iff₀ q).1 (near.le.trans d)]

theorem eventually_excess_mark_rational_le (a : v.field A) (p : 0 < ε) : ∀ᶠ α in thin G, ∀ T ∈ v.frames, On T.sitesᶜ A → ∀ y, v.Rational y →
    exc (v.Γ T A) (T.mark (α.about y) (val v y A)) ≤ T.unit * α.mass * ε := (cost_eventually_thin_rational_le_mass_mul v a p).mono fun α h T m o y r => by
  rw [excess_sections_mark_eq_unit_mul v m ⟨a, o⟩ (r.div α) (const_val r a) ((val v y).on a o), mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y r _) T.unit_pos.le

theorem rk_sol_le_unit_mul_h0_add (a : v.field A) (w : ℝ) (p : 0 < ε) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ α in thin G, ∀ s : Finset P, (∀ y ∈ s, v.Rational y) →
    (s : Set P).PairwiseDisjoint α.about → M ≤ s.card * α.mass → ∀ T ∈ v.frames, T.width = w → On T.sitesᶜ A →
      rk (sol T α s (val v · A)) ≤ T.unit * (v.h0 A w + ε) := by
  obtain ⟨δ, q, semi⟩ := v.h0_le_add_of_excess_le a w p
  have q' : 0 < δ / 3 := by positivity
  obtain ⟨B, b, near⟩ := v.exists_subbundle_dist_lt₃ a q'
  refine ⟨max 1 (max w ((|w| * Nat.card ι + v.ht B) / (δ / 3))), by positivity, (eventually_excess_mark_rational_le v b.1 q').mono fun α h s r d big T m e o => ?_⟩
  rw [max_le_iff, max_le_iff, div_le_iff₀ q'] at big
  let N : Marking Ω G P ι := (fun y => (α.about y, val v y A)) '' s
  have k : v.IsMarking N := ⟨s.finite_toSet.image _, Set.forall_mem_image.2 fun y m => (r y m).div α, Set.forall_mem_image.2 fun y m => const_val (r y m) a⟩
  have count {T : Frame Ω G P} (m : T ∈ v.frames) (o : On T.sitesᶜ A) {X} (x : v.dom T X) :
      rk (v.Γ T X ⊓ sol T α s (val v · A)) = T.unit * v.h0m N X T.width := by
    rw [← v.rk_Γ_marks k m (Set.forall_mem_image.2 fun y _ => (val v y).on a o) x, Frame.marks, iInf_image, sol, Finset.inf_eq_iInf]; rfl
  have t := v.field.top (ι := ι)
  have x := (v.bdl_stepm_of_field k t w).1
  suffices exc (v.markedStep N ⊤ w) A ≤ δ by
    have := count m o (Class.top _)
    rw [v.Γ_const m v.const.top (On _).top, top_inf_eq, sol, inf_left_idem, e, ← v.h0m_stepm_of_le k t le_rfl] at this
    have u := T.unit_pos
    grw [sol, this, v.h0m_mono k x x N.empty_subset le_rfl, v.h0m_empty, semi _ x ‹_›]
  obtain ⟨U, m, e, o, o'⟩ := exists_off v.toGround (s.card * α.mass) A B
  have ox := v.on_stepm k t (On U.sitesᶜ).top (Set.forall_mem_image.2 fun y _ => (val v y).on a o) w
  have h₀ := (v.h0m_nonneg ..).trans_eq (v.h0m_stepm_of_ge k t (le_refl w))
  have h₁ := count m o ⟨x, ox⟩
  rw [← e] at big
  rw [v.h0m_stepm_of_ge k t big.2.1] at h₁
  generalize v.markedStep N ⊤ w = X at *
  have u := U.unit_pos; have := α.mass_nonneg
  have h₂ := rk_sol_le d e (fun y _ => (val v y).on a o) fun y => (val v y).rk_eq a
  have h₃ : exc (v.Γ U B) (sol U α s (val v · A)) ≤ U.unit * U.width * (δ / 3 + exc B A) := by
    refine (excess_sol_le (v.Γ_le ..) ..).trans ((s.sum_le_card_nsmul _ (U.unit * α.mass * (δ / 3 + exc B A)) fun y i => ?_).trans_eq (by rw [e]; ring))
    grw [excess_mark_le ((val v y).on b.1 o') ((val v y).on a o), h U m o' y (r y i), Divisor.mass_about, (val v y).exc_value_le₂ b.1 a, mul_add]
  generalize sol U α s (val v · A) = S at h₁ h₂ h₃
  have h₄ : rk (v.Γ U X ⊓ S ⊓ v.Γ U B) ≤ U.unit * (U.width * rk (X ⊓ B)) := by
    grw [inf_le_left (b := S), ← v.Γ_inf m ⟨x, ox⟩ ⟨b.1, o'⟩, v.rk_Γ m (Class.inf _ ⟨x, ox⟩ ⟨b.1, o'⟩), h0_le v (v.field.inf x b.1) (by linarith)]
  have h₅ := excess_mono₃ (inf_le_right (a := v.Γ U X) (b := S)) (le_refl (v.Γ U B))
  rw [excess_eq_rank_sub_rank_inf₂, excess_swap₂ _ S, v.rk_Γ m ⟨b.1, o'⟩] at h₅
  have h₆ : w * rk X ≤ |w| * Nat.card ι := mul_le_mul (le_abs_self w) (rk_le_card X) (rk_nonneg X) (abs_nonneg w)
  have : exc X B ≤ δ / 3 + δ / 3 + exc A B := le_of_mul_le_mul_left (a := U.unit * U.width) (by
    rw [excess_eq_rank_sub_rank_inf₂, excess_swap₂ B A]; linear_combination -h₁ + h₂ + h₃ + h₄ + h₅ + U.unit * (h₀ + h₆ + big.2.2 + v.le_ht b U.width)) (mul_pos u (by linarith))
  linarith [excess_triangle₄ X B A, dist_eq_excess_add_excess A B]

theorem rk_le_of_follows (a : v.field A) (w : ℝ) (p : 0 < ε) : ∃ η > 0, ∀ T ∈ v.frames, T.width = w → On T.sitesᶜ A → ∀ S ≤ (T.K 0).pow ι,
    (∃ᶠ α in thin G, ∀ y, v.Rational y → exc S (T.mark (α.about y) (val v y A)) ≤ T.unit * α.mass * η) → rk S ≤ T.unit * (v.h0 A w + ε) := by
  obtain ⟨M, q, h⟩ := rk_sol_le_unit_mul_h0_add v a w (half_pos p)
  refine ⟨ε / 2 / (M + 1), by positivity, fun T m e o S l f => ?_⟩
  obtain ⟨α, f, h, lo, hi⟩ := (f.and_eventually (h.and (thin_Ioo one_pos))).exists
  obtain ⟨s, card, r, d⟩ := exists_cells lo (frequently_rational v.toGround) ⌈M / α.mass⌉₊
  have u := T.unit_pos
  grw [rk_le_rk_add_excess S (sol T α s (val v · A)), h s r d
    (card ▸ (div_le_iff₀ lo).1 (Nat.le_ceil _)) T m e o, excess_sol_le l, s.sum_le_card_nsmul _ _ fun y m => f y (r y m), card, nsmul_eq_mul,
    (Nat.ceil_lt_add_one (div_pos q lo).le).le, div_add_one lo.ne', show (M + α.mass) / α.mass ≤ (M + 1) / α.mass by gcongr]
  exact le_of_eq (by field_simp; ring)

end Maass.Values
