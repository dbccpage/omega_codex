import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.Superharmonic

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Set Polynomial

variable [SteinbergRankThree.Datum] {a b x y : Cl} {r : ℝ} {p : Cl → Prop}

theorem one_lt_l : (1 : ℝ) < ℓ := mod_cast one_lt_ell
theorem l_pos : (0 : ℝ) < ℓ := one_pos.trans one_lt_l
theorem l_ne : (ℓ : Cl) ≠ 0 := mod_cast (Fact.out : ℓ.Prime).ne_zero
theorem norm_l_lt : ‖(ℓ : Cl)‖ < 1 := norm_ell.trans_lt (inv_lt_one_of_one_lt₀ one_lt_l)

theorem ultrametric_norm_add_le₇ (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le h k)
theorem ultrametric_norm_add_lt₈ (h : ‖x‖ < r) (k : ‖y‖ < r) : ‖x + y‖ < r := (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h k)
theorem ultrametric_norm_sub_le₇ (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := sub_eq_add_neg x y ▸ ultrametric_norm_add_le₇ h (by rwa [norm_neg])
theorem ultrametric_norm_sub_lt₆ (h : ‖x‖ < r) (k : ‖y‖ < r) : ‖x - y‖ < r := sub_eq_add_neg x y ▸ ultrametric_norm_add_lt₈ h (by rwa [norm_neg])
theorem ultrametric_norm_add_eq (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]
theorem ultrametric_norm_sub_eq (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := sub_eq_add_neg x y ▸ ultrametric_norm_add_eq (by rwa [norm_neg])
theorem norm_eq_of_lt (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by simpa using ultrametric_norm_add_eq h
theorem ultrametric_norm_sum_le₈ {ι : Type*} {s : Finset ι} {f : ι → Cl} (h : ∀ i ∈ s, ‖f i‖ ≤ r) (p : 0 ≤ r := by positivity) : ‖∑ i ∈ s, f i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p h

theorem gauss_sub (h : ‖a‖ ≤ 1) : ∀ᶠ t in gaussPoint, ‖t - a‖ = 1 := mem_iInf_of_mem a (mem_iInf_of_mem h (mem_principal_self _))
theorem gauss_norm : ∀ᶠ t in gaussPoint, ‖t‖ = 1 := by simpa using gauss_sub (a := 0) (by simp)

theorem tendsto_gauss_iff {α : Type*} {l : Filter α} {f : α → Cl} : Tendsto f l gaussPoint ↔ ∀ a, ‖a‖ ≤ 1 → ∀ᶠ t in l, ‖f t - a‖ = 1 := by
  simp [gaussPoint]

theorem gauss_affine (a b : Cl) : ∀ᶠ t in gaussPoint, ‖a + b * t‖ = max ‖a‖ ‖b‖ := by
  obtain rfl | n := eq_or_ne b 0
  · simp
  obtain l | l := le_or_gt ‖a‖ ‖b‖
  · filter_upwards [gauss_sub (a := -(a / b)) (by simpa using div_le_one_of_le₀ l (norm_nonneg _))] with t h
    rw [max_eq_right l, ← mul_one ‖b‖, ← h, ← norm_mul]; congr 1; field_simp; ring
  · filter_upwards [gauss_norm] with t h
    rw [max_eq_left l.le, ultrametric_norm_add_eq (by simpa [h])]

theorem tendsto_affine (h : ‖a‖ ≤ 1) (k : ‖b‖ = 1) : Tendsto (a + b * ·) gaussPoint gaussPoint :=
  tendsto_gauss_iff.2 fun c l => (gauss_affine (a - c) b).mono fun t e => by rw [add_sub_right_comm, e, k, max_eq_right (ultrametric_norm_sub_le₇ h l)]

theorem tendsto_shift (h : ‖a‖ ≤ 1) : Tendsto (a + ·) gaussPoint gaussPoint := by simpa using tendsto_affine h norm_one

theorem tendsto_nodes {x : ℕ → Cl} (h : ∀ j, ‖x j‖ ≤ 1) (k : ∀ i j, i ≠ j → ‖x i - x j‖ = 1) : Tendsto x atTop gaussPoint := by
  refine tendsto_gauss_iff.2 fun a l => ?_
  rw [← Nat.cofinite_eq_atTop]
  refine Set.Subsingleton.finite fun i p j q => by_contra fun n => (k i j n).not_lt ?_
  simpa using ultrametric_norm_sub_lt₆ ((ultrametric_norm_sub_le₇ (h i) l).lt_of_ne p) ((ultrametric_norm_sub_le₇ (h j) l).lt_of_ne q)

theorem gauss_nodes (h : ∀ᶠ t in gaussPoint, p t) : ∃ x : ℕ → Cl, (∀ j, p (x j)) ∧ ∀ i j, i ≠ j → ‖x i - x j‖ = 1 := by
  obtain ⟨x, l, k⟩ := exists_nodes
  replace k (i j n) : ‖x i - x j‖ = 1 := congrArg NNReal.toReal (k i j n)
  obtain ⟨n, h⟩ := eventually_atTop.1 ((tendsto_nodes l k).eventually h)
  exact ⟨fun j => x (j + n), fun j => h _ (by omega), fun i j _ => k _ _ (by omega)⟩

instance : gaussPoint.NeBot := ⟨fun e => let ⟨_, h, _⟩ := gauss_nodes (p := fun _ => False) (e ▸ eventually_bot); h 0⟩

theorem gauss_class (h : ∀ᶠ t in gaussPoint, p t) : ∀ᶠ t in gaussPoint, ∀ s, ‖s - t‖ < 1 → p s := by
  have : Tendsto (fun x : Cl × Cl => x.1 + x.2) (gaussPoint ×ˢ 𝓟 {s | ‖s‖ < 1}) gaussPoint := tendsto_gauss_iff.2 fun a l =>
    eventually_prod_principal_iff.2 ((gauss_sub l).mono fun t e s m => by rw [add_sub_right_comm, ultrametric_norm_add_eq (e ▸ m), e])
  exact (eventually_prod_principal_iff.1 (this.eventually h)).mono fun t h s l => by simpa using h _ l

theorem exists_residues (𝕜 : Coef) : ∃ S : Finset Cl, (∀ a ∈ S, a ∈ 𝕜.int) ∧ ∀ b ∈ 𝕜.int, ∃ a ∈ S, ‖b - a‖ < 1 := by
  classical
  have : ProperSpace 𝕜.field.toSubmodule := have : FiniteDimensional ℚ_[ℓ] 𝕜.field.toSubmodule := 𝕜.finite; FiniteDimensional.proper ℚ_[ℓ] _
  obtain ⟨t, s, f, c⟩ := (isCompact_closedBall (0 : 𝕜.field.toSubmodule) 1).finite_cover_balls one_pos
  refine ⟨(f.image Subtype.val).toFinset, fun a m => ?_, fun b m => ?_⟩
  · obtain ⟨a, k, rfl⟩ := (Finite.mem_toFinset _).1 m
    exact ⟨a.2, mem_closedBall_zero_iff.1 (s k)⟩
  · obtain ⟨a, m, l⟩ := mem_iUnion₂.1 (@c ⟨b, m.1⟩ (mem_closedBall_zero_iff.2 m.2))
    exact ⟨a, (Finite.mem_toFinset _).2 ⟨a, m, rfl⟩, mem_ball_iff_norm.1 l⟩

theorem gauss_field (𝕜 : Coef) : ∀ᶠ t in gaussPoint, ∀ a ∈ 𝕜, ∀ b ∈ 𝕜, ‖a + b * t‖ = max ‖a‖ ‖b‖ := by
  obtain ⟨S, i, c⟩ := exists_residues 𝕜
  filter_upwards [S.eventually_all.2 fun a m => gauss_sub (i a m).2, gauss_norm] with t k h a ha b hb
  obtain rfl | n := eq_or_ne b 0
  · simp
  obtain l | l := le_or_gt ‖a‖ ‖b‖
  · obtain ⟨s, m, d⟩ := c (-(a / b)) ⟨neg_mem (div_mem ha hb), show ‖-(a / b)‖ ≤ 1 by simpa using div_le_one_of_le₀ l (norm_nonneg _)⟩
    rw [max_eq_right l, ← mul_one ‖b‖, ← k s m, ← ultrametric_norm_sub_eq (d.trans_eq (k s m).symm), ← norm_mul]; congr 1; field_simp; ring
  · rw [max_eq_left l.le, ultrametric_norm_add_eq (by simpa [h])]

@[elab_as_elim] theorem roots_induction {motive : Cl[X] → Prop} (q : Cl[X]) (const : ∀ c, motive (C c))
    (step : ∀ q γ, q ≠ 0 → motive q → motive ((X - C γ) * q)) : motive q := by
  obtain rfl | n := eq_or_ne q 0
  · simpa using const 0
  rw [(IsAlgClosed.splits q).eq_prod_roots]
  induction q.roots using Multiset.induction with
  | empty => simpa using const _
  | cons γ s h =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    exact step _ _ (mul_ne_zero (by simpa) (monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero) h

namespace RatOn
variable {T T' : Set Cl} {f g : Cl → Cl}

@[fun_prop] theorem const (c : Cl) : RatOn T fun _ => c := ⟨C c, 1, by simp⟩
@[fun_prop] protected theorem id : RatOn T fun t => t := ⟨X, 1, by simp⟩
theorem congr : RatOn T f → (∀ t ∈ T, f t = g t) → RatOn T g | ⟨p, q, h⟩, e => ⟨p, q, fun t m => e t m ▸ h t m⟩
theorem mono : RatOn T f → T' ⊆ T → RatOn T' f | ⟨p, q, h⟩, s => ⟨p, q, fun t m => h t (s m)⟩

@[fun_prop] theorem add (h : RatOn T f) (k : RatOn T g) : RatOn T fun t => f t + g t :=
  let ⟨⟨p, q, h⟩, p', q', k⟩ := And.intro h k
  ⟨p * q' + q * p', q * q', fun t m => by simp [h t m, k t m, div_add_div]⟩

@[fun_prop] theorem mul (h : RatOn T f) (k : RatOn T g) : RatOn T fun t => f t * g t :=
  let ⟨⟨p, q, h⟩, p', q', k⟩ := And.intro h k
  ⟨p * p', q * q', fun t m => by simp [h t m, k t m, div_mul_div_comm]⟩

@[fun_prop] theorem sub (h : RatOn T f) (k : RatOn T g) : RatOn T fun t => f t - g t := (h.add ((const (-1)).mul k)).congr fun _ _ => by ring

@[fun_prop] theorem pow (h : RatOn T f) (n : ℕ) : RatOn T fun t => f t ^ n :=
  let ⟨p, q, h⟩ := h
  ⟨p ^ n, q ^ n, fun t m => by simp [h t m, div_pow]⟩

theorem inv (h : RatOn T f) (n : ∀ t ∈ T, f t ≠ 0) : RatOn T fun t => (f t)⁻¹ :=
  let ⟨p, q, h⟩ := h
  ⟨q, p, fun t m => by simpa [h t m] using n t m⟩

@[fun_prop] theorem sum {ι : Type*} {s : Finset ι} {f : ι → Cl → Cl} (h : ∀ i, RatOn T (f i)) : RatOn T fun t => ∑ i ∈ s, f i t := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons i s _ k => simpa only [Finset.sum_cons] using (h i).add k

theorem affine (h : RatOn T f) (a b : Cl) : RatOn {t | a + b * t ∈ T} fun t => f (a + b * t) :=
  let ⟨p, q, h⟩ := h
  ⟨p.comp (C a + C b * X), q.comp (C a + C b * X), fun t m => by simpa using h _ m⟩

end RatOn

variable {P : Type} [Leaf P] {T : Set Cl} {U : Set P} {c : Cl → P}

theorem IsCurve.affine (h : IsCurve T U c) (a b : Cl) : IsCurve {t | a + b * t ∈ T} U fun t => c (a + b * t) :=
  ⟨fun _ m => h.mem _ m, fun v => (h.rat v).affine a b⟩

theorem IsCurve.exists_denom (h : IsCurve T U c) : ∃ (p : Var P → Cl[X]) (q : Cl[X]), ∀ t ∈ T, q.eval t ≠ 0 ∧ ∀ v, coord (c t) v = (p v).eval t / q.eval t := by
  classical
  choose p q e using h.rat
  refine ⟨fun v => p v * ∏ w ∈ Finset.univ.erase v, q w, ∏ v, q v, fun t m => ?_⟩
  have n (s : Finset _) : (∏ v ∈ s, q v).eval t ≠ 0 := by simp [eval_prod, Finset.prod_eq_zero_iff, (e _ t m).1]
  exact ⟨n _, fun v => by rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), eval_mul, eval_mul, mul_div_mul_right _ _ (n _)]; exact (e v t m).2⟩

end SteinbergForms.Length
