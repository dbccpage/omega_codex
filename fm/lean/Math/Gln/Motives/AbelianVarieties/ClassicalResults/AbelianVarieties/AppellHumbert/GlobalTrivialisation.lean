import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open Complex Metric

namespace Global

variable {g : ℕ} {ι : Type} {W : ι → Set (E g)} {γ : ι → ι → E g → ℂ} {u : ι → ι → ι → E g → ℂ} {p : E g → ℂ}

structure Good (W : ι → Set (E g)) (γ : ι → ι → E g → ℂ) (u : ι → ι → ι → E g → ℂ) (p : E g → ℂ) (r : ℝ)
    (t : ι → E g → ℂ) : Prop where
  diff : ∀ i v, v ∈ W i → ‖v‖ < r → DifferentiableAt ℂ (t i) v
  ne : ∀ i v, v ∈ W i → ‖v‖ < r → t i v ≠ 0
  glue : ∀ i j v, v ∈ W i → v ∈ W j → ‖v‖ < r → t j v = γ i j v * t i v
  double : ∀ i j k v, 2 • v ∈ W i → v ∈ W j → -v ∈ W k → 2 * ‖v‖ < r →
    t i (2 • v) = exp (p v) * u i j k v * t j v ^ 3 * t k (-v)

theorem two_half (w : E g) : 2 • ((2⁻¹ : ℂ) • w) = w := by
  rw [two_nsmul, ← add_smul]; norm_num

theorem half_two (v : E g) : (2⁻¹ : ℂ) • (2 • v) = v := by
  rw [two_nsmul, smul_add, ← add_smul]; norm_num

theorem norm_two (v : E g) : ‖2 • v‖ = 2 * ‖v‖ := by
  rw [two_nsmul, ← two_smul ℂ, norm_smul]; simp

theorem isOpen_dom (hW : ∀ i, IsOpen (W i)) (i j k : ι) : IsOpen {v : E g | 2 • v ∈ W i ∧ v ∈ W j ∧ -v ∈ W k} :=
  ((hW i).preimage (continuous_nsmul 2)).inter ((hW j).inter ((hW k).preimage continuous_neg))

theorem quad_diff (hp : Quad p) : Differentiable ℂ p := by
  obtain ⟨c, l, B, h⟩ := hp
  have : p = fun v => c + l v + B v v := funext h
  rw [this]
  exact ((differentiable_const c).add l.differentiable).add (B.differentiable.clm_apply differentiable_id)

theorem step (hW : ∀ i, IsOpen (W i)) (hc : ∀ v, ∃ i, v ∈ W i) (h1 : ∀ i, ∀ v ∈ W i, γ i i v = 1)
    (hu : ∀ i j k, DifferentiableOn ℂ (u i j k) {v | 2 • v ∈ W i ∧ v ∈ W j ∧ -v ∈ W k})
    (hu0 : ∀ i j k v, 2 • v ∈ W i → v ∈ W j → -v ∈ W k → u i j k v ≠ 0)
    (hug : ∀ i j k i' j' k' v, 2 • v ∈ W i → v ∈ W j → -v ∈ W k → 2 • v ∈ W i' → v ∈ W j' → -v ∈ W k' →
      u i' j' k' v * γ j j' v ^ 3 * γ k k' (-v) = γ i i' (2 • v) * u i j k v)
    (hp : Differentiable ℂ p) {r : ℝ} {t : ι → E g → ℂ} (ht : Good W γ u p r t) :
    ∃ t', Good W γ u p (2 * r) t' ∧ ∀ i v, v ∈ W i → ‖v‖ < r → t' i v = t i v := by
  choose c hc using hc
  let F : ι → ι → ι → E g → ℂ := fun i j k v => exp (p v) * u i j k v * t j v ^ 3 * t k (-v)
  have hF : ∀ i j k i' j' k' v, 2 • v ∈ W i → v ∈ W j → -v ∈ W k → 2 • v ∈ W i' → v ∈ W j' → -v ∈ W k' →
      ‖v‖ < r → F i' j' k' v = γ i i' (2 • v) * F i j k v := by
    intro i j k i' j' k' v a1 a2 a3 b1 b2 b3 hv
    have e := hug i j k i' j' k' v a1 a2 a3 b1 b2 b3
    simp only [F]
    rw [ht.glue j j' v a2 b2 hv, ht.glue k k' (-v) a3 b3 (by rwa [norm_neg])]
    linear_combination (exp (p v) * t j v ^ 3 * t k (-v)) * e
  let t' : ι → E g → ℂ := fun i w => F i (c ((2⁻¹ : ℂ) • w)) (c (-((2⁻¹ : ℂ) • w))) ((2⁻¹ : ℂ) • w)
  have key : ∀ i j k v, 2 • v ∈ W i → v ∈ W j → -v ∈ W k → ‖v‖ < r → t' i (2 • v) = F i j k v := by
    intro i j k v a1 a2 a3 hv
    simp only [t', half_two]
    rw [hF i j k i _ _ v a1 a2 a3 a1 (hc v) (hc (-v)) hv, h1 i _ a1, one_mul]
  have half : ∀ w : E g, ∃ v : E g, w = 2 • v := fun w => ⟨_, (two_half w).symm⟩
  have agree : ∀ i v, v ∈ W i → ‖v‖ < r → t' i v = t i v := by
    intro i w hw hr
    obtain ⟨v, rfl⟩ := half w
    rw [norm_two] at hr
    rw [key i _ _ v hw (hc v) (hc (-v)) (by linarith [norm_nonneg v]), ht.double i _ _ v hw (hc v) (hc (-v)) hr]
  refine ⟨t', ⟨?_, ?_, ?_, ?_⟩, agree⟩
  · intro i w hw hr
    obtain ⟨v, rfl⟩ := half w
    rw [norm_two] at hr
    have hv : ‖v‖ < r := by linarith
    have ho := (isOpen_dom hW i (c v) (c (-v))).mem_nhds (x := v) ⟨hw, hc v, hc (-v)⟩
    have d1 : DifferentiableAt ℂ (F i (c v) (c (-v))) v := by
      have a : DifferentiableAt ℂ (fun x => t (c (-v)) (-x)) v :=
        (ht.diff _ (-v) (hc _) (by rwa [norm_neg])).comp v differentiableAt_id.neg
      exact (((hp v).cexp.mul ((hu _ _ _).differentiableAt ho)).mul ((ht.diff _ v (hc v) hv).pow 3)).mul a
    have d2 : DifferentiableAt ℂ (fun x : E g => t' i (2 • x)) v := by
      refine d1.congr_of_eventuallyEq ?_
      filter_upwards [ho, (isOpen_lt continuous_norm continuous_const).mem_nhds (x := v) hv] with x hx hx'
      exact key _ _ _ x hx.1 hx.2.1 hx.2.2 hx'
    have d3 : DifferentiableAt ℂ (fun x : E g => (2⁻¹ : ℂ) • x) (2 • v) := by fun_prop
    have d2' : DifferentiableAt ℂ (fun x : E g => t' i (2 • x)) ((2⁻¹ : ℂ) • (2 • v)) := by rwa [half_two]
    have d4 := d2'.comp (2 • v) d3
    have e : ((fun x : E g => t' i (2 • x)) ∘ fun x : E g => (2⁻¹ : ℂ) • x) = t' i := by
      funext x
      exact congrArg (t' i) (two_half x)
    rwa [e] at d4
  · intro i w hw hr
    obtain ⟨v, rfl⟩ := half w
    rw [norm_two] at hr
    have hv : ‖v‖ < r := by linarith
    rw [key i _ _ v hw (hc v) (hc (-v)) hv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (hu0 _ _ _ v hw (hc v) (hc _)))
      (pow_ne_zero _ (ht.ne _ v (hc v) hv))) (ht.ne _ _ (hc _) (by rwa [norm_neg]))
  · intro i j w hi hj hr
    obtain ⟨v, rfl⟩ := half w
    rw [norm_two] at hr
    have hv : ‖v‖ < r := by linarith
    rw [key i _ _ v hi (hc v) (hc (-v)) hv, key j _ _ v hj (hc v) (hc (-v)) hv]
    exact hF _ _ _ _ _ _ v hi (hc v) (hc _) hj (hc v) (hc _) hv
  · intro i j k v a1 a2 a3 hr
    have hv : ‖v‖ < r := by linarith
    rw [key i j k v a1 a2 a3 hv, agree j v a2 hv, agree k (-v) a3 (by rwa [norm_neg])]

theorem limit (hW : ∀ i, IsOpen (W i))
    (hs : ∀ r t, Good W γ u p r t → ∃ t', Good W γ u p (2 * r) t' ∧ ∀ i v, v ∈ W i → ‖v‖ < r → t' i v = t i v)
    {r : ℝ} (hr : 0 < r) {t₀ : ι → E g → ℂ} (h₀ : Good W γ u p r t₀) :
    ∃ t, ∀ R, Good W γ u p R t := by
  choose! S hS1 hS2 using hs
  let T : ℕ → ι → E g → ℂ := fun n => Nat.rec t₀ (fun n t => S (2 ^ n * r) t) n
  have hT : ∀ n, Good W γ u p (2 ^ n * r) (T n) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul]; exact h₀
    | succ n ih => rw [pow_succ', mul_assoc]; exact hS1 _ _ ih
  have mono : ∀ n m, n ≤ m → ∀ i v, v ∈ W i → ‖v‖ < 2 ^ n * r → T m i v = T n i v := by
    intro n m h i v hi hv
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      rw [← ih]
      refine hS2 _ _ (hT m) i v hi (hv.trans_le ?_)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h) hr.le
  have big : ∀ R : ℝ, ∃ n : ℕ, R < 2 ^ n * r := by
    intro R
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / r) (one_lt_two (α := ℝ))
    exact ⟨n, (div_lt_iff₀ hr).1 hn⟩
  choose N hN using big
  let t : ι → E g → ℂ := fun i v => T (N ‖v‖) i v
  have ht : ∀ n i v, v ∈ W i → ‖v‖ < 2 ^ n * r → t i v = T n i v := by
    intro n i v hi hv
    rcases le_total n (N ‖v‖) with h | h
    · exact mono _ _ h i v hi hv
    · exact (mono _ _ h i v hi (hN _)).symm
  refine ⟨t, fun R => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i v hi _
    refine ((hT (N ‖v‖)).diff i v hi (hN _)).congr_of_eventuallyEq ?_
    filter_upwards [(hW i).mem_nhds hi,
      (isOpen_lt continuous_norm continuous_const).mem_nhds (x := v) (hN ‖v‖)] with x hx hx'
    exact ht _ i x hx hx'
  · intro i v hi _
    exact (hT _).ne i v hi (hN _)
  · intro i j v hi hj _
    exact (hT _).glue i j v hi hj (hN _)
  · intro i j k v a1 a2 a3 _
    have h2 := hN (2 * ‖v‖)
    have hv : ‖v‖ < 2 ^ N (2 * ‖v‖) * r := by linarith [norm_nonneg v]
    rw [ht _ i _ a1 (by rw [norm_two]; exact h2), ht _ j v a2 hv, ht _ k (-v) a3 (by rw [norm_neg]; exact hv)]
    exact (hT _).double i j k v a1 a2 a3 h2

end Global

open Global in
theorem global (h1 : StOsgood) (h3 : StLocal) : StGlobal := by
  intro g ι W γ u hW hc hγ hγ1 hγ2 hu hu0 hug
  obtain ⟨o, ho⟩ := hc 0
  have z1 : 2 • (0 : E g) ∈ W o := by rwa [smul_zero]
  have z3 : -(0 : E g) ∈ W o := by rwa [neg_zero]
  have ua : AnalyticAt ℂ (u o o o) 0 := h1 g _ _ (isOpen_dom hW o o o) (hu o o o) 0 ⟨z1, ho, z3⟩
  have un : u o o o 0 ≠ 0 := hu0 o o o 0 z1 ho z3
  have ha : AnalyticAt ℂ (fun v => log (u o o o v * (u o o o 0)⁻¹) + log (u o o o 0)) 0 := by
    have a : AnalyticAt ℂ (fun v => u o o o v * (u o o o 0)⁻¹) 0 := ua.mul analyticAt_const
    refine (a.clog ?_).add analyticAt_const
    rw [mul_inv_cancel₀ un]
    exact one_mem_slitPlane
  obtain ⟨r, φ, p, hr, hp, hφ, hfe⟩ := h3 g _ ha
  obtain ⟨s, hs, hsW⟩ := Metric.isOpen_iff.1 (hW o) 0 ho
  have inW : ∀ v : E g, ‖v‖ < min r s → v ∈ W o := fun v hv =>
    hsW (mem_ball_zero_iff.2 (hv.trans_le (min_le_right _ _)))
  have h₀ : Good W γ u p (min r s) fun i v => γ o i v * exp (φ v) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i v hi hv
      exact ((hγ o i).differentiableAt (((hW o).inter (hW i)).mem_nhds ⟨inW v hv, hi⟩)).mul
        (hφ.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hv.trans_le (min_le_left _ _))))).cexp
    · intro i v hi hv
      have e := hγ2 o i o v (inW v hv) hi (inW v hv)
      rw [hγ1 o v (inW v hv)] at e
      exact mul_ne_zero (left_ne_zero_of_mul_eq_one e) (exp_ne_zero _)
    · intro i j v hi hj hv
      rw [← hγ2 o i j v (inW v hv) hi hj]
      ring
    · intro i j k v a1 a2 a3 hv
      have hv' : ‖v‖ < min r s := by linarith [norm_nonneg v]
      have b1 : 2 • v ∈ W o := inW _ (by rwa [norm_two])
      have b2 := inW v hv'
      have b3 : -v ∈ W o := inW _ (by rwa [norm_neg])
      have e := hug o o o i j k v b1 b2 b3 a1 a2 a3
      have f := hfe v (mem_ball_zero_iff.2 (by linarith [min_le_left r s]))
      have f' : φ (2 • v) = p v + (log (u o o o v * (u o o o 0)⁻¹) + log (u o o o 0)) + (φ v + φ v + φ v) + φ (-v) := by
        linear_combination f
      have f2 : exp (φ (2 • v)) = exp (p v) * u o o o v * exp (φ v) ^ 3 * exp (φ (-v)) := by
        rw [f']
        simp only [exp_add]
        rw [exp_log un, exp_log (mul_ne_zero (hu0 o o o v b1 b2 b3) (inv_ne_zero un)), inv_mul_cancel_right₀ un]
        ring
      rw [f2]
      linear_combination (-(exp (p v) * exp (φ v) ^ 3 * exp (φ (-v)))) * e
  obtain ⟨t, ht⟩ := limit hW (fun r t h => step hW hc hγ1 hu hu0 hug (quad_diff hp) h) (lt_min hr hs) h₀
  exact ⟨t, p, hp, fun i v hi => ((ht _).diff i v hi (lt_add_one _)).differentiableWithinAt,
    fun i v hi => (ht _).ne i v hi (lt_add_one _), fun i j v hi hj => (ht _).glue i j v hi hj (lt_add_one _),
    fun i j k v a1 a2 a3 => (ht _).double i j k v a1 a2 a3 (lt_add_one _)⟩

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
