import Gln.GaussianModel.FormsAsCovers.SheafTests.NullPolynomials
import Gln.GaussianModel.FormsAsCovers.SheafTests.PatchFarTest

noncomputable section
namespace FormsAsCovers.Tests
open Filter Topology Finset Sheaves
open MvPolynomial (X C aeval)
open Weight (clip abs_clip_apply_le_one mul_clip_inv_smul_of_abs_le)
variable {P Λ ι : Type} {Y : Space P} {e u D Z : P → ℝ} {F : ι → P → ℝ}

theorem Below.of_le (p : 0 ≤ u) (l : u ≤ e) : Below u e := ⟨1, zero_le_one, fun x => by simpa [abs_of_nonneg (p x)] using l x⟩

namespace Space

theorem exists_parts (s : Finset ι) (d : ∀ i, F i ∈ Y.Div) (p : ∀ i, 0 ≤ F i) (h : D ∈ Y.Div) (q : 0 ≤ D) (l : D ≤ ∑ i ∈ s, F i) :
    ∃ G : ι → P → ℝ, (∀ i, G i ∈ Y.Div ∧ 0 ≤ G i ∧ G i ≤ D ⊓ F i) ∧ ∑ i ∈ s, G i = D := by
  classical
  induction s using Finset.induction generalizing D with
  | empty => exact ⟨0, by simp [p, q], q.antisymm l⟩
  | insert i s m ih =>
    have z : 0 ≤ D ⊓ F i := le_inf q (p i)
    obtain ⟨G, a, b⟩ := ih (D := D - D ⊓ F i) (by divisor) (by simp) (by
      rw [sum_insert m] at l; simpa [sub_inf, sum_nonneg fun i _ => p i, add_comm] using l)
    refine ⟨Function.update G i (D ⊓ F i), fun j => ?_, by simp [m, sum_update_of_notMem, b]⟩
    obtain rfl | n := eq_or_ne j i
    · simpa only [Function.update_self] using ⟨by divisor, z, le_rfl⟩
    · simpa only [Function.update_of_ne n] using ⟨(a j).1, (a j).2.1, (a j).2.2.trans (inf_le_inf_right _ (sub_le_self _ z))⟩

theorem eventually_sum (s : Finset ι) (d : ∀ i, F i ∈ Y.Div) (h : D ∈ Y.Div) (l : D ≤ ∑ i ∈ s, F i) :
    ∀ᶠ T in Y.rich, ∀ t, T.Additive (T.LiesOn D) t → (∀ i ∈ s, ∀ N, T.LiesOn (D ⊓ F i) N → t N = 0) → ∀ M, T.LiesOn D M → t M = 0 := by
  refine (eventually_cover (fun i : s => F i) h (d ·) #s fun p q => ?_).mono fun T k t a z => k t a fun i => z i i.2
  replace l : D p ≤ ∑ i ∈ s, F i p := by simpa using l p
  simpa using exists_le_of_sum_le (f := fun _ => D p) (g := fun i => #s * F i p) (nonempty_of_sum_ne_zero (q.trans_le l).ne')
    (by grw [← mul_sum, ← l]; simp)

theorem eventually_glue (s : Finset ι) (d : ∀ i, F i ∈ Y.Div) (p : ∀ i, 0 ≤ F i) : ∀ᶠ T in Y.rich, ∀ t : ι → T.Ob → ℝ,
    (∀ i, T.Additive (T.LiesOn (F i)) (t i)) → (∀ i j M, T.LiesOn (F i ⊓ F j) M → t i M = t j M) →
    ∃ r, T.Additive (T.LiesOn (∑ i ∈ s, F i)) r ∧ ∀ i ∈ s, ∀ M, T.LiesOn (F i) M → r M = t i M := by
  classical
  induction s using Finset.induction with
  | empty => exact .of_forall fun T _ _ _ => ⟨0, by simp [Objects.Additive], by simp⟩
  | insert i s m ih =>
    have ds : ∑ i ∈ s, F i ∈ Y.Div := by divisor
    filter_upwards [ih, eventually_div (d i), eventually_div ds, eventually_inf (d i) ds, eventually_sum s d (inf_div (d i) ds) inf_le_right]
      with T ih x y inf cover t a eq
    obtain ⟨r, b, e⟩ := ih t a eq
    obtain ⟨r', c, e₁, e₂⟩ := T.glue ⟨x, p i⟩ ⟨y, sum_nonneg fun i _ => p i⟩ (a i) b fun M x y => sub_eq_zero.1 <|
      cover (t i - r) (((a i).mono fun _ m => m.mono (by simp)).sub (b.mono fun _ m => m.mono (by simp)))
        (fun j m N n => by simp [e j m N (n.mono (by simp)), eq i j N (n.mono fun p _ => min_le_min_right _ (min_le_left ..))]) M (inf M x y)
    exact ⟨r', by rwa [sum_insert m], (forall_mem_insert ..).2 ⟨e₁, fun j m M n =>
      (e₂ M (n.mono fun x _ => single_le_sum (fun i _ => p i) m x)).trans (e j m M n)⟩⟩

theorem eventually_isTest [Fintype ι] (F : ι → P → ℝ) (d : ∀ i, F i ∈ Y.Div) (h : Z ∈ Y.Div) (q : 0 ≤ Z) (k : Y.ConvexOn {p | 0 < Z p} (-Z)) (c : ℝ)
    (l : ∀ p, 0 < Z p → ∃ i, Z p ≤ c * F i p) (hc : 1 ≤ c) : ∀ᶠ T in Y.rich, ∀ t a, 0 ≤ a → T.Additive (T.LiesOn Z) t →
    (∀ i N, T.LiesOn (Z ⊓ F i) N → |t N| ≤ a * T.mass N) → T.IsTest (T.LiesOn Z) (a * T.cost 1 ^ 2) t := by
  obtain ⟨v, cv, ev⟩ := k
  replace ev (p) (h : 0 < Z p) : -Z p = v p := ev h
  obtain ⟨G, g, s⟩ := exists_parts (F := fun i => c • F i ⊔ 0) univ (fun _ => by divisor) (fun _ => le_sup_right) h q fun p => by
    obtain z | z := (q p).eq_or_lt
    · exact z ▸ sum_nonneg (f := fun i => c • F i ⊔ 0) (fun _ _ => le_sup_right) p
    obtain ⟨i, l⟩ := l p z
    exact (le_max_of_le_left l).trans (single_le_sum (f := fun i => c • F i ⊔ 0) (fun _ _ => le_sup_right) (mem_univ i) p)
  have := mem_div cv
  have w : 0 ≤ -v ⊔ 0 - Z := fun p => by have := ev p; simp only [Pi.sub_apply, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]; clear * - this; grind
  have dw : -v ⊔ 0 - Z ∈ Y.Div := by divisor
  filter_upwards [eventually_nef cv, eventually_nef (Y.sup_mem cv (zero_mem _)), eventually_div h, eventually_div dw, eventually_inf h dw,
    eventually_all.2 fun i => eventually_div (g i).1] with T n n' x y inf dg t a p add le
  obtain ⟨r, b, e₁, e₂⟩ := T.glue (t' := 0) ⟨x, q⟩ ⟨y, w⟩ add (by simp [Objects.Additive]) fun M x y => add.zero x <| (inf M x y).mass_eq fun p => by
    have := ev p; simp only [Pi.inf_apply, Pi.sub_apply, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]; clear * - this; grind
  have := T.isTest_of_concave (u := -v) (t := r) (D := fun i : Option ι => i.elim (-v ⊔ 0 - Z) G) (Option.rec ⟨y, w⟩ fun i => ⟨dg i, (g i).2.1⟩)
    (by simpa) (by simpa) (by simp [s]) (by simpa [liesOn_sup_zero] using b) p <| by
      rintro (_ | i) N m
      · simpa [e₂ N m] using mul_nonneg p (T.mass_nonneg N)
      have : T.LiesOn (Z ⊓ F i) N := m.of_le c fun p z => ((g i).2.2 p).trans <| by
        replace z := z.trans_le ((g i).2.2 p)
        simp only [Pi.inf_apply, Pi.sup_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, lt_min_iff, lt_max_iff, lt_self_iff_false, or_false] at z ⊢
        rw [max_eq_left z.2.le, mul_min_of_nonneg _ _ (by positivity)]
        exact min_le_min_right _ (le_mul_of_one_le_left z.1.le hc)
      exact e₁ N (this.mono (by simp)) ▸ le i N this
  exact ⟨add, this.2, fun m => e₁ _ m ▸ this.le (m.mono fun p h => by simp [← ev p h])⟩

variable [PseudoMetricSpace Λ] {g : P → Λ} {ζ ξ : Poly P} {z z' : Λ → Poly P}

theorem IsLabel.weigh_div (h : Y.IsLabel e g) (w : Weight Λ) (d : u ∈ Y.Div) (b : Below u e) : weigh g w u ∈ Y.Div := by
  obtain ⟨⟨K, k, m⟩, H, dom⟩ := And.intro h.compact (h.weighs d b)
  obtain ⟨c, p, l⟩ := (k.image w.continuous).isBounded.exists_pos_norm_le
  convert Y.Div.smul_mem c (dom _ (abs_clip_apply_le_one (c⁻¹ • w))).div using 1
  ext x
  obtain z | z := (h.nonneg x).eq_or_lt
  · simp [weigh, show u x = 0 by simpa [← z] using b.choose_spec.2 x]
  · simp [weigh, ← mul_assoc, mul_clip_inv_smul_of_abs_le p (l _ ⟨_, m x z, rfl⟩)]

variable (Y) in
def Freezes (e : P → ℝ) (g : P → Λ) (ζ : Poly P) (z : Λ → Poly P) : Prop :=
  ∃ K : Sheaves P → ℝ, ∀ ε > 0, ∀ x, ∃ U ∈ 𝓝 x, ∃ W, ζ - z x - C ε * W ∈ Y.null ((g ⁻¹' U).indicator e) ∧ ∀ᶠ T in Y.rich, T.NormLE (aeval T.log W) (K T)

theorem indicator_pos {S : Set P} {p} : 0 < S.indicator e p ↔ p ∈ S ∧ 0 < e p := by by_cases h : p ∈ S <;> simp [h]

theorem null_indicator {S : Set P} (h : ζ ∈ Y.null (S.indicator e)) (l : ∀ p, 0 < D p → D p ≤ e p ∧ p ∈ S) : ζ ∈ Y.null D :=
  null_mono h fun p q => by simp [l p q]

theorem Freezes.const : Y.Freezes e g ζ fun _ => ζ :=
  ⟨0, fun _ _ _ => ⟨_, univ_mem, 0, by simp, .of_forall fun T => by simpa using T.normLE_const 0⟩⟩

theorem Freezes.add (h : Y.Freezes e g ζ z) (k : Y.Freezes e g ξ z') : Y.Freezes e g (ζ + ξ) fun x => z x + z' x := by
  obtain ⟨⟨K, h⟩, K', k⟩ := And.intro h k
  refine ⟨K + K', fun ε p x => ?_⟩
  obtain ⟨⟨U, a, W, b, c⟩, U', a', W', b', c'⟩ := And.intro (h ε p x) (k ε p x)
  refine ⟨_, inter_mem a a', W + W', ?_, (c.and c').mono fun T h => by simpa using h.1.add h.2⟩
  rw [show ζ + ξ - (z x + z' x) - C ε * (W + W') = ζ - z x - C ε * W + (ξ - z' x - C ε * W') by ring]
  refine add_mem (null_indicator b ?_) (null_indicator b' ?_) <;> simp +contextual [indicator_pos]

theorem Freezes.mul (h : Y.Freezes e g ζ z) (ξ) : Y.Freezes e g (ζ * ξ) fun x => z x * ξ := by
  obtain ⟨K, h⟩ := h
  choose K' k using fun T : Sheaves P => exists_normLE (aeval T.log ξ)
  refine ⟨K * K', fun ε p x => ?_⟩
  obtain ⟨U, a, W, b, c⟩ := h ε p x
  exact ⟨U, a, W * ξ, by convert Ideal.mul_mem_right ξ _ b using 1; ring, c.mono fun T h => by simpa using h.mul (k T)⟩

theorem Freezes.sub (h : Y.Freezes e g ζ z) (k : Y.Freezes e g ξ z') : Y.Freezes e g (ζ - ξ) fun x => z x - z' x := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

theorem eventually_absorbs {H} (h : H ∈ Y.Convex) : ∀ᶠ T in Y.rich, ∃ R : ℝ, 1 ≤ R ∧ R • T.H - H ∈ T.Nef :=
  (eventually_div (mem_div h)).mono fun _ d => (exists_dom d).imp fun _ h => ⟨h.1, h.2.2⟩

theorem Weighs.convex {H} (h : Y.Weighs g H u) : H ∈ Y.Convex := (h 0 (by simp)).convex

theorem IsLabel.label_constant_weigh (h : Y.IsLabel e g) (w : Weight Λ) (d : u ∈ Y.Div) (b : Below u e) : Y.Freezes e g (X (weigh g w u)) fun x => C (w x) * X u := by
  obtain ⟨H, dom⟩ := h.weighs d b
  obtain ⟨R, r⟩ := skolem.1 (eventually_absorbs dom.convex)
  refine ⟨fun T => T.price (R T), fun ε p x => ⟨_, w.continuous.continuousAt (Metric.closedBall_mem_nhds (w x) p),
    X (weigh g (clip (ε⁻¹ • (w - .const (w x)))) u), ?_, ?_⟩⟩
  · have k (w) := h.weigh_div w d b
    simp only [mem_null, map_sub, map_mul, mk_X, mk_C]
    rw [← cls_smul _ d, ← cls_smul _ (k _), sub_sub, ← cls_add (by divisor) (by divisor), sub_eq_zero]
    refine cls_congr fun y q => ?_
    have := mul_clip_inv_smul_of_abs_le (w := w - Weight.const (w x)) (x := g y) p (by simpa [Real.dist_eq] using (indicator_pos.1 q).1)
    simp [weigh, ← mul_assoc, this, sub_mul]
  · filter_upwards [r, (dom _ (abs_clip_apply_le_one (ε⁻¹ • (w - .const (w x))))).eventually] with T r d
    simpa using (normLE_todd_log r.1 (d _ r.2)).2

theorem IsLabel.eventually_built (h : Y.IsLabel e g) (d : D ∈ Y.Div) (q : 0 ≤ D) (b : Below D e) (S : ℕ → ∀ T : Sheaves P, T.Ob → Prop)
    (k : ∀ n x, ∃ U ∈ 𝓝 x, ∀ F ∈ Y.Div, (∀ p, 0 < F p → F p ≤ D p ∧ g p ∈ U) → ∀ᶠ T in Y.rich, ∀ N, T.LiesOn F N → S n T N) :
    ∀ᶠ T in Y.rich, ∀ M, T.LiesOn D M → ∃ c, ∀ n, T.Built (S n T) c M := by
  obtain ⟨⟨K, cpt, mem⟩, H, dom⟩ := And.intro h.compact (h.weighs d b)
  suffices ∀ n, ∀ᶠ T in Y.rich, ∀ (R : ℝ) (m : ℕ) M, 1 ≤ R → R • T.H - H ∈ T.Nef → T.Kills ((m : ℝ) • D) M →
      T.Built (S n T) (T.cost ((m + 1) * R) * T.mass M) M by
    filter_upwards [eventually_countable_forall.2 this, eventually_absorbs dom.convex] with T k ⟨R, l, r⟩ M ⟨m, z⟩ using ⟨_, fun n => k n R m M l r z⟩
  intro n
  choose U hU k using k n
  choose f one supp using fun x => Weight.exists_bump x (hU x)
  obtain ⟨s, cov⟩ := cpt.elim_finite_subcover (fun x => {y | 1 < f x y}) (fun x => isOpen_lt continuous_const (f x).continuous) fun x _ =>
    Set.mem_iUnion.2 ⟨x, one x⟩
  classical
  let F (t : Finset s) := weigh g (∑ i ∈ t, f i).clip D
  have eq (t p) : F t p = min 1 (∑ i ∈ t, f i (g p)) * D p := by
    simp [F, weigh, Weight.clip_apply, neg_one_lt_zero.le.trans (sum_nonneg fun (i : s) (_ : i ∈ t) => (supp i (g p)).1)]
  have part (t) : Y.Dominates H (F t) := dom _ (abs_clip_apply_le_one _)
  filter_upwards [eventually_all.2 fun t => (part t).eventually, eventually_all.2 fun t => eventually_all.2 fun i : s =>
    k i _ (sub_mem (part (insert i t)).div (part t).div) fun p z =>
      ⟨(sub_le_self _ (eq t p ▸ mul_nonneg (le_min zero_le_one (sum_nonneg fun i _ => (supp _ _).1)) (q p))).trans
        ((eq ..).trans_le (mul_le_of_le_one_left (q p) (min_le_left ..))),
      (supp i _).2 fun e => by simp [eq, sum_insert_zero (f := fun i : s => f i (g p)) e] at z⟩] with T part k R m M l r z
  refine (cut_sets (fun t => (m : ℝ) • F t) (one_le_mul_of_one_le_of_one_le (by simp) l) (by ext; simp [eq]) (fun t t' l p => ?_)
    (fun t => (part t R r).smul (by simp)) (T.kills_mono z fun p _ => ?_)).mono
    fun N ⟨t, i, _, z⟩ => k t i N (smul_sub (m : ℝ) (F _) (F t) ▸ z).liesOn.of_smul
  · simp only [Pi.smul_apply, smul_eq_mul, eq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_min_left _ (sum_le_sum_of_subset_of_nonneg l fun _ _ _ => (supp _ _).1)) (q p))
      m.cast_nonneg
  obtain z | z := (h.nonneg p).eq_or_lt
  · simp [eq, show D p = 0 by simpa [← z] using b.choose_spec.2 p]
  obtain ⟨x, i, l⟩ := Set.mem_iUnion₂.1 (cov (mem p z))
  rw [Pi.smul_apply, Pi.smul_apply, eq, min_eq_left, one_mul]
  exact (le_of_lt l).trans (single_le_sum (f := fun i : s => f i (g p)) (fun _ _ => (supp _ _).1) (mem_univ ⟨x, i⟩))

theorem IsLabel.null (h : Y.IsLabel e g) (f : Y.Freezes e g ζ z) (l : ∀ p, 0 < D p → D p ≤ e p)
    (k : ∀ x, ∃ U ∈ 𝓝 x, z x ∈ Y.null ((g ⁻¹' U).indicator D)) : ζ ∈ Y.null D := by
  obtain ⟨K, f⟩ := f
  intro F d le
  wlog q : 0 ≤ F generalizing F
  · simpa only [Null, liesOn_sup_zero] using this (F ⊔ 0) (by divisor) (by simp +contextual [le_of_lt, le]) le_sup_right
  have fe : F ≤ e := fun p => (le_or_gt (F p) 0).elim (·.trans (h.nonneg p)) fun z => (le p z).trans (l p (z.trans_le (le p z)))
  refine (h.eventually_built d q (.of_le q fe) (fun n T N => T.LiesOn F N ∧ ∀ c χ, T.IsTest (T.LiesOn F) c χ →
    |T.op ζ χ N| ≤ (n + 1 : ℝ)⁻¹ * |K T * c| * T.mass N) fun n x => ?_).mono fun T b c χ t M m => ?_
  · obtain ⟨⟨U, a, W, b, c⟩, V, a', b'⟩ := And.intro (f (n + 1 : ℝ)⁻¹ (by positivity) x) (k x)
    refine ⟨_, inter_mem a a', fun G dg s => ?_⟩
    have := add_mem (null_indicator b fun p z => ⟨(s p z).1.trans (fe p), (s p z).2.1⟩)
      (null_indicator b' fun p z => ⟨(s p z).1.trans (le p (z.trans_le (s p z).1)), (s p z).2.2⟩)
    rw [sub_right_comm, sub_add_cancel] at this
    filter_upwards [c, eventually_null this dg] with T w z N m
    have i (N) (m : T.LiesOn G N) : T.LiesOn F N := m.mono fun p z => (s p z).1
    refine ⟨i N m, fun c χ t => ?_⟩
    have e := z (t.mono i) m
    rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, op_mul, op_C] at e
    have := T.mass_nonneg N
    grw [e, Pi.smul_apply, smul_eq_mul, abs_mul, op_apply, (w (thick_liesOn F) t).le (i N m), abs_of_pos (by positivity), ← le_abs_self, ← mul_assoc]
  · obtain ⟨r, b⟩ := b M m
    refine eq_zero_of_bounded (b := |K T * c| * r) fun n => ?_
    have := (b n).abs_le (thick_liesOn F) (fun _ h => h.1) ((thick_liesOn F).additive_op t.1 ζ) (by positivity) fun N h => h.2 c χ t
    rw [mul_assoc, le_inv_mul_iff₀ (by positivity)] at this
    rw [abs_mul, Nat.abs_cast]
    linarith [abs_nonneg (T.op ζ χ M)]

end Space
end FormsAsCovers.Tests
