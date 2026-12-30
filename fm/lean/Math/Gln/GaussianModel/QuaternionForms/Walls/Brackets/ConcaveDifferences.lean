import Gln.GaussianModel.QuaternionForms.Walls.Brackets.BorelCombinations
import Gln.GaussianModel.QuaternionForms.Walls.Brackets.Taylor

noncomputable section
namespace QuaternionForms.Walls.Brackets
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
set_option linter.unusedSectionVars false

variable {X κ E : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] (H : Set (X → ℝ≥0∞)) (μ : Multiset (X → ℝ) → Measure X)
  [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]

def Splits (f k : X → ℝ) (x : X) : Prop := ConcaveAt H k x ∧ ConcaveAt H (f + k) x

def DiffAt (f : X → ℝ) (x : X) : Prop := ∃ k, Splits H f k x

def Stands (f : X → ℝ) (K : Set X) (A : ConcaveProductCombination H 1) : Prop := ∀ ⦃φ m k⦄, TestOn (concaveSet H m) φ → tsupport φ ⊆ K →
  (∀ x ∈ tsupport φ, Splits H f k x) → A.act (pair μ) φ m = pair μ φ (k ::ₘ m) - pair μ φ ((f + k) ::ₘ m)

def slot (f : X → ℝ) : Fn X := fun φ => (Classical.epsilon (Stands H μ f (tsupport φ))).act (pair μ) φ

variable {H μ} {S K : Set X} {φ f g k l : X → ℝ} {x : X} {d : ℕ} {m : Multiset (X → ℝ)} {r : ℝ}

theorem Splits.nhds (a : Splits H f k x) : ∀ᶠ y in 𝓝 x, Splits H f k y := (concaveAt_nhds a.1).and (concaveAt_nhds a.2)

theorem Splits.add (a : Splits H f k x) (b : Splits H g l x) : Splits H (f + g) (k + l) x :=
  ⟨concaveAt_add a.1 b.1, add_add_add_comm f k g l ▸ concaveAt_add a.2 b.2⟩

theorem Splits.smul (a : Splits H f k x) (p : 0 ≤ r) : Splits H (r • f) (r • k) x := ⟨concaveAt_smul p a.1, smul_add r f k ▸ concaveAt_smul p a.2⟩
theorem Splits.congr (a : Splits H f k x) (e : g =ᶠ[boxes H x] f) : Splits H g k x := ⟨a.1, concaveAt_congr a.2 (e.add .rfl)⟩
theorem splits_zero (a : ConcaveAt H f x) : Splits H f 0 x := ⟨concaveAt_zero, by simpa⟩
theorem DiffAt.add : DiffAt H f x → DiffAt H g x → DiffAt H (f + g) x := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
theorem DiffAt.neg : DiffAt H f x → DiffAt H (-f) x := fun ⟨_, a, b⟩ => ⟨_, b, by simpa⟩

section
variable (W : IsWalls H d μ)
include W

theorem exists_stands (c : IsCompact K) (a : ∀ x ∈ K, DiffAt H f x) : ∃ A, Stands H μ f K A := by
  have i := testOn_indicator c
  refine (test_induction i.1 (fun χ => ∃ A : ConcaveProductCombination H 1, ∀ φ m k, TestOn (concaveSet H m) φ → (∀ x ∈ tsupport φ, Splits H f k x) →
    A.act (pair μ) φ m = pair μ (φ * χ) (k ::ₘ m) - pair μ (φ * χ) ((f + k) ::ₘ m)) ⟨.zero, by simp [pair]⟩ ?_ fun x hx => ?_).imp
      fun A h φ m k t s b => by rw [h φ m k t b, mul_indicator s]
  · rintro ψ χ u v ⟨A, a⟩ ⟨B, b⟩
    refine ⟨A.add B, fun φ m k t s => ?_⟩
    have u := (testOn_self t.1).mul_test u.1
    have v := (testOn_self t.1).mul_test v.1
    rw [ConcaveProductCombination.act_add, a φ m k t s, b φ m k t s, mul_add, apply_add (pair_measure_cons W t.2 fun x h => (s x h).1) u v,
      apply_add (pair_measure_cons W t.2 fun x h => (s x h).2) u v]
    ring
  · obtain ⟨l, b⟩ := a x (i.2 hx)
    refine small_intro b.nhds fun χ u s _ => ⟨(ConcaveProductCombination.single (m := {l}) ⟨u.1, fun y h => by simpa [concaveSet] using (s h).1⟩ (Multiset.card_singleton _)).add
      (.single (m := {f + l}) (.smul ⟨u.1, fun y h => by simpa [concaveSet] using (s h).2⟩ (-1)) (Multiset.card_singleton _)), fun φ m k t b => ?_⟩
    have v : TestOn (tsupport φ ∩ tsupport χ) (φ * χ) := ⟨t.1.mul u.1, subset_inter tsupport_mul_subset_left tsupport_mul_subset_right⟩
    have e₁ := pair_add W v (fun _ h => t.2 h.1) (fun y h => (b y h.1).1) fun _ h => (s h.2).2
    have e₂ := pair_add W v (fun _ h => t.2 h.1) (fun y h => (b y h.1).2) fun _ h => (s h.2).1
    rw [add_left_comm, ← add_assoc] at e₁
    rw [ConcaveProductCombination.act_add, ConcaveProductCombination.act_single, ConcaveProductCombination.act_single]
    simp [pair, integral_neg] at e₁ e₂ ⊢
    linarith

theorem Stands.agree {A} (b : Stands H μ f K A) (a : ∀ x ∈ K, DiffAt H f x) : Agree H K (A.act (pair μ)) (slot H μ f) := fun φ m t s => by
  have e := Classical.epsilon_spec (exists_stands W t.1.compact fun x h => a x (s h))
  refine eq_of_local ((A.measure W m).mono t.2) ((ConcaveProductCombination.measure _ W m).mono t.2) (testOn_self t.1) fun x hx => ?_
  obtain ⟨k, a⟩ := a x (s hx)
  exact small_intro a.nhds fun ψ u v => (b (u.mono t.2) (u.2.trans s) v).trans (e (u.mono t.2) u.2 v).symm

theorem slot_rep (c : IsCompact K) (a : ∀ x ∈ K, DiffAt H f x) : Rep H μ K (slot H μ f) := (exists_stands W c a).imp fun _ b => b.agree W a

variable (s : S ⊆ concaveSet H m)
include s

theorem slot_measure (a : ∀ x ∈ S, DiffAt H f x) : IsMeasureOn (slot H μ f · m) S := measure_of_compact fun _ u k =>
  (slot_rep W k fun x h => a x (u h)).elim fun A b => ⟨_, (A.measure W m).mono (u.trans s), fun _ t => (b (t.mono (u.trans s)) t.2).symm⟩

variable (t : TestOn S φ)
include t

theorem slot_eq (a : ∀ x ∈ tsupport φ, Splits H f k x) : slot H μ f φ m = pair μ φ (k ::ₘ m) - pair μ φ ((f + k) ::ₘ m) :=
  Classical.epsilon_spec (exists_stands W t.1.compact fun x h => ⟨k, a x h⟩) (t.mono s) subset_rfl a

theorem slot_concave (a : ∀ x ∈ S, ConcaveAt H f x) : slot H μ f φ m = -pair μ φ (f ::ₘ m) := by
  simp [slot_eq W s t fun x h => splits_zero (a x (t.2 h)), pair_zero W]

theorem slot_zero : slot H μ 0 φ m = 0 := by simp [slot_concave W s t fun _ _ => concaveAt_zero, pair_zero W]

theorem slot_add (a : ∀ x ∈ S, DiffAt H f x) (b : ∀ x ∈ S, DiffAt H g x) : slot H μ (f + g) φ m = slot H μ f φ m + slot H μ g φ m := by
  refine eq_of_local (slot_measure W s fun x h => (a x h).add (b x h)) ((slot_measure W s a).add (slot_measure W s b)) t fun x h => ?_
  obtain ⟨⟨k, a⟩, l, b⟩ := And.intro (a x h) (b x h)
  refine small_intro (a.nhds.and b.nhds) fun ψ t u => ?_
  rw [slot_eq W s t fun _ h => (u h).1, slot_eq W s t fun _ h => (u h).2, slot_eq W s t fun _ h => (u h).1.add (u h).2, add_add_add_comm,
    pair_add W (testOn_self t.1) (t.2.trans s) (fun _ h => (u h).1.1) fun _ h => (u h).2.1,
    pair_add W (testOn_self t.1) (t.2.trans s) (fun _ h => (u h).1.2) fun _ h => (u h).2.2]
  ring

theorem slot_neg (a : ∀ x ∈ S, DiffAt H f x) : slot H μ (-f) φ m = -slot H μ f φ m := by
  rw [eq_neg_iff_add_eq_zero, ← slot_add W s t (fun x h => (a x h).neg) a, neg_add_cancel, slot_zero W s t]

theorem slot_smul (a : ∀ x ∈ S, DiffAt H f x) (r : ℝ) : slot H μ (r • f) φ m = r * slot H μ f φ m := by
  wlog p : 0 < r generalizing f r
  · rcases (not_lt.1 p).eq_or_lt with rfl | p
    · simp [slot_zero W s t]
    · simpa [slot_neg W s t a] using this (fun x h => (a x h).neg) (-r) (neg_pos.2 p)
  refine eq_of_local (slot_measure W s fun x h => (a x h).elim fun _ a => ⟨_, a.smul p.le⟩) (measure_const_mul (slot_measure W s a) r) t fun x h => ?_
  obtain ⟨k, a⟩ := a x h
  refine small_intro a.nhds fun ψ t u => ?_
  rw [slot_eq W s t u, slot_eq W s t fun _ h => (u h).smul p.le, ← smul_add, pair_smul W p, pair_smul W p, mul_sub]

theorem slot_congr (a : ∀ x ∈ S, DiffAt H f x) (e : ∀ x ∈ S, g =ᶠ[boxes H x] f) : slot H μ g φ m = slot H μ f φ m := by
  refine eq_of_local (slot_measure W s fun x h => (a x h).imp fun _ a => a.congr (e x h)) (slot_measure W s a) t fun x h => ?_
  obtain ⟨k, a⟩ := a x h
  refine small_intro a.nhds fun ψ t u => ?_
  rw [slot_eq W s t u, slot_eq W s t fun y h => (u h).congr (e y (t.2 h)), pair_congr W (f := g + k) (g := f + k) t fun x h => (e x h).add .rfl]

theorem slot_affine (a : ∀ x ∈ S, AffineAt H f x) : slot H μ f φ m = 0 := by
  have b x h : DiffAt H f x := ⟨0, splits_zero (a x h).concaveAt⟩
  refine eq_of_nonneg (slot_measure W s b) .zero t fun ψ t p => ?_
  have n m : 0 ≤ pair μ ψ m := integral_nonneg p
  linarith [slot_neg W s t b, slot_concave W s t fun x h => (a x h).concaveAt, slot_concave W s t (f := -f) fun x h => (a x h).neg.concaveAt,
    n (f ::ₘ m), n (-f ::ₘ m)]

end

theorem exists_radius {h : κ → X → ℝ} (k : IsCompact K) (a : ∀ i, AffineOn H (h i) K) :
    ∃ R, ∀ {F}, ConcaveOn ℝ (Metric.ball 0 R) F → PolyhedralLimitOn H (fun x => F (h · x)) K := by
  obtain ⟨R, s⟩ := (k.image_of_continuousOn (f := fun x i => h i x) (continuousOn_pi.2 fun i => (a i).concOn.continuousOn)).isBounded.subset_ball 0
  exact ⟨R, fun c => concOn_comp k a Metric.isOpen_ball c fun x m => s ⟨x, m, rfl⟩⟩

theorem exists_compact [Boxed H] {P : Set X → Prop} (e : ∀ᶠ K in (boxes H x).smallSets, P K) : ∃ K ∈ boxes H x, IsCompact K ∧ P K := by
  obtain ⟨U, u, h⟩ := eventually_smallSets.1 e
  obtain ⟨K, m, s, k, -⟩ := exists_box u
  exact ⟨K, m, k, h K s⟩

theorem exists_chart [Boxed H] {u : X → E} (a : SmoothAt H u x) : ∃ (n : ℕ) (h : Fin n → X → ℝ) (Φ : _ → E), ContDiff ℝ ∞ Φ ∧
    ∃ K ∈ boxes H x, IsCompact K ∧ (∀ a, AffineOn H (h a) K) ∧ ∀ y ∈ K, u y = Φ (h · y) := by
  obtain ⟨n, h, Φ, d, a, e⟩ := a
  exact ⟨n, h, Φ, d, exists_compact ((eventually_all.2 fun i => affineAt_iff.1 (a i)).and e.smallSets)⟩

theorem diffAt [Boxed H] (a : SmoothAt H f x) : DiffAt H f x := by
  obtain ⟨n, h, Φ, d, K, m, k, a, e⟩ := exists_chart a
  obtain ⟨R, c⟩ := exists_radius k a
  obtain ⟨C, p, b⟩ := exists_concaveOn d R
  exact ⟨_, ⟨K, m, c ((concaveOn_quad 0 p.le 0).subset (subset_univ _) (convex_ball ..))⟩, K, m, (c b).congr fun y h => by simp [e y h]; ring⟩

theorem slot_flat (W : IsWalls H d μ) (s : S ⊆ concaveSet H m) {h : κ → X → ℝ} (k : IsCompact K) (a : ∀ i, AffineOn H (h i) K) (b : ∀ x ∈ S, K ∈ boxes H x) :
    ∃ N, IsMeasureOn N S ∧ ∀ x ∈ S, ∀ G : _ → ℝ, ContDiff ℝ ∞ G → fderiv ℝ (fderiv ℝ G) (h · x) = 0 → ∀ ε > 0,
      ∀ᶠ ψ in small S x, 0 ≤ ψ → slot H μ (fun y => G (h · y)) ψ m ≤ ε * N ψ := by
  obtain ⟨R, c⟩ := exists_radius k a
  have q w {C : ℝ} (p : 0 < C) r y (i : y ∈ S) : ConcaveAt H (fun y => C * (r - quad ((h · y) - w))) y :=
    ⟨K, b y i, c ((concaveOn_quad w p.le r).subset (subset_univ _) (convex_ball ..))⟩
  refine ⟨_, pair_measure_cons W s (q 0 one_pos 0), fun x hx G d e ε p => ?_⟩
  obtain ⟨C, C₀, r, r₀, F⟩ := exists_concaveOn_of_flat d e R p
  have w := q (h · x) C₀ r
  have w₁ y i := concaveAt_smul p.le (q 0 one_pos 0 y i)
  have w₂ y i := concaveAt_inf (w y i) concaveAt_zero
  refine small_intro ((continuousAt_of_concave (w x hx)).eventually_const_lt (u := 0) (by simp [quad, *])) fun ψ t u n => ?_
  rw [slot_eq W s t fun y i => ⟨concaveAt_add (w₁ y (t.2 i)) (w₂ y (t.2 i)), K, b y (t.2 i), (c F).congr fun y _ => by simp; ring⟩,
    pair_add W t s w₁ w₂, pair_wall W fun y i => ⟨w y (t.2 i), u i⟩, pair_smul W p, add_zero]
  exact sub_le_self _ (integral_nonneg n)

end QuaternionForms.Walls.Brackets
