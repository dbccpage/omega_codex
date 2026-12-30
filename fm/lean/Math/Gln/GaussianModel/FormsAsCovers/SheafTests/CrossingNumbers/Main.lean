import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.DeepTube

noncomputable section
namespace FormsAsCovers.Tests
open Filter Topology Space Sheaves Finset
open MvPolynomial (X)
variable {P Λ ι : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {A B S Z z Ω α β ξ : P → ℝ}

inductive Sheaves.Formal.Splits {T : Sheaves P} (z : P → ℝ) (G : ι → P → ℝ) : T.Formal Ω → Prop
  | of {F : T.Formal Ω} (i) : F.In (T.LiesOn (G i)) → F.In (T.LiesOn z) →
    (Below (G i) z → ∃ M, T.LiesOn (G i) M ∧ ∀ D, T.Eff D → Below D Ω → F.cone D = T.cone D M) → Splits z G F
  | ext {E F H : T.Formal Ω} : (∀ D, T.Eff D → Below D Ω → T.Ext (E.cone D) (F.cone D) (H.cone D)) → Splits z G E → Splits z G H → Splits z G F

variable (Y) in
def Space.Formally (z Ω A : P → ℝ) (Q : ∀ T : Sheaves P, T.Formal Ω → Prop) : Prop :=
  ∃ s : Set (Σ ι : Type, Fintype ι × (ι → P → ℝ)), s.Countable ∧ (∀ G ∈ s, (∀ i, G.2.2 i ∈ Y.Div ∧ 0 ≤ G.2.2 i) ∧ ∑ i ∈ G.2.1.elems, G.2.2 i = A) ∧
    ∀ᶠ T in Y.rich, ∀ F, (∀ G ∈ s, Formal.Splits z G.2.2 F) → Q T F

theorem Space.Formally.mp {Q Q' : ∀ T : Sheaves P, T.Formal Ω → Prop} (h : Y.Formally z Ω A Q) (l : ∀ᶠ T in Y.rich, ∀ F, Q T F → Q' T F) :
    Y.Formally z Ω A Q' := h.imp fun _ h => ⟨h.1, h.2.1, (h.2.2.and l).mono fun _ h F s => h.2 F (h.1 F s)⟩

theorem Space.Formally.all [Countable ι] {Q : ι → ∀ T : Sheaves P, T.Formal Ω → Prop} (h : ∀ i, Y.Formally z Ω A (Q i)) :
    Y.Formally z Ω A fun T F => ∀ i, Q i T F := by
  choose s c g e using h
  exact ⟨⋃ i, s i, Set.countable_iUnion c, fun G m => (Set.mem_iUnion.1 m).elim (g · G),
    (eventually_countable_forall.2 e).mono fun _ h F l i => h i F fun G m => l G (Set.mem_iUnion_of_mem i m)⟩

namespace Patch
variable (π : Patch Y k Λ) {π₀ : Patch Y k Λ} (far : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ) {w v w₀ : Weight Λ} {i j : Fin k} {c C : ℝ}

theorem form_eq_on (e : ∀ p, 0 < S p → w (π.label p) = v (π.label p)) : Y.toChow S (π.form w i j) = Y.toChow S (π.form v i j) := by
  have x (u p s) : weigh π.label w u p = weigh π.label v u p := congrArg (· * _) (e p s)
  simp [form, cls_congr (x _) (π.weigh_a w i) (π.weigh_a v i), cls_congr (x _) (π.weigh_b w j) (π.weigh_b v j)]

variable {π far} in
theorem Crosses.congr (h : π.Crosses far v w Z z B S i j) (d : S ∈ Y.Div) (l : S ≤ Z) (b : B ∈ Y.small .univ z)
    (e : ∀ p, 0 < S p → v (π.label p) = w₀ (π.label p)) : π.Crosses far w₀ w Z z B S i j := by
  have n := Ideal.mul_mem_left _ (X (π.a i) ^ (k - 1)) (toChow_eq.1 (π.form_eq_on (w := v * w) (v := w₀ * w) (i := i) (j := j) fun p s => congrArg (· * _) (e p s)))
  filter_upwards [h, eventually_null n d, eventually_small b] with T h n b a χ test test' F f
  refine (h a χ test test' F f).trans (f.signed_congr (thick_liesOn S) b fun N s _ => sub_eq_zero.1 ?_)
  simpa only [mul_sub, map_sub, LinearMap.sub_apply, Pi.sub_apply] using n (test.mono fun _ n => n.mono fun p _ => l p) s

theorem crosses_of_zero (d : S ∈ Y.Div) (l : S ≤ Z ⊓ π.piece i j) (b : B ∈ Y.small .univ z) (e : ∀ p, 0 < S p → w (π.label p) = 0) :
    π.Crosses far v w Z z B S i j := by
  have n (v : Weight Λ) : π.form (v * w) i j ∈ Y.null S := by
    rw [mem_null, π.form_eq_on (v := 0) fun p s => by simp [e p s]]
    simpa [mem_null] using π.form_linear (D := S) (i := i) (j := j) (w := 0) (w' := 0) 0 0
  filter_upwards [eventually_null (one_mul w ▸ n 1) d, eventually_null (Ideal.mul_mem_left _ (X (π.a i) ^ (k - 1)) (n v)) d, eventually_small b]
    with T n n' b a χ test ⟨_, test'⟩ F f
  have on (N) (n : T.LiesOn S N) : T.LiesOn Z N := n.mono fun p _ => (l p).trans inf_le_left
  exact f.signed_congr (thick_liesOn S) b fun N s _ => (n (test'.mono on) s).trans (n' (test.mono on) s).symm

theorem crosses_of_same (d : S ∈ Y.Div) (l : S ≤ Z ⊓ π.piece i j) (b : B ∈ Y.small .univ z)
    (h : π.Meets π₀ far w₀ v Z S (-π.a i) (π.b j)) : π.Crosses far ((k : ℝ) • v) w Z z B S i j := by
  have le (p) : S p ≤ π.e p - max (π.a i p) (π.b j p) := (l p).trans inf_le_right
  have sq : π.theta i j * (π.theta i j - (k : Poly P) * X (π.a i) ^ (k - 1)) ∈ Y.null S := by
    have a := null_mono (D' := S) (π.left.pow π.isLabel.div i) fun p _ => (le p).trans (sub_le_sub_left le_sup_left _)
    have b := null_mono (D' := S) (π.right.pow π.isLabel.div j) fun p _ => (le p).trans (sub_le_sub_left le_sup_right _)
    obtain ⟨g, e, -⟩ := exists_geom_sub (X (π.a i) : Poly P) (-X (π.b j)) (X (π.a i)) k
    rw [← geom_sum₂_self, ← geom, theta, e, ← neg_sub, neg_mul_comm, ← mul_assoc, geom_mul, neg_pow]
    exact Ideal.mul_mem_right _ _ (sub_mem a (Ideal.mul_mem_left _ _ b))
  have n := mem_null.1 <| π.isLabel.null (D := S) ((π.freezes_form (v * w) i j).mul (π.theta i j - (k : Poly P) * X (π.a i) ^ (k - 1)))
    (fun p _ => (le p).trans (π.piece_le i j p)) fun x => ⟨_, univ_mem, by simpa only [mul_assoc, Set.preimage_univ, Set.indicator_univ] using Ideal.mul_mem_left _ _ sq⟩
  have e := toChow_eq.2 (π.form_linear (D := S) (i := i) (j := j) (w := v * w) (w' := 0) k 0)
  have n' : geom k (-X (-π.a i)) (-X (π.b j)) * π.form (v * w) i j - X (π.a i) ^ (k - 1) * π.form ((k : ℝ) • v * w) i j ∈ Y.null S := by
    simp only [mem_null, theta, map_mul, map_sub, map_geom, map_neg, map_pow, mk_X, cls_neg (π.left.div i), smul_mul_assoc, smul_zero, add_zero,
      map_natCast, map_zero, neg_neg, zero_mul] at n e ⊢
    linear_combination n - Y.cls S (π.a i) ^ (k - 1) * e
  filter_upwards [h.eventually d (l.trans (inf_le_inf_left _ (π.piece_le i j))) w i j, eventually_null n' d, eventually_small b]
    with T m n b a χ test ⟨_, add, _, _⟩ F f
  refine f.signed_congr (thick_liesOn S) b fun N s _ => (m a χ test add N s).trans (sub_eq_zero.1 ?_)
  simpa only [map_sub, LinearMap.sub_apply, Pi.sub_apply] using n (test.mono fun _ n => n.mono fun p _ => (l p).trans inf_le_left) s

def Compares (T : Sheaves P) (w w' : Weight Λ) (Z : P → ℝ) (t t' : T.Ob → ℝ) : Prop :=
  ∃ χ, (∀ s ∈ [χ, far T χ, t, t'], ∃ a, T.IsTest (T.LiesOn Z) a s) ∧ π.IsFar T w Z (far T χ) t ∧ π.IsFar T w' Z χ t'

theorem crossing (h : π.Admits w A c) (dz : z ∈ Y.Div) (nz : 0 ≤ z) (big : Below z Ω) (b : B ∈ Y.small .univ Ω) (flat : X B ∈ Y.null (A ⊓ z)) (hC : 0 ≤ C)
    (loc : ∀ x ∈ tsupport w, ∃ U ∈ 𝓝 x, ∀ i j, ∀ S ∈ Y.Div, S ≤ A ⊓ z ⊓ π.piece i j → (∀ p, 0 < S p → C * z p < π.e p ∧ π.label p ∈ U) →
      X ξ - X (π.a i) ∈ Y.null S ∧ π.Crosses far v w (A ⊓ z) Ω B S i j) :
    Y.Formally z Ω A fun T F => ∀ t t', π.Compares far T w (v * w) (A ⊓ z) t t' → F.signed B t = F.signed B (T.op (X ξ ^ (k - 1)) t') := by
  have dZ := inf_div h.div dz
  have de := π.isLabel.div
  have dA := h.div
  let Good (S) := ∀ᶠ T in Y.rich, ∀ F : T.Formal Ω, F.In (T.LiesOn (A ⊓ z ⊓ S)) → ∀ t t', π.Compares far T w (v * w) (A ⊓ z) t t' →
    F.signed B t = F.signed B (T.op (X ξ ^ (k - 1)) t')
  have dw (φ) := π.isLabel.weigh_div φ de (.of_le π.isLabel.nonneg le_rfl)
  have near (x) (m : x ∈ tsupport w) : ∃ φ : Weight Λ, 1 < φ x ∧ (∀ y, 0 ≤ φ y) ∧ ∀ i j, Good ((π.e ⊓ weigh π.label φ π.e - C • z) ⊓ π.piece i j) := by
    obtain ⟨U, u, l⟩ := loc x m
    obtain ⟨φ, one, s⟩ := Weight.exists_bump x u
    refine ⟨φ, one, fun y => (s y).1, fun i j => ?_⟩
    have := π.piece_div i j
    have d : A ⊓ z ⊓ ((π.e ⊓ weigh π.label φ π.e - C • z) ⊓ π.piece i j) ∈ Y.Div := by divisor
    obtain ⟨n, cr⟩ := l i j _ d (inf_le_inf_left _ inf_le_right) fun p q => by
      simp [weigh] at q
      exact ⟨q.2.1.1, (s _).2 fun e => by simp [e] at q; linarith [mul_nonneg hC (nz p)]⟩
    filter_upwards [cr, eventually_small b, eventually_null (Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ (k - 1)) n) d] with T cr b n
    rintro F f t t' ⟨χ, tests, f₁, f₂⟩
    obtain ⟨a, test⟩ := tests χ (by simp)
    obtain ⟨_, test'⟩ := tests t' (by simp)
    rw [f.signed_congr (thick_liesOn _) b fun N s _ => f₁.cycle (s.mono fun _ _ => inf_le_left) (s.mono fun _ _ => inf_le_right.trans inf_le_right),
      cr a χ test (tests _ (by simp)) F f, op_mul]
    refine f.signed_congr (thick_liesOn _) b fun N s _ => ?_
    have := n (test'.mono fun _ s => s.mono fun _ _ => inf_le_left) s
    simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero] at this
    rw [this]
    exact (thick_liesOn _).op_congr (fun N s => (f₂.cycle (s.mono fun _ _ => inf_le_left) (s.mono fun _ _ => inf_le_right.trans inf_le_right)).symm) _ s
  choose! φ one pos near using near
  obtain ⟨K, cpt, mem⟩ := π.isLabel.compact
  obtain ⟨s, sub, cov⟩ := (cpt.inter_right (isClosed_tsupport w)).elim_nhds_subcover (fun x => φ x ⁻¹' Set.Ioi 1)
    fun x m => (isOpen_Ioi.preimage (φ x).continuous).mem_nhds (one x m.2)
  let R := A - c • ∑ x ∈ s, π.e ⊓ weigh π.label (φ x) π.e
  have dR : R ∈ Y.Div := by unfold R; divisor
  have main : Good R := by
    have l (p) (e : 0 < π.e p) (n : w (π.label p) ≠ 0) : R p ≤ c * π.main p := by
      obtain ⟨x, m, l⟩ := Set.mem_iUnion₂.1 (cov ⟨mem p e, subset_tsupport _ n⟩)
      have := single_le_sum (f := fun x => min (π.e p) (φ x (π.label p) * π.e p)) (fun x m => le_min e.le (mul_nonneg (pos x (sub x m).2 _) e.le)) m
      simp only [min_eq_left (le_mul_of_one_le_left e.le (le_of_lt l))] at this
      simp only [R, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Pi.inf_apply, weigh, smul_eq_mul]
      nlinarith [h.le p e n, h.pos]
    filter_upwards [π.vanishes dZ dR h.pos.le fun p _ => l p, π.vanishes (w := v * w) dZ dR h.pos.le fun p _ e n => l p e (right_ne_zero_of_mul n),
      eventually_small b] with T v₁ v₂ b
    rintro F f t t' ⟨χ, tests, f₁, f₂⟩
    have on (s m) := (tests s m).choose_spec.mono fun _ (s : T.LiesOn (A ⊓ z ⊓ π.e) _) => s.mono fun _ _ => inf_le_left
    refine f.signed_congr (thick_liesOn _) b fun N s _ => ?_
    rw [v₁ _ _ _ (on _ (by simp)) f₁ N (s.mono fun _ _ => inf_le_left) (s.mono fun _ _ => inf_le_right), (thick_liesOn (A ⊓ z ⊓ R)).op_congr (χ' := 0)
      (fun N s => v₂ _ _ _ (on _ (by simp)) f₂ N (s.mono fun _ _ => inf_le_left) (s.mono fun _ _ => inf_le_right)) _ s]
    simp
  let D : Option (s × Option (Fin k × Fin k)) → P → ℝ := fun x => x.elim R fun x =>
    x.2.elim (C • z) fun y => (π.e ⊓ weigh π.label (φ x.1) π.e - C • z) ⊓ π.piece y.1 y.2
  have dD (x) : D x ∈ Y.Div := by have := π.piece_div; rcases x with _ | ⟨x, _ | y⟩ <;> simp only [D, Option.elim] <;> divisor
  have hc := h.pos
  obtain ⟨G, g, sum⟩ := exists_parts (F := fun x => (c + 1) • (D x ⊔ 0)) univ (fun x => by divisor) (fun x => smul_nonneg (by positivity) le_sup_right)
      h.div h.nonneg fun p => by
    have e (x : s) : (π.e ⊓ weigh π.label (φ x) π.e) p ≤ ∑ y, max (D (some (x, y)) p) 0 := by
      obtain ⟨i, j, e⟩ := π.exists_piece p
      rw [Fintype.sum_option]
      refine le_trans ?_ (add_le_add le_sup_left (le_sup_left.trans (single_le_sum (fun _ _ => le_sup_right) (mem_univ (i, j)))))
      have := mul_nonneg hC (nz p)
      simp only [D, Option.elim, Pi.inf_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e]; grind
    have l := sum_le_sum fun x (_ : x ∈ univ) => e x
    have n : 0 ≤ ∑ x : s, ∑ y, max (D (some (x, y)) p) 0 := by positivity
    have r : D none p = A p - c * ∑ x : s, (π.e ⊓ weigh π.label (φ x) π.e) p := by simp [D, R, ← sum_attach s]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, ← mul_sum]
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    nlinarith [le_max_left (D none p) 0, le_max_right (D none p) 0]
  have le (x p) (q : 0 < G x p) : G x p ≤ (c + 1) * D x p := by
    have : G x p ≤ (c + 1) * max (D x p) 0 := ((g x).2.2 p).trans inf_le_right
    rwa [max_eq_left (le_of_not_ge fun l => by simp [l] at this; linarith)] at this
  have good (x) (n : ¬Below (G x) z) : Good (D x) := by
    rcases x with _ | ⟨x, _ | y⟩
    · exact main
    · refine (n ⟨(c + 1) * C, by positivity, fun p => ?_⟩).elim
      simpa [abs_of_nonneg ((g _).2.1 p), D, mul_nonneg hC (nz p), mul_assoc] using ((g (some (x, none))).2.2 p).trans inf_le_right
    · exact near x (sub x x.2).2 ..
  refine ⟨{⟨_, inferInstance, G⟩}, Set.countable_singleton _, forall_eq.2 ⟨fun x => ⟨(g x).1, (g x).2.1⟩, sum⟩, ?_⟩
  filter_upwards [Filter.eventually_all.2 fun x => Filter.eventually_all.2 (good x), eventually_inf dA dz,
    Filter.eventually_all.2 fun x => eventually_inf dZ (dD x), eventually_small b, eventually_null flat dZ] with T good inf inf' b flat F split t t' cmp
  have q := thick_liesOn (T := T) (A ⊓ z)
  obtain ⟨a, test⟩ : ∃ a, T.IsTest (T.LiesOn (A ⊓ z)) a (t - T.op (X ξ ^ (k - 1)) t') := by
    obtain ⟨_, tests, -⟩ := cmp
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (T.op _ t')]
    exact ⟨_, (tests t (by simp)).choose_spec.add ((q.exists_op (tests t' (by simp)).choose_spec _).choose_spec.smul _)⟩
  suffices F.In (T.LiesOn (A ⊓ z)) ∧ F.signed B (t - T.op (X ξ ^ (k - 1)) t') = 0 by simpa only [map_sub, sub_eq_zero] using this.2
  replace split : Formal.Splits z G F := split _ rfl
  induction split with
  | @of F x f fz honest =>
    have onA {M} (m : T.LiesOn (G x) M) : T.LiesOn A M := m.mono fun p _ => ((g x).2.2 p).trans inf_le_left
    have on : F.In (T.LiesOn (A ⊓ z)) := fun _ e b => inf _ (onA (f e b)) (fz e b)
    refine ⟨on, ?_⟩
    by_cases l : Below (G x) z
    · obtain ⟨M, m, e⟩ := honest l
      obtain ⟨c, hc, l⟩ := l
      replace m := inf M (onA m) (m.of_le c (fun p _ => le_of_abs_le (l p)) hc)
      simp only [Formal.signed, LinearMap.sub_apply, Formal.res_apply, e _ b.pos.1 b.pos.2, e _ b.neg.1 b.neg.2, ← res_apply]
      have := q.op_X_add test.additive m b.div b.neg.1.1
      rw [add_sub_cancel, flat test m, zero_add] at this
      rw [q.res_eq_op b.pos.1 test.additive m, q.res_eq_op b.neg.1 test.additive m, this, sub_self]
    · rw [map_sub, sub_eq_zero]
      exact good x l F (fun _ e b => inf' x _ (on e b) ((f e b).of_le (c + 1) (le x))) t t' cmp
  | @ext E F H x _ _ e h =>
    have on : F.In (T.LiesOn (A ⊓ z)) := fun D d b => q.ext₂ (x D d b) (e.1 d b) (h.1 d b)
    have {D} (d : T.Eff D ∧ Below D Ω) := q.additive_act test.additive (T.todd D) (x D d.1 d.2) (e.1 d.1 d.2) (on d.1 d.2) (h.1 d.1 d.2)
    simp only [Formal.signed, LinearMap.sub_apply, Formal.res_apply] at e h ⊢
    exact ⟨on, by linear_combination this b.pos - this b.neg + e.2 + h.2⟩

end Patch
end FormsAsCovers.Tests
