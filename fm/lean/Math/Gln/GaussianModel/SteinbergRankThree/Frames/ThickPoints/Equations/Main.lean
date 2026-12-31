import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Jumps
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Cells

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Equations Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {Y A : Ω.Sub Unit} {s : Set ℝ} {t t' T b ε : ℝ}

namespace Symmetries.Jumps
variable {R : v.Symmetries Φ} (h : R.Jumps s t t')
include h

theorem mono {u u' : ℝ} (p : 0 < u) (p' : 0 < t') (l : u ≤ t) (l' : t' ≤ u') : R.Jumps s u u' := fun ε e => by
  have := p.trans_le l; have := p'.trans_le l'
  obtain ⟨ρ, r, Y, A, h, f⟩ := h ((u / t) ^ 2 * ε * (t' / u') ^ 2 / 2) (by positivity)
  refine ⟨(t' / u') ^ 2 * ρ, by positivity, Y, A, ⟨h.1, h.2, fun φ m => ?_⟩, fun n => f ?_⟩
  · have q := R.scale_pos φ
    refine (eventually_acts_le (R.field_le (R.act.mem φ h.2)) (mul_pos q p) (by gcongr) ((h.le φ m).mono fun E k => k.trans_lt ?_)).mono fun _ => le_of_lt
    rw [mul_div_mul_left _ _ q.ne']; linarith [show 0 < (u / t) ^ 2 * ε * (t' / u') ^ 2 * ρ by positivity]
  · simp only [not_le] at n ⊢; exact eventually_acts_le (R.field_le h.2) p' l' n

theorem round (i : v.Isotropic) (p : 0 < t') (l : t' < T) (lt : (t' / T) ^ 2 < b) (e : 0 < ε) :
    ∃ Y A, 0 < exc ⊤ A ∧ R.Holds s t (ε * exc ⊤ A) Y A ∧ ∀ᶠ E in plateau G T, v.leaves E Y A ≤ b * exc ⊤ A := by
  obtain ⟨b₀, lt, gap⟩ := exists_between lt
  obtain ⟨c, pc, i⟩ := i p l lt
  obtain ⟨d, pd, eq⟩ : ∃ d > 0, c * (b - b₀) = 2 * d := ⟨_, half_pos (mul_pos pc (sub_pos.2 gap)), by ring⟩
  obtain ⟨ρ, pρ, Y, A, h, f⟩ := h (ε / (d⁻¹ + 1)) (by positivity)
  have a := R.field_le h.2
  obtain ⟨E, k, x⟩ := (f.and_eventually (isCell S)).exists
  have k := k.trans (v.acts_le_excess x a (Class.top _) le_top)
  have pA := pρ.trans_le k
  obtain ⟨r, rfl⟩ : ∃ r, ρ = r * exc ⊤ A := ⟨_, (div_mul_cancel₀ _ pA.ne').symm⟩
  have pr := pos_of_mul_pos_left pρ pA.le
  have main (n : ℕ) : ∃ Y' A', 0 < exc ⊤ A' ∧ R.Holds s t (n * r * (ε / (d⁻¹ + 1)) * exc ⊤ A') Y' A' ∧
      ∀ᶠ E in plateau G T, v.leaves E Y' A' ≤ b * exc ⊤ A' ∨ v.leaves E Y' A' ≤ (1 - n * r * d) * exc ⊤ A' := by
    induction n with
    | zero =>
      refine ⟨⊥, ⊥, by simp, ⟨Class.bot _, Class.bot _, fun φ _ => (isCell S).mono fun E e => ?_⟩, .of_forall fun E => .inr ?_⟩
      · simp [v.acts_bot e (Class.bot _)]
      · simp [leaves, v.acts_nonneg]
    | succ n ih =>
      obtain ⟨Z, z, oY, oA⟩ := Sys.exists_sites Y A
      obtain ⟨Y', A', p', h', ih⟩ := ih
      obtain ⟨g, y', a'⟩ := exists_copy Y' A' z
      have k := h'.copy g
      obtain ⟨u, i⟩ := i (R.field_le h.1) a (R.field_le k.1) (R.field_le k.2) oY oA y' a' pρ f (r * d * (exc ⊤ A * exc ⊤ A')) (by positivity)
      have o := (v.act u).on a oA
      have top : exc ⊤ (v.act u A ⊔ perm g A') = exc ⊤ A * exc ⊤ A' := by rw [excess_top_sum_eq_mul o a', excess_top_perm, excess_top_act (a := a)]
      refine ⟨_, _, top ▸ mul_pos pA p', ((h.translate u).sum k ((v.act u).on (R.field_le h.1) oY) o y' a').mono (le_of_eq ?_), ?_⟩
      · rw [top, excess_top_perm, excess_top_act (a := a)]; push_cast; ring
      filter_upwards [i, ih, isCell S] with E i ih e
      have m := v.leaves_sum_le e (R.field_le k.2) (v.act.mem u a) y' a' (by rwa [compl_compl]) (v.act u Y)
      have same : v.leaves E (perm g Y') (perm g A') = v.leaves E Y' A' := by rw [leaves, leaves, excess_top_perm, v.acts_perm e (R.field_le h'.2)]
      rw [sup_comm, sup_comm (perm g A'), same, excess_top_act (a := a)] at m
      rw [same, excess_top_perm] at i
      rw [top]; push_cast
      obtain le | lt := le_or_gt (v.leaves E Y' A') (b * exc ⊤ A')
      · exact .inl (by linarith [mul_le_mul_of_nonneg_right le pA.le])
      · exact .inr (by linear_combination i + exc ⊤ A * ih.resolve_left lt.not_ge + c * r * exc ⊤ A * lt.le - r * exc ⊤ A * exc ⊤ A' * eq)
  obtain ⟨Y', A', p', h', f⟩ := main ⌈d⁻¹ / r⌉₊
  have lo := (div_le_iff₀ pr).1 (Nat.le_ceil (d⁻¹ / r))
  have hi : ⌈d⁻¹ / r⌉₊ * r ≤ d⁻¹ + 1 := by
    grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ pr.ne']; nlinarith
  refine ⟨Y', A', p', h'.mono (by grw [hi]; exact le_of_eq (by field_simp)), f.mono fun E h => h.elim id fun h => h.trans ?_⟩
  gcongr; grw [← lo, inv_mul_cancel₀ pd.ne']; linarith [sq_nonneg (t' / T)]

theorem strong (i : v.Isotropic) (p : 0 < t') (l : t' < T) :
    ∃ c > 0, ∀ ε > 0, ∃ Y A, 0 < exc ⊤ A ∧ R.Holds s t (ε * exc ⊤ A) Y A ∧ ∃ᶠ E in plateau G T, c * exc ⊤ A ≤ v.acts E Y A := by
  have q := p.trans l
  have := plateau_neBot (G := G) q
  obtain ⟨b, lt, one⟩ := exists_between (pow_lt_one₀ (div_pos p q).le ((div_lt_one q).2 l) two_ne_zero)
  refine ⟨1 - b, sub_pos.2 one, fun ε e => ?_⟩
  obtain ⟨Y, A, a, h, k⟩ := h.round i p l lt e
  exact ⟨Y, A, a, h, k.frequently.mono fun E k => by rw [leaves] at k; linarith⟩

theorem add {u u' w w' : ℝ} (k : R.Jumps s u u') (i : v.Isotropic) (o : v.AddsOrders) (f : s.Finite) (p : 0 < t) (p' : 0 < t') (q' : 0 < u')
    (l₁ : t < w) (l₂ : u ≤ w) (l : w < t + u) (l' : t' + u' < w') : R.Jumps s w w' := fun ε e => by
  obtain ⟨η, pη, eq⟩ : ∃ η > 0, w' = t' + u' + 3 * η := ⟨(w' - t' - u') / 3, by linarith, by ring⟩
  have pw : 0 < w' := by linarith
  obtain ⟨c₁, p₁, h⟩ := h.strong i p' (lt_add_of_pos_right _ pη)
  obtain ⟨c₂, p₂, k⟩ := k.strong i q' (lt_add_of_pos_right _ pη)
  obtain ⟨C, o⟩ := o
  obtain ⟨K, prod, pK⟩ := (((f.inter_of_left (.Ioi 0)).eventually_all.2 fun a m => v.acts_product (mul_pos m.2 p) (mul_lt_mul_of_pos_left l₁ m.2)
    (mul_le_mul_of_nonneg_left l₂ (le_of_lt m.2)) (mul_add a t u ▸ mul_lt_mul_of_pos_left l m.2)).and (eventually_gt_atTop 0)).exists
  obtain ⟨δ, d, hδ⟩ : ∃ δ > 0, 2 * K * δ = ε * ((η / w') ^ C * c₁ * c₂) := ⟨ε * ((η / w') ^ C * c₁ * c₂) / (2 * K), by positivity, by field_simp⟩
  obtain ⟨Y, A, a, h, fails⟩ := h δ d
  obtain ⟨Y', A', a', k, fails'⟩ := k (δ * exc ⊤ A) (by positivity)
  obtain ⟨Z, z, oY, oA⟩ := Sys.exists_sites Y A
  obtain ⟨g, oY', oA'⟩ := exists_copy Y' A' z
  have fails' := fails'.mp ((isCell S).mono fun E e => (v.acts_perm e (R.field_le k.2) g Y').ge.trans')
  have k := k.copy g
  obtain ⟨x, fails⟩ := o (t := t' + η) (t' := u' + η) (T := w') pη (by linarith) (by linarith) (by linarith) (R.field_le h.1) (R.field_le h.2)
    (R.field_le k.1) (R.field_le k.2) oY oA oY' oA' (by positivity) (by positivity) fails fails'
  have oY := (v.act x).on (R.field_le h.1) oY
  have oA := (v.act x).on (R.field_le h.2) oA
  have h := h.translate x
  refine ⟨_, by positivity, _, _, ⟨Class.inf _ h.1 k.1, Class.sup _ h.2 k.2, fun φ m => ?_⟩, fails⟩
  rw [PHom.map_inf _ h.1 k.1, PHom.map_sup _ h.2 k.2]
  refine (prod _ ⟨m, R.scale_pos φ⟩ (R.field_le (R.act.mem φ h.2)) (R.field_le (R.act.mem φ k.2)) ((R.act φ).on h.1 oY) ((R.act φ).on h.2 oA)
    ((R.act φ).on k.1 oY') ((R.act φ).on k.2 oA') (h.le φ m) (k.le φ m)).mono fun E l => l.trans_eq ?_
  rw [R.excess_top_symmetry_act k.2, excess_top_perm]; linear_combination exc ⊤ A * exc ⊤ A' * hδ

end Symmetries.Jumps

namespace Setting
variable (R : v.Setting Φ) (i : v.Isotropic) (o : v.AddsOrders)
include i o

theorem jumps (f : s.Finite) (p : 0 < t) (l : t < t') : R.Jumps s t t' := by
  obtain ⟨q, gt, lt⟩ := (ContinuousAt.eventually_lt (f := fun q : ℝ => q ^ 3 * t) (x₀ := 1) (by fun_prop) continuousAt_const (by simpa using l)).exists_gt
  have pq := one_pos.trans gt
  obtain ⟨u, ⟨a, m, j⟩, pu, small⟩ := ((R.frequently_jumps o f gt).and_eventually
    (Ioo_mem_nhdsGT (div_pos (sub_pos.2 lt) (show 0 < q + q ^ 2 by positivity)))).exists
  have j : R.Jumps s u (q * u) := j.mono pu (mul_pos m.1 pu) le_rfl (by grw [m.2])
  have main (n : ℕ) : R.Jumps s (u + n * (u / q)) (q * u + n * (q ^ 2 * u)) := by
    induction n with
    | zero => simpa using j
    | succ n ih =>
      have := div_pos pu pq
      exact ih.add j i o f (by positivity) (by positivity) (by positivity) (by push_cast; linarith) (le_add_of_nonneg_right (by positivity))
        (by push_cast; linarith [div_lt_self pu gt]) (by push_cast; nlinarith [mul_pos pq pu])
  refine (main ⌈t * q / u⌉₊).mono p (by positivity) ?_ ?_
  · grw [← Nat.le_ceil, show t * q / u * (u / q) = t by field_simp]; linarith
  · grw [Nat.ceil_lt_add_one (by positivity), add_mul, show t * q / u * (q ^ 2 * u) = q ^ 3 * t by field_simp]
    linarith [(lt_div_iff₀ (by positivity)).1 small]

theorem hasIdeals : R.HasIdeals := fun {s t T} f p l ε e => by
  obtain ⟨t', gt, lt, b⟩ := ((eventually_lt_nhds l).and
    (ContinuousAt.eventually_lt (f := fun x : ℝ => (x / T) ^ 2) (by fun_prop) continuousAt_const (lt_add_of_pos_right _ e))).exists_gt
  exact (R.jumps i o f p gt).round i (p.trans gt) lt b e

theorem hasEquations : R.HasEquations := R.hasEquations_of_ideals (R.hasIdeals i o)

end Setting
end SteinbergRankThree.Surface.Var
