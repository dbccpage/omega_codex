import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.SmallStars

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Set Polynomial

variable [SteinbergRankThree.Datum] {P Q : Type} [Leaf P] [Leaf Q] {U Y : Set P} {u u' : ℝ → P → ℝ} {T : Set Cl} {c : Cl → P} {π a b : Cl} {θ κ B ε : ℝ} {z : P} {R : ℕ}

namespace IsSuper

theorem comp (h : IsSuper U u) {Y : Set Q} (φ : Q → P) (k : ∀ T c, IsCurve T Y c → IsCurve T U fun t => φ (c t)) (m : ∀ z ∈ Y, φ z ∈ U) :
    IsSuper Y fun θ z => u θ (φ z) :=
  ⟨fun z k => h.nonneg _ (m z k), fun z k => h.concave _ (m z k), fun c => h.disc (k _ _ c), fun c => h.star (k _ _ c)⟩

theorem pull (h : IsSuper U u) {Y : Set Q} (φ : Q → P) (m : ∀ z ∈ Y, φ z ∈ U) (k : ∀ T c, IsCurve T Y c → ∀ v, RatOn T fun t => coord (φ (c t)) v) :
    IsSuper Y fun θ z => u θ (φ z) := h.comp φ (fun T c h => ⟨fun t k => m _ (h.mem t k), k T c h⟩) m

theorem mono (h : IsSuper Y u) (s : U ⊆ Y) : IsSuper U u := h.pull id s fun _ _ c => c.rat

theorem steps (h : IsSuper U u) (k : IsCurve T U c) (n : π ≠ 0) (l : ‖π‖ < 1) : Steps π T fun θ t => u θ (c t) :=
  steps_of n l fun a b _ => h.star (k.affine a b)

theorem eventually_le (h : IsSuper U u) (k : IsCurve T U c) {x : Cl} (l : ‖x‖ ≤ 1) (i : ∀ t, ‖t - x‖ < 1 → a + b * t ∈ T)
    (e : ∀ᶠ t in gaussPoint, a + b * t ∈ T) (p : 0 ≤ θ) (q : 0 < ε) : ∀ᶠ t in gaussPoint, u θ (c (a + b * t)) ≤ u θ (c (a + b * x)) + ε := by
  have := h.disc ((k.affine a b).affine x 1) (fun t l => i _ (by simpa)) ((tendsto_affine l norm_one).eventually e) θ p ε q
  simpa using (tendsto_shift (a := -x) (by simpa)).eventually this

theorem le_of_eventually (h : IsSuper U u) (k : IsCurve T U c) {x : Cl} (l : ‖x‖ ≤ 1) (i : ∀ t, ‖t - x‖ < 1 → a + b * t ∈ T) (p : 0 ≤ θ)
    (e : ∀ᶠ t in gaussPoint, a + b * t ∈ T ∧ B ≤ u θ (c (a + b * t))) : B ≤ u θ (c (a + b * x)) := le_of_forall_pos_le_add fun _ q =>
  (e.and (h.eventually_le k l i (e.mono fun _ h => h.1) p q)).exists.elim fun _ h => h.1.2.trans h.2

theorem add (h : IsSuper U u) (k : IsSuper U u') : IsSuper U fun θ z => u θ z + u' θ z := by
  refine ⟨fun z m θ p => add_nonneg (h.nonneg z m θ p) (k.nonneg z m θ p), fun z m => (h.concave z m).add (k.concave z m), fun c i e θ p ε q => ?_,
    fun {T c S π} C s θ θ' B' θs B p ps e far near => ?_⟩
  · filter_upwards [h.disc c i e θ p _ (half_pos q), k.disc c i e θ p _ (half_pos q)] with t _ _; linarith
  have split (a b) {θ B} (p : 0 ≤ θ) (m : ∀ᶠ t in gaussPoint, a + b * t ∈ T) (e : ∀ᶠ t in gaussPoint, B ≤ u θ (c (a + b * t)) + u' θ (c (a + b * t))) :
      ∃ A, (∀ᶠ t in gaussPoint, A ≤ u θ (c (a + b * t))) ∧ ∀ᶠ t in gaussPoint, B - A ≤ u' θ (c (a + b * t)) := by
    let G := {x : Cl | ‖x‖ = 1 ∧ ∀ t, ‖t - x‖ < 1 → a + b * t ∈ T}
    have g : ∀ᶠ x in gaussPoint, x ∈ G := gauss_norm.and (gauss_class m)
    have : Nonempty G := g.exists.elim fun x m => ⟨x, m⟩
    have key (y x : G) : B - u' θ (c (a + b * y)) ≤ u θ (c (a + b * x)) := le_of_forall_pos_le_add fun ε q => by
      obtain ⟨t, _, _, _⟩ := (e.and ((h.eventually_le C x.2.1.le x.2.2 m p (half_pos q)).and (k.eventually_le C y.2.1.le y.2.2 m p (half_pos q)))).exists
      linarith
    exact ⟨⨅ x : G, u θ (c (a + b * x)), g.mono fun x m => ciInf_le_of_le ⟨_, forall_mem_range.2 (key ⟨x, m⟩)⟩ ⟨x, m⟩ le_rfl,
      g.mono fun x m => sub_le_comm.1 (le_ciInf (key ⟨x, m⟩))⟩
  obtain ⟨A', f, f'⟩ := split 0 π⁻¹ (B := B') p (by simpa [inv_mul_eq_div] using s.far) (by simpa [inv_mul_eq_div] using far)
  simp only [zero_add, inv_mul_eq_div] at f f'
  choose! A n n' using fun a m => split a π (ps a m) (s.near a m) (near a m)
  have := add_le_add (h.star C s θ θ' _ θs _ p ps e f n) (k.star C s θ θ' _ θs _ p ps e f' n')
  rw [Finset.sum_sub_distrib] at this; dsimp only at this ⊢; linarith

theorem const (p : 0 ≤ B) : IsSuper U fun _ _ => B := by
  refine ⟨by simp [p], fun _ _ => concaveOn_const _ (convex_Ici _), fun _ _ _ _ _ _ q => by simp [q.le], fun _ _ _ _ _ _ _ _ _ _ f n => ?_⟩
  simp only [eventually_const] at f n
  grw [f, Finset.sum_le_sum n]; simp [add_mul, add_comm]

theorem sum {ι : Type*} (s : Finset ι) {u : ι → ℝ → P → ℝ} (h : ∀ i, IsSuper U (u i)) : IsSuper U fun θ z => ∑ i ∈ s, u i θ z := by
  induction s using Finset.cons_induction with
  | empty => exact const le_rfl
  | cons i s _ k => simpa only [Finset.sum_cons] using (h i).add k

theorem le_rate (h : IsSuper U u) (m : z ∈ U) : κ ≤ rate (u · z) ↔ ∀ θ ≥ 0, κ * θ ≤ u θ z := by
  rw [rate, le_ciInf_iff ⟨0, forall_mem_range.2 fun θ : Ioi (0 : ℝ) => div_nonneg (h.nonneg z m θ θ.2.le) θ.2.le⟩]
  refine ⟨fun k θ p => ?_, fun k θ => (le_div_iff₀ θ.2).2 (k θ θ.2.le)⟩
  obtain rfl | q := p.eq_or_lt
  exacts [by simpa using h.nonneg z m 0 p, (le_div_iff₀ q).1 (k ⟨θ, q⟩)]

theorem rate_nonneg (h : IsSuper U u) (m : z ∈ U) : 0 ≤ rate (u · z) := (h.le_rate m).2 (by simpa using h.nonneg z m)

theorem tendsto_rate (h : IsSuper U u) {z} (m : z ∈ U) : Tendsto (fun θ => u θ z / θ) atTop (𝓝 (rate (u · z))) := by
  refine tendsto_order.2 ⟨fun κ l => (eventually_gt_atTop 0).mono fun θ p => l.trans_le ((le_div_iff₀ p).2 ((h.le_rate m).1 le_rfl θ p.le)), fun κ l => ?_⟩
  obtain ⟨⟨s, p : 0 < s⟩, l⟩ := exists_lt_of_ciInf_lt l
  refine (eventually_ge_atTop s).mono fun θ k => lt_of_le_of_lt ?_ l
  have q := p.trans_le k
  have w := sub_nonneg.2 ((div_le_one q).2 k)
  have := (h.concave z m).2 (x := 0) (y := θ) (by simp) q.le w (div_pos p q).le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ q.ne'] at this
  rw [le_div_iff₀ p]; linear_combination this + mul_nonneg w (h.nonneg z m 0 le_rfl)

theorem mul_le (h : IsSuper U u) (m : z ∈ U) (k : ∃ᶠ θ in atTop, κ * θ - B ≤ u θ z) : ∀ θ ≥ 0, κ * θ ≤ u θ z := by
  refine (h.le_rate m).1 ((ge_of_tendsto_of_frequently ((h.tendsto_rate m).add (tendsto_id.const_div_atTop B)) ?_).trans (add_zero _).le)
  exact (k.and_eventually (eventually_gt_atTop 0)).mono fun θ ⟨l, p⟩ => by rw [id, ← add_div, le_div_iff₀ p]; linarith

end IsSuper

def Close (ρ : ℝ) (T : Set Cl) (s t : Cl) : Prop := ∀ γ ∉ T, ρ * ‖s - γ‖ ≤ ‖t - γ‖

theorem Close.eval {ρ s t} (h : Close ρ T s t) (r : ρ ∈ Icc 0 1) (q : Cl[X]) (n : ∀ t ∈ T, q.eval t ≠ 0) {d} (l : q.natDegree ≤ d) :
    ρ ^ d * ‖q.eval s‖ ≤ ‖q.eval t‖ := by
  grw [pow_le_pow_of_le_one r.1 r.2 l]; clear l
  induction q using roots_induction with
  | const => simp
  | step q γ z i =>
    rw [natDegree_mul (X_sub_C_ne_zero _) z]
    simp only [natDegree_X_sub_C, pow_add, pow_one, eval_mul, norm_mul, eval_sub, eval_X, eval_C] at n ⊢
    rw [mul_mul_mul_comm]; have := r.1
    exact mul_le_mul (h γ fun m => n γ m (by simp)) (i fun t m => right_ne_zero_of_mul (n t m)) (by positivity) (by positivity)

theorem IsCurve.exists_degree (h : IsCurve T U c) : ∃ d : ℕ, ∀ ρ ∈ Icc 0 1, ∀ s ∈ T, ∀ t ∈ T, Close ρ T s t → Close ρ T t s → ∀ a ∈ walls (P := P),
    ρ ^ d * ‖a (coord (c s))‖ ≤ ‖a (coord (c t))‖ := by
  obtain ⟨p, q, e⟩ := h.exists_denom
  obtain ⟨d, l, k⟩ := ((eventually_ge_atTop q.natDegree).and (eventually_all.2 fun v => eventually_ge_atTop (p v).natDegree)).exists
  refine ⟨d + d, fun ρ r s ms t mt x y a w => ?_⟩
  obtain ⟨b, -, f⟩ := Leaf.isWall a w
  let g := b.1 • q + ∑ v, b.2 v • p v
  have f (t) (m : t ∈ T) : a (coord (c t)) = g.eval t / q.eval t := by
    simp [f, g, e t m, add_div, eval_finsetSum, Finset.sum_div, Algebra.smul_def, mul_div_assoc]
  have x := x.eval r g (fun t m z => wall_ne_zero w (c t) (by simp [f t m, z])) (natDegree_add_le_of_degree_le ((natDegree_smul_le ..).trans l)
    (natDegree_sum_le_of_forall_le _ _ fun v _ => (natDegree_smul_le ..).trans (k v)))
  have y := y.eval r q (fun t m => (e t m).1) l
  rw [f s ms, f t mt, norm_div, norm_div, ← mul_div_assoc, div_le_div_iff₀ (norm_pos_iff.2 (e s ms).1) (norm_pos_iff.2 (e t mt).1)]
  have := r.1
  linear_combination mul_le_mul x y (by positivity) (by positivity)

theorem IsSuper.of_around {δ : ℝ} (p : 1 < δ) (h : ∀ z ∈ region P R, IsSuper (around R δ z) u) : IsSuper (region P R) u := by
  have self (z) (m : z ∈ region P R) : z ∈ around R δ z := ⟨m, fun _ _ => and_self_iff.2 (le_mul_of_one_le_left (norm_nonneg _) p.le)⟩
  have pos (z m) := (h z m).nonneg z (self z m)
  have key {T c} (C : IsCurve T (region P R) c) : ∀ᶠ ρ in 𝓝 1, ρ ≤ 1 → ∀ a b, (∀ t, ‖t‖ < 1 → a + b * t ∈ T) →
      IsCurve {t | a + b * t ∈ T ∧ ρ * ‖t‖ ≤ 1 ∧ ∀ γ, ‖γ - t‖ < ρ * ‖t‖ → a + b * γ ∈ T} (around R δ (c (a + b * 0))) fun t => c (a + b * t) := by
    obtain ⟨d, k⟩ := C.exists_degree
    filter_upwards [eventually_gt_nhds one_pos, (Continuous.tendsto' (f := fun ρ : ℝ => δ * ρ ^ d) (by fun_prop) 1 δ (by simp)).eventually_const_le p]
      with ρ r₀ big r₁ a b i
    refine ⟨fun t ⟨m, l, n⟩ => ⟨C.mem _ m, fun w mw => ?_⟩, fun v => ((C.affine a b).rat v).mono fun _ m => m.1⟩
    have cl (γ) (o : γ ∉ T) : ρ * ‖a + b * 0 - γ‖ ≤ ‖a + b * t - γ‖ ∧ ρ * ‖a + b * t - γ‖ ≤ ‖a + b * 0 - γ‖ := by
      obtain rfl | z := eq_or_ne b 0
      · simpa using mul_le_of_le_one_left (norm_nonneg _) r₁
      obtain ⟨γ, rfl⟩ : ∃ x, γ = a + b * x := ⟨(γ - a) / b, by field_simp; ring⟩
      simp only [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, mul_left_comm ρ, mul_le_mul_iff_right₀ (norm_pos_iff.2 z), zero_sub, norm_neg]
      have g := mul_le_of_le_one_left (norm_nonneg γ) r₁
      refine ⟨not_lt.1 fun x => o (n _ (by rwa [norm_eq_of_lt (x.trans_le g), norm_sub_rev])), ?_⟩
      rw [← le_div_iff₀' r₀] at l g ⊢
      exact ultrametric_norm_sub_le₇ (l.trans (by gcongr; exact not_lt.1 fun x => o (i _ x))) g
    have o := i 0 (by simp)
    have x := k ρ ⟨r₀.le, r₁⟩ _ o _ m (fun γ o => (cl γ o).1) (fun γ o => (cl γ o).2) w mw
    have y := k ρ ⟨r₀.le, r₁⟩ _ m _ o (fun γ o => (cl γ o).2) (fun γ o => (cl γ o).1) w mw
    constructor
    · grw [← y, ← mul_assoc, ← big, one_mul]
    · grw [← x, ← mul_assoc, ← big, one_mul]
  refine ⟨pos, fun z m => (h z m).concave z (self z m), fun {T c} C i e θ t ε q => ?_, fun {T c S π} C s => ?_⟩
  · have k := (key C).self_of_nhds le_rfl 0 1 (by simpa)
    simp only [zero_add, one_mul] at k
    refine (h _ (C.mem _ (i 0 (by simp)))).disc k (fun t l => ⟨i t l, l.le, fun γ x => i _ (norm_eq_of_lt x ▸ l)⟩) ?_ θ t ε q
    filter_upwards [e, gauss_norm, gauss_class e] with t m u k using ⟨m, u.le, u ▸ k⟩
  have lim : Tendsto (fun M : ℕ => ‖π‖ ^ ((M + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := ‖π‖)).rpow ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)) (.inl (norm_ne_zero_iff.2 s.ne))
  obtain ⟨M, k⟩ := (lim.eventually (key C)).exists
  obtain ⟨π, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π (n := M + 2) (by omega)
  rw [norm_pow, Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)] at k
  have n : π ≠ 0 := by simpa using s.ne
  have q := norm_pos_iff.2 n
  have l : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg q.le (by omega)).1 (norm_pow π _ ▸ s.lt)
  refine Steps.aboveEnds (steps_of n l fun a b S s => ?_) (fun t m => pos _ (C.mem t m)) s
  refine (h _ (C.mem _ (s.mem_of_lt 0 (by simp)))).star (k l.le a b s.mem_of_lt) ⟨n, l, s.unit, s.apart, fun t t₁ t₀ => ?_, ?_, fun α m => ?_⟩
  · refine ⟨s.inner t t₁ t₀, by grw [t₁, mul_inv_cancel₀ q.ne'], fun γ d => ?_⟩
    have e := norm_eq_of_lt (d.trans_le (mul_le_of_le_one_left (norm_nonneg _) l.le))
    refine s.inner γ (e ▸ t₁) fun α m => not_le.1 fun x => (t₀ α m).not_ge ?_
    rw [← e, norm_eq_of_lt (x.trans_lt (s.unit α m ▸ l)), s.unit α m, mul_one] at d
    simpa using ultrametric_norm_sub_le₇ x d.le
  · filter_upwards [s.far, gauss_norm, gauss_class s.far] with t m u k
    have e : ‖π‖ * ‖t / π‖ = 1 := by simp [u, n]
    refine ⟨m, e.le, fun γ d => ?_⟩
    have := k (γ * π) (by rw [show γ * π - t = π * (γ - t / π) by field_simp, norm_mul]; exact (mul_le_of_le_one_right q.le (e ▸ d.le)).trans_lt l)
    simpa [n] using this
  · filter_upwards [s.near α m, gauss_norm, gauss_class (s.near α m)] with t mt u k
    have e : ‖α + π * t‖ = 1 := (ultrametric_norm_add_eq (by simpa [u, s.unit α m])).trans (s.unit α m)
    refine ⟨mt, by simp [e, l.le], fun γ d => ?_⟩
    obtain ⟨γ, rfl⟩ : ∃ x, γ = α + π * x := ⟨(γ - α) / π, by field_simp; ring⟩
    exact k γ (by simpa [e, ← mul_sub, mul_lt_iff_lt_one_right q] using d)

end SteinbergForms.Length
