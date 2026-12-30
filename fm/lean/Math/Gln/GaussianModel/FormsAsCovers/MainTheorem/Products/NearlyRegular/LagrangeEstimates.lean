import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ChangeOfStep

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)
open Spans (Slide)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}
  {k : Deg H} {κ x m K : ℝ} {p : Deg H → ℝ} {N : ℕ}

namespace Window

variable (w : Window X N K k h c)
include w

theorem am (Y : X.Over) : IsAmple (Y.all.rich H) h := by
  have := one_pos.trans_le w.one_le
  have a : IsAmple (Y.all.rich H) k := w.ample
  simpa [this.ne'] using (a.add (show K • h - k ∈ _ from w.step)).smul (inv_pos.2 this)

theorem start (n : ℕ) (l : n ≤ N := by omega) : IsConvex (c - n • h).1 := convex_add w.first (convex_smul (w.am X.self).cv (t := N - n) (by simpa))

theorem one (l : 1 ≤ N := by omega) : IsConvex (c - h).1 := convex_of (w.start 1)

theorem dom {c'} (v : IsConvex c'.1) (l : IsConvex (K • k - c').1) : Dom (Y.all.rich H) ((K * K) • h) (c' - c) :=
  have s := convex_smul w.step (zero_le_one.trans w.one_le)
  ⟨show IsConvex (_ + _ : Deg H).1 from convex_add s (convex_add w.centre v rfl), show IsConvex (_ - _ : Deg H).1 from convex_add s (convex_add (w.start 0) l rfl)⟩

end Window

variable (d) [NeZero d]

theorem exists_return (K : ℝ) : ∃ C ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} {h k c : Deg H} (g s) {N κ x m p q}, Window X N K k h c → κ ∈ Set.Ioc 0 1 →
    Dom (X.self.all.rich H) (((constants d).o : ℝ) • h) g → Dom (X.self.all.rich H) ((2 * K + 2 * d) • k) s → IsSlight X h κ x m p → (∀ a, p a = q (a + (g + c - s))) →
      IsSlight X k κ (C * x) (C * m) q := by
  obtain ⟨L, one, l₁, l₂⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop K).and (eventually_ge_atTop ((constants d).o + K * K + (2 * K + 2 * d) * K)))).exists
  obtain ⟨C, C0, slight⟩ := exists_slight d one
  refine ⟨C, C0, fun {P _ X H h k c} g s {N κ x m p q} w l a b => ?_⟩
  have am := w.am X.self; have := zero_le_one.trans w.one_le
  exact slight _ w.big l am w.ample.cv (convex_add w.step (convex_smul am.cv (sub_nonneg.2 l₁))) (dom_trans am.cv (dom_trans am.cv a
    (w.dom (c' := 0) (convex_of (convex_smul am.cv le_rfl)) (convex_of (convex_smul w.ample.cv this))).neg le_rfl rfl)
    (b.mono (show IsConvex (((2 * K + 2 * d) * K) • h - _).1 from convex_of (convex_smul w.step (t := 2 * K + 2 * d) (by positivity)))).neg l₂)

theorem eventually_long : ∀ᶠ N in atTop, ∀ K, ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} {k h g : Deg H} {Y : X.Over} {R : ℕ} {M : ℕ → Y.Mod H}
    {M' : Y.Mod H} {U Z : ∀ j, GradedSubmodules (M j)} {V : ℕ → GradedSubmodules M'} {c κ ω δ'} {s : ℕ → Deg H} {δ : ℕ → ℝ} {f : ∀ j, Slide (M j) M' (s j)}, Window X N K k h c → IsSlim M' k κ ω →
    Dom (X.self.all.rich H) ((2 * K + 2 * d) • k) g → IsPair (V 0) (V R) h (ray h c N) δ' → (∀ j < R, Window X N K k h (c - s j) ∧ IsSlim (M j) k κ ω ∧
      IsPair (U j) (Z j) h (ray h (c - s j) N) (δ j) ∧ Step (f j) (U j) (Z j) (V j) (V (j + 1)) (ray h (c - s j) N) (δ j)) →
    IsSlight X k κ (C * (δ' + ∑ j ∈ range R, δ j)) (C * (R * ω))
      (shift g (hilbert h c (V R) - hilbert h c (V 0) - ∑ j ∈ range R, shift (-s j) (hilbert h (c - s j) (Z j) - hilbert h (c - s j) (U j)))) := by
  filter_upwards [exists_long d 1, eventually_ge_atTop 1] with N ⟨L, L0, long⟩ one K
  obtain ⟨B, B0, base⟩ := exists_base d (le_max_left 1 K)
  obtain ⟨S, S0, back⟩ := exists_return d K
  filter_upwards [eventually_ge_atTop (S * (2 * L)), eventually_ge_atTop (S * (L * B))] with C l₁ l₂ P _ X H k h g Y R M M' U Z V c κ ω δ' s δ f w slim dom ends steps
  have am := w.am Y
  replace base {M : Y.Mod H} {c} (w : Window X N K k h c) (s : IsSlim M k κ ω) := base s w.ample am.cv w.one ((max_eq_right w.one_le).symm ▸ w.centre)
  obtain ⟨φ, small, long⟩ := long w.big am (base w slim)
  have sum := (IsSmall.sum (s := range R) fun j m => have ⟨w, l, p, t⟩ := steps j (mem_range.1 m); long (sub_add_cancel c (s j)) (base w l) p.left p.right t).isSlight am.cv le_rfl
  refine (back _ g w slim.mem (dom_origin am.cv) dom sum fun a => ?_).mono ?_ (by have := slim.nonneg; grw [← l₂, sum_const, card_range, nsmul_eq_mul]; linarith only)
  · rw [sum_sub_distrib, sum_range_sub fun j => centred h c (V j)]
    simp only [centred, shift_apply, Pi.sub_apply, Finset.sum_apply, show a + (origin d h 0 + c - g) + g = a + origin d h c by simp only [origin]; module,
      show ∀ s, a + origin d h c + -s = a + origin d h (c - s) from fun _ => by simp only [origin]; module]
  have := slim.lengths; have p := ends.left.nonneg am
  have q : 0 ≤ ∑ j ∈ range R, δ j := sum_nonneg fun j m => have ⟨_, l, p, _⟩ := steps j (mem_range.1 m); have := l.lengths; p.left.nonneg am
  grw [sum_add_distrib, sum_range_sub fun j => φ (V j), ← mul_sum, le_of_abs_le (small ends.right), ← neg_le_of_abs_le (small ends.left), ← l₁]
  linarith only [mul_nonneg S0 (mul_nonneg L0 q)]

set_option maxHeartbeats 400000 in
theorem eventually_move : ∀ᶠ N in atTop, ∀ K, ∀ᶠ C : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} {k h : Deg H} {Y : X.Over} {M : Y.Mod H} {Z : GradedSubmodules M}
    {c c' t A B κ ω δ}, Window X N K k h c → Window X N K k h c' → IsTest X t k A B κ → IsSlim M k κ ω →
    (∀ j ≤ C, IsNear (GradedSubmodules.mod Z) h (ray h (c + (j / C : ℝ) • (c' - c)) N) δ) → |t (hilbert h c' Z) - t (hilbert h c Z)| ≤ C * (A * δ + B * ω) := by
  obtain ⟨n, D, D0, move⟩ := exists_move d
  filter_upwards [eventually_ge_atTop n] with N long K
  obtain ⟨D', D0', move⟩ := move _ (le_max_left 1 K)
  obtain ⟨S, S0, back⟩ := exists_return d K
  obtain ⟨J, big⟩ := exists_nat_gt (K * K)
  have J0 : 0 < J := mod_cast (mul_self_nonneg K).trans_lt big
  filter_upwards [eventually_ge_atTop (2 * J), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * J * (S * D)), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * J * (S * D'))]
    with C l₀ l₁ l₂ P _ X H k h Y M Z c c' t A B κ ω δ w w' test slim near
  have am := w.am Y; have C0 : (0 : ℝ) < C := by norm_cast; omega
  obtain ⟨s, large, small⟩ : ∃ s, C ≤ 2 * J * s ∧ s * J ≤ C :=
    ⟨C / (2 * J) + 1, (Nat.lt_mul_div_succ C (by omega)).le, by linarith only [l₀, Nat.mul_div_le C (2 * J)]⟩
  let x (i : ℕ) : ℝ := (min (i * s) C : ℕ) / C
  have each (i) : |t (hilbert h (c + x (i + 1) • (c' - c)) Z) - t (hilbert h (c + x i • (c' - c)) Z)| ≤ A * (S * (D * δ)) + B * (S * (D' * ω)) := by
    have v (i) : Window X N K k h (c + x i • (c' - c)) :=
      have p : 0 ≤ x i := by positivity
      have q : 0 ≤ 1 - x i := sub_nonneg.2 (div_le_one_of_le₀ (by simp) C0.le)
      { w with first := convex_add (convex_smul w.first q) (convex_smul w'.first p), centre := convex_add (convex_smul w.centre q) (convex_smul w'.centre p) }
    rw [← map_sub]
    refine back 0 0 (v (i + 1)) slim.mem (.zero (convex_smul am.cv (by positivity))) (.zero (convex_smul w.ample.cv (by linarith only [w.one_le, d.cast_nonneg (α := ℝ)])))
      (move (c' := c + x (i + 1) • (c' - c)) w.big slim w.ample am (convex_of (convex_smul am.cv le_rfl)) ?_ ((v i).start n) ((max_eq_right w.one_le).symm ▸ (v i).centre)
        ((near _ (min_le_right ..)).mono ray_mono)) (fun a => by rw [zero_add, sub_zero, shift_apply]) test
    have p : 0 ≤ x (i + 1) - x i := sub_nonneg.2 (by unfold x; gcongr; omega)
    have le : (x (i + 1) - x i) * (K * K) ≤ 1 := by
      have : ((min ((i + 1) * s) C : ℕ) : ℝ) ≤ s + (min (i * s) C : ℕ) := by rw [← Nat.cast_add, Nat.cast_le, add_one_mul]; omega
      grw [big.le]; rw [← sub_div, div_mul_eq_mul_div, div_le_one C0]; grw [sub_le_iff_le_add.2 this]
      exact_mod_cast small
    exact ((((w.dom (Y := Y) (convex_of (w'.start 0)) w'.centre).smul p).congr (smul_smul ..) rfl).of_le (y := 1) am.nef le).congr (one_smul ..) (by rw [add_sub_add_left_eq_sub, sub_smul])
  have sum := (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul (range (2 * J)) _ _ fun i _ => each i)
  rw [sum_range_sub fun i => t (hilbert h (c + x i • (c' - c)) Z), show x (2 * J) = 1 from (congrArg (fun n : ℕ => (n / C : ℝ)) (min_eq_right large)).trans (div_self C0.ne'),
    show x 0 = 0 by simp [x], one_smul, add_sub_cancel, zero_smul, add_zero, card_range, nsmul_eq_mul] at sum
  have := slim.lengths; push_cast at sum
  linarith only [sum, mul_le_mul_of_nonneg_right l₁ (mul_nonneg test.nonneg.1 ((near 0 (by omega)).nonneg am)), mul_le_mul_of_nonneg_right l₂ (mul_nonneg test.nonneg.2 slim.nonneg)]

theorem exists_lagrange (K : ℝ) : ∃ C ≥ 0, ∀ t : ℚ, (t : ℝ) ∈ Set.Icc 0 K → ∃ w : ℕ → ℝ, ∑ j ∈ range d, |w (j + 1)| ≤ C * t ∧ ∀ {P : Type} [Divisors P] {X : Summit.Model P d}
    {Y : X.Over} {H} {g : Deg H} (E : Y.Cx H) a, IsAmple (Y.all.rich H) g → E.obj.chi (a + (t : ℝ) • g) = ∑ j ∈ range (d + 1), w j * E.obj.chi (a + (j : ℝ) • g) := by
  let L := Lagrange.basis (range (d + 1)) (Nat.cast : ℕ → ℝ)
  obtain ⟨C, C0, bound⟩ := ((isCompact_Icc (a := 0) (b := K)).image (f := fun t => ∑ j ∈ range d, |(L (j + 1)).divX.eval t|) (by fun_prop)).bddAbove.exists_ge 0
  refine ⟨C, C0, fun t m => ⟨fun j => (L j).eval ↑t, ?_, fun {P _ X Y H g} E a am => ?_⟩⟩
  · have := m.1
    grw [← bound _ ⟨t, m, rfl⟩]; rw [sum_mul]; refine sum_le_sum fun j _ => ?_
    beta_reduce
    conv_lhs => rw [← (L _).divX_mul_X_add, Polynomial.coeff_zero_eq_eval_zero, ← Nat.cast_zero, Lagrange.eval_basis_of_ne (by simp) (by simp)]
    simp [abs_of_nonneg this]
  obtain ⟨p, deg, e⟩ := am.rich.divisible.exists_poly ((switch am.axes).obj ((tw _ _ a).obj E))
  replace e (t : ℚ) : E.obj.chi (a + (t : ℝ) • g) = p.eval ↑t := by rw [← e, chi_switch, chi_twist, add_comm]; rfl
  conv_lhs => rw [e, Lagrange.eq_interpolate (f := p) (s := range (d + 1)) Nat.cast_injective.injOn (Polynomial.degree_le_natDegree.trans_lt (by rw [card_range]; norm_cast; omega))]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  exact sum_congr rfl fun j _ => by have := e j; push_cast at this; rw [this, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

theorem eventually_size : ∀ᶠ N in atTop, ∀ K, ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} {k h : Deg H} {Y : X.Over} {M : Y.Mod H} {U Z : GradedSubmodules M}
    {c t A B κ ω m}, Window X N K k h c → IsTest X t k A B κ → IsSlim M k κ ω → IsPair U Z h (ray h c N) m → (∀ a ∈ ray h c N, ex (Z.1 a) (U.1 a) ≤ m) →
    letI p := hilbert h c Z - hilbert h c U
    |t p| ≤ C * (A * m + B * ω) ∧ ∀ ε ∈ Set.Icc 0 K, ∀ ⦃s⦄, Dom (X.self.all.rich H) (ε • k) s → |t (shift s p) - t p| ≤ ε * C * (A * m + B * ω) := by
  filter_upwards [eventually_long d] with N long K
  obtain ⟨L, L0, long⟩ := ((eventually_ge_atTop 0).and (long K)).exists
  obtain ⟨S, S0, lagrange⟩ := exists_lagrange d (2 * K)
  filter_upwards [eventually_ge_atTop (2 * L), eventually_ge_atTop (S * (4 * L))] with C l₁ l₂ P _ X H k h Y M U Z c t A B κ ω m w test slim pair small
  have := slim.lengths; have m0 := pair.left.nonneg (w.am Y); have K0 := one_pos.trans_le w.one_le; have nef := w.ample.cv
  have pos := add_nonneg (mul_nonneg test.nonneg.1 m0) (mul_nonneg test.nonneg.2 slim.nonneg)
  have bound {g} (dom : Dom (X.self.all.rich H) ((2 * K + 2 * d) • k) g) : |t (shift g (hilbert h c Z - hilbert h c U))| ≤ 2 * L * (A * m + B * ω) := by
    have := long (R := 1) (U := fun _ => U) (Z := fun _ => U) (V := fun j => if j = 0 then U else Z) (δ := fun _ => m) (f := fun _ => .ofHom (𝟙 M)) w slim dom pair
      (fun j l => by
        obtain rfl : j = 0 := by omega
        rw [sub_zero]
        exact ⟨w, slim, ⟨le_rfl, pair.left, pair.left⟩, .of_hom _ ⟨le_rfl, pair.le⟩ ⟨(gc _).l_le le_rfl, (gc _).l_le pair.le⟩ fun a i =>
          ⟨(ex_mono le_rfl le_sup_left).trans (small a i), (sub_le_self _ (ex_nonneg ..)).trans ((Rk.real_self _).trans_le m0)⟩⟩) test
    simp only [sub_self, map_zero, sum_const_zero, sub_zero, one_ne_zero, ite_true, ite_false] at this
    rw [sum_range_one] at this; push_cast at this; linarith only [this, mul_nonneg L0 (mul_nonneg test.nonneg.2 slim.nonneg)]
  obtain ⟨E, e⟩ := exists_hilbert_eq h c Z; obtain ⟨F, f⟩ := exists_hilbert_eq h c U
  rw [e, f] at bound ⊢
  refine ⟨by grw [← l₁]; convert bound (.zero (convex_smul nef (by positivity))); ext; simp, fun ε i s dom => ?_⟩
  suffices ∀ x : ℚ, ε < x → x < 2 * K → |t (shift s (E.obj.chi - F.obj.chi)) - t (E.obj.chi - F.obj.chi)| ≤ x * C * (A * m + B * ω) by
    have C0 : 0 ≤ C := by linarith only [L0, l₁]
    refine ge_of_tendsto (x := nhdsWithin ε (.Ioi ε)) (((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const C).mul_const _)
      (Eventually.mono (Ioo_mem_nhdsGT (show ε < 2 * K by linarith only [i.2, K0])) fun y l => ?_)
    obtain ⟨x, p, q⟩ := exists_rat_btwn l.1
    grw [this x p (q.trans l.2), q]; rfl
  intro x p q
  have x0 := i.1.trans_lt p
  obtain ⟨u, le, eq⟩ := lagrange x ⟨x0.le, q.le⟩
  have am : IsAmple (X.self.all.rich H) ((x : ℝ)⁻¹ • ((x : ℝ) • k + s)) := .smul (by convert (w.ample.smul (sub_pos.2 p)).add dom.1 using 1; module) (inv_pos.2 x0)
  have far {g} (m : Dom (X.self.all.rich H) ((2 : ℝ) • k) g) {j} (l : j ∈ range d) := bound (g := -((x : ℝ) • k) + ((j + 1 : ℕ) : ℝ) • g) (dom_trans nef
    (Dom.refl (convex_smul nef x0.le)).neg ((m.smul (j + 1).cast_nonneg).congr (smul_smul ..) rfl) (by linarith only [q, Nat.cast_le (α := ℝ).2 (mem_range.1 l)]) rfl)
  replace eq {g} (a : IsAmple (Y.all.rich H) g) : shift (-((x : ℝ) • k) + (x : ℝ) • g) (E.obj.chi - F.obj.chi) =
      ∑ j ∈ range (d + 1), u j • shift (-((x : ℝ) • k) + (j : ℝ) • g) (E.obj.chi - F.obj.chi) := by
    ext b; simp only [Finset.sum_apply, Pi.smul_apply, shift_apply, Pi.sub_apply, ← add_assoc, eq E _ a, eq F _ a, smul_eq_mul, mul_sub, sum_sub_distrib]
  have main := congr(t $(eq am) - t $(eq w.ample))
  rw [smul_inv_smul₀ x0.ne', neg_add_cancel_left, neg_add_cancel, show shift (0 : Deg H) = .id by ext; simp, map_sum, map_sum, ← sum_sub_distrib, sum_range_succ'] at main
  simp only [map_smul, smul_eq_mul, ← mul_sub, Nat.cast_zero, zero_smul, sub_self, mul_zero, add_zero, LinearMap.id_apply] at main
  grw [main, weigh_le fun j l => (abs_sub ..).trans (add_le_add (far ((((Dom.refl (convex_smul nef x0.le)).add (dom.of_le w.ample.nef p.le)).smul (inv_pos.2 x0).le).congr
    (by rw [smul_add, inv_smul_smul₀ x0.ne', two_smul]) rfl) l) (far ((Dom.of_abs (x := 1) w.ample.nef (by simp)).congr rfl (one_smul ..)) l)), le, ← l₂]
  linarith only

end FormsAsCovers.Summit.Products.Rough
