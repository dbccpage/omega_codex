import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.FieldIndependence
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.CommonDivisors

namespace RankTwoForms.Origin
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass
open Balls

variable {K K' L : Ground} {O : Origin K} {B B' : Ball} {u v : ℕ → ℕ} {X Y : ℕ → SubsystemClass (Fun L.k)} {σ θ ε : ℝ}

theorem _root_.RankTwoForms.Balls.div_mul_le {X Y} (x : L.S.FixedSub X) (y : L.S.FixedSub Y) (p : 0 < X.share) (q : 0 < Y.share) :
    L.S.div (X * Y) ≼ L.S.div X + L.S.div Y + (1 - Y.share) • L.S.cls X.whole + (1 - X.share) • L.S.cls Y.whole := by
  refine (((div_nonneg x).smul (sub_nonneg.2 y.1.share_le_one)).add ((div_nonneg y).smul (sub_nonneg.2 x.1.share_le_one))).congr ?_
  simp only [div, whole_mul, SubsystemClass.sub_mul, share_mul, cls_mul x.2 y.2, cls_mul (x.fixed p) (y.fixed q)]
  module

namespace Small
variable (h : O.Small B) (z : Centre K L) (t : Tendsto u (hyperfilter ℕ) atTop)
include h t

theorem error_mul_le (t' : Tendsto v (hyperfilter ℕ) atTop) (x : L.OverSub X) (y : L.OverSub Y) :
    O.error z B (u + v) (X * Y) ≤ max (O.error z B u X) (O.error z B v Y) := by
  obtain ⟨X', a, x⟩ := exists_fixed x
  obtain ⟨Y', b, y⟩ := exists_fixed y
  rw [(a.mul b).error_eq, a.error_eq, b.error_eq]
  have T : Tendsto (u + v) (hyperfilter ℕ) atTop := t.atTop_add_atTop t'
  have w := mul_pos two_pos h.weight_pos
  have s := (h.proper.tendsto_share z).comp t; have s' := (h.proper.tendsto_share z).comp t'
  let c := dot (O.rest z B) (z.cl (K.S.cls (O.prod B.members)))
  have := le_of_tendsto_of_tendsto (h.tendsto_dot (X := X' * Y') z T (y.mp (x.mono fun _ => .mul)))
    (((h.tendsto_dot z T (.of_forall fun n => O.fixed_hamming z B ((u + v) n))).add (((s.mul s').const_sub 1).mul (h.tendsto_dot_div z T))).add
      (((h.tendsto_dot z t x).add ((s'.const_sub 1).mul_const c)).max ((h.tendsto_dot z t' y).add ((s.const_sub 1).mul_const c)))) (by
    filter_upwards [x, y, s.eventually_const_lt one_pos, s'.eventually_const_lt one_pos, (h.proper.tends_one z t).pos, (h.proper.tends_one z t').pos] with n x y s s' p p'
    have i := O.isIdeal z B; have f := O.fixed_hamming z B
    have q {α β} (l : α ≼ β) := l.dot (h.proper.nef_rest z)
    have a₁ := q (localShare_triangle (i (u n + v n)) ((i (u n)).mul (i (v n))) (x.mul y))
    have a₂ := q (localShare_mul_mul (i (u n)) (i (v n)) x y)
    have a₃ := q (localShare_le_of_le (i (u n + v n)) ((f _).mul (f _)) ((i _).mul (i _)).1 (SubsystemClass.mul_le_mul (O.hamming_le_ideal z B (u n)) (O.hamming_le_ideal z B (v n))))
    have a₄ := q (div_mul_le (f (u n)) (f (v n)) s s')
    have a₅ := q (localShare_mono (i (u n + v n)) ((f (u n)).mul (f (v n))) (f (u n + v n))
      ((hamming_mul_le ..).trans (hamming_anti _ _ (by push_cast; rw [mul_add]; exact Nat.ceil_add_le ..))))
    simp only [Surf.div_mul (i _) (i _), div_ideal, whole_hamming₃, cls_whole, share_mul, Ideal.share (i _), dot_add_right, dot_sub_right, dot_smul_right,
      Function.comp, Pi.add_apply, Pi.mul_apply, Nat.cast_add] at a₁ a₂ a₃ a₄ ⊢
    generalize e : max (_ : ℝ) _ = m
    obtain ⟨b₁, b₂⟩ := max_le_iff.1 e.le
    field_simp at b₁ b₂ ⊢
    linarith)
  simpa only [h.error_hamming_one z T le_rfl, mul_one, sub_self, zero_mul, add_zero, zero_add, ← max_mul_of_nonneg _ _ w.le, mul_le_mul_iff_left₀ w] using this

theorem norm_localShare_le (x : z.Based u X) (f : ∃ C, ∀ᶠ n in hyperfilter ℕ, L.S.Fixed (X n).whole ∧ ‖L.S.cls (X n).whole‖ ≤ C * u n) (e : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, ‖L.S.localShare (O.ideal z B (u n)) (X n)‖ ≤ (√(O.error z B u X * O.weight B) + ε) * u n :=
  (h.schwarz z t (tied_of_based x f) 1 e).mono fun _ h => by simpa only [one_mul, one_smul, Nat.cast_one] using h.1

theorem abs_error_sub_le (m : B'.members = B.members) (l : B'.radius ≤ B.radius) (x : z.Based u X) :
    |O.error z B u X - O.error z B' u X| ≤ 4 * √(1 - O.weight B' / O.weight B) := by
  obtain ⟨Y, a, y⟩ := exists_tied t x
  simpa only [a.error_eq] using h.abs_error_sub_le' z t m l y

theorem error_hamming (l : B' ≤ B) {m : ℕ} (p : 0 < m) : O.error z B u (fun n => O.ham z B' (m * u n)) = 0 := by
  have o {v : ℕ → ℕ} : L.OverSub fun n => O.ham z B' (v n) := .of_forall fun _ => (O.fixed_hamming ..).1
  induction m, p using Nat.le_induction with
  | base => simpa using h.error_hamming_one z t l
  | succ m _ ih =>
    refine le_antisymm (le_trans ?_ ((O.error_add_le z B u o o).trans (add_nonpos ih.le (h.error_hamming_one z t l).le))) (O.error_nonneg z B u o)
    refine O.error_mono z B u o (.of_forall fun _ => (O.fixed_hamming ..).1.add (O.fixed_hamming ..).1) (.of_forall fun n => hamming_le_add _ _ _ ?_ |>.trans_eq' (by rw [ham, ← add_one_mul]))
    have c (k : ℕ) := Nat.ceil_lt_add_one (mul_nonneg B'.pos.le k.cast_nonneg)
    have a := c (m * u n); have b := c (u n); have d := Nat.le_ceil (B'.radius * ((m + 1) * u n : ℕ))
    rw [← Nat.lt_add_one_iff, ← Nat.cast_lt (α := ℝ)]
    push_cast at *; linarith

variable {α : Type} [Fintype α] {f : K.Hom L} {z : α → Centre K L} {m : α → ℕ} (b : ∀ i, (z i).toHom = f)
  (o : Pairwise fun i j => dot (O.divisor (z i) B) (O.divisor (z j) B) = 0) (x : f.Based u X)
  (c : ∃ C, ∀ᶠ n in hyperfilter ℕ, L.S.Fixed (X n).whole ∧ ‖L.S.cls (X n).whole‖ ≤ C * u n) (p : 0 ≤ θ) (l : ∀ i, 0 < m i → O.error (z i) B (m i • u) X ≤ θ ^ 2)
include b o x c p l

theorem cls_quot_le (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, ∀ C N A, X n = subsystemClassMk C N A →
    (1 - (X n).share) • L.S.cls (sys N (A ⊔ C)) + ((X n).share * u n) • ∑ i, (m i : ℝ) • O.divisor (z i) B ≼
      L.S.div (X n) + ((θ * √(O.weight B) * ∑ i, (m i : ℝ) + ε) * u n) • (1, 0) := by
  have T (i) := h.proper.tends (z i) t (m i)
  have P := (h.proper.tends_one K.centre t).pos
  replace x := tied_of_based x c
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, ε = (Fintype.card α + 3) * δ := ⟨ε / (Fintype.card α + 3), by positivity, by field_simp⟩
  filter_upwards [x.fixed, P, eventually_all.2 fun i => h.schwarz (z i) t (b i ▸ x) (m i) d,
    (tendsto_iff_norm_sub_tendsto_zero.1 (Tends.prod P T .univ).div).eventually_le_const d,
    Tends.localShare_prod P T (by simp [h.divisor_fst]) (fun i j => by rw [b i, ← b j]; simp [(h.isGeneric _).orthogonal]) (fun i j n => by simp [o n]) .univ d]
    with n x q s g k C N A e
  refine .ofNef fun ξ y => ?_
  have r := y.dot_nonneg (L.S.nef_rulings zero_le_one)
  have a := (Surf.cls_quot_le ((Tends.prod P T .univ).ideal n) x e).dot y
  replace k := (k _ x).dot y
  replace g := (IsNefLe.ofNorm (mul_le_mul_of_nonneg_left (norm_sub_rev _ _ |>.trans_le g) zero_le_two)).dot y
  replace s := Finset.sum_le_sum (s := .univ) (g := fun i => (m i * (θ * √(O.weight B)) + δ) * (u n * dot ξ (1, 0))) fun i _ => ((s i).2.dot y).trans (by
    rw [dot_smul_right, mul_assoc]
    obtain e | e := (m i).eq_zero_or_pos
    · simp [e]
    grw [Real.sqrt_mul' _ h.weight_pos.le, l i e, Real.sqrt_sq p])
  generalize ∑ i, (m i : ℝ) • O.divisor (z i) B = E at *
  simp only [dot_add_right, dot_sub_right, dot_smul_right, dot_sum_right, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at a k g s ⊢
  field_simp at g
  linarith [mul_le_mul_of_nonneg_left g (X n).share_nonneg, mul_le_of_le_one_left (mul_nonneg (mul_pos q d).le r) x.1.share_le_one]

theorem sum_divisor_le (s : Tendsto (fun n => (X n).share) (hyperfilter ℕ) (𝓝 1)) (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ,
    L.S.cls (X n).sub + (u n : ℝ) • ∑ i, (m i : ℝ) • O.divisor (z i) B ≼ L.S.cls (X n).whole + ((θ * √(O.weight B) * ∑ i, (m i : ℝ) + ε) * u n) • (1, 0) := by
  have q := h.cls_quot_le t b o x c p l (half_pos e)
  generalize ∑ i, (m i : ℝ) • O.divisor (z i) B = E, θ * √(O.weight B) * ∑ i, (m i : ℝ) = a at *
  obtain ⟨C, c⟩ := c
  filter_upwards [q, c, x.1, s.eventually_const_lt one_pos, (s.mul_const (2 * C + a + ε)).eventually_const_le (u := 2 * C + a + ε / 2) (by linarith)] with n q c x p g
  refine .ofNef fun ξ y => le_of_mul_le_mul_left ?_ p
  replace q := ((q _ _ _ (X n).subsystemClassMk_part.symm).right ((nef_cls _).smul (sub_nonneg.2 x.share_le_one))).dot y
  replace c := ((IsNefLe.ofNorm (mul_le_mul_of_nonneg_left c.2 zero_le_two)).smul (sub_nonneg.2 x.share_le_one)).dot y
  simp only [div, dot_add_right, dot_sub_right, dot_smul_right] at q c ⊢
  linarith [mul_le_mul_of_nonneg_right g (mul_nonneg (u n).cast_nonneg (y.dot_nonneg (L.S.nef_rulings zero_le_one)))]

end Small
end RankTwoForms.Origin
