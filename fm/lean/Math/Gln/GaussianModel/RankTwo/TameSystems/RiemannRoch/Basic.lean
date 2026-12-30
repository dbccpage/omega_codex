import Gln.GaussianModel.RankTwo.TameSystems.Norm.Main
import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.PowerGrowth

namespace Maass.Varieties.Rate
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N X Y Z V : ∀ n, Sys (Ω n)} {P B : ℕ → ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {b c t Λ : ℝ} {l : ℕ}

variable (𝓕) in
def Mild (X : ∀ n, Sys (Ω n)) : Prop := ∃ b, 𝓕.UpperLe X b

theorem Mild.rational (x : Mild 𝓕 X) : 𝓕.Rational X := x.choose_spec.rational
theorem Mild.over (x : Mild 𝓕 X) : 𝓕.Over X := x.rational.over
theorem Mild.mul (x : Mild 𝓕 X) (y : Mild 𝓕 Y) : Mild 𝓕 (X * Y) := ⟨_, x.choose_spec.mul y.choose_spec⟩
theorem Mild.pow (x : Mild 𝓕 X) (m : ℕ) : Mild 𝓕 (X ^ m) := ⟨_, x.choose_spec.pow m⟩
theorem _root_.Maass.Varieties.NormLe.mild (x : 𝓕.NormLe X b) : Mild 𝓕 X := ⟨_, x.upperLe⟩
theorem _root_.Maass.Varieties.Box.mild (x : 𝓕.Box X a) : Mild 𝓕 X := x.even.normLe.mild
theorem Mild.gens (y : Mild 𝓕 Y) (g : Fractions.Gens 𝓕 X Y) : Mild 𝓕 X := ⟨_, g.incl.upperLe (g.over y.over) y.choose_spec⟩
theorem Mild.hull_le (x : Mild 𝓕 X) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ 𝓕.dim X := x.choose_spec.hull_le_dim l
theorem Mild.tendsto (x : Mild 𝓕 X) : Tendsto (𝓕.hull X) atTop (𝓝 (𝓕.dim X)) := x.choose_spec.tendsto_hull
theorem Mild.dim_nonneg (x : Mild 𝓕 X) : 0 ≤ 𝓕.dim X := (hull_nonneg x.over le_rfl).trans (x.hull_le le_rfl)

theorem Mild.le_dim (y : Mild 𝓕 Y) (h : ∀ Λ, 0 ≤ Λ → 𝓕.hull X Λ ≤ 𝓕.hull Y Λ) : 𝓕.dim X ≤ 𝓕.dim Y :=
  ciSup_le fun Λ => (h Λ Λ.cast_nonneg).trans (y.hull_le Λ.cast_nonneg)

theorem Mild.dim_le_mul (x : Mild 𝓕 X) (y : Mild 𝓕 Y) : 𝓕.dim X ≤ 𝓕.dim (X * Y) :=
  (x.mul y).le_dim fun _ => (covers_mul x.over y.over).hull_le (x.mul y).over x.over

theorem dim_box (v : 𝓕.Box V fun _ => t) : 𝓕.dim V = t ^ 2 := by rw [← dimOver_univ v.even.over, v.dimOver_eq]; simp

theorem box_pow (v : 𝓕.Box V fun _ => t) (m : ℕ) : 𝓕.Box (V ^ m) fun _ => m * t := by
  induction m with
  | zero => simpa [Pi.zero_def] using Box.one (𝓕 := 𝓕)
  | succ m h => rw [pow_succ]; convert h.mul v using 2; simp [add_mul]

variable (𝓕) in
def counting : Filter (𝓕.Pad × ℝ × I) := (𝓕.late .univ).curry (atTop.curry 𝓕.𝒰)

omit [∀ n, Complete (Ω n)] in
theorem eventually_counting {P : 𝓕.Pad × ℝ × I → Prop} : (∀ᶠ p in counting 𝓕, P p) ↔ ∀ᶠ T in 𝓕.late .univ, ∀ᶠ Λ in atTop, ∀ᶠ n in 𝓕.𝒰, P (T, Λ, n) := .rfl

omit [∀ n, Complete (Ω n)] in
theorem counting_term {P : I → Prop} (h : ∀ᶠ n in 𝓕.𝒰, P n) : ∀ᶠ p in counting 𝓕, P p.2.2 := eventually_counting.2 (.of_forall fun _ => .of_forall fun _ => h)

omit [∀ n, Complete (Ω n)] in
theorem counting_pos : ∀ᶠ p in counting 𝓕, 0 < p.2.1 := eventually_counting.2 (.of_forall fun _ => (eventually_gt_atTop 0).mono fun _ h => .of_forall fun _ => h)

instance : (counting 𝓕).NeBot := forall_mem_nonempty_iff_neBot.1 fun s h => by
  obtain ⟨_, h⟩ := (eventually_counting (P := (· ∈ s))).1 h |>.exists
  obtain ⟨_, h⟩ := h.exists
  exact ⟨_, h.exists.choose_spec⟩

theorem Mild.tendsto_div (x : Mild 𝓕 X) (p : 0 < c) :
    Tendsto (fun p => (p.1.sys p.2.2 * X p.2.2).hull (𝓕.const p.2.2) (p.2.1 * p.1.κ p.2.2 / c) / p.1.κ p.2.2) (counting 𝓕) (𝓝 (𝓕.dim X)) := by
  simp only [← div_mul_eq_mul_div]
  refine tendsto_order.2 ⟨fun d h => ?_, fun d h => ?_⟩ <;> rw [eventually_counting]
  · obtain ⟨u, l, h⟩ := ((eventually_ge_atTop 0).and (x.tendsto.eventually_const_lt h)).exists
    refine .of_forall fun T => ((tendsto_id.atTop_div_const p).eventually_ge_atTop u).mono fun Λ le => ?_
    exact (tendsto_hullIn (T.over.mul x.over) T.κ_pos (l.trans le)).eventually_const_lt
      (h.trans_le ((T.isPad.hull_le x.over l).trans (hullIn_mono (T.over.mul x.over) T.κ_pos l le)))
  · filter_upwards [x.choose_spec.late (half_pos (sub_pos.2 h))] with T le
    filter_upwards [eventually_ge_atTop 0] with Λ l
    exact (tendsto_hullIn (T.over.mul x.over) T.κ_pos (div_nonneg l p.le)).eventually_lt_const (by linarith [le _ (div_nonneg l p.le)])

theorem Mild.count (x : Mild 𝓕 X) :
    Tendsto (fun p => (p.1.sys p.2.2 * X p.2.2).hull (𝓕.const p.2.2) (p.2.1 * p.1.κ p.2.2) / p.1.κ p.2.2) (counting 𝓕) (𝓝 (𝓕.dim X)) := by
  simpa only [div_one] using x.tendsto_div one_pos

theorem Mild.count_tail (x : Mild 𝓕 X) :
    Tendsto (fun p => Fractions.tail (𝓕.const p.2.2) (p.1.sys p.2.2 * X p.2.2) (p.2.1 * p.1.κ p.2.2) / p.1.κ p.2.2) (counting 𝓕) (𝓝 0) := by
  simpa only [Fractions.tail, sub_self, mul_zero, ← sub_div, mul_div_assoc] using (x.count.sub (x.tendsto_div two_pos)).const_mul 2

theorem dim_le_of_linear (h : ∀ᶠ n in 𝓕.𝒰, Linear (𝓕.const n) l (N n) (Z n)) (x : Mild 𝓕 X) (y : Mild 𝓕 N) (z : Mild 𝓕 Z) :
    𝓕.dim (X * Z) ≤ 𝓕.dim X + l * (𝓕.dim (X * N) - 𝓕.dim X) := by
  refine le_of_tendsto_of_tendsto (x.mul z).count (x.count.add (((x.mul y).count.sub x.count).const_mul _)) ?_
  refine eventually_counting.2 (.of_forall fun T => (eventually_ge_atTop 0).mono fun Λ p => ?_)
  filter_upwards [h, T.over.mul x.over] with n h m
  simpa only [Pi.mul_apply, mul_assoc, add_div, sub_div, mul_div_assoc] using
    div_le_div_of_nonneg_right (h m.top (mul_nonneg p (T.κ_pos n).le)) (T.κ_pos n).le

variable (𝓕) in
structure Fracs (N : ∀ n, Sys (Ω n)) (b : ℝ) (P B : ℕ → ∀ n, Sys (Ω n)) : Prop where
  norm : 𝓕.NormLe N b
  thin : Tendsto (fun n => (N n).rank) 𝓕.𝒰 (𝓝 0)
  zero : B 0 = 1
  gens (l : ℕ) : Fractions.Gens 𝓕 (P l) (B l)
  neutral (l : ℕ) : ∀ᶠ n in 𝓕.𝒰, ∀ M Λ, Sys.Over M (𝓕.const n) ⊤ → 0 ≤ Λ → (P l n * M).hull (𝓕.const n) Λ = M.hull (𝓕.const n) Λ
  next (l : ℕ) : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Fractions.IsNext (𝓕.const n) ε (N n) (P l n) (B l n) (B (l + 1) n)
  deg (l : ℕ) (i : Fin 2) : 𝓕.deg (B l) i = l * 𝓕.deg N i
  lower (l : ℕ) : 𝓕.LowerLe (B l) (√l * b)

variable (𝓕) in
structure DegreeDimensionBound (Z : ∀ n, Sys (Ω n)) (m q : ℝ) : Prop where
  mild : Mild 𝓕 Z
  thin : Tendsto (fun n => (Z n).rank) 𝓕.𝒰 (𝓝 0)
  nonneg : 0 ≤ q
  lower : 𝓕.LowerLe Z √q
  deg (i) : 𝓕.deg Z i ≤ m
  dim_le {V : ∀ n, Sys (Ω n)} {t : ℝ} : 𝓕.Box V (fun _ => t) → 𝓕.dim (V * Z) ≤ t ^ 2 + t * (𝓕.deg Z 0 + 𝓕.deg Z 1) + q / 2

namespace Fracs
variable (f : Fracs 𝓕 N b P B)
include f

theorem gens_succ (l) : Fractions.Gens 𝓕 (B (l + 1)) (B l * N) := (f.next l 1 one_pos).mono fun _ h => h.gen

theorem mild (l) : Mild 𝓕 (B l) := by
  induction l with
  | zero => exact f.zero ▸ Box.one.mild
  | succ l h => exact (h.mul f.norm.mild).gens (f.gens_succ l)

theorem mild_unit (l) : Mild 𝓕 (P l) := (f.mild l).gens (f.gens l)

theorem dim_unit (l) (x : Mild 𝓕 X) : 𝓕.dim (X * P l) ≤ 𝓕.dim X := x.le_dim fun _ =>
  (covers_of_zero (((f.neutral l).and x.over).mono fun n h M m Λ p => by
    rw [Pi.mul_apply, mul_comm (X n), mul_assoc, h.1 _ _ (h.2.top.mul m) p]; simp)).hull_le x.over (x.mul (f.mild_unit l)).over

theorem linear (l) : ∀ᶠ n in 𝓕.𝒰, Linear (𝓕.const n) l (N n) (B l n) := by
  induction l with
  | zero => exact .of_forall fun n M Λ _ _ => by simp [f.zero]
  | succ l h =>
    filter_upwards [h, f.next l 1 one_pos, f.neutral l, f.norm.rational.over] with n h next e o M Λ m p
    have := next.add_le m p
    rw [mul_assoc, e _ _ m p, e _ _ (m.mul o.top) p, mul_comm _ M, mul_comm (B l n)] at this
    push_cast
    linarith [h m p]

theorem dim_le (l) (x : Mild 𝓕 X) : 𝓕.dim (X * B l) ≤ 𝓕.dim X + l * (𝓕.dim (X * N) - 𝓕.dim X) := dim_le_of_linear (f.linear l) x f.norm.mild (f.mild l)

theorem degreeDimensionBound_multiple (p : 0 < l) : DegreeDimensionBound 𝓕 (B l) (l * b) (l * b ^ 2) where
  mild := f.mild l
  thin := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 p
    refine squeeze_zero' (.of_forall fun _ => Sys.rank_nonneg _) (Eventually.mono (f.gens_succ l) fun n ⟨_, _, _, g, e, e'⟩ => ?_) f.thin
    rw [← e, Sys.rank_sys, g.eq, ← Sys.rank_sys, e', Pi.mul_apply, Sys.rank_mul]
    exact mul_le_of_le_one_left (Sys.rank_nonneg _) ((Sys.rank_le_size _).trans (Sys.size_le_one _))
  nonneg := by positivity
  lower := by simpa [Real.sqrt_sq f.norm.nonneg] using f.lower l
  deg i := by grw [f.deg, f.norm.upperLe.deg_le i]
  dim_le v := by grw [f.dim_le l v.mild, f.norm.upperLe.dim_box_le v, dim_box v, f.deg, f.deg]; linarith

end Fracs

end
end Maass.Varieties.Rate
