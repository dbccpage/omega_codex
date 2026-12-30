import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.StacksAndSums
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.LargerPairings

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Flag Maass Lin.Sub Filter Topology MeasureTheory intervalIntegral
open GaussianFoundations.Nullstellensatz (RankOneConstantFlag)

variable {k : Lin} [Tensor k] [Complete k] {ι : Type} [Fintype ι] {S : Set Site} {a b d τ : ℝ}

def tails (z : RankOneConstantFlag k) (d a b : ℝ) : ℝ := |∫ t in (0)..a, dist (z t) ⊤| + |∫ t in b..d, dist (z t) ⊥|

theorem norm_copySum {x y : RankOneConstantFlag k} {d} (c : IsCopySum x d y) (s : x.LawSupportedIn (.Icc 0 1)) : ‖y‖ ^ 2 ≤ d + y.mean ^ 2 := by
  induction c with
  | zero => simp
  | succ g S _ o o' h =>
    have : ‖x.map (.ofEmb (perm g))‖ ^ 2 ≤ 1 := by
      rw [Flag.norm_sq, Maass.Gauss.law_copy]
      exact (integral_mono_ae x.integrable_sq (integrable_const 1) (s.mono fun t m => pow_le_one₀ m.1 m.2)).trans (by simp)
    rw [Flag.norm_add_sq, (factors_on disjoint_compl_right).pair_eq (y' := x.map (.ofEmb (perm g))) o o', mean_add, Nat.cast_succ]
    linarith [sq_nonneg (x.map (.ofEmb (perm g))).mean]

theorem tails_copySum {x y : RankOneConstantFlag k} {d} {c r : ℝ} (h : IsCopySum x d y) (s : x.LawSupportedIn (.Icc 0 1)) (p : 0 < r) (m : |y.mean - c| ≤ r / 2) :
    tails y d (c - r) (c + r) ≤ d / (2 * r) := by
  have e : ∫ t, max (0 - t) 0 ∂y.law = 0 := integral_eq_zero_of_ae ((h.lawSupportedIn_of_isCopySum s).mono fun t m => max_eq_right (sub_nonpos.2 m.1))
  have e' : ∫ t, max (t - d) 0 ∂y.law = 0 := integral_eq_zero_of_ae ((h.lawSupportedIn_of_isCopySum s).mono fun t m => max_eq_right (sub_nonpos.2 m.2))
  have v : ∫ t, (t + -y.mean) ^ 2 ∂y.law ≤ d := by
    rw [← y.norm_comp_sq (.add _), ← shift, norm_shift_sq]; simp; linarith [norm_copySum h s]
  simp only [tails, show ∀ X : k.Sub Unit, dist X ⊤ = rk (⊤ : k.Sub Unit) - rk X from fun _ => dist_of_le le_top, dist_comm _ ⊥, dist_of_le bot_le, rk_bot, sub_zero]
  rw [← integral_Iic_sub_Iic (y.integral_below _).1 (y.integral_below _).1, ← integral_Ioi_sub_Ioi' (y.integral_above _).1 (y.integral_above _).1]
  simp only [fun a => (y.integral_below a).2, fun a => (y.integral_above a).2, e, e', sub_zero]
  have i := ((integrable_const (c - r)).sub y.integrable).pos_part
  have j := (y.integrable.sub (integrable_const (c + r))).pos_part
  grw [← v, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← MeasureTheory.integral_div]
  refine (MeasureTheory.integral_add i j).ge.trans (MeasureTheory.integral_mono (i.add j) ((y.memLp.add (memLp_const _)).integrable_sq.div_const _) fun t => ?_)
  rw [abs_le] at m
  simp only [Pi.sub_apply, le_div_iff₀ (mul_pos two_pos p), max_def]
  split_ifs <;> nlinarith [sq_nonneg (t - y.mean - r), sq_nonneg (t - y.mean + r), sq_nonneg (t - y.mean)]

theorem window {g : (ι → k.Sub Unit) → ℝ} {m : ι → ℝ} {z : ι → RankOneConstantFlag k} (anti : Antitone g) (m0 : ∀ j, 0 ≤ m j) (o : ∀ j t, On S (z j t))
    (lip : ∀ y y' : ι → k.Sub Unit, (∀ j, On S (y j)) → (∀ j, On S (y' j)) → g y' ≤ g y + ∑ j, m j * dist (y j) (y' j)) (tl : ∀ j, tails (z j) d a b ≤ τ) :
    |(∫ t in (0)..d, g (z · t)) - (∫ t in a..b, g (z · t)) - a * g ⊤ - (d - b) * g ⊥| ≤ τ * ∑ j, m j := by
  have i (p q) : IntervalIntegrable (fun t => g (z · t)) volume p q := Monotone.intervalIntegrable fun _ _ l => anti fun j => (z j).antitone l
  have key (p q) (W : k.Sub Unit) (w : On S W) : |(∫ t in p..q, g (z · t)) - (q - p) * g fun _ => W| ≤ ∑ j, m j * |∫ t in p..q, dist (z j t) W| := by
    have i' (j) : IntervalIntegrable (fun t => m j * dist (z j t) W) volume p q :=
      .const_mul ⟨integrable_dist (z j).antitone.stronglyMeasurable stronglyMeasurable_const,
        integrable_dist (z j).antitone.stronglyMeasurable stronglyMeasurable_const⟩ _
    rw [← smul_eq_mul, ← intervalIntegral.integral_const, ← integral_sub (i ..) intervalIntegrable_const]
    refine (norm_integral_le_abs_of_norm_le (E := ℝ) (.of_forall fun t => ?_) (IntervalIntegrable.sum .univ fun j _ => i' j)).trans ?_
    · have := lip (fun _ => W) (z · t) (fun _ => w) (o · t)
      simp only [dist_comm W] at this
      rw [Real.norm_eq_abs, abs_le, Finset.sum_apply]
      constructor <;> linarith [lip (z · t) (fun _ => W) (o · t) fun _ => w]
    · simp only [Finset.sum_apply]
      grw [integral_finsetSum fun j _ => i' j, Finset.abs_sum_le_sum_abs]
      simp [abs_of_nonneg (m0 _)]
  refine le_trans ?_ (((abs_add_le _ _).trans (add_le_add (key 0 a ⊤ (On S).top) (key b d ⊥ (On S).bot))).trans ?_)
  · rw [← integral_add_adjacent_intervals (i 0 b) (i b d), ← integral_add_adjacent_intervals (i 0 a) (i a b), Pi.top_def, Pi.bot_def]
    exact (congrArg _ (by ring)).le
  · rw [← Finset.sum_add_distrib, mul_comm τ, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (mul_add ..).ge.trans (mul_le_mul_of_nonneg_left (tl j) (m0 j))

section
variable {N : k.Sub Unit} {A y y' : ι → k.Sub Unit} {Z : k.Sub (ι × Unit)}

theorem rankModulo_pi_sup_le_add_sum_dist (l : Z ≤ N.right ι) (n : On Sᶜ N) (a : ∀ j, On Sᶜ (A j)) (o : ∀ j, On S (y j)) (o' : ∀ j, On S (y' j)) :
    exc Z (pi fun j => A j ⊔ y' j) ≤ exc Z (pi fun j => A j ⊔ y j) + ∑ j, exc N (A j) * dist (y j) (y' j) := by
  have e (y : ι → k.Sub Unit) : exc Z (pi fun j => A j ⊔ y j) = exc Z (pi fun j => A j ⊔ y j ⊓ (N ⊔ A j)) := by
    simp only [← sup_inf_assoc_of_le _ le_sup_right, pi_inf, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
    rw [inf_left_comm, inf_of_le_left (l.trans (pi_mono fun _ => le_sup_left)), inf_comm]
  grw [e, e y, excess_triangle₄ Z (pi fun j => A j ⊔ y j ⊓ (N ⊔ A j)), excess_pi₂]
  gcongr with j
  have a := a j; have o := o j; have o' := o' j
  have := exc_pow_sup_inf_pow (X := y j) (X' := y' j) (Q := N ⊔ A j) (Q' := A j) (by sites) (by sites) (by sites) (by sites) le_sup_right
  simp only [pow_unit] at this
  rw [this, mul_comm]
  exact mul_le_mul_of_nonneg_left (excess_le_dist₂ ..) (exc_nonneg N (A j))

theorem rankModulo_pi_sup_eq (a : ∀ j, On Sᶜ (A j)) (o : ∀ j, On S (y j)) :
    exc Z (pi fun j => A j ⊔ y j) = exc Z (pi A) + ∑ j, rk (A j) * rk (y j) - rk (pi y ⊓ (Z ⊔ pi A)) := by
  have e (j) : rk (A j ⊔ y j) = rk (A j) + rk (y j) - rk (A j) * rk (y j) := by rw [Indep.rk_sup (by sites [a j, o j])]; ring
  have := rk_sup_add_inf (pi y) (Z ⊔ pi A)
  simp only [exc, rk_pi, e, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this ⊢
  rw [pi_sup, ← sup_assoc, sup_comm]
  linarith

end

variable {z : ℕ → RankOneConstantFlag k} {y : ℕ → k.Sub Unit}

theorem integral_window (g : ℝ → ℝ) : ∫ t in a..b, g t = (b - a) * ∫ t in (0)..1, g (a + (b - a) * t) := by simp

theorem Stacks.abs_rk_le (s : Stacks z a b y) {n} (tl : tails (z n) d a b ≤ τ) : |(b - a) * rk (y n) + a - ∫ t in (0)..d, rk (z n t)| ≤ τ := by
  obtain ⟨u, S, v, -, o, s⟩ := s
  have := window (g := fun y => -rk (y ())) (m := 1) (z := fun _ => z n) (fun _ _ l => neg_le_neg (rk_mono (l _))) (by simp) (fun _ => o n)
    (fun y y' _ _ => by simp only [Fintype.sum_unique, Pi.one_apply]; linarith [(abs_le.1 (abs_rk_sub_le (y ()) (y' ()))).2]) fun _ => tl
  simp only [intervalIntegral.integral_neg] at this
  rw [integral_window (a := a), ← v.rk_eq (s n)] at this
  convert this using 2 <;> simp; ring

theorem Stacks.abs_sub_excess_le_sum (s : Stacks z a b y) : ∃ S : Set Site, S.Countable ∧ ∀ {ι : Type} [Fintype ι] (n : ι → ℕ) {N : k.Sub Unit} {A : ι → k.Sub Unit} {Z},
    Z ≤ N.right ι → (∀ j, tails (z (n j)) d a b ≤ τ) → On Sᶜ N → (∀ j, On Sᶜ (A j)) → On Sᶜ Z →
      |b * exc Z (pi A) + ∑ j, rk (A j) * (∫ t in (0)..d, rk (z (n j) t)) - (∫ t in (0)..d, rk ((pi fun j => z (n j) t) ⊓ (Z ⊔ pi A))) -
        (b - a) * exc Z (pi fun j => A j ⊔ y (n j))| ≤ τ * ∑ j, exc N (A j) := by
  obtain ⟨u, -, v, -, -, s⟩ := s
  obtain ⟨S, c, o⟩ := exists_on_flags z
  obtain ⟨T, c', i⟩ := u.exists_on
  refine ⟨_, c.union c', fun {ι _} n {N A Z} l tl oN oA oZ => ?_⟩
  have oA' (j) : On Sᶜ (A j) := by sites [oA j]
  have := window (g := fun y => exc Z (pi fun j => A j ⊔ y j)) (fun _ _ l => by dsimp only; gcongr; apply l) (fun j => exc_nonneg N (A j)) (fun j => o (n j))
    (fun _ _ => rankModulo_pi_sup_le_add_sum_dist l (by sites) oA') tl
  rw [integral_window (a := a), ← v.exc_eq_intervalIntegral (u.hasIntegral_on i (by sites)) (.pi fun j => (u.hasIntegral_on i (by sites [oA j])).sup (s (n j)))] at this
  have i (j) : IntervalIntegrable (fun t => rk (A j) * rk (z (n j) t)) volume 0 d :=
    (Antitone.intervalIntegrable fun _ _ l => rk_mono ((z _).antitone l)).const_mul _
  have i' : IntervalIntegrable (fun t => ∑ j, rk (A j) * rk (z (n j) t)) volume 0 d := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum .univ fun j _ => i j
  simp only [fun t => rankModulo_pi_sup_eq (Z := Z) oA' fun j => o (n j) t] at this
  rw [integral_sub (intervalIntegrable_const.add i') (Antitone.intervalIntegrable fun _ _ l => by gcongr),
    integral_add intervalIntegrable_const i', integral_finsetSum fun j _ => i j] at this
  refine (congrArg _ ?_).trans_le this
  simp [show exc Z ⊤ = 0 by simp [exc]]; ring

theorem Stacks.rises {F A A' : Ground} {f : F.Hom A} {f' : F.Hom A'} {z : ℕ → RankOneConstantFlag A.k} {z' : ℕ → RankOneConstantFlag A'.k} {y y'} (s : Stacks z a b y) (s' : Stacks z' a b y')
    (l : a < b) (x : A.S.V.Subsheaf (ulim _ y)) (x' : A'.S.V.field (ulim _ y'))
    (tl : ∀ᶠ n in hyperfilter ℕ, tails (z n) d a b ≤ τ ∧ tails (z' n) d a b ≤ τ) (mean : ∀ n, ∫ t in (0)..d, rk (z n t) = ∫ t in (0)..d, rk (z' n t))
    (le : ∀ (ι : Type) [Finite ι] (n : ι → ℕ) Z,
      ∫ t in (0)..d, rk ((pi fun j => z (n j) t) ⊓ f.emb Z) ≤ ∫ t in (0)..d, rk ((pi fun j => z' (n j) t) ⊓ f'.emb Z)) :
    Rises (2 * τ / (b - a)) f f' y y' := by
  refine ⟨x, x', le_of_tendsto_of_tendsto (tendsto_rk_ultralimit ..) ((tendsto_rk_ultralimit ..).add_const _) (tl.mono fun n t => ?_), ?_⟩
  · rw [← sub_le_iff_le_add', le_div_iff₀ (sub_pos.2 l)]
    linarith [(abs_le.1 (s.abs_rk_le t.1)).1, (abs_le.1 (s'.abs_rk_le t.2)).2, mean n]
  obtain ⟨S, c, h⟩ := s.abs_sub_excess_le_sum (d := d) (τ := τ)
  obtain ⟨S', c', h'⟩ := s'.abs_sub_excess_le_sum (d := d) (τ := τ)
  refine ⟨_, c.union c', _, tl, fun ι _ n N B Z z t oN oB oZ => ?_⟩
  have h := (abs_le.1 (h n (A := fun j => f.emb (B j)) ((f.emb.mono z).trans (f.emb.map_pi _).le) (t · |>.1) (f.emb.on (by sites))
    (fun j => f.emb.on (by sites [oB j])) (f.emb.on (by sites)))).2
  have h' := (abs_le.1 (h' n (A := fun j => f'.emb (B j)) ((f'.emb.mono z).trans (f'.emb.map_pi _).le) (t · |>.2) (f'.emb.on (by sites))
    (fun j => f'.emb.on (by sites [oB j])) (f'.emb.on (by sites)))).1
  simp only [← f.emb.map_pi, ← f.emb.map_sup, ← f'.emb.map_pi, ← f'.emb.map_sup, Emb.excess_hom_eq, Emb.rk_eq, mean] at h h'
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 l)]
  linarith [le ι n (Z ⊔ pi B)]

end RankTwoForms.Algebraicity₂.Gauss
