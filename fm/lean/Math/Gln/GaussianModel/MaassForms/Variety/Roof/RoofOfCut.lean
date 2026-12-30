import Gln.GaussianModel.MaassForms.Variety.Roof.LargeNumbers
import Gln.GaussianModel.MaassForms.Variety.Roof.Basic

namespace Maass.Roofs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties Real
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y A B C D V W G : ∀ n, Sys (Ω n)} {S P : ℕ → ∀ n, Sys (Ω n)} {j : I → ℕ} {a b b' : ι → ℝ} {τ σ s δ ε α ω : ℝ} {m r u : ℕ}

local notation "K" => cutConst (Fintype.card ι)

theorem tendsto_nat_div (r : ℕ) : Tendsto (fun a : ℕ => ((a / r : ℕ) / a : ℝ)) atTop (𝓝 (r : ℝ)⁻¹) :=
  ((tendsto_nat_floor_mul_div_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).congr fun a => by
    simp [inv_mul_eq_div, Nat.floor_div_eq_div]

theorem tendsto_fraction (u r : ℕ) : Tendsto (fun a : ℕ => ((a / r * u : ℕ) / a : ℝ)) atTop (𝓝 (u / r : ℝ)) := by
  convert (tendsto_nat_div r).const_mul (u : ℝ) using 2 <;> push_cast <;> ring

theorem lift_fraction (x : 𝓕.Rational X) (u : ℕ) (p : 0 < r) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).Rational (fun n => X n ^ (k n / r * u)) ∧
    (𝓕.scale k).cls (fun n => X n ^ (k n / r * u)) = (u / r : ℝ) • 𝓕.up k (𝓕.cls X) := by
  filter_upwards [x.slow_ray, lifts x, slow_tendsto] with k ray x t
  have a := (ray _ _ ((tendsto_nat_div r).comp t)).rational
  have b := ray _ _ ((tendsto_mod_div_atTop_nhds_zero_nat p).comp t)
  simp only [pow_mul]
  refine ⟨a.pow u, (cls_pow a u).trans ?_⟩
  rw [← x.cls, show bundle k X = (fun n => X n ^ (k n / r)) ^ r * fun n => X n ^ (k n % r) from funext fun n => by
    simp [bundle, ← pow_mul, ← pow_add, Nat.div_add_mod'], cls_mul (a.pow r) b.rational, cls_pow a,
    cls_eq_zero (X := fun n => X n ^ (k n % r)) (by simp [b.deg_eq]), add_zero, smul_smul, div_mul_cancel₀ _ (by positivity)]

theorem box_pow (w : 𝓕.Box W a) (m : ℕ) : 𝓕.Box (W ^ m) fun i => m * a i := by
  induction m with
  | zero => simp; exact Box.one
  | succ m h => convert h.mul w using 1; exacts [pow_succ .., by ext; simp [add_mul]]

theorem even_pow (w : 𝓕.Even W a) (m : ℕ) : 𝓕.Even (W ^ m) fun i => m * a i := by
  induction m with
  | zero => simp; exact Box.one.even
  | succ m h => convert h.mul w using 1; exacts [pow_succ .., by ext; simp [add_mul]]

theorem exists_base_cuts [Nonempty ι] (w : 𝓕.Box W fun _ => ω) (p : 0 < ω) (v : 𝓕.Even V a) (l : ∀ i, a i ≤ α) :
    ∃ O, 𝓕.Box O 0 ∧ ∀ {j τ} {i : ℕ}, 𝓕.Timed V j τ → 0 < i → α ≤ i * ω →
      𝓕.HasCut V j ((1 - K * τ * (α / (i * ω)) ^ 2) * exp (-τ)) (O * W ^ i * V ^ ⌊τ⌋₊) := by
  classical
  obtain ⟨O, κ, o, -, abs, pad⟩ := exists_base fun p : ℕ × ℕ => (w.even.over.pow p.1).mul (v.over.pow p.2)
  refine ⟨O, o, fun {j τ i} t z h => IsPad.hasCut (κ := κ) ?_ t v (fun r => mul_assoc O _ _ ▸ abs (i, r)) l h⟩
  simpa using pad (i, 0) (fun _ => i * ω) (by simpa using box_pow w i) fun _ => by positivity

def LongCut (𝓕 : Varieties Ω ι) (V : ∀ n, Sys (Ω n)) (j : I → ℕ) (τ : ℝ) (S : ℕ → ∀ n, Sys (Ω n)) (A : ∀ n, Sys (Ω n)) : Prop :=
  ∀ δ > 0, ∀ᶠ a : ℕ in atTop, ∃ s, 𝓕.IsCut V (fun n => a * j n) s (S a) (A ^ a) ∧ 1 - δ ≤ s * exp (a * τ)

theorem LongCut.pos (h : LongCut 𝓕 V j τ S A) (d : 0 < δ) :
    ∀ᶠ a : ℕ in atTop, ∃ s > 0, 𝓕.IsCut V (fun n => a * j n) s (S a) (A ^ a) ∧ 1 - δ < s * exp (a * τ) := by
  filter_upwards [h (min δ 1 / 2) (by positivity)] with a ⟨s, c, l⟩
  exact ⟨s, pos_of_mul_pos_left (b := exp (a * τ)) (by linarith [min_le_right δ 1]) (exp_nonneg _), c, by linarith [min_le_left δ 1]⟩

theorem LongCut.rational (h : LongCut 𝓕 V j τ S A) (t : 𝓕.Timed V j τ) (x : 𝓕.Even A b) (v : 𝓕.Even V a) :
    ∀ᶠ k in 𝓕.slow, (𝓕.scale k).Rational fun n => S (k n) n := by
  have (i) (ε : ℝ) (e : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, ∃ B, Bdl B ∧
      dist B (((𝓕.term n).height i).emb ((S m n).source ⊓ (S m n).kernel)) ≤ ε * (S m n).rank ∧ ht B ≤ (b i + 1) * (𝓕.unit n * m) * (S m n).rank := by
    filter_upwards [h.pos one_pos, tendsto_natCast_atTop_atTop.eventually_ge_atTop ε] with m ⟨s, p, c, _⟩ l
    have := (rational_iff_moves (𝓕 := 𝓕) (N := fun n => (S m n).source) (A := fun n => (S m n).kernel) (a := fun i => m * b i)
      (by simpa using c.over_left p)).1 ⟨by simpa using c.rational p (x.rational.pow m), fun i => by
        simpa using (c.deg_le (t.mul m) p (even_pow x m) v i).trans (sub_le_self _ (mul_nonneg (t.mul m).nonneg (v.deg_eq ▸ deg_nonneg ..)))⟩
    filter_upwards [this i ε e] with n ⟨B, b, d, h⟩
    exact ⟨B, b, d, h.trans (mul_le_mul_of_nonneg_right (by nlinarith [𝓕.unit_pos n]) (exc_nonneg ..))⟩
  filter_upwards [slow_of_eventually ((h.pos one_pos).mono fun _ ⟨_, p, c, _⟩ => c.over_left p), slow_pos,
    eventually_all.2 fun i => slow_forall_pos (fun ε e => slow_of_eventually (this i ε e)) fun _ _ _ _ l h => h.mono fun _ ⟨B, b, d, h⟩ =>
      ⟨B, b, d.trans (mul_le_mul_of_nonneg_right l (Sys.rank_nonneg _)), h⟩] with k o p h
  have := (rational_iff_moves (𝓕 := 𝓕.scale k) (N := fun n => (S (k n) n).source) (A := fun n => (S (k n) n).kernel) (a := fun i => b i + 1)
    (by simp only [Sys.sys_source]; exact o)).2 fun i ε e => (h i ε e).mono fun n ⟨B, b, d, h⟩ => ⟨B, b, d, h.trans (by
      rw [← 𝓕.unit_scale p]; exact mul_le_mul_of_nonneg_right (by nlinarith [(𝓕.scale k).unit_pos n]) (exc_nonneg ..))⟩
  simpa only [Sys.sys_source] using this.1

theorem LongCut.cls_le (h : LongCut 𝓕 V j τ S A) (t : 𝓕.Timed V j τ) (x : 𝓕.Even A b) (v : 𝓕.Even V a) (p : 0 < r) (l : u / r < τ) :
    ∀ᶠ k in 𝓕.slow, (𝓕.scale k).cls (fun n => S (k n) n) ≤ 𝓕.up k (𝓕.cls A - (u / r : ℝ) • 𝓕.cls V) := by
  have (δ : ℝ) (d : 0 < δ) : ∀ᶠ m : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) δ (A n ^ m) (S m n * V n ^ (m / r * u)) := by
    have lim := (tendsto_const_div_atTop_nhds_zero_nat τ).div (((tendsto_fraction u r).const_sub τ).pow 2) (pow_pos (sub_pos.2 l) 2).ne'
    rw [zero_div] at lim
    filter_upwards [h.pos (half_pos d), lim.eventually_lt_const (half_pos d), (tendsto_fraction u r).eventually_lt_const l,
      eventually_gt_atTop 0] with m ⟨s, p, c, e⟩ lim l z
    rw [Pi.div_apply] at lim
    generalize m / r * u = q at *
    have : m * τ / (m * τ - q) ^ 2 = τ / m / (τ - q / m) ^ 2 := by field_simp
    exact c.covers (t.mul m) p ((div_lt_iff₀' (by positivity)).1 l) (by linarith)
  filter_upwards [slow_forall_pos (fun ε e => slow_of_eventually (this ε e)) fun _ _ _ _ l h => h.mono fun _ h => h.mono l,
    h.rational t x v, lift_fraction v.rational u p, lifts x.rational] with k c s v x
  rw [map_sub, map_smul, le_sub_iff_add_le, ← v.2, ← x.cls, ← cls_mul s v.1]
  exact Covers.cls_le (𝓕 := 𝓕.scale k) c x.rational (s.mul v.1)

theorem incl_of_cuts (c : 𝓕.IsCut V j σ C X) (d : 𝓕.IsCut V j s D X) (t : 𝓕.Timed V j τ) (p : 0 < s) (d0 : 0 < δ) (z : 0 ≤ σ) (l : 1 - δ < σ * exp τ) :
    ∀ᶠ n in 𝓕.𝒰, (C n).IsSub (𝓕.const n) (D n) → Sys.Incl (𝓕.const n) δ (C n) (D n) := by
  have : (1 - δ) * s < σ := (mul_lt_mul_of_pos_right l p).trans_le (by grw [d.share_le t, mul_assoc, ← exp_add]; simp)
  filter_upwards [(d.share.const_mul _).eventually_lt c.share this, c.over] with n l x ⟨K', N, A, _, le, e, f⟩
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right x.pos] at l
  rw [← e, ← f] at l ⊢
  exact Sys.incl_sys le (by simp [d0]) (by simp only [Sys.rank_sys] at l; linarith)

theorem LongCut.sup (h : LongCut 𝓕 V j τ S A) (h' : LongCut 𝓕 V j τ P B) (t : 𝓕.Timed V j τ) (x : 𝓕.Over A) (y : 𝓕.Over B) :
    ∃ R, LongCut 𝓕 V j τ R (A * B) ∧ ∀ᶠ k in 𝓕.slow, 𝓕.Incl ((fun n => S (k n) n) * bundle k B) (fun n => R (k n) n) ∧
      𝓕.Incl ((fun n => P (k n) n) * bundle k A) fun n => R (k n) n := by
  obtain ⟨R, r⟩ := exists_diagonal_pos (l := atTop) (A := fun _ : ℕ => ∀ n, Sys (Ω n)) (p := fun δ a R =>
      (∃ s, 𝓕.IsCut V (fun n => a * j n) s R ((A * B) ^ a) ∧ 1 - δ ≤ s * exp (a * τ)) ∧
        ∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) δ (S a n * B n ^ a) (R n) ∧ Sys.Incl (𝓕.const n) δ (P a n * A n ^ a) (R n))
    (fun δ d => by
      filter_upwards [h.pos d, h'.pos d] with a ⟨σ, p, c, l⟩ ⟨σ', p', c', l'⟩
      replace c := c.mul_right (y.pow a)
      replace c' := c'.mul_right (x.pow a)
      rw [mul_comm (B ^ a)] at c'
      obtain ⟨s, R, r, le, -, sub⟩ := c.sup c'
      refine ⟨R, ⟨s, by rwa [mul_pow], by grw [← le]; exact l.le⟩, ?_⟩
      filter_upwards [incl_of_cuts c r (t.mul a) (p.trans_le le) d p.le l, incl_of_cuts c' r (t.mul a) (p.trans_le le) d p'.le l', sub] with n using And.imp)
    fun _ l ⟨⟨s, c, e⟩, h⟩ => ⟨⟨s, c, by linarith⟩, h.mono fun _ h => ⟨h.1.mono l, h.2.mono l⟩⟩
  refine ⟨R, fun δ d => (r δ d).mono fun _ => And.left, ?_⟩
  filter_upwards [slow_forall_pos (fun ε e => slow_of_eventually ((r ε e).mono fun _ => And.right))
    fun _ _ _ _ l h => h.mono fun _ h => ⟨h.1.mono l, h.2.mono l⟩] with k h
  exact ⟨fun ε e => (h ε e).mono fun _ => And.left, fun ε e => (h ε e).mono fun _ => And.right⟩

theorem cls_base (o : 𝓕.Box W 0) : 𝓕.cls W = 0 := cls_eq_zero (congrFun o.even.deg_eq)

variable [Nonempty ι]

theorem exists_longCut (t : 𝓕.Timed (Y ^ m) j (m : ℝ)⁻¹) (y : 𝓕.Even Y a) (e : 0 < ε) :
    ∃ B P, 𝓕.Box B (fun _ => ε) ∧ LongCut 𝓕 (Y ^ m) j (m : ℝ)⁻¹ P (Y * B) := by
  obtain ⟨B, b⟩ := 𝓕.exists_box fun _ => e.le
  obtain ⟨α, l⟩ := Finite.exists_le fun i => m * a i
  obtain ⟨O, o, c⟩ := exists_base_cuts b e (even_pow y m) l
  refine ⟨O * B, (exists_diagonal_pos (l := atTop) (A := fun _ : ℕ => ∀ n, Sys (Ω n)) (p := fun δ a R =>
    ∃ s, 𝓕.IsCut (Y ^ m) (fun n => a * j n) s R ((Y * (O * B)) ^ a) ∧ 1 - δ ≤ s * exp (a * (m : ℝ)⁻¹)) (fun δ d => ?_)
      fun _ l ⟨s, c, e⟩ => ⟨s, c, by linarith⟩).imp fun _ h => ⟨by simpa using o.mul b, h⟩⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.atTop_mul_const e).eventually_ge_atTop α,
    (tendsto_const_div_atTop_nhds_zero_nat (K * (m : ℝ)⁻¹ * (α / ε) ^ 2)).eventually_le_const d] with i z big small
  obtain ⟨s, C, le, c⟩ := (c (t.mul i) z big).mul_right ((o.even.over.pow (i - 1)).mul (y.over.pow (i % m)))
  refine ⟨C, s, ?_, ?_⟩
  · convert c using 1
    rw [← div_eq_mul_inv, Nat.floor_div_eq_div, mul_pow, mul_pow, ← pow_sub_one_mul z.ne' O, ← congrArg (Y ^ ·) (Nat.div_add_mod i m), pow_add, pow_mul]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  · grw [← le, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, ← small]
    exact le_of_eq (by congr 1; field_simp)

theorem LongCut.eventually_roof_of_cut (h : LongCut 𝓕 (Y ^ m) j (m : ℝ)⁻¹ S A) (t : 𝓕.Timed (Y ^ m) j (m : ℝ)⁻¹) (m0 : 0 < m) (x : 𝓕.Even A b) (y : 𝓕.Even Y a) (e : 0 < ε) :
    ∀ᶠ k in 𝓕.slow, (𝓕.scale k).Roof ε (bundle k Y * fun n => S (k n) n) (bundle k A) := by
  obtain ⟨B, P, box, p⟩ := exists_longCut t y e
  have v := even_pow y m
  have z := y.mul box.even
  obtain ⟨R, r, i⟩ := h.sup p t x.over z.over
  have (u : ℕ) := r.cls_le (u := u) (r := (u + 1) * m) t (x.mul z) v (by positivity) (by push_cast; field_simp; simp)
  filter_upwards [i, r.rational t (x.mul z) v, h.rational t x v, p.rational t z v, eventually_countable_forall.2 this, lifts x.rational,
    lift_rulings 𝓕, (Nef.cls (𝓕 := 𝓕) Y).up] with k i r s p c u o nef
  have oy : 𝓕.Over (bundle k Y * fun n => S (k n) n) := (y.over.pows k).mul s.over
  have ob : 𝓕.Over (bundle k B) := box.even.over.pows k
  have oa : 𝓕.Over (bundle k A) := x.over.pows k
  refine ⟨_, r, (incl_mul oy ob).trans (by rw [mul_comm (bundle k Y), mul_assoc, ← map_mul]; exact i.1) oy (oy.mul ob) r.over,
    (incl_mul oa p.over).trans (mul_comm _ (bundle k A) ▸ i.2) oa (oa.mul p.over) r.over, ?_⟩
  refine le_of_forall_le_add (𝓕.up k (𝓕.cls Y)) fun δ d => ?_
  obtain ⟨q, l⟩ := exists_nat_one_div_lt d
  refine (c q).trans (le_of_eq_of_le ?_ (add_le_add le_rfl (smul_le_smul_of_nonneg_right l.le nef.nonneg)))
  simp only [cls_mul x.rational z.rational, cls_mul y.rational box.even.rational, cls_box box, cls_pow y.rational, map_add, map_sub, map_smul, u.cls, o]
  match_scalars <;> field_simp
  ring

theorem roof_of_cut (g : 𝓕.IsCut (Y ^ m) j σ G X) (t : 𝓕.Timed (Y ^ m) j (m : ℝ)⁻¹) (x : 𝓕.Even X b) (y : 𝓕.Even Y a) (w : 𝓕.Box W fun _ => ω)
    (m1 : 1 < m) (r0 : 0 < r) (w0 : 0 < ω) (l : ∀ i, a i ≤ s) (first : (1 - (3 * r : ℝ)⁻¹) * exp (-(m : ℝ)⁻¹) < σ) (wide : m * s ≤ r * ω)
    (small : 9 * K * m * s ^ 2 < r * ω ^ 2) (e : 0 < ε) : ∀ᶠ k in 𝓕.slow, ∃ Z, (𝓕.scale k).Rational Z ∧
      (𝓕.scale k).Roof ε (bundle k Y * Z) (bundle k (X * W)) ∧ 𝓕.up k ((1 - (r : ℝ)⁻¹) • 𝓕.cls G) ≤ (𝓕.scale k).cls Z := by
  have v := even_pow y m
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast r0
  have t1 : (3 * r : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have rg := g.rational ((mul_pos (sub_pos.2 t1) (exp_pos _)).trans first) x.rational
  obtain ⟨O, o, c⟩ := exists_base_cuts (α := m * s) (box_pow w r) (by positivity) v fun i => by grw [l i]
  have frac : ((r - 1 : ℕ) / r : ℝ) = 1 - (r : ℝ)⁻¹ := by rw [Nat.cast_pred r0]; field_simp
  have long {δ} := eventually_isCut (δ := δ) t (g.mul_right o.even.over) (w.even.over.pow r) (by positivity) t1 first (fun i z => by
    have i1 : (1 : ℝ) ≤ i := by exact_mod_cast z
    have := (c t z (wide.trans (le_mul_of_one_le_left (by positivity) i1))).mul_right x.over
    rw [Nat.floor_eq_zero.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast m1)), pow_zero, mul_one, mul_comm _ X, ← mul_assoc X] at this
    refine ⟨_, mul_lt_mul_of_pos_right (sub_lt_sub_left ?_ _) (exp_pos _), this⟩
    have k0 := cutConst_nonneg (Fintype.card ι)
    calc K * (m : ℝ)⁻¹ * (m * s / (i * (r * ω))) ^ 2 = 9 * K * m * s ^ 2 / (3 * i * r * ω) ^ 2 := by field_simp; ring
      _ < r * ω ^ 2 / (3 * i * r * ω) ^ 2 := by gcongr ?_ / _
      _ = 2 * (3 * r : ℝ)⁻¹ / ((2 * i) * (3 * i)) := by field_simp
      _ ≤ _ := by gcongr _ / (?_ * ?_) <;> linarith)
    (tendsto_nat_div r) (tendsto_fraction (r - 1) r) (by field_simp; norm_num) (by rw [frac]; gcongr; linarith)
  obtain ⟨S, h⟩ := exists_diagonal_pos (l := atTop) (A := fun _ : ℕ => ∀ n, Sys (Ω n)) (p := fun δ a S =>
      (∃ s, 𝓕.IsCut (Y ^ m) (fun n => a * j n) s S ((X * W * O) ^ a) ∧ 1 - δ ≤ s * exp (a * (m : ℝ)⁻¹)) ∧
        ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) δ (S n) ((G * O) n ^ (a / r * (r - 1))))
    (fun δ d => by
      filter_upwards [long (lt_min d one_half_pos)] with a ⟨s, S, c, l, h⟩
      refine ⟨S * W ^ (a % r), ⟨s, ?_, by linarith [min_le_left δ (1 / 2)]⟩, ?_⟩
      · convert c.mul_right (w.even.over.pow (a % r)) using 1
        rw [mul_assoc (_ ^ a), ← pow_mul, ← pow_add, Nat.div_add_mod, ← mul_pow, mul_right_comm]
      · filter_upwards [h, w.even.over, c.over_left (pos_of_mul_pos_left (lt_of_lt_of_le (by linarith [min_le_right δ (1 / 2)]) l) (exp_nonneg _))] with n h w s
        exact ((Sys.covers_mul (𝓕.term n).rich s (w.pow _)).trans h).mono (by simp))
    fun _ l ⟨⟨s, c, e⟩, h⟩ => ⟨⟨s, c, by linarith⟩, h.mono fun _ h => h.mono l⟩
  have cut : LongCut 𝓕 (Y ^ m) j (m : ℝ)⁻¹ S (X * W * O) := fun δ d => (h δ d).mono fun _ => And.left
  have even := (x.mul w.even).mul o.even
  filter_upwards [slow_forall_pos (fun ε e => slow_of_eventually ((h ε e).mono fun _ => And.right)) fun _ _ _ _ l h => h.mono fun _ h => h.mono l,
    cut.rational t even v, cut.eventually_roof_of_cut t (by omega) even y e, lift_fraction (rg.mul o.even.rational) (r - 1) r0, lifts (x.mul w.even).rational,
    o.slow] with k c z roof f x o'
  rw [map_mul] at roof
  refine ⟨_, z, (roof.of_mul_right (δ := 0) x.rational o'.even.rational (by rw [← bundle_def, cls_base o', zero_smul])).mono (by simp), ?_⟩
  have := Covers.cls_le (𝓕 := 𝓕.scale k) c z f.1
  rwa [f.2, frac, cls_mul rg o.even.rational, cls_base o, add_zero, ← map_smul] at this

end
end Maass.Roofs
