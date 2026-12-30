import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.TwoConditionsCost
import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.ErrorRate
import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.ClassSemicontinuity
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Basic
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.EqualDegrees

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N M X V : ∀ n, Sys (Ω n)} {Y Z : ∀ n, (Ω n).Sub Unit} {b t ε σ η : ℝ}

namespace Rate

theorem exists_fills (y : 𝓕.NormLe (quot Y) b) (h : σ < 1 - 𝓕.corank Y) : ∃ X, Mild 𝓕 X ∧ ∀ η > 0, ∀ᶠ n in 𝓕.𝒰, Fills (𝓕.const n) (Y n) σ η (X n) := by
  have lim := (((tendsto_const_nhds (x := b)).div_atTop tendsto_id).const_add 1 |>.pow 2).const_mul (𝓕.corank Y)
  obtain ⟨t, t0, lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and (lim.eventually_lt_const (u := 1 - σ) (by simp; linarith))).exists
  obtain ⟨V, v⟩ := 𝓕.exists_box fun _ => t0.le
  have q := corank_nonneg (𝓕 := 𝓕) Y
  obtain ⟨ε, e, lt⟩ := Degree.exists_small (fun ε => 𝓕.corank Y * (𝓕.dim (V * quot Y) + ε)) (b := (1 - σ) * t ^ 2) <| calc
    _ ≤ 𝓕.corank Y * (t + b) ^ 2 := by gcongr; grw [y.upperLe.dim_box_le v, y.upperLe.deg_le, y.upperLe.deg_le]; linarith [sq_nonneg b]
    _ < _ := lt_of_eq_of_lt (by simp only [id]; field_simp) (mul_lt_mul_of_pos_right lt (pow_pos t0 2))
  obtain ⟨T, late⟩ := ((v.mild.mul y.mild).choose_spec.late e).exists
  have x := T.box.mild.mul v.mild
  refine ⟨_, x, fun η η0 => ?_⟩
  obtain ⟨Λ, l, big⟩ := exists_pos_lt_mul η0 ((1 - σ) * t ^ 2)
  have a := (tendsto_corank Y).mul (tendsto_hullIn (x.mul y.mild).over T.κ_pos l.le)
  replace lt := (mul_le_mul_of_nonneg_left (late Λ l.le) q).trans_lt lt
  rw [← mul_assoc] at lt
  have full : t ^ 2 ≤ 𝓕.hullIn (T.sys * V) T.κ (t ^ 2) := by simpa [v.hull_eq (sq_nonneg t)] using T.isPad.hull_le v.even.over (sq_nonneg t)
  filter_upwards [a.eventually_le_const (lt.trans big), a.eventually_lt ((tendsto_hullIn x.over T.κ_pos (sq_nonneg t)).sub_const (σ * t ^ 2)) (by linarith)] with n c d
  have κ := T.κ_pos n
  refine ⟨t ^ 2 * T.κ n, by positivity, Λ * T.κ n, by positivity, le_min ?_ ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ κ] at c; exact c.trans_eq (by ring)
  · rw [← mul_div_assoc, div_lt_iff₀ κ] at d; exact d.le.trans_eq (by field_simp)

theorem le_corank_mul_dim_sub_for_cost (x : 𝓕.NormLe N b) (y : 𝓕.NormLe (quot Y) b) (z : 𝓕.NormLe (quot Z) b) (r : Mild 𝓕 (quot (Y ⊓ Z))) (i : ∀ n, Indep (Y n) (Z n))
    (v : 𝓕.Box V fun _ => t) (b0 : 0 < b) (η0 : 0 < η) (bt : b ≤ η ^ 2 * t) (o : Mild 𝓕 X) (m : Mild 𝓕 M)
    (h : ∀ η > 0, ∀ᶠ n in 𝓕.𝒰, Fills (𝓕.const n) (Y n) σ η (X n)) (k : ℕ) :
    k * (𝓕.corank Y * (1 - 𝓕.corank Z) * (𝓕.dot (𝓕.cls N) (𝓕.cls (quot Y)) - 2240 * η * b ^ 2) +
      𝓕.corank Z * max σ 0 * (𝓕.dot (𝓕.cls N) (𝓕.cls (quot Z)) - 2240 * η * b ^ 2)) ≤
        𝓕.corank (Y ⊓ Z) * (𝓕.dim (X * (V * N ^ k * M) * quot (Y ⊓ Z)) - 𝓕.dim (X * (V * N ^ k * M))) := by
  have p := v.mild.mul (x.mild.pow k)
  have all := o.mul (p.mul m)
  have q := corank_nonneg (𝓕 := 𝓕) Y
  have q' := corank_nonneg (𝓕 := 𝓕) Z
  have rank (Y : ∀ n, (Ω n).Sub Unit) : Tendsto (fun n => rk (Y n)) 𝓕.𝒰 (𝓝 (1 - 𝓕.corank Y)) := by simpa using (tendsto_corank (𝓕 := 𝓕) Y).const_sub 1
  have e := tendsto_nhds_unique (rank (Y ⊓ Z)) (((rank Y).mul (rank Z)).congr fun n => (i n).rk_inf.symm)
  have first := x.le_growth (k := k) y v b0 η0 bt all zero_le_one fun B b => by
    grw [one_mul, (p.mul b).dim_le_mul (o.mul m)]; exact (congrArg _ (by ac_rfl)).le
  obtain ⟨B, lin, second⟩ := exists_linear x z v b0 η0 bt
  have term : Tendsto (·.2.2) (counting 𝓕) 𝓕.𝒰 := fun _ => counting_term
  have t₁ := (tendsto_corank Y).comp term
  have t₂ := ((tendsto_corank Z).comp term).mul all.count
  have lim := (((((tendsto_corank (Y ⊓ Z)).comp term).mul (all.mul r).count).sub ((t₁.mul ((rank Z).comp term)).mul (all.mul y.mild).count)).sub t₂).add
    (t₁.mul (all.mul y.mild).count_tail)
  refine le_of_forall_pos_le_add fun ε e0 => ?_
  have := second k (𝓕.corank Z * max σ 0) _ _ (by positivity) fun l => le_trans
    (mul_le_mul_of_nonneg_left (mul_right_comm (V * N ^ k) (B l) M ▸ (p.mul (lin l).1).dim_le_mul m) (by positivity)) <|
      le_of_tendsto_of_tendsto ((((tendsto_corank Z).comp term).mul_const (max σ 0)).mul ((p.mul m).mul (lin l).1).count) (t₂.add ((lim.add_const ε).const_mul (l : ℝ))) <| by
    refine eventually_counting.2 (.of_forall fun T => (eventually_gt_atTop 0).mono fun Λ l0 => ?_)
    filter_upwards [h _ (div_pos e0 l0), o.over, T.over.mul (p.mul m).over, (lin l).1.over, (lin l).2] with n fill oX oM oB lin
    have κ := T.κ_pos n
    have := div_le_div_of_nonneg_right (fill.hull_le (𝓕.term n).rich oX oM oB (i n) lin (mul_pos l0 κ).le) κ.le
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inf_apply, quot, mul_assoc (G := Sys (Ω n)), mul_left_comm (X n) (T.sys n)] at this ⊢
    convert this using 1 <;> field_simp
  rw [show 𝓕.corank (Y ⊓ Z) = 1 - (1 - 𝓕.corank Y) * (1 - 𝓕.corank Z) by linarith] at this ⊢
  linarith [mul_le_mul_of_nonneg_left first (mul_nonneg q (ge_of_tendsto' (rank Z) fun _ => rk_nonneg _))]

theorem Mild.dim_pow_le (x : Mild 𝓕 X) : ∀ᶠ m : ℕ in atTop, 𝓕.dim (X ^ m) ≤ m ^ 2 * (𝓕.vol (𝓕.cls X) + 2) := by
  have o := x.over
  obtain ⟨b, x⟩ := x
  obtain ⟨η, h, (p : 0 < η)⟩ := ((hasVolume x.rational _ (sq_nonneg (2 * b)) 1 one_pos).and self_mem_nhdsWithin).exists
  filter_upwards [h, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (b ^ 2)] with m h m0 big
  replace h := (le_abs_self _).trans h
  grw [min_le_left, volume_eq_vol (.cls X), Fintype.card_fin, sub_le_iff_le_add, div_le_iff₀ (by positivity),
    ← hull_le_hullAt (o.pow m) (fun _ => by positivity) (by positivity), ← mul_pow] at h
  linarith [(x.spread.pow m).dim_le_hull (r := 2 * b * m) fun i => by grw [deg_pow x.rational, x.deg_le]; linarith, mul_le_mul_of_nonneg_left big m.cast_nonneg]

theorem Mild.dim_mul_pow_le (x : Mild 𝓕 X) (m : Mild 𝓕 M) : ∃ᶠ j : ℕ in atTop, 𝓕.dim (M * X ^ j) ≤ j ^ 2 * (𝓕.vol (𝓕.cls X) + 1) := by
  obtain ⟨c, c0, big⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (𝓕.dot (𝓕.cls M) (𝓕.cls X) + 𝓕.vol (𝓕.cls M) + 2))).exists
  refine (tendsto_id.const_mul_atTop' c0).frequently (((m.mul (x.pow c)).dim_pow_le.and (eventually_gt_atTop 0)).mono fun j ⟨h, j0⟩ => ?_).frequently
  grw [(m.mul (x.pow _)).dim_le_mul (m.pow (j - 1)), mul_right_comm M, mul_pow_sub_one j0.ne', pow_mul, id, ← mul_pow, h]
  rw [cls_mul m.rational (x.pow c).rational, cls_pow x.rational, Nat.cast_mul, mul_pow, mul_assoc, mul_left_comm]
  gcongr _ * ?_
  have c1 : (1 : ℝ) ≤ c := mod_cast c0
  simp only [vol_eq_dot, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_comm (𝓕.cls X) (𝓕.cls M)] at big ⊢
  nlinarith [(Nef.cls (𝓕 := 𝓕) M).dot_nonneg (.cls M)]

theorem le_mul_dot_cls_of_dim_sub_for_cost {c r : ℝ} (y : 𝓕.NormLe N b) (b0 : 0 < b) (x : Mild 𝓕 X) (v : Mild 𝓕 V) (r0 : 0 ≤ r)
    (h : ∀ (k : ℕ) M, Mild 𝓕 M → k * c ≤ r * (𝓕.dim (V * N ^ k * M * X) - 𝓕.dim (V * N ^ k * M))) : c ≤ r * 𝓕.dot (𝓕.cls N) (𝓕.cls X) := by
  suffices ∀ a : ℕ, 0 < a → a * (c - r * 𝓕.dot (𝓕.cls N) (𝓕.cls X)) ≤ r * (𝓕.vol (𝓕.cls X) + 3) by
    by_contra! lt
    obtain ⟨a, a0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 lt)).eventually_gt_atTop _)).exists
    exact big.not_ge (this a a0)
  intro a a0
  obtain ⟨b, b0, n⟩ : ∃ b > 0, 𝓕.NormLe (N ^ a) b := ⟨max _ b, by positivity, (y.pow a).mono (le_max_left ..)⟩
  obtain ⟨e, e0, one⟩ : ∃ e > 0, 1120 * e * b ^ 2 = 1 := ⟨(1120 * b ^ 2)⁻¹, by positivity, by field_simp⟩
  obtain ⟨W, w⟩ := 𝓕.exists_box (a := fun _ => b / e ^ 2) fun _ => by positivity
  obtain ⟨j, hi, j0, big⟩ := (((n.mild.mul x).dim_mul_pow_le (v.mul w.mild)).and_eventually ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (𝓕.vol (𝓕.cls (N ^ a)))))).exists
  have lo := (le_dim_pow n w b0 e0 (by field_simp; rfl) j).trans ((w.mild.mul (n.mild.pow j)).dim_le_mul v)
  have sum (i : ℕ) : i * (a * j * c) ≤ r * (𝓕.dim (V * N ^ (a * j) * (W * X ^ i)) - 𝓕.dim (V * N ^ (a * j) * W)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := h (a * j) _ (w.mild.mul (x.pow i))
      simp only [pow_succ, ← mul_assoc, Nat.cast_succ, Nat.cast_mul] at this ih ⊢
      linarith
  rw [one, show W * (N ^ a) ^ j * V = V * N ^ (a * j) * W by rw [pow_mul]; ac_rfl] at lo
  rw [show V * W * (N ^ a * X) ^ j = V * N ^ (a * j) * (W * X ^ j) by rw [pow_mul, mul_pow, mul_mul_mul_comm], cls_mul n.rational x.rational] at hi
  specialize sum j
  grw [hi, ← lo] at sum
  simp only [cls_pow y.rational, vol_eq_dot, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_comm (𝓕.cls X) (𝓕.cls N)] at sum big ⊢
  have p : 0 ≤ r * j := by positivity
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left big p]) (by positivity : (0 : ℝ) < j ^ 2)

variable (𝓕 Y Z) in
abbrev expected : 𝓕.Cl := (1 - 𝓕.corank Z) • 𝓕.chern Y + (1 - 𝓕.corank Y) • 𝓕.chern Z

theorem expected_le (x : 𝓕.NormLe N b) (y : 𝓕.NormLe (quot Y) b) (z : 𝓕.NormLe (quot Z) b) (r : Mild 𝓕 (quot (Y ⊓ Z))) (i : ∀ n, Indep (Y n) (Z n)) (b0 : 0 < b) :
    𝓕.dot (𝓕.cls N) (expected 𝓕 Y Z) ≤ 𝓕.dot (𝓕.cls N) (𝓕.chern (Y ⊓ Z)) := by
  refine neg_le_neg_iff.1 (Degree.le_of_small (fun η => -(𝓕.corank Y * (1 - 𝓕.corank Z) * (𝓕.dot (𝓕.cls N) (𝓕.cls (quot Y)) - 2240 * η * b ^ 2) +
    𝓕.corank Z * max (1 - 𝓕.corank Y - η) 0 * (𝓕.dot (𝓕.cls N) (𝓕.cls (quot Z)) - 2240 * η * b ^ 2))) (fun η η0 => neg_le_neg ?_) ?_)
  · obtain ⟨X, o, h⟩ := exists_fills y (sub_lt_self _ η0)
    obtain ⟨V, v⟩ := 𝓕.exists_box (a := fun _ => b / η ^ 2) fun _ => by positivity
    rw [chern, map_smul]
    exact le_mul_dot_cls_of_dim_sub_for_cost x b0 r (o.mul v.mild) (corank_nonneg _) fun k M m => by
      simpa only [mul_assoc (G := ∀ n, Sys (Ω n))] using le_corank_mul_dim_sub_for_cost x y z r i v b0 η0 (by field_simp; rfl) o m h k
  · have : 𝓕.corank Y ≤ 1 := le_of_tendsto' (tendsto_corank Y) fun n => sub_le_self _ (rk_nonneg _)
    simp [chern, this]; ring

theorem le_expected (y : 𝓕.Subsheaf Y) (z : 𝓕.Subsheaf Z) (i : ∀ n, Indep (Y n) (Z n)) :
    𝓕.chern (Y ⊓ Z) ≤ expected 𝓕 Y Z ∧ 𝓕.dot 𝓕.rulings (𝓕.chern (Y ⊓ Z)) = 𝓕.dot 𝓕.rulings (expected 𝓕 Y Z) := by
  have same {Y Y' : ∀ n, (Ω n).Sub Unit} (e : ∀ᶠ n in 𝓕.𝒰, Y' n = Y n) : Printed.Sheaves.corank 𝓕 1 ⊤ Y' = 𝓕.corank Y ∧ 𝓕.cls (quot Y') = 𝓕.cls (quot Y) :=
    ⟨𝓕.lim_congr (e.mono fun n h => by simp [h, exc]), cls_congr (e.mono fun n h => congrArg _ h)⟩
  have has {Y} {S : I → Set Site} (y : 𝓕.Subsheaf Y) (o : ∀ n, On (S n) (Y n)) : ∃ Y', (∀ᶠ n in 𝓕.𝒰, Y' n = Y n) ∧ Printed.Sheaves.Lies S ⊤ Y' ∧
      Printed.Sheaves.HasClass 𝓕 1 ⊤ Y' (𝓕.chern Y) ∧ Tendsto (fun n => rk (Y' n) / (1 : I → ℝ) n) 𝓕.𝒰 (𝓝 (1 - 𝓕.corank Y)) := by
    have (n : I) : ∃ Y' : (Ω n).Sub Unit, 𝓕.field n Y' ∧ On (S n) Y' ∧ (𝓕.field n (Y n) → Y' = Y n) := by
      by_cases h : 𝓕.field n (Y n)
      exacts [⟨_, h, o n, fun _ => rfl⟩, ⟨⊤, Class.top _, Class.top _, (absurd · h)⟩]
    choose Y' f o e using this
    replace e := y.field.mono e
    refine ⟨Y', e, fun n => ⟨Class.top _, o n⟩, ⟨⟨fun _ => one_pos, fun _ => Class.top _, f, ?_⟩, fun p => ?_, congrArg₂ _ (same e).1 (same e).2⟩,
      ((tendsto_corank Y).const_sub 1).congr' (e.mono fun n h => by simp [h])⟩
    · exact (same e).1 ▸ (tendsto_corank Y).congr' (e.mono fun n h => by simp [h, exc])
    · exact (y.rational ((same e).1 ▸ p)).congr (e.mono fun n h => congrArg (sys ⊤) h.symm)
  choose S oY oZ using i
  obtain ⟨Y', eY, lY, hY, rY⟩ := has y oY
  obtain ⟨Z', eZ, lZ, hZ, rZ⟩ := has (S := Sᶜ) z oZ
  obtain ⟨α, a, le, d⟩ := hY.tensor_degree hZ le_top le_top lY lZ rY rZ
  have e := same (Y := Y ⊓ Z) (Y' := Y' ⊓ Z') ((eY.and eZ).mono fun _ h => congrArg₂ (· ⊓ ·) h.1 h.2)
  rw [mul_one, inf_idem] at a
  obtain rfl : 𝓕.chern (Y ⊓ Z) = α := (congrArg₂ _ e.1 e.2).symm.trans a.eq
  rw [add_comm] at le d
  exact ⟨le, by rw [dot_rulings, dot_rulings, d, d]⟩

theorem expected_le_of_zero (y : 𝓕.Subsheaf Y) (z : 𝓕.Subsheaf Z) (e : 𝓕.corank Y = 0) : expected 𝓕 Y Z ≼ 𝓕.chern (Y ⊓ Z) := .of_forall 𝓕.rulings fun ε p => by
  obtain ⟨δ, d, h⟩ := z.exists_chern_le p
  have : 𝓕.gap (Y ⊓ Z) Z ≤ 𝓕.corank Y := le_of_tendsto_of_tendsto' (tendsto_gap ..) (tendsto_corank Y) fun n => by
    rw [Pi.inf_apply, dist_of_le inf_le_right]; linarith [rk_sup_add_inf (Y n) (Z n), rk_le_one (Y n ⊔ Z n)]
  simpa [expected, e, chern.eq_1 𝓕 Y] using h _ (y.inf z) (by linarith)

variable (𝓕) in
structure Approximates (X : ℕ → ∀ n, (Ω n).Sub Unit) (Y : ∀ n, (Ω n).Sub Unit) : Prop where
  subsheaf (m : ℕ) : 𝓕.Subsheaf (X m)
  tame (m : ℕ) : 0 < 𝓕.corank (X m) → ∀ᶠ b in atTop, 𝓕.NormLe (quot (X m)) b
  gap : Tendsto (fun m => 𝓕.gap (X m) Y) atTop (𝓝 0)
  chern : Tendsto (fun m => 𝓕.chern (X m)) atTop (𝓝 (𝓕.chern Y))

theorem Approximates.corank {X} (h : Approximates 𝓕 X Y) : Tendsto (fun m => 𝓕.corank (X m)) atTop (𝓝 (𝓕.corank Y)) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun _ => abs_corank_sub_le ..) h.gap)

theorem exists_approximates (y : 𝓕.Subsheaf Y) (Z : ℕ → ∀ n, (Ω n).Sub Unit) (i : ∀ m n, Indep (Y n) (Z m n)) :
    ∃ X, Approximates 𝓕 X Y ∧ ∀ m n, Indep (X m n) (Z m n) := by
  choose X x near close tame using fun m : ℕ => y.exists_tame (ε := 1 / (m + 1)) (by positivity)
  choose g fix off using fun m n => Cut.exists_off (fun _ : Unit => Y n) (fun _ : Unit => X m n) (fun _ : Unit => Z m n) fun _ _ => i m n
  have q (m) : quot (fun n => perm (g m n) (X m n)) = quot (X m) := funext fun n => by simpa using sys_perm (g m n) ⊤ (X m n)
  have c (m) : 𝓕.corank (fun n => perm (g m n) (X m n)) = 𝓕.corank (X m) := by simp [corank]
  refine ⟨fun m n => perm (g m n) (X m n), ⟨fun m => ⟨(x m).field.mono fun n => (𝓕.field n).perm_mem _, by rw [c, q]; exact (x m).rational⟩, fun m => ?_,
    squeeze_zero (fun _ => gap_nonneg ..) (fun m => le_of_eq_of_le ?_ (near m)) tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩, fun m n => off m n () ()⟩
  · rw [c, q]; exact fun p => (eventually_ge_atTop _).mono fun _ => (tame m p).choose_spec.mono
  · exact 𝓕.lim_congr (.of_forall fun n => by nth_rw 1 [← fix m n ()]; simp)
  · simp only [chern, c, q]
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) close tendsto_one_div_add_atTop_nhds_zero_nat)

theorem dot_expected (x : ∀ᶠ b in atTop, 𝓕.NormLe N b) (y : 𝓕.Subsheaf Y) (z : 𝓕.Subsheaf Z) (i : ∀ n, Indep (Y n) (Z n)) :
    𝓕.dot (𝓕.cls N) (𝓕.chern (Y ⊓ Z)) = 𝓕.dot (𝓕.cls N) (expected 𝓕 Y Z) := by
  obtain ⟨Y', a, j⟩ := exists_approximates y (fun _ => Z) fun _ => i
  obtain ⟨Z', b, j⟩ := exists_approximates z Y' fun m n => (j m n).symm
  replace j (m n) := (j m n).symm
  have t : Tendsto (fun m => expected 𝓕 (Y' m) (Z' m)) atTop (𝓝 (expected 𝓕 Y Z)) :=
    ((b.corank.const_sub 1).smul a.chern).add ((a.corank.const_sub 1).smul b.chern)
  have t' : Tendsto (fun m => 𝓕.chern (Y' m ⊓ Z' m)) atTop (𝓝 (𝓕.chern (Y ⊓ Z))) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => by
    obtain ⟨δ, d, h⟩ := (y.inf z).exists_length_le e
    filter_upwards [(a.gap.add b.gap).eventually_le_const (u := δ) (by simpa), ((tendsto_const_nhds (x := 𝓕.rulings)).dot_cl t).eventually_le_const
      (lt_add_of_pos_right _ d)] with m near low
    exact mem_closedBall_iff_norm.2 (h _ ((a.subsheaf m).inf (b.subsheaf m)) (le_trans (le_of_tendsto_of_tendsto' (tendsto_gap ..)
      ((tendsto_gap ..).add (tendsto_gap ..)) fun n => dist_inf_inf ..) near) (by rwa [(le_expected y z i).2, (le_expected (a.subsheaf m) (b.subsheaf m) (j m)).2]))
  refine ((Nef.cls N).dot_mono (le_expected y z i).1).antisymm (le_of_tendsto_of_tendsto' (tendsto_const_nhds.dot_cl t) (tendsto_const_nhds.dot_cl t') fun m => ?_)
  obtain p | p := (corank_nonneg (𝓕 := 𝓕) (Y' m)).eq_or_lt
  · exact expected_le_of_zero (a.subsheaf m) (b.subsheaf m) p.symm (.cls N)
  obtain q | q := (corank_nonneg (𝓕 := 𝓕) (Z' m)).eq_or_lt
  · simpa only [expected, add_comm, inf_comm] using expected_le_of_zero (b.subsheaf m) (a.subsheaf m) q.symm (.cls N)
  obtain ⟨c, x, y, z, c0⟩ := (x.and ((a.tame m p).and ((b.tame m q).and (eventually_gt_atTop 0)))).exists
  have r := ((a.subsheaf m).inf (b.subsheaf m)).rational (p.trans_le (le_of_tendsto_of_tendsto' (tendsto_corank _) (tendsto_corank _)
    fun n => sub_le_sub_left (rk_mono inf_le_left) 1))
  exact expected_le x y z ⟨_, y.upperLe.inf z.upperLe r⟩ (j m) c0

end Rate

open Rate in
theorem Subsheaf.chern_tensor (y : 𝓕.Subsheaf Y) (z : 𝓕.Subsheaf Z) (i : ∀ n, Indep (Y n) (Z n)) :
    ‖𝓕.chern (Y ⊓ Z) - ((1 - 𝓕.corank Z) • 𝓕.chern Y + (1 - 𝓕.corank Y) • 𝓕.chern Z)‖ = 0 := by
  have key {X} (x : 𝓕.Subsheaf X) : 𝓕.dot (𝓕.chern X) (𝓕.chern (Y ⊓ Z) - expected 𝓕 Y Z) = 0 := by
    obtain ⟨X', a, -⟩ := exists_approximates x ⊤ fun _ n => On.indep_compl (on_univ _) (Class.top _)
    refine tendsto_nhds_unique (a.chern.dot_cl tendsto_const_nhds) (tendsto_const_nhds.congr fun m => ?_)
    rw [chern, map_smul, LinearMap.smul_apply]
    obtain p | p := (corank_nonneg (𝓕 := 𝓕) (X' m)).eq_or_lt
    exacts [by rw [← p, zero_smul], by rw [map_sub, dot_expected (a.tame m p) y z i, sub_self, smul_zero]]
  rw [← pow_eq_zero_iff two_ne_zero, length_sq, map_sub (𝓕.dot 𝓕.rulings), (le_expected y z i).2, map_sub 𝓕.dot, map_add 𝓕.dot, map_smul 𝓕.dot, map_smul 𝓕.dot]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, key y, key z, key (y.inf z)]
  simp

end
end Maass.Varieties
