import Gln.GaussianModel.MaassForms.Classes.Hull.Boxes
import Gln.GaussianModel.MaassForms.Classes.FixedSystems.Degree
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.GrowthBound
import Gln.GaussianModel.MaassForms.Variety.Cut.Main

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

namespace Products
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓥 : Products Ω ι} {X Y E : ∀ n, Sys (Ω n)}
  {a b : ι → ℝ} {Λ Λ' t : ℝ}

theorem tendsto_hullAt (x : 𝓥.out.Over X) (l : 0 ≤ Λ) (a : ι → ℝ) :
    Tendsto (fun n => (𝓥.term n).hull (X n) (fun i => a i * 𝓥.unit n) (Λ * 𝓥.unit n ^ Fintype.card ι) / 𝓥.unit n ^ Fintype.card ι) 𝓥.𝒰
      (𝓝 (𝓥.out.hullAt X a Λ)) := 𝓥.out.tendsto_lim (a := 0) (b := Λ) <| x.mono fun n x =>
  have u := pow_pos (𝓥.unit_pos n) (Fintype.card ι)
  ⟨div_nonneg (Product.hull_nonneg x (by positivity)) u.le, (div_le_iff₀ u).2 (Product.price_hull_le_parameter x (by positivity))⟩

theorem hullAt_mono (x : 𝓥.out.Over X) (l : 0 ≤ Λ) (h : a ≤ b) (h' : Λ ≤ Λ') : 𝓥.out.hullAt X a Λ ≤ 𝓥.out.hullAt X b Λ' :=
  le_of_tendsto_of_tendsto (tendsto_hullAt x l a) (tendsto_hullAt x (l.trans h') b) <| x.mono fun n x =>
    have := 𝓥.unit_pos n
    div_le_div_of_nonneg_right (Product.hull_mono x (by positivity) (fun i => mul_le_mul_of_nonneg_right (h i) this.le) (by gcongr)) (by positivity)

theorem hullAt_mul_le (x : 𝓥.out.Over X) (p : 0 ≤ a) (l : 0 ≤ Λ) (h : 1 ≤ b) :
    𝓥.out.hullAt X (b * a) ((∏ i, b i) * Λ) ≤ (∏ i, b i) * 𝓥.out.hullAt X a Λ := by
  refine le_of_tendsto_of_tendsto (tendsto_hullAt x (mul_nonneg (Finset.prod_nonneg fun i _ => zero_le_one.trans (h i)) l) _)
    ((tendsto_hullAt x l a).const_mul _) (x.mono fun n x => ?_)
  have := 𝓥.unit_pos n
  simp only [Pi.mul_apply, mul_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Product.hull_mul_le x (fun i => mul_nonneg (p i) this.le) (by positivity) h) (by positivity)

theorem Linear.mul (x : 𝓥.Linear X) (y : 𝓥.Linear Y) : 𝓥.Linear (X * Y) :=
  let ⟨s, h⟩ := x.bounded; let ⟨t, k⟩ := y.bounded
  ⟨x.rational.mul y.rational, s + t, (h.and k).mono fun _ h => by simp only [add_mul]; exact h.1.mul h.2⟩

theorem Linear.slow (x : 𝓥.Linear X) : ∀ᶠ k in 𝓥.out.slow, (𝓥.scale k).Linear fun n => X n ^ k n := by
  filter_upwards [x.rational.slow, slow_pos] with k e p
  refine ⟨e.rational, x.bounded.imp fun t h => h.mono fun n h => (h.pow (k n)).mono fun _ => ?_⟩
  rw [show (𝓥.scale k).unit n = 𝓥.unit n * k n from 𝓥.out.unit_scale p n, Pi.smul_apply, smul_eq_mul]; linarith

variable (𝓥) in
def Cells (E : ∀ n, Sys (Ω n)) (a : ι → ℝ) : Prop := ∃ C : ι → ∀ n, Sys (Ω n), ∏ i, C i = E ∧
  ∀ ε > 0, ∀ᶠ n in 𝓥.𝒰, ∀ i, (𝓥.term n).IsCell i (C i n) (a i * 𝓥.unit n) (ε * min (𝓥.unit n) 1)

theorem Cells.box (h : 𝓥.Cells E a) : 𝓥.out.Box E a := fun ε e => by
  obtain ⟨C, rfl, h⟩ := h
  exact (h ε e).mono fun n h => ⟨_, (Product.isBox_of_isCell h (by have := 𝓥.unit_pos n; positivity)).mono
    (mul_le_mul_of_nonneg_left (min_le_left ..) e.le) (mul_le_of_le_one_right e.le (min_le_right ..)), by simp⟩

theorem Cells.linear (h : 𝓥.Cells E a) (p : 0 ≤ a) : 𝓥.Linear E := by
  refine ⟨h.box.even.rational, ∑ i, a i + 1, ?_⟩
  obtain ⟨C, rfl, h⟩ := h
  refine (h 1 one_pos).mono fun n h => ?_
  have := 𝓥.unit_pos n
  rw [Finset.prod_apply]
  exact (Product.linear_of_isCell h (fun i => mul_nonneg (p i) this.le) (by positivity)).mono fun i => by
    dsimp only; grw [min_le_left, Finset.single_le_sum (fun i _ => p i) (Finset.mem_univ i), add_mul]

variable (𝓥) in
theorem exists_cells_at {α : Type} [Countable α] {X : α → ∀ n, Sys (Ω n)} {Λ : α → ℝ} (x : ∀ j, 𝓥.out.Over (X j)) (l : ∀ j, 0 ≤ Λ j) (p : ∀ i, 0 < a i) :
    ∃ E κ, 𝓥.Cells E a ∧ (∀ n, 0 < κ n) ∧ ∀ j,
      𝓥.out.hullIn (E * X j) κ (Λ j) = 𝓥.out.hullAt (X j) a (Λ j) ∧ 𝓥.out.hull (X j * E) (Λ j) = 𝓥.out.hullAt (X j) a (Λ j) := by
  classical
  obtain ⟨f, tf⟩ := 𝓥.unbounded.out
  obtain ⟨s, ts⟩ := exists_seq_tendsto (atTop : Filter (Finset α))
  obtain ⟨δ, -, d, z⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have mem (j) : ∀ᶠ n in 𝓥.𝒰, j ∈ s (f n) := ((ts.comp tf).eventually_ge_atTop {j}).mono (by simp)
  have u := 𝓥.unit_pos; have U n := pow_pos (u n) (Fintype.card ι)
  choose C κ c k h using fun n => (𝓥.term n).exists_box ((s (f n)).image fun j => (X j n, Λ j * 𝓥.unit n ^ Fintype.card ι))
    ((Finset.Iic (f n)).image fun m i => δ m * a i * 𝓥.unit n) (fun i => mul_pos (p i) (u n)) (mul_pos (d (f n)) (lt_min (lt_min (u n) one_pos) (U n)))
  let E n := ∏ i, C n i
  have cells : 𝓥.Cells E a := ⟨fun i n => C n i, Finset.prod_fn .., fun ε e => ((z.comp tf).eventually_le_const e).mono fun n l i =>
    (c n i).mono (mul_le_mul l (min_le_left ..) (by have := u n; positivity) e.le)⟩
  have near {F F' : I → ℝ} {r} (t : Tendsto (fun n => F' n / 𝓥.unit n ^ Fintype.card ι) 𝓥.𝒰 (𝓝 r))
      (h : ∀ᶠ n in 𝓥.𝒰, |F n - F' n| ≤ δ (f n) * min (min (𝓥.unit n) 1) (𝓥.unit n ^ Fintype.card ι)) : 𝓥.out.lim (fun n => F n / 𝓥.unit n ^ Fintype.card ι) = r :=
    𝓥.out.lim_eq <| t.congr_dist <| squeeze_zero' (.of_forall fun _ => dist_nonneg) (h.mono fun n h => by
      rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (U n), div_le_iff₀ (U n)]
      exact h.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (d _).le)) (z.comp tf)
  replace h j := ((mem j).and (x j)).mono fun n m => h n _ (Finset.mem_image_of_mem _ m.1) m.2 (mul_nonneg (l j) (U n).le)
  refine ⟨E, fun n => 𝓥.unit n ^ Fintype.card ι * κ n, cells, fun n => mul_pos (U n) (k n), fun j => ⟨?_, ?_⟩⟩
  · rw [← near (tendsto_hullAt (x j) (l j) a) ((h j).mono fun _ => And.left)]
    simp only [Varieties.hullIn, mul_assoc, div_mul_eq_div_div_swap]; rfl
  have eq m : 𝓥.out.hullAt (X j * E) (δ m • a) (Λ j) = 𝓥.out.hullAt (X j) ((fun _ => δ m + 1) * a) (Λ j) := by
    refine near (tendsto_hullAt (x j) (l j) _) ?_
    filter_upwards [h j, tf.eventually_ge_atTop m] with n h g
    simpa [add_mul, Pi.add_def] using h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 g)) fun i => mul_pos (mul_pos (d m) (p i)) (u n)
  refine tendsto_nhds_unique ((Varieties.tendsto_hullAt ((x j).mul cells.box.even.over) (l j)).comp (f := (δ · • a)) (x := atTop)
    (tendsto_nhdsWithin_iff.2 ⟨by simpa using z.smul_const a, .of_forall fun m i => mul_pos (d m) (p i)⟩)) ?_
  have one m : 1 ≤ δ m + 1 := by linarith [d m]
  simp only [comp_def, eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun m => (∏ _ : ι, (δ m + 1)) * _) tendsto_const_nhds ?_
    (fun m => hullAt_mono (x j) (l j) (fun i => le_mul_of_one_le_left (p i).le (one m)) le_rfl) fun m =>
    (hullAt_mono (x j) (l j) le_rfl (le_mul_of_one_le_left (l j) (Finset.one_le_prod₀ fun _ _ => one m))).trans (hullAt_mul_le (x j) (fun i => (p i).le) (l j) fun _ => one m)
  simpa using ((z.add_const 1).pow _).mul_const (𝓥.out.hullAt (X j) a (Λ j))

variable (𝓥) in
theorem exists_cells {α : Type} [Countable α] {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓥.out.Over (X j)) (p : ∀ i, 0 < a i) :
    ∃ E κ, 𝓥.Cells E a ∧ 𝓥.out.IsPad E κ a ∧ ∀ j Λ, 0 ≤ Λ →
      𝓥.out.hullIn (E * X j) κ Λ = 𝓥.out.hullAt (X j) a Λ ∧ 𝓥.out.hull (X j * E) Λ = 𝓥.out.hullAt (X j) a Λ := by
  choose B b using fun m : ℕ => 𝓥.out.exists_box (a := fun _ => m) fun _ => m.cast_nonneg
  let Y : Option (α ⊕ ℕ) → ∀ n, Sys (Ω n) := fun j => j.elim 1 (Sum.elim X B)
  have y : ∀ j, 𝓥.out.Over (Y j) := Option.rec .one (Sum.rec x fun m => (b m).even.over)
  obtain ⟨L, d⟩ := TopologicalSpace.exists_dense_seq NNReal
  obtain ⟨E, κ, c, k, h⟩ := 𝓥.exists_cells_at (fun j : _ × ℕ => y j.1) (fun j => (L j.2).coe_nonneg) p
  replace h j Λ (l : 0 ≤ Λ) : 𝓥.out.hullIn (E * Y j) κ Λ = 𝓥.out.hullAt (Y j) a Λ ∧ 𝓥.out.hull (Y j * E) Λ = 𝓥.out.hullAt (Y j) a Λ := by
    obtain ⟨T, κ', t, e⟩ := Varieties.exists_isPad y p
    have ext {f : ℝ → ℝ} (c : ContinuousOn f (.Ici 0)) (h : ∀ m, f (L m) = 𝓥.out.hullAt (Y j) a (L m)) : f Λ = 𝓥.out.hullAt (Y j) a Λ :=
      congrFun (d.equalizer (c.comp_continuous NNReal.continuous_coe NNReal.coe_nonneg) (((Varieties.continuousOn_hullIn (t.box.even.over.mul (y j))
        t.unit_pos).congr fun Λ l => ((e j).2 Λ l).symm).comp_continuous NNReal.continuous_coe NNReal.coe_nonneg) (funext h)) ⟨Λ, l⟩
    have o := (y j).mul c.box.even.over
    classical
    exact ⟨ext (Varieties.continuousOn_hullIn (c.box.even.over.mul (y j)) k) fun m => (h (j, m)).1,
      ext ((Varieties.continuousOn_hullOver o).congr fun _ l => (Varieties.hullOver_univ o l).symm) fun m => (h (j, m)).2⟩
  have q : 0 ≤ ∏ i, a i := Finset.prod_nonneg fun i _ => (p i).le
  have full : 𝓥.out.hullIn E κ (∏ i, a i) = ∏ i, a i := by simpa [Y, Varieties.hullAt_one p q] using (h none _ q).1
  refine ⟨E, κ, c, ⟨p, k, c.box, full, mul_one E ▸ Varieties.absorbed_of_mean c.box p k full .one fun Λ l ε e => ?_⟩, fun j => h (some (.inl j))⟩
  obtain ⟨m, m0, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_finsetProd Finset.univ fun i _ =>
    (tendsto_const_div_atTop_nhds_zero_nat (a i)).const_add 1).eventually_lt_const (u := 1 + ε) (by simpa))).exists
  have pos : 0 < ∏ _ : ι, (m : ℝ) := by positivity
  obtain ⟨h, h'⟩ := h (some (.inr m)) _ (mul_pos l pos).le
  have : 𝓥.out.hullIn (E * B m) κ (Λ * ∏ _ : ι, (m : ℝ)) < (1 + ε) * ∏ _ : ι, (m : ℝ) := by
    refine (h.trans (h'.symm.trans (((b m).mul c.box).hull_eq (by positivity)))).trans_lt (min_lt_of_left_lt ?_)
    rw [← div_lt_iff₀ pos, ← Finset.prod_div_distrib]; simpa only [Pi.add_apply, same_add_div (Nat.cast_ne_zero.2 m0.ne' : (m : ℝ) ≠ 0)] using lt
  filter_upwards [(Varieties.tendsto_hullIn (c.box.mul (b m)).even.over k (by positivity)).eventually_le_const this, b m ε e] with n h ⟨W, w, e⟩
  refine ⟨W, fun _ => m, fun _ => by positivity, w, ?_⟩
  simpa only [mul_comm (κ n), ← mul_assoc, Pi.one_apply, mul_one, e, Pi.mul_apply] using (div_le_iff₀ (k n)).1 h

theorem exists_hull_eq (x : 𝓥.out.Over X) (p : ∀ i, 0 < a i) : ∃ E, 𝓥.out.Box E a ∧ ∀ Λ, 0 ≤ Λ → 𝓥.out.hull (X * E) Λ = 𝓥.out.hullAt X a Λ :=
  let ⟨E, _, c, _, h⟩ := 𝓥.exists_cells (fun _ : Unit => x) p
  ⟨E, c.box, fun Λ l => (h () Λ l).2⟩

private theorem nef_add_rulings (X : ∀ n, Sys (Ω n)) (p : 0 ≤ a) : Varieties.Nef (𝓥.out.cls X + ∑ i, a i • 𝓥.out.ruling i) :=
  .add (.cls _) (.sum fun i _ => .smul (p i) (𝓥.out.nef_ruling i))

theorem tendsto_hilbert {t : ι → ℝ} (x : 𝓥.out.Over X) (h : ∀ᶠ n in 𝓥.𝒰, (𝓥.term n).Linear (X n) fun i => t i * 𝓥.unit n) (p : 0 ≤ a)
    (l : ∏ i, (a i + t i) ≤ Λ) :
    Tendsto (fun n => (𝓥.term n).hilbert (X n) (fun i => a i * 𝓥.unit n) / 𝓥.unit n ^ Fintype.card ι) 𝓥.𝒰 (𝓝 (𝓥.out.hullAt X a Λ)) := by
  have le n : ∏ i, (a i * 𝓥.unit n + t i * 𝓥.unit n) ≤ Λ * 𝓥.unit n ^ Fintype.card ι := by
    simpa [← add_mul, Finset.prod_mul_distrib] using mul_le_mul_of_nonneg_right l (pow_pos (𝓥.unit_pos n) _).le
  have q n : 0 ≤ fun i => a i * 𝓥.unit n := fun i => mul_nonneg (p i) (𝓥.unit_pos n).le
  obtain ⟨n, k⟩ := h.exists
  exact (tendsto_hullAt x (nonneg_of_mul_nonneg_left ((k.prod_nonneg (q n)).trans (le n)) (pow_pos (𝓥.unit_pos n) _)) a).congr'
    (h.mono fun n h => congrArg (· / _) (h.hull_eq (q n) (le n)))

variable [Nonempty ι]

theorem hullAt_pow_le (x : 𝓥.out.Rational X) (p : 0 ≤ a) (l : 0 ≤ Λ) :
    𝓥.out.hullAt X a Λ ^ Fintype.card ι ≤ 𝓥.out.vol (𝓥.out.cls X + ∑ i, a i • 𝓥.out.ruling i) * Λ ^ (Fintype.card ι - 1) := by
  have n := nef_add_rulings (𝓥 := 𝓥) X p
  rw [← Varieties.volume_eq_vol n]
  by_cases! q : ∀ i, 0 < a i
  · obtain ⟨E, b, h⟩ := exists_hull_eq x.over q
    rw [← h Λ l, ← b.cls_eq, ← Varieties.cls_mul x b.even.rational]; exact Varieties.hull_pow_le (x.mul b.even.rational) l
  obtain ⟨i, z⟩ := q
  rw [show 𝓥.out.hullAt X a Λ = 0 from (𝓥.out.lim_congr (x.over.mono fun n x => div_eq_zero_iff.2 (.inl (Product.hull_eq_zero (i := i) x
    (mul_nonneg l (pow_pos (𝓥.unit_pos n) _).le) (mul_nonpos_of_nonpos_of_nonneg z (𝓥.unit_pos n).le))))).trans (𝓥.out.lim_const 0), zero_pow Fintype.card_ne_zero]
  exact mul_nonneg (Varieties.volume_nonneg n) (by positivity)

theorem hullAt_slow (x : 𝓥.out.Rational X) (p : ∀ i, 0 < a i) : ∀ᶠ k in 𝓥.out.slow, ∀ Λ, 0 ≤ Λ →
    (𝓥.out.scale k).hullAt (fun n => X n ^ k n) a Λ = min (𝓥.out.vol (𝓥.out.cls X + ∑ i, a i • 𝓥.out.ruling i)) Λ := by
  have n := nef_add_rulings (𝓥 := 𝓥) X fun i => (p i).le
  filter_upwards [Varieties.hull_slow_box x, x.slow, Varieties.up_cls x, eventually_all.2 𝓥.out.up_ruling, Varieties.volume_up n] with k h e up r v Λ l
  obtain ⟨E, b : (𝓥.out.scale k).Box E a, f⟩ := exists_hull_eq (𝓥 := 𝓥.scale k) e.over p
  refine (f Λ l).symm.trans ?_
  rw [← Varieties.volume_eq_vol n, ← v]
  have h := h E a 1 Λ b l
  rw [pow_one, ← Varieties.volume_eq_vol (.cls _), Varieties.cls_mul e.rational b.even.rational, b.cls_eq] at h
  simp only [map_add, map_sum, map_smul, up, r]; exact h

theorem tendsto_hullAt_pow (x : 𝓥.out.Rational X) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) :
    Tendsto (fun m : ℕ => 𝓥.out.hullAt (X ^ m) (fun i => a i * m) (Λ * m ^ Fintype.card ι) / m ^ Fintype.card ι) atTop
      (𝓝 (min (𝓥.out.vol (𝓥.out.cls X + ∑ i, a i • 𝓥.out.ruling i)) Λ)) := by
  refine (closed_nhds_basis _).tendsto_right_iff.2 fun S ⟨n, c⟩ => ?_
  have := eventually_of_slow (𝒰 := 𝓥.𝒰) (p := fun m n =>
    (𝓥.term n).hull (X n ^ m) (fun i => a i * (𝓥.unit n * m)) (Λ * (𝓥.unit n * m) ^ Fintype.card ι) / (𝓥.unit n * m) ^ Fintype.card ι ∈ S) (by
      filter_upwards [hullAt_slow x p, slow_pos] with k h q
      have u : ∀ n, (𝓥.scale k).unit n = 𝓥.unit n * k n := 𝓥.out.unit_scale q
      simp only [← u]; exact (tendsto_hullAt (𝓥 := 𝓥.scale k) (x.over.pows k) l a).eventually_mem (by rwa [out_scale, h Λ l]))
  exact this.mono fun m h => c.mem_of_tendsto ((tendsto_hullAt (x.over.pow m) (by positivity) _).div_const _) (h.mono fun n h => by
    simpa only [div_div, mul_assoc, ← mul_pow, mul_comm (m : ℝ), Pi.pow_apply] using h)

end Products

namespace Product
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] {V : Product Ω ι} {X : Sys Ω} {a : ι → ℝ} {Λ : ℝ}

@[simp] theorem family_hullAt (X : Sys Ω) (a Λ) : V.family.hullAt (fun _ => X) a Λ = V.hull X a Λ := by simp [Varieties.hullAt]

variable [Nonempty ι]

theorem hull_pow_le (x : V.Fixed X) (p : 0 ≤ a) (l : 0 ≤ Λ) : V.hull X a Λ ^ Fintype.card ι ≤ V.vol X a * Λ ^ (Fintype.card ι - 1) := by
  rw [← family_hullAt]; exact Products.hullAt_pow_le x.rational p l

theorem tendsto_hull_pow (x : V.Fixed X) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) :
    Tendsto (fun m : ℕ => V.hull (X ^ m) (fun i => a i * m) (Λ * m ^ Fintype.card ι) / m ^ Fintype.card ι) atTop (𝓝 (min (V.vol X a) Λ)) := by
  simp only [← family_hullAt]; exact Products.tendsto_hullAt_pow x.rational p l

end Product
end Maass
