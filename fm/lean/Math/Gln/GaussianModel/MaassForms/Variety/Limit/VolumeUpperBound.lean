import Gln.GaussianModel.MaassForms.Variety.Degree.Block
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace Maass.Varieties.Limit
open GaussianFoundations GaussianFoundations.Galois Filter Topology Fintype
open scoped Nat

section Term
variable {Ω : Lin} [Tensor Ω] {ι : Type} [Fintype ι] {V : Variety Ω ι} {X T : Sys Ω} {u η Λ b δ δ' κ : ℝ}

structure Test (V : Variety Ω ι) (u : ℝ) (X : Sys Ω) (η Λ b δ : ℝ) (T : Sys Ω) (κ : ℝ) : Prop where
  box : ∃ W, Height.IsBox V.height W (fun _ => η * u) (δ * u) δ ∧ ∏ i, W i = T
  full : η ^ card ι - δ ≤ T.hull V.const (η ^ card ι * κ) / κ
  absorbed : ∃ (W : _) (t : ι → ℝ), (∀ i, 0 < t i) ∧ Height.IsBox V.height W (fun i => t i * u) (δ * u) δ ∧
    (T * ∏ i, W i).hull V.const (2 * (κ * ∏ i, t i)) ≤ (T * ∏ i, W i).hull V.const (κ * ∏ i, t i) + δ * (κ * ∏ i, t i)
  bound : (T * X).hull V.const (Λ * κ) / κ ≤ b + δ

theorem isBox_mono {W a} {t t' : ℝ} (h : Height.IsBox V.height W a t δ) (l : t ≤ t') (e : δ ≤ δ') : Height.IsBox V.height W a t' δ' :=
  ⟨h.over, fun i => (h.same i).mono l e, fun n => (h.other n).mono l e⟩

theorem Test.mono (h : Test V u X η Λ b δ T κ) (u0 : 0 < u) (k0 : 0 < κ) (l : δ ≤ δ') : Test V u X η Λ b δ' T κ := by
  obtain ⟨W, t, p, w, a⟩ := h.absorbed
  have := Finset.prod_pos (s := .univ) fun i _ => p i
  exact ⟨h.box.imp fun _ h => ⟨isBox_mono h.1 (by gcongr) l, h.2⟩, by linarith [h.full],
    ⟨W, t, p, isBox_mono w (by gcongr) l, a.trans (by gcongr)⟩, by linarith [h.bound]⟩

end Term

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X F : ∀ n, Sys (Ω n)} {η Λ b δ c : ℝ}

theorem hull_le_of_eventually_test (x : 𝓕.Over X) (e : 0 < η) (l : 0 ≤ Λ)
    (h : ∀ j : ℕ, ∀ᶠ n in 𝓕.𝒰, ∃ T, ∃ κ > 0, Test (𝓕.term n) (𝓕.unit n) (X n) η Λ b (1 / (j + 1)) T κ) : 𝓕.hull X Λ ≤ b := by
  obtain ⟨p, h⟩ := exists_diagonal_pos (l := (𝓕.𝒰 : Filter I)) (A := fun n => Sys (Ω n) × Set.Ioi (0 : ℝ))
    (p := fun δ n p => Test (𝓕.term n) (𝓕.unit n) (X n) η Λ b δ p.1 p.2)
    (fun δ d => (exists_nat_one_div_lt d).elim fun j lt => (h j).mono fun n ⟨T, κ, k, t⟩ => ⟨(T, ⟨κ, k⟩), t.mono (𝓕.unit_pos n) k lt.le⟩)
    fun {_ _ n p} _ l t => t.mono (𝓕.unit_pos n) p.2.2 l
  have box : 𝓕.Box (fun n => (p n).1) fun _ => η := fun δ d => (h δ d).mono fun _ h => h.box
  have o := box.even.over
  have k (n) : (0 : ℝ) < (p n).2 := (p n).2.2
  have t := tendsto_hullIn o k (pow_pos e (card ι)).le
  refine (IsPad.hull_le ⟨fun _ => e, k, box, ?_, fun δ d => (h δ d).mono fun _ h => h.absorbed⟩ x l).trans
    (_root_.le_of_forall_pos_le_add fun δ d => le_of_tendsto (tendsto_hullIn (o.mul x) k l) ((h δ d).mono fun _ h => h.bound))
  rw [Finset.prod_const, Finset.card_univ]
  exact (le_of_tendsto t (Eventually.mono o fun n o => (div_le_iff₀ (k n)).2 (o.hull_le (mul_pos (pow_pos e _) (k n)).le))).antisymm
    (_root_.le_of_forall_pos_le_add fun δ d => sub_le_iff_le_add.1 (ge_of_tendsto t ((h δ d).mono fun _ h => h.full)))

theorem eventually_test_of_pad_lt {T κ a} (x : 𝓕.Over X) (e : 0 < η) (l : 0 ≤ Λ) (c0 : 0 < c) (d : 0 < δ) (p : 𝓕.IsPad T κ a)
    (w : ∀ i, η * c ≤ a i ∧ a i ≤ η * c + δ * c / 4) (h : 𝓕.hullIn (T * X) κ (Λ * c ^ card ι) < (b + δ) * c ^ card ι) :
    ∀ᶠ n in 𝓕.𝒰, Test (𝓕.term n) (𝓕.unit n * c) (X n) η Λ b δ (T n) (κ n * c ^ card ι) := by
  have c1 := pow_pos c0 (card ι)
  have e1 := pow_pos e (card ι)
  have big : η ^ card ι * c ^ card ι ≤ ∏ i, a i := by
    rw [← mul_pow, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => (mul_pos e c0).le) fun i _ => (w i).1
  have full := p.full
  generalize ∏ i, a i = P at big full
  have P0 : 0 < P := (mul_pos e1 c1).trans_le big
  obtain ⟨ε, e0, e1', e2, e3⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ δ ∧ ε ≤ δ * c / 2 := ⟨min 1 (min δ (δ * c / 2)), by positivity, by simp⟩
  filter_upwards [p.box ε e0, p.absorbed ε e0, (tendsto_hullIn (p.box.even.over.mul x) p.unit_pos (mul_nonneg l c1.le)).eventually_le_const h,
    ((tendsto_hullIn p.box.even.over p.unit_pos P0.le).const_mul (η ^ card ι / P)).eventually_const_le (u := η ^ card ι - δ)
      (by rw [full, div_mul_cancel₀ _ P0.ne']; exact sub_lt_self _ d)] with n ⟨W, box, eq⟩ ⟨W', t, t0, box', ab⟩ h full
  have u := 𝓕.unit_pos n
  have k := p.unit_pos n
  have m : ε * 𝓕.unit n ≤ δ * (𝓕.unit n * c) := by nlinarith only [e3, e0, u]
  refine ⟨⟨W, ⟨box.over, fun i => ?_, fun n => (box.other n).mono m e2⟩, eq⟩, full.trans ?_, ⟨W', fun i => t i / c, fun i => div_pos (t0 i) c0, ?_, ?_⟩, ?_⟩
  · refine (((box.same i).block (box.over i)).shift _).even ?_ m e2
    have p : 0 ≤ a i * 𝓕.unit n - η * (𝓕.unit n * c) := by linarith only [mul_le_mul_of_nonneg_right (w i).1 u.le]
    rw [abs_of_nonneg p]
    linarith only [mul_le_mul_of_nonneg_right (w i).2 u.le, mul_le_mul_of_nonneg_right e3 u.le, mul_le_mul_of_nonneg_left e1' p]
  · have := Sys.mul_hull_le (X := T n) (k := 𝓕.const n) (mul_pos P0 k).le (div_pos (mul_pos e1 c1) P0).le ((div_le_one P0).2 big)
    rw [show η ^ card ι * c ^ card ι / P * (P * κ n) = η ^ card ι * (κ n * c ^ card ι) by rw [← mul_assoc, div_mul_cancel₀ _ P0.ne']; ring] at this
    rw [le_div_iff₀ (mul_pos k c1), mul_assoc, ← mul_assoc _ (κ n), div_mul_cancel₀ _ k.ne']
    exact le_of_eq_of_le (by ring) this
  · simpa only [show ∀ i, t i / c * (𝓕.unit n * c) = t i * 𝓕.unit n from fun _ => by rw [mul_left_comm, div_mul_cancel₀ _ c0.ne', mul_comm]]
      using isBox_mono box' m e2
  · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_assoc (κ n), mul_div_cancel₀ _ c1.ne']
    exact ab.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right e2 (mul_pos k (Finset.prod_pos fun i _ => t0 i)).le))
  · rw [← div_div, div_le_iff₀ c1, mul_comm (κ n), ← mul_assoc]; exact h

theorem eventually_test_of_hull_le (x : 𝓕.Over X) (e : 0 < η) (l : 0 ≤ Λ) (c0 : 0 < c) (d : 0 < δ) (f : 𝓕.Box F fun _ => η * c)
    (h : 𝓕.hull (F * X) (Λ * c ^ card ι) ≤ b * c ^ card ι) : ∀ᶠ n in 𝓕.𝒰, ∃ T, ∃ κ > 0, Test (𝓕.term n) (𝓕.unit n * c) (X n) η Λ b δ T κ := by
  classical
  have o := f.even.over
  have c1 := pow_pos c0 (card ι)
  have l' := mul_nonneg l c1.le
  have w (i : ι) : Tendsto (fun T : 𝓕.Pad => T.width i) (𝓕.late .univ) (𝓝 0) := by
    have : Tendsto Pad.width (𝓕.late .univ) (Filter.pi fun i : ι => if i ∈ Finset.univ then 𝓝 0 else atTop) := tendsto_comap.mono_left inf_le_left
    simpa using tendsto_pi.1 this i
  have a : ∀ᶠ T in 𝓕.late .univ, 𝓕.Absorbed (T.sys * F) T.κ := le_principal_iff.1
    (inf_le_right.trans (iInf_le (fun X : {X // 𝓕.Over X} => 𝓟 {T : 𝓕.Pad | 𝓕.Absorbed (T.sys * X.1) T.κ}) ⟨F, o⟩))
  obtain ⟨T, a, w, h⟩ := (a.and ((eventually_all.2 fun i => (w i).eventually_le_const (u := δ * c / 4) (by positivity)).and
    ((tendsto_hullOver .univ (o.mul x) l').eventually_lt_const (u := (b + δ) * c ^ card ι) (by rw [hullOver_univ (o.mul x) l']; nlinarith only [h, d, c1])))).exists
  rw [show T.unit .univ = T.κ by ext; simp [Pad.unit], ← mul_assoc] at h
  refine (eventually_test_of_pad_lt x e l c0 d (T.isPad_mul f a) (fun i => ?_) h).mono fun n t => ⟨_, _, mul_pos (T.isPad.unit_pos n) c1, t⟩
  constructor <;> simp only [Pi.add_apply] <;> linarith only [w i, T.isPad.pos i]

variable [Nonempty ι]

theorem vol_add_smul_le {ξ ρ : 𝓕.Cl} (x : Nef ξ) (r : Nef ρ) (p : 0 ≤ η) (l : η ≤ 1) : 𝓕.vol (ξ + η • ρ) ≤ (1 - η) * 𝓕.vol ξ + η * 𝓕.vol (ξ + ρ) := by
  simp only [vol, ← mul_div_assoc, ← add_div]
  gcongr
  simp only [add_comm ξ, Cl.coe_add, Cl.coe_smul, add_pow, smul_pow, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', mul_add, Finset.mul_sum, add_left_comm]
  refine add_le_add (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (pow_le_of_le_one p l j.succ_ne_zero) ?_) (by simp; linarith)
  rw [← nsmul_eq_mul', map_nsmul]
  exact nsmul_nonneg (((Moving.of r).pow _).mul ((Moving.of x).pow _)).inter_nonneg _

theorem hull_box_le {C v : ℝ} (x : 𝓕.Rational X) (e : 0 ≤ η) (e1 : η ≤ 1) (l : 0 ≤ Λ) (c0 : 0 < c) (f : 𝓕.Box F fun _ => η * c) (b0 : 0 ≤ b)
    (d : ∀ i, 𝓕.deg X i ≤ C * c) (h : 𝓕.vol (𝓕.cls X) ≤ v * c ^ card ι) (k : (v + η * (C + 1) ^ card ι) * Λ ^ (card ι - 1) ≤ b ^ card ι) :
    𝓕.hull (F * X) (Λ * c ^ card ι) ≤ b * c ^ card ι := by
  classical
  have r := (𝓕.nef_rulings).smul c0.le
  have e (i) : 𝓕.degree i (𝓕.cls X + c • 𝓕.rulings) = 𝓕.deg X i + c := by simp [degree_cls x, rulings, degree_ruling]
  have a : 𝓕.vol (𝓕.cls X + c • 𝓕.rulings) ≤ (C + 1) ^ card ι * c ^ card ι := ((Nef.cls X).add r).vol_le.trans (by
    rw [← mul_pow, ← Finset.card_univ, ← Finset.prod_const]
    simp only [e]
    exact Finset.prod_le_prod₀ (fun i _ => add_nonneg (deg_nonneg ..) c0.le) fun i _ => by linarith [d i])
  have s := vol_add_smul_le (.cls X) r ‹0 ≤ η› e1
  have n := (volume_nonneg (Nef.cls (𝓕 := 𝓕) X)).trans_eq (volume_eq_vol (.cls X))
  refine le_of_pow_le_pow_left₀ (card_ne_zero (α := ι)) (by positivity) ((hull_pow_le (f.even.rational.mul x) (by positivity)).trans ?_)
  rw [volume_eq_vol (.cls _), cls_mul f.even.rational x, f.cls_eq, ← Finset.smul_sum, add_comm, mul_smul]
  calc _ ≤ (v + η * (C + 1) ^ card ι) * c ^ card ι * (Λ * c ^ card ι) ^ (card ι - 1) := by gcongr; exact s.trans (by nlinarith)
    _ = (v + η * (C + 1) ^ card ι) * Λ ^ (card ι - 1) * (c ^ card ι) ^ (card ι - 1 + 1) := by ring
    _ ≤ _ := by rw [Nat.sub_add_cancel card_pos, mul_pow]; gcongr

variable (ι) in
theorem exists_conditions_imp_vol_cls_le (C v : ℝ) : ∃ P : ℕ → ∀ (Ω : Lin) [Tensor Ω], Variety Ω ι → ℝ → Sys Ω → Prop,
    ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω ι) (X), 𝓕.Rational X →
      (∀ c > 0, (∀ i, 𝓕.deg X i ≤ C * c) → 𝓕.vol (𝓕.cls X) ≤ v * c ^ card ι → ∀ j, ∀ᶠ n in 𝓕.𝒰, P j (Ω n) (𝓕.term n) (𝓕.unit n * c) (X n)) ∧
      ((∀ j, ∀ᶠ n in 𝓕.𝒰, P j (Ω n) (𝓕.term n) (𝓕.unit n) (X n)) → 𝓕.vol (𝓕.cls X) ≤ v) := by
  obtain v0 | v0 := lt_or_ge v 0
  · refine ⟨fun _ _ _ _ _ _ => False, fun I Ω _ _ 𝓕 X _ => ⟨fun c c0 _ h => ?_, fun h => (h 0).exists.elim fun _ => False.elim⟩⟩
    nlinarith [(volume_nonneg (Nef.cls (𝓕 := 𝓕) X)).trans_eq (volume_eq_vol (.cls X)), pow_pos c0 (card ι)]
  obtain ⟨Λ, -, lt, tend⟩ := exists_seq_strictAnti_tendsto v
  have l (r) := v0.trans_lt (lt r)
  have (r : ℕ) : ∃ b ∈ Set.Ioo 0 (Λ r), ∃ η ∈ Set.Ioo (0 : ℝ) 1, (v + η * (C + 1) ^ card ι) * Λ r ^ (card ι - 1) ≤ b ^ card ι := by
    obtain ⟨b, m, h⟩ := (Eventually.and (Ioo_mem_nhdsLT (l r)) ((((continuous_pow (card ι)).tendsto (Λ r)).mono_left nhdsWithin_le_nhds).eventually_const_lt
      ((mul_lt_mul_of_pos_right (lt r) (pow_pos (l r) (card ι - 1))).trans_eq (mul_pow_sub_one card_ne_zero _)))).exists
    have t : Continuous fun η : ℝ => (v + η * (C + 1) ^ card ι) * Λ r ^ (card ι - 1) := by fun_prop
    exact ⟨b, m, (Eventually.and (Ioo_mem_nhdsGT one_pos) (((t.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const (by simpa using h))).exists⟩
  choose b hb η e k using this
  refine ⟨fun j Ω _ V u X => ∀ p ∈ Finset.Iic (j, j, j), 0 < p.2.1 → ∃ T, ∃ κ > 0, Test V (u * p.2.1) (X ^ p.2.1) (η p.1) (Λ p.1) (b p.1) (1 / (p.2.2 + 1)) T κ,
    fun I Ω _ _ 𝓕 X x => ⟨fun c c0 d h j => (eventually_all_finset _).2 fun ⟨r, m, s⟩ _ => eventually_imp_distrib_left.2 fun (m0 : 0 < m) => ?_, fun h => ?_⟩⟩
  · obtain ⟨F, f⟩ := 𝓕.exists_box (a := fun _ => η r * (c * m)) fun _ => mul_nonneg (e r).1.le (by positivity)
    simp only [mul_assoc]
    refine eventually_test_of_hull_le (X := X ^ m) (x.over.pow m) (e r).1 (l r).le (by positivity) (by positivity) f
      (hull_box_le (x.pow m) (e r).1.le (e r).2.le (l r).le (by positivity) f (hb r).1.le (fun i => ?_) ?_ (k r))
    · rw [deg_pow x]; nlinarith [d i, m.cast_nonneg (α := ℝ)]
    · rw [← volume_eq_vol (.cls _), cls_pow x, volume_smul (.cls X) m.cast_nonneg, volume_eq_vol (.cls _), mul_pow, ← mul_assoc, mul_comm]
      gcongr
  · refine ge_of_tendsto' tend fun r => ?_
    have (s : ℕ) := slow_of_eventually (l := (𝓕.𝒰 : Filter I)) ((eventually_gt_atTop 0).mono fun m m0 =>
      (h (r + m + s)).mono fun n h => h (r, m, s) (by simp; omega) m0)
    obtain ⟨k, p, a, t⟩ := (slow_pos.and ((hull_slow x).and (eventually_countable_forall.2 this))).exists
    have := hull_le_of_eventually_test (𝓕 := 𝓕.scale k) (b := b r) (x.over.pows k) (e r).1 (l r).le (by simp only [𝓕.unit_scale p]; exact t)
    rw [a _ (l r).le, volume_eq_vol (.cls X), min_le_iff] at this
    exact (this.resolve_right (hb r).2.not_ge).trans (hb r).2.le

end Maass.Varieties.Limit
