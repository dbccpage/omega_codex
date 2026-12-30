import Gln.GaussianModel.MaassForms.Variety.Volume.Main
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Count
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.SharpSubvarieties

namespace Maass.Cycles
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties
open scoped Nat
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y Z : ∀ n, Sys (Ω n)} {ξ η : 𝓕.Cl}

def power (X : ∀ n, Sys (Ω n)) (k : I → ℕ) (t : ℚ≥0) (n) : Sys (Ω n) := X n ^ ⌈(t * k n : ℝ)⌉₊

theorem tendsto_ceil {l : Filter I} {k : I → ℕ} (h : Tendsto k l atTop) (t : ℚ≥0) : Tendsto (fun n => (⌈(t * k n : ℝ)⌉₊ / k n : ℝ)) l (𝓝 t) :=
  (tendsto_nat_ceil_mul_div_atTop t.cast_nonneg).comp (tendsto_natCast_atTop_atTop.comp h)

theorem even_power (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, ∀ t, (𝓕.scale k).Even (power X k t) ((t : ℝ) • 𝓕.deg X) := by
  filter_upwards [x.slow_ray, slow_tendsto] with k h u t using h _ _ (tendsto_ceil u t)

omit [∀ n, Complete (Ω n)] in
theorem even_of_ceil {k : I → ℕ} {t : ℚ≥0} (h : (𝓕.scale fun n => ⌈(t * k n : ℝ)⌉₊).Even Z 0) : (𝓕.scale k).Even Z 0 := by
  refine ⟨h.over, fun i ε e => (h.even i (ε / (t + 1)) (by positivity)).mono fun n ⟨B, b, l, d, s, u⟩ => ?_⟩
  have := 𝓕.unit_pos n
  have m : max (⌈(t * k n : ℝ)⌉₊ : ℝ) 1 ≤ (t + 1) * max (k n : ℝ) 1 := by
    refine (max_le (Nat.ceil_lt_add_one (by positivity)).le (le_add_of_nonneg_left (by positivity))).trans ?_
    rw [add_one_mul]; gcongr <;> simp
  have o : ε / (t + 1) * (𝓕.unit n * max (⌈(t * k n : ℝ)⌉₊ : ℝ) 1) ≤ ε * (𝓕.unit n * max (k n : ℝ) 1) := by grw [m]; field_simp; rfl
  refine ⟨B, b, l, d.trans (mul_le_mul_of_nonneg_right (div_le_self e.le (le_add_of_nonneg_left t.cast_nonneg)) (exc_nonneg ..)), s.mono (neg_le_neg o), ?_⟩
  simp only [Pi.zero_apply, zero_mul] at u ⊢
  exact u.trans (mul_le_mul_of_nonneg_right o (exc_nonneg ..))

variable [DecidableEq ι]

theorem dims_le_zero {s a} (z : 𝓕.Even Z a) (h : ∀ i ∈ s, a i = 0) : (count 𝓕).IsCoveredInDimension s (dims 𝓕 Z) 0 := by
  rw [← dims_one, count_le z.bounded .one]
  intro M m
  rw [mul_comm, dimOver_mul_eq m.over z.rational (z.deg_eq ▸ h), one_mul]

theorem dims_eq_zero (z : 𝓕.Even Z 0) : dims 𝓕 Z = 0 :=
  (dims_eq z.bounded .one (fun s => by simpa using dims_le_zero z (by simp)) fun s => by simpa using (count 𝓕).le_add s 0 _).trans dims_one

theorem exists_ray (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, ∃ R : ℚ≥0 →+ Dims (𝓕.scale k), ∀ t, R t = dims _ (power X k t) := by
  filter_upwards [x.slow_ray, slow_tendsto, even_power x] with k h u e
  refine ⟨⟨⟨fun t => dims _ (power X k t), dims_eq_zero (by simpa using e 0)⟩, fun s t => ?_⟩, fun _ => rfl⟩
  choose r q using fun n => exists_add_of_le (Nat.ceil_add_le (s * k n : ℝ) (t * k n))
  have z := h r _ ((((tendsto_ceil u s).add (tendsto_ceil u t)).sub (tendsto_ceil u (s + t))).congr fun n => by
    rw [← add_div, ← Nat.cast_add, q]; simp [add_mul, add_div])
  simp only [NNRat.cast_add, sub_self, zero_smul] at z
  have : power X k s * power X k t = power X k (s + t) * fun n => X n ^ r n := by funext n; simp [power, ← pow_add, q, add_mul]
  dsimp only
  rw [dims_mul (e s).bounded (e t).bounded, this, ← dims_mul (e _).bounded z.bounded, dims_eq_zero z, add_zero]

theorem power_mono (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (h : 𝓕.cls X ≤ 𝓕.cls Y) :
    ∀ᶠ k in 𝓕.slow, ∀ t s, (count (𝓕.scale k)).IsCoveredInDimension s (dims _ (power X k t)) (dims _ (power Y k t)) := by
  refine eventually_countable_forall.2 fun t => ?_
  obtain rfl | p := eq_zero_or_pos t
  · unfold power; simp [Count.IsCoveredInDimension]
  filter_upwards [even_power x, even_power y, (tendsto_comp_slow («φ» := fun m => ⌈(t * m : ℝ)⌉₊) (fun m _ => by positivity)
    (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))).eventually (covers_of_cls_le x y h)] with k a b ⟨Z, z, c⟩ s
  replace z := even_of_ceil z
  rw [← add_zero (dims _ (power Y k t)), ← dims_eq_zero z, dims_mul (b t).bounded z.bounded, count_le (a t).bounded ((b t).mul z).bounded]
  exact fun M m => Covers.dimOver_le (𝓕 := 𝓕.scale k) (c.mul_right m.over) (((b t).mul z).bounded.mul m) ((a t).over.mul m.over)

open Classical in
def ray (k : I → ℕ) (ξ : 𝓕.Cl) : ℚ≥0 →+ Dims (𝓕.scale k) :=
  epsilon fun R => ∀ t, R t = dims _ (power (epsilon fun X => 𝓕.Rational X ∧ 𝓕.cls X = ξ) k t)

theorem ray_cls (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, ∀ t, ray k (𝓕.cls X) t = dims _ (power X k t) := by
  have ⟨y, e⟩ := Classical.epsilon_spec (p := fun Y => 𝓕.Rational Y ∧ 𝓕.cls Y = 𝓕.cls X) ⟨X, x, rfl⟩
  filter_upwards [exists_ray y, even_power x, even_power y, power_mono y x e.le, power_mono x y e.ge] with k h a b p q t
  exact (Classical.epsilon_spec h t).trans (dims_eq (b t).bounded (a t).bounded (p t) (q t))

theorem ray_add (h : Nef ξ) (h' : Nef η) : ∀ᶠ k in 𝓕.slow, ray k (ξ + η) = ray k ξ + ray k η := by
  obtain ⟨X, x, rfl⟩ := h.exists_cls
  obtain ⟨Y, y, rfl⟩ := h'.exists_cls
  filter_upwards [ray_cls x, ray_cls y, ray_cls (x.mul y), even_power x, even_power y] with k a b c p q
  ext t
  rw [← cls_mul x y, AddMonoidHom.add_apply, a, b, c, dims_mul (p t).bounded (q t).bounded]
  exact congrArg _ (funext fun n => mul_pow ..)

theorem ray_mono (h : Nef ξ) (h' : Nef η) (l : ξ ≤ η) : ∀ᶠ k in 𝓕.slow, ∀ s t, (count _).IsCoveredInDimension s (ray k ξ t) (ray k η t) := by
  obtain ⟨X, x, rfl⟩ := h.exists_cls
  obtain ⟨Y, y, rfl⟩ := h'.exists_cls
  filter_upwards [ray_cls x, ray_cls y, power_mono x y l] with k a b c s t
  simp only [a, b, c]

theorem ray_nsmul (h : Nef ξ) (j : ℕ) : ∀ᶠ k in 𝓕.slow, ray k ((j : ℝ) • ξ) = j • ray k ξ := by
  induction j with
  | zero =>
    filter_upwards [ray_cls (𝓕 := 𝓕) .one, even_power (𝓕 := 𝓕) .one] with k a b
    ext t
    simpa using (a t).trans (dims_eq_zero (by convert b t; ext; simp))
  | succ j ih => filter_upwards [ih, ray_add (h.smul j.cast_nonneg) h] with k a b; simp [add_smul, a, b]

theorem ray_small (h : Nef ξ) : ∀ᶠ k in 𝓕.slow, ∀ s, (count _).Small s (ray k ξ) := by
  obtain ⟨X, x, rfl⟩ := h.exists_cls
  filter_upwards [ray_cls x, even_power x] with k a b s Y ε e
  obtain ⟨Y, y, rfl⟩ := Y.exists_eq
  have t := tendsto_dimOver_mul (s := s) (f := atTop) y (.of_forall fun m : ℕ => b (m : ℚ≥0)⁻¹) fun i _ => by
    simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const (𝓕.deg X i)
  obtain ⟨m, p, l⟩ := ((eventually_gt_atTop 0).and (t.eventually_le_const (lt_add_of_pos_right _ e))).exists
  exact ⟨(m : ℚ≥0)⁻¹, by positivity, by simpa only [a, count_dim, dims_mul, dim_dims, Bounded.mul, y, (b _).bounded]⟩

theorem dim_slow [Nonempty ι] (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).dimOver .univ (fun n => X n ^ k n) = 𝓕.volume (𝓕.cls X) := by
  filter_upwards [x.slow, hull_slow x] with k e v
  obtain ⟨Λ, p, l, l'⟩ := ((e.bounded.hullOver_eq .univ).and ((eventually_ge_atTop 0).and (eventually_ge_atTop (𝓕.volume (𝓕.cls X))))).exists
  rw [← p, hullOver_univ e.over l, v Λ l, min_eq_left l']

theorem dim_ray [Nonempty ι] (h : Nef ξ) : ∀ᶠ k in 𝓕.slow, ∀ t, (ray k ξ t).dim .univ = (t : ℝ) ^ Fintype.card ι * 𝓕.volume ξ := by
  refine eventually_countable_forall.2 fun t => ?_
  have n := h.smul (t := (t.den : ℝ)⁻¹) (by positivity)
  obtain ⟨X, x, e⟩ := (h.smul t.cast_nonneg).exists_cls
  filter_upwards [ray_nsmul n t.den, ray_nsmul n t.num, ray_cls x, even_power x, dim_slow x] with k a b c d v
  rw [smul_inv_smul₀ (by simp)] at a
  rw [smul_smul, ← div_eq_mul_inv, ← NNRat.cast_def, ← e] at b
  have : ray k ξ t = ray k (𝓕.cls X) 1 := by simp only [a, b, AddMonoidHom.nsmul_apply, ← map_nsmul]; simp
  rw [this, c, dim_dims (d 1).bounded, ← volume_smul h t.cast_nonneg, ← e]
  unfold power
  simpa using v

end
end Maass.Cycles
