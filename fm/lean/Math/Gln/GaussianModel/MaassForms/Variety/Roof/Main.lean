import Gln.GaussianModel.MaassForms.Variety.Roof.RiemannInequality

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Roofs
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {X Y X' Y' Z V : ∀ n, Sys (Ω n)} {ξ η : 𝓕.Cl} {ε δ c : ℝ} {a : ι → ℝ}

variable (ι) in
theorem exists_subtract {v : ℝ} (C : ℝ) (v0 : 0 < v) (e : 0 < ε) : ∃ s₀ > 0, ∀ s ∈ Set.Ioc 0 s₀,
    ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω ι) (X Y), 𝓕.Rational X → 𝓕.Rational Y →
      (∀ i, 𝓕.deg X i ≤ C) → v ≤ 𝓕.vol (𝓕.cls X) → (∀ i, 𝓕.deg Y i ≤ s) → ∃ᶠ k in 𝓕.slow, ∃ Z, (𝓕.scale k).Rational Z ∧
        (𝓕.scale k).Precedes ((fun n => Y n ^ k n) * Z) (fun n => X n ^ k n) ∧
        𝓕.inter ((𝓕.cls X : 𝓕.Chow) ^ Fintype.card ι) - Fintype.card ι * 𝓕.inter ((𝓕.cls X : 𝓕.Chow) ^ (Fintype.card ι - 1) * 𝓕.cls Y) - ε * s ≤
          (𝓕.scale k).inter (((𝓕.scale k).cls Z : (𝓕.scale k).Chow) ^ Fintype.card ι) := by
  obtain ⟨e, e0, e1, small⟩ : ∃ e > (0 : ℝ), 2 * e < 1 ∧ 2 * e * (Fintype.card ι * bound ι C + 1) < ε :=
    exists_small ((small_lt (by simp)).and (small_lt (by simpa)))
  obtain ⟨s₀, p, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_subtracts ι (v := (Fintype.card ι).factorial * v) C (by positivity) e0)
  refine ⟨s₀ / 2, half_pos p, fun s ⟨s0, s1⟩ I Ω _ _ 𝓕 X Y x y dx big dy => ?_⟩
  have q : 0 < e * (2 * s) := by positivity
  obtain ⟨B, b⟩ := 𝓕.exists_box fun _ => q.le
  have bb := below_cls b.even.rational b.even.deg_eq.le
  have h := @sub (2 * s) ⟨by positivity, by linarith⟩ I Ω _ _ 𝓕 _ _ x (y.mul b.even.rational) (below_cls x dx) (by grw [power_eq, big])
  rw [cls_mul y b.even.rational, map_add] at h
  refine ((h (((below_cls y dy).add bb).mono (by nlinarith))).mono le_rfl ?_).exact b y x
  rw [← along_apply, ← Roofs.power]
  linear_combination (Fintype.card ι : ℝ) * (below_cls x dx).along_le bb q + s * small

variable (𝓕) in
def Exceeds (Y X : ∀ n, Sys (Ω n)) (v : ℝ) : Prop := ∀ ε > 0, ∃ᶠ k in 𝓕.slow, ∃ Z, (𝓕.scale k).Rational Z ∧
  (𝓕.scale k).Precedes ((fun n => X n ^ k n) * Z) (fun n => Y n ^ k n) ∧
    v - ε ≤ (𝓕.scale k).inter (((𝓕.scale k).cls Z : (𝓕.scale k).Chow) ^ Fintype.card ι)

theorem siu_theorem {v : ℝ} (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (p : 0 < v) (h : v ≤ 𝓕.inter ((𝓕.cls Y : 𝓕.Chow) ^ Fintype.card ι) -
    Fintype.card ι * 𝓕.inter ((𝓕.cls Y : 𝓕.Chow) ^ (Fintype.card ι - 1) * 𝓕.cls X)) : 𝓕.Precedes X Y ∧ 𝓕.Exceeds Y X v := by
  refine ⟨precedes_iff.2 fun ε e => ?_, fun _ => exact_of_surplus x y p fun w m _ => hasResidualClass_of_lt_power_sub_along x y m.1 (m.2.trans_le h)⟩
  filter_upwards [lifts x, lifts y, lift_power (𝓕.cls Y), lift_along (𝓕.cls Y) (𝓕.cls X)] with k x y a b
  exact (hasResidualClass_of_lt_power_sub_along x.rational y.rational (half_pos p) (by rw [x.cls, y.cls, a, b]; exact (half_lt_self p).trans_le h) e).reaches x.even.over

theorem precedes_of_moving (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (h : ∀ᶠ k in 𝓕.slow, ∀ ξ : (𝓕.scale k).Cl, Nef ξ →
    0 ≤ (𝓕.scale k).inter ((ξ : (𝓕.scale k).Chow) ^ (Fintype.card ι - 1) * 𝓕.up k (𝓕.cls Y - 𝓕.cls X))) : 𝓕.Precedes X Y := precedes_of_along x y h

theorem exceeds_of_moving (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (p : 0 < c) (h : ∀ᶠ k in 𝓕.slow, ∀ ξ : (𝓕.scale k).Cl, Nef ξ →
    c * (𝓕.scale k).inter ((ξ : (𝓕.scale k).Chow) ^ Fintype.card ι) ^ (1 - (Fintype.card ι : ℝ)⁻¹) ≤
      (𝓕.scale k).inter ((ξ : (𝓕.scale k).Chow) ^ (Fintype.card ι - 1) * 𝓕.up k (𝓕.cls Y - 𝓕.cls X))) :
    𝓕.Exceeds Y X (c ^ Fintype.card ι) := fun _ => exact_of_surplus x y (pow_pos p _) fun _ m _ => surplus_of_moving x y p h m

theorem riemann (d : Fintype.card ι = 2) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (e : ξ = 𝓕.cls Y - 𝓕.cls X)
    (p : 0 ≤ 𝓕.inter (ξ * 𝓕.rulings)) (q : 0 ≤ 𝓕.inter (ξ * ξ)) : 𝓕.Precedes X Y ∧ 𝓕.Exceeds Y X (𝓕.inter (ξ * ξ)) := by
  have h : ∀ᶠ k in 𝓕.slow, ∀ η, Nef η → √(𝓕.inter (ξ * ξ)) * √(Roofs.power η) ≤ along η (𝓕.up k (𝓕.cls Y - 𝓕.cls X)) := by
    filter_upwards [inter_up (ξ.toChow * ξ.toChow), inter_up (ξ.toChow * 𝓕.rulings.toChow), lift_rulings 𝓕] with k a b o η n
    simp only [map_mul, upChow_coe, o] at a b
    rw [← e, ← a]
    exact sqrt_le_along d (p.trans b.ge) (q.trans a.ge) n
  have r := precedes_of_along x y (h.mono fun _ h η n => le_trans (by positivity) (h η n))
  refine ⟨r, ?_⟩
  obtain z | z := q.eq_or_lt
  · exact fun ε e => Eventually.frequently (r.slow.mono fun k r => ⟨1, .one, by rwa [mul_one], le_trans (by linarith) (power_nonneg (.cls 1))⟩)
  · have := exceeds_of_moving x y (Real.sqrt_pos.2 z) (h.mono fun _ h η n =>
      le_of_eq_of_le (by rw [Real.sqrt_eq_rpow (Roofs.power η), Roofs.power, d]; norm_num) (h η n))
    rwa [d, Real.sq_sqrt q] at this

theorem diskant {c : 𝓕.Chow} (x : Nef ξ) (y : Nef η) (l : ξ ≤ η) (p : 0 < 𝓕.vol η) (d : 0 ≤ δ)
    (h : 𝓕.vol η - 𝓕.vol ξ ≤ δ ^ Fintype.card ι * 𝓕.vol η) (m : Moving c) : (1 - δ) * 𝓕.inter (η * c) ≤ 𝓕.inter (ξ * c) := by
  obtain ⟨Y, r, rfl⟩ := x.exists_cls
  obtain o | o := le_or_gt (1 - δ) 0
  · exact (mul_nonpos_of_nonpos_of_nonneg o (inter_mul_nonneg y.nonneg m)).trans (inter_mul_nonneg x.nonneg m)
  refine le_of_tendsto ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := .Iio (1 - δ)))).mul_const _) ?_
  filter_upwards [Ioo_mem_nhdsLT o] with T ⟨t0, t1⟩
  obtain ⟨X, s, e⟩ := (y.smul t0.le).exists_cls
  simpa [e] using inter_le_of_reaches (fun _ => reaches_diskant s r y e l t0.le (by linarith) (by
    rw [power_eq, power_eq, ← mul_sub, mul_left_comm]
    exact mul_lt_mul_of_pos_left (h.trans_lt (by gcongr; linarith)) (by positivity))) s r m

end
end Maass.Varieties
