import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.FiniteOrderAngles

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology MeasureTheory
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Polys τ F} (Z : Cover 𝒜 Qbar) (N : SubField F) (ω : ℝ → ℝ) {b δ η : ℝ} {θ φ : Angle}

structure Probe (b : ℝ) where
  A : Pt → F.Sub Unit
  J : Jet F Unit
  Y : Angle → F.Sub Unit
  taylor : Z.Taylor b A J
  mem : (∀ z, N (A z)) ∧ ∀ m θ, N (J m θ)
  mem_value (s) : N (Y s)
  off (s) : On 𝒜.sitesᶜ (Y s)
  rk_eq (s) : rk (Y s) = rankOf A
  near {η : ℝ} : 0 < η → ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ ω η → dist (A (z + (θ, 0))) (A z) ≤ η
  near_value {η : ℝ} {s t : Angle} : 0 < η → dist s t ≤ ω η → dist (Y s) (Y t) ≤ η
  le_rk (m : ℕ) (s t) : m * rk (Y s ⊔ Y t) ≤ rk (J m s ⊔ J m t)
  thin {η : ℝ} : 0 < η → ∀ᶠ a in 𝓝[>] 0, ∀ m > 0, ∀ s, exc ((Y s).right (Fin m)) (J m s ⊔ (𝒜.kernel (Fin m) m 0 a).left Unit) ≤ η * a

def Tells (θ : Angle) : Prop := ∃ δ > 0, ∃ ω, (∀ η > 0, 0 < ω η) ∧ ∀ b > 0, ∃ (X : Z.Probe N ω b) (s : _), δ ≤ dist (X.Y (s + θ)) (X.Y s)

variable {Z N ω}

theorem Tells.of_multiples (m : φ ∈ closure (.range fun n : ℤ => n • θ)) : Z.Tells N φ → Z.Tells N θ := fun ⟨δ, p, ω, o, h⟩ => by
  obtain ⟨n, l⟩ := Metric.mem_closure_range_iff.1 m _ (o _ (half_pos p))
  refine ⟨δ / 2 / (|n| + 1), by positivity, ω, o, fun b z => (h b z).imp fun X ⟨s, d⟩ => ?_⟩
  by_contra! k
  have nat (i : ℕ) (s) : dist (X.Y (s + i • θ)) (X.Y s) ≤ i * (δ / 2 / (|n| + 1)) := by
    induction i with
    | zero => simp
    | succ i h => grw [dist_triangle _ (X.Y (s + i • θ)), h, succ_nsmul, ← add_assoc, k]; push_cast; linarith
  have : dist (X.Y (s + n • θ)) (X.Y s) ≤ |n| * (δ / 2 / (|n| + 1)) := by
    obtain ⟨i, rfl | rfl⟩ := n.eq_nat_or_neg
    exacts [by simpa using nat i s, by simpa [dist_comm] using nat i (s + -(i • θ))]
  grw [dist_triangle _ (X.Y (s + n • θ)), this, X.near_value (half_pos p) (by simpa using l.le)] at d
  field_simp at d; linarith

theorem ball_pos (p : 0 < δ) : 0 < volume.real (Metric.closedBall (0 : Angle) δ) := ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ p).ne' (measure_ne_top _ _)

namespace Probe
variable (X : Z.Probe N ω b) (o : ∀ η > 0, 0 < ω η)
include o

theorem continuous : Continuous X.Y := Metric.continuous_iff.2 fun _ _ p => ⟨_, o _ (half_pos p), fun _ l => (X.near_value (half_pos p) l.le).trans_lt (half_lt_self p)⟩

theorem integrable (φ) : Integrable fun s => dist (X.Y (s + φ)) (X.Y s) :=
  have := X.continuous o; Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

theorem integral_rk (φ) : ∫ s, rk (X.Y s ⊔ X.Y (s + φ)) = rankOf X.A + (∫ s, dist (X.Y (s + φ)) (X.Y s)) / 2 := by
  have e (s t) : rk (X.Y s ⊔ X.Y t) = rankOf X.A + dist (X.Y t) (X.Y s) / 2 := by simp [dist_eq_two_mul_excess, exc, X.rk_eq, sup_comm]
  simp only [e]; rw [integral_add (by simp) ((X.integrable o φ).div_const _), integral_div]; simp

theorem le_integral {s} (p : 0 < δ) (d : δ ≤ dist (X.Y (s + θ)) (X.Y s)) (l : dist φ θ ≤ ω (δ / 4)) :
    δ / 4 * volume.real (Metric.closedBall (0 : Angle) (ω (δ / 4))) ≤ ∫ s, dist (X.Y (s + φ)) (X.Y s) := by
  have q : 0 < δ / 4 := by positivity
  refine le_trans ?_ ((setIntegral_ge_of_const_le (c := δ / 4) (s := Metric.closedBall s (ω (δ / 4))) measurableSet_closedBall (measure_ne_top _ _)
    (fun t m => ?_) (X.integrable o φ).integrableOn).trans (setIntegral_le_integral (X.integrable o φ) (.of_forall fun _ => dist_nonneg)))
  · rw [Measure.real, Measure.real, Measure.addHaar_closedBall_center _ s, mul_comm]; rfl
  · linarith [X.near_value q m, X.near_value (s := s + θ) (t := s + φ) q (by rwa [dist_add_left, dist_comm]), X.near_value (s := s + φ) (t := t + φ) q (by simpa [dist_comm] using m),
      dist_triangle4 (X.Y (s + θ)) (X.Y (s + φ)) (X.Y (t + φ)) (X.Y s), dist_triangle (X.Y (t + φ)) (X.Y t) (X.Y s)]

theorem eventually_le [Complete F] [IsRich F] (l : δ < ∫ s, dist (X.Y (s + φ)) (X.Y s)) : ∀ᶠ z in generic, δ ≤ dist (X.A (z + (φ, 0))) (X.A z) := by
  have t := X.taylor.sup (X.taylor.rotate φ)
  have c := X.continuous o
  have k : ∫ s, rk (X.Y s ⊔ X.Y (s + φ)) ≤ rankOf (fun z : Pt => X.A z ⊔ X.A (z.1 + φ, z.2)) + 0 :=
    ge_of_tendsto ((tendsto_const_div_atTop_nhds_zero_nat (b + b)).const_add _) <| (eventually_gt_atTop 0).mono fun m p => by
      have := (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg m.cast_nonneg (rk_nonneg _))
        ((continuous_rk.comp (t.continuous m)).integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall fun s => X.le_rk m s (s + φ))).trans (t.integral_rk p)
      rw [integral_const_mul] at this
      field_simp; linarith
  have u := X.taylor.sections.tendsto; have v := (X.taylor.rotate φ).sections.tendsto
  replace v : Tendsto (fun z : Pt => rk (X.A (z.1 + φ, z.2))) generic _ := u.comp (tendsto_comap_iff.2 tendsto_comap)
  refine ((((t.sections.tendsto.const_mul 2).sub u).sub v).eventually_const_le (u := δ) (by linarith [X.integral_rk o φ])).mono fun ⟨s, a⟩ h => ?_
  simp only [dist_eq_two_mul_excess, exc, Prod.mk_add_mk, add_zero, sup_comm (X.A (s + φ, a))]; linarith

end Probe

theorem moves_of_tells [Complete F] [IsRich F] (h : ∀ x, Angle.frac x ≠ 0 → Z.Tells N (Angle.frac x)) : Z.Moves N := by
  replace h {θ} (n : θ ≠ 0) : Z.Tells N θ := let ⟨k, l, m⟩ := Apart.exists_torsion n; (h k l).of_multiples m
  refine ⟨fun {θ} n => ?_, fun {ρ} p => ?_⟩
  · obtain ⟨δ, p, ω, o, h⟩ := h n
    choose X s d using fun k : ℕ => h ((k + 1 : ℝ)⁻¹ / 4) (by positivity)
    have q := o (δ / 4) (by positivity)
    have z : 0 < δ / 4 * volume.real (Metric.closedBall (0 : Angle) (ω (δ / 4))) := mul_pos (by positivity) (ball_pos q)
    exact ⟨fun k => (X k).A, fun k => ⟨_, (X k).taylor, (X k).mem⟩, fun η p => ⟨_, o η p, fun k => (X k).near p⟩, _, half_pos z,
      fun k => (X k).eventually_le o ((half_lt_self z).trans_le ((X k).le_integral o p (d k) (by simpa using q.le)))⟩
  let K := {φ : Angle | ρ ≤ ‖φ‖}
  choose δ z ω o h using fun θ : K => h (norm_pos_iff.1 (p.trans_le θ.2))
  choose X s d using fun θ => h θ (1 / 4) (by simp)
  have q (θ) := o θ _ (div_pos (z θ) four_pos)
  obtain ⟨t, cover⟩ := (isClosed_le continuous_const continuous_norm : IsClosed K).isCompact.elim_finite_subcover (fun θ : K => Metric.ball θ.1 (ω θ (δ θ / 4)))
    (fun _ => Metric.isOpen_ball) fun φ m => Set.mem_iUnion.2 ⟨⟨φ, m⟩, Metric.mem_ball_self (q _)⟩
  obtain ⟨c, c0, small⟩ := (t.eventually_all.2 fun θ _ => eventually_le_nhds (b := δ θ / 4 * volume.real (Metric.closedBall (0 : Angle) (ω θ (δ θ / 4))) / 2) (a := 0)
    (by have := z θ; have := ball_pos (q θ); positivity)).exists_gt
  let e := t.equivFin.symm
  refine ⟨c, c0, t.card, fun η p => ?_⟩
  obtain ⟨r, r0, thin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 fun k => (X (e k)).thin p)
  obtain ⟨a, l⟩ := exists_rat_btwn (show (0 : ℝ) < r from r0)
  refine ⟨a, mod_cast l.1, fun k => (X (e k)).A, fun k => (X (e k)).Y, fun k => ⟨(X _).continuous (o _), (X _).off, (X _).mem_value, 1, _, (X _).taylor,
    (X _).mem.1, (X _).mem.2, (eventually_gt_atTop 0).mono fun m p =>
      (integral_mono_of_nonneg (.of_forall fun _ => exc_nonneg ..) (integrable_const _) (.of_forall (thin l k m p))).trans (by simp)⟩, fun φ m => ?_⟩
  obtain ⟨θ, m, n⟩ := Set.mem_iUnion₂.1 (cover m)
  simp only [Probe.integral_rk _ (o _), show ∀ A : Pt → F.Sub Unit, rankOf A = Leaf.rank A from fun _ => rfl, add_sub_cancel_left]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ (e.symm ⟨θ, m⟩)))
  grw [e.apply_symm_apply, small θ m, (X θ).le_integral (o θ) (z θ) (d θ) (le_of_lt n)]

end RankTwoForms.Integers.Orbits.Cover
