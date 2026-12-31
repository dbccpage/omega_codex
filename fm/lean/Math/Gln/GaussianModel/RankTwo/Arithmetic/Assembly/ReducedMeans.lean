import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Main

noncomputable section
namespace RankTwoForms.Arithmetic.ArithmeticSynthesis
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Filter Topology Set MeasureTheory
open Remote (rkAt IsReduction)

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {I J ι κ : Type} [Finite ι] [Finite κ]

theorem exists_tendsto {𝒰 : Ultrafilter I} {f : I → ℝ} {a b} (h : ∀ᶠ i in 𝒰, f i ∈ Icc a b) : ∃ c ∈ Icc a b, Tendsto f 𝒰 (𝓝 c) :=
  isCompact_Icc.ultrafilter_le_nhds' (𝒰.map f) h

def meanAt (v : L.Place) (a : ℝ) (f : Mat ι κ) (X : L.Sub ι) : ℝ := ∫ s in 0..1, rkAt v (s * a) f X

section
variable (v : L.Place) (a : ℝ) (f : Mat ι κ) (X X' : L.Sub ι)

theorem integrable_rkAt {s t} : IntervalIntegrable (fun s => rkAt v (s * a) f X) volume s t := by
  obtain p | p := le_total 0 a
  exacts [((Remote.monotone_rkAt v f X).comp (monotone_mul_right_of_nonneg p)).intervalIntegrable,
    ((Remote.monotone_rkAt v f X).comp_antitone (antitone_mul_right p)).intervalIntegrable]

theorem dist_meanAt : dist (meanAt v a f X) (meanAt v a f X') ≤ dist X X' := by
  rw [dist_eq_norm, meanAt, meanAt, ← intervalIntegral.integral_sub (integrable_rkAt ..) (integrable_rkAt ..)]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => Remote.abs_rkAt_sub_le ..).trans (by simp)

theorem abs_meanAt : |meanAt v a f X| ≤ Nat.card κ :=
  (intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => (Real.norm_of_nonneg (by simp)).trans_le (Remote.rkAt_le_card v _ f X)).trans (by simp)

variable {a}

theorem meanAt_le (p : 0 ≤ a) : meanAt v a f X ≤ rkAt v a f X :=
  (intervalIntegral.integral_mono_on zero_le_one (integrable_rkAt ..) intervalIntegrable_const
    fun _ m => Remote.monotone_rkAt v f X (mul_le_of_le_one_left p m.2)).trans (by simp)

theorem le_meanAt (p : 0 ≤ a) {ε} (e : ε ∈ Ioo (0 : ℝ) 1) : (1 - ε) * rkAt v (ε * a) f X ≤ meanAt v a f X :=
  le_trans (by simp) ((intervalIntegral.integral_mono_on e.2.le intervalIntegrable_const (integrable_rkAt ..)
    fun _ m => Remote.monotone_rkAt v f X (mul_le_mul_of_nonneg_right m.1 p)).trans
    (intervalIntegral.integral_mono_interval e.1.le e.2.le le_rfl (.of_forall (by simp)) (integrable_rkAt ..)))

end

theorem tendsto_means {𝒰 : Ultrafilter I} {𝒱 : Ultrafilter J} {v a} {x : Point (FieldUltrapower 𝒰 L) Ω} (r : IsReduction v a (𝓝[>] 0) x) (p : ∀ᶠ i in 𝒰, 0 ≤ a i)
    {u : I → J} (t : Tendsto u 𝒰 𝒱) (f : Mat ι κ) (X : I → L.Sub ι) [HasLim X] {m : ℝ × J → ℝ}
    (h : ∀ h > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, dist (meanAt (v i) (h * a i) f (X i)) (m (h, u i)) < ε) :
    Tendsto m ((𝓝[>] 0).curry 𝒱) (𝓝 (rk ((x (ulim 𝒰 X)).map f))) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  set c := rk ((x (ulim 𝒰 X)).map f)
  obtain ⟨η, l, n⟩ := ((((by fun_prop : Continuous fun η => (1 - η) * (c - ε / 4)).tendsto 0).eventually_const_lt (u := c - ε / 2)
    (by linarith)).filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT one_pos)).exists
  have s : Tendsto (η * ·) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul n.1 (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  rw [eventually_curry_iff]
  filter_upwards [s.eventually (r.lt_rkAt (sub_lt_self c (by positivity : 0 < ε / 4))), r.rkAt_lt (lt_add_of_pos_right c (half_pos e)),
    self_mem_nhdsWithin] with θ lo hi q
  refine Ultrafilter.frequently_iff_eventually.1 (t.frequently (Eventually.frequently ?_))
  filter_upwards [lo, hi, p, h θ q _ (half_pos e)] with i lo hi p d
  replace p := mul_nonneg (le_of_lt q) p
  rw [Real.dist_eq, abs_lt] at d ⊢
  rw [mul_assoc] at lo
  constructor <;> nlinarith [meanAt_le (v i) f (X i) p, le_meanAt (v i) f (X i) p n]

end RankTwoForms.Arithmetic.ArithmeticSynthesis
