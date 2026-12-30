import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.AlongPath
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Basic
import Gln.GaussianModel.RankTwo.Lattices.Hecke

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Heights.Complete Arithmetic Filter Topology MeasureTheory Real

theorem Join.exists_depths {t : ℕ → ℝ} (big : Tendsto t atTop atTop) {H : ℕ → ℝ → ℝ} (h : ∀ j, ∀ ε > 0, ∀ᶠ σ in atTop, H j σ ≤ exp ((1 + ε) * σ)) :
    ∃ d, Arithmetic.Depths t d ∧ ∀ j, ∀ ε > 0, ∀ᶠ n in atTop, ∀ σ ∈ Set.Icc (t n) (t n + 3), H j σ ≤ ε * (√(d n) * exp σ) := by
  obtain ⟨k, top, slow⟩ := exists_slow (l := atTop) (p := fun k n => (k + 1 : ℝ) ^ 2 ≤ t n ∧ ∀ j ∈ Finset.Iic k, ∀ σ ≥ t n, H j σ ≤ exp ((1 + 1 / (k + 1)) * σ))
    fun k => big.eventually ((eventually_ge_atTop _).and ((eventually_all_finset _).2 fun j _ => eventually_forall_ge_atTop.2 (h j _ Nat.one_div_pos_of_nat)))
  have top' := tendsto_atTop_add_const_right _ (1 : ℝ) (tendsto_natCast_atTop_atTop.comp top)
  have ratio : Tendsto (fun n => t n / (k n + 1)) atTop atTop :=
    tendsto_atTop_mono' _ (slow.mono fun n h => (le_div_iff₀ (by positivity)).2 ((sq _).ge.trans (h _ le_rfl).1)) top'
  refine ⟨fun n => exp (4 * (t n / (k n + 1))), ⟨tendsto_exp_atTop.comp (ratio.const_mul_atTop four_pos), fun ε p => ?_⟩, fun j ε p => ?_⟩
  · filter_upwards [big.eventually_ge_atTop 0, (top'.const_div_atTop 4).eventually_le_const p] with n a b
    rw [mul_div_left_comm, mul_comm]; gcongr; exact b
  filter_upwards [slow, top.eventually_ge_atTop j, ratio.eventually_ge_atTop (3 - log ε)] with n a b c σ m
  grw [(a _ le_rfl).2 j (by simpa) σ m.1, ← exp_half, ← exp_log p, ← exp_add, ← exp_add, exp_le_exp]
  have : 1 / (k n + 1) * σ ≤ t n / (k n + 1) + 3 := by
    grw [one_div_mul_eq_div, m.2, add_div]; gcongr; exact div_le_self zero_le_three (by simp)
  linarith

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {W : AllFields τ L} {Y : Coordinate W}
  {R : S.Realises Y} {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

omit [Tensor Ω] [Complete Ω] in
theorem Join.exists_bad {t : ℕ → ℝ} (big : Tendsto t atTop atTop) {q : Far W → Prop} (h : ∀ᶠ F in typicalFar W, q F) : ∃ bad : ℕ → Set (Integers.PrimePlace L),
    (∀ δ > 0, ∃ k, ∀ᶠ m in atTop, legs Θ 1 (t m) {y | y.1.1 ∈ Set.Icc (t m) (t m + 3) → y.2 ∈ bad k} ≤ δ) ∧
      ∀ k (F : Far W), (∀ᶠ i in F.𝒰, (F.p i, F.v i) ∉ bad k) → q F := by
  choose bad small out using fun k : ℕ => Legs.exists_bad h same (δ := (k : ENNReal)⁻¹) (by simp)
  refine ⟨bad, fun δ p => (ENNReal.exists_inv_nat_lt (ENNReal.half_pos p.ne').ne').imp fun k l => (big.eventually (small k)).mono fun m s => ?_, out⟩
  have b : ∀ᵐ y ∂legs Θ 1 (t m), y.2.1 ∈ Integers.primesIn 1 (t m) := by
    refine measure_mono_null ?_ (nonpos_iff_eq_zero.1 ((ArithmeticSynthesis.legs_le_window {x | x.1 ∉ Integers.primesIn 1 (t m)}).trans ?_))
    · exact fun _ h _ => h
    simp +contextual [RankTwoForms.window_apply, -RankTwoForms.mem_primesIn]
  refine (measure_mono_ae ?_).trans ((ArithmeticSynthesis.legs_le_window (bad k)).trans (by grw [s, l]; simp [ENNReal.mul_div_le]))
  filter_upwards [b] with y b h a
  obtain ⟨⟨_, _⟩, (_ : 0 ≤ y.1.1 - log y.2.1), (_ : y.1.1 - log y.2.1 ≤ 2)⟩ := And.intro (RankTwoForms.mem_primesIn.1 b) a.1
  exact h ⟨by linarith, by linarith⟩

theorem Huge.hasFarSide [ValuedLimits] {ℋ : Huge L S} {φ : Lattices.Form} (modules : ℋ.HasModules R Θ) (types : ℋ.HasTypes R φ) (𝒞 : Classes S) :
    HasFarSide R Θ Q 𝒞 φ := fun t big => by
  obtain ⟨⟨c₀, g, pos, slow, types⟩, C, lip⟩ := And.intro types φ.lipschitz
  have type (a : ℝ) : IsType (a * φ.f ·) := ⟨lip.continuous.measurable.const_mul _, .mul (.const _) ⟨C, lip.abs_le⟩, by simp [integral_const_mul, φ.mean]⟩
  obtain ⟨c, lim, h⟩ := exists_seq_forall_of_frequently (types.and (Eventually.and (Ioo_mem_nhdsGT one_half_pos)
    (nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := (· * C)) (g := fun _ => 1 / 2) (by fun_prop) (by fun_prop) (by simp))))).frequently
  choose types m small using h
  choose 𝒦 H 𝒴 ok low mem cheap using fun j => modules _ (type (-c j))
    (fun Λ => by grw [abs_mul, abs_neg, lip.abs_le, abs_of_pos (m j).1]; exact le_of_lt (small j))
    (c j ^ 3) ⟨pow_pos (m j).1 3, (pow_le_pow_left₀ (m j).1.le (m j).2.le 3).trans (by norm_num)⟩ g slow
  choose y hy E typical using fun j => types j (𝒦 j) (fun k => {y ∈ 𝒴 j k | y.1.Valid}) (ok j) fun k =>
    inter_mem (mem j k) (mem_inf_of_left (preimage_mem_comap eventually_valid))
  obtain ⟨d, depths, deep⟩ := Join.exists_depths big low
  obtain ⟨bad, small, good⟩ := Join.exists_bad same big ((eventually_countable_forall.2 typical).and (typical_hasUnit Q same))
  refine ⟨d, depths, _, small, fun F => ?_⟩
  by_cases window : ∀ᶠ i in F.𝒰, (F.σ i).1 ∈ Set.Icc (t (F.m i)) (t (F.m i) + 3)
  swap
  · refine ⟨0, by simp, fun P _ u _ _ _ _ _ tu e avoid => ?_⟩
    obtain ⟨i, a, b⟩ := (avoid.and (tu.eventually (Ultrafilter.eventually_not.2 window))).exists
    exact (a fun m => (b (by rwa [e] at m)).elim).elim
  let F' (j) : FarLegs R Θ (H j) := { F with
    tendsto := tendsto_atTop_mono' _ (window.mono fun _ => And.left) (big.comp F.tendsto)
    low Z _ m l := F.low Z m fun ε p => by filter_upwards [l, window, F.tendsto.eventually (deep j ε p)] with i l m h using l.trans (h _ m) }
  choose M Λ using fun j => cheap j (y j) (fun k => (hy j k).1) (F' j)
  have zero := lim.mono_right nhdsWithin_le_nhds
  have square (j) : ∫ Λ, (-c j * φ.f Λ) ^ 2 = c j ^ 2 := by simp [mul_pow, integral_const_mul, φ.mean_sq]
  obtain ⟨D, norm, out⟩ := 𝒞.exists_far (F := F.toCoeff) ⟨c, _, lim, fun ε p => (zero.eventually_le_const (half_pos p)).mono fun j l => by
    rw [square]; nlinarith [sq_nonneg (c j)], M⟩
  refine ⟨D, norm, fun P B u A e k l η tu eq avoid he tl near => ?_⟩
  obtain ⟨typical, _, unit⟩ := good k P.toFar (avoid.mono fun _ n m => n fun _ => m)
  rw [out _ e B.shallow A.spec _ _ η (type (l / (2 * cosh (P.ξ.1 / 2)))) (fun ε p => ?_) near]
  · simp only [mul_assoc, ← sq, integral_const_mul, φ.mean_sq]; field_simp
  filter_upwards [zero.eventually_le_const (pos P.ξ.1 l), (zero.rpow_const (p := 1 / 5) (by norm_num)).eventually_le_const (u := ε) (by simpa)] with j a b
  have c0 := (m j).1
  refine ⟨c j ^ (3 / 5 : ℝ), by positivity, by grw [← b, sq, ← rpow_add c0, ← rpow_add_one c0.ne']; norm_num, ?_⟩
  obtain ⟨Λ⟩ := Λ j
  obtain ⟨g, ⟨T, cT, o⟩, range, h⟩ := typical j P B (Λ.along tu eq (A := A) he) l rfl tl a <| le_trans
    (mul_le_mul_of_nonneg_left (by rw [square]; nlinarith [sq_nonneg (c j), (m j).2]) (M j).Y.pos.le) Λ.unit_le
  exact Λ.nonempty_at tu eq he (fun k => (hy j k).2) (depths.tendsto.comp (F.tendsto.comp tu)) unit cT o range h

end RankTwoForms.Congruence
