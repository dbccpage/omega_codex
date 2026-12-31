import Gln.GaussianModel.TensorProducts.Hodge.LatticeToCutTime
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Theta
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.LatticePackingSums

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.𝔸 Set Real MeasureTheory
open FormsAsCovers.Tube (points)
open FormsAsCovers.Blur.Hodge (widen spread widen_bell mirror_spread)
open scoped Matrix RealInnerProductSpace

variable {n : ℕ} {c : Chain n} {ρ w W x y t : ℝ} {u : Euc (Fin n)}

variable (n) in
def bell (w : ℝ) : Test (Fin n) ℝ := widen w (FormsAsCovers.Blur.Hodge.bell n)

def early (c : Chain n) (x w : ℝ) : ℝ := c.before 1 x (bell n w) - x

def after (c : Chain n) (x w : ℝ) : ℝ := (w ^ n)⁻¹ * (c.G (bell n w) - c.before 1 x (bell n w))

open Classical in
theorem bell_apply (pos : 0 < w) (v) : bell n w v = if finite v ∈ lattice (Fin n) 1 then exp (-π * (‖real v‖ / w) ^ 2) else 0 := by
  rw [bell, widen_bell pos.ne', norm_smul, norm_of_nonneg (inv_pos.2 pos).le, inv_mul_eq_div]

@[simp] theorem bell_zero : bell n w 0 = 1 := by simp [bell]

theorem G_bell (pos : 0 < w) (x) : c.G (bell n w) = x + early c x w + w ^ n * after c x w := by
  rw [after, mul_inv_cancel_left₀ (by positivity), early]; ring

theorem bell_eq_cell (pos : 0 < w) : bell n w = Test.cell ((bell n w).slice 0) 0 1 := by
  ext v; rw [Test.cell_apply _ _ one_ne_zero, sub_zero]; simp [bell_apply pos]

theorem level_bell (pos : 0 < w) : (bell n w).level = 1 := by rw [bell_eq_cell pos, Test.level_cell_one]

theorem hasSum_mass (z : c.z = 0) (h : t ∈ c.times 1) (pos : 0 < w) : HasSum (fun u : points c t => exp (-π * (‖u.1‖ / w) ^ 2)) (c.mass 1 t (bell n w)) := by
  let e : points c t ≃ c.atoms (.sym 1) t := ⟨fun u => ⟨(u, 0), FormsAsCovers.Tube.mem_atoms.2 u.2⟩, fun v => ⟨v.1.1, FormsAsCovers.Tube.mem_atoms.1 v.2⟩, fun _ => rfl,
    fun _ => Subtype.ext (Prod.ext rfl (FormsAsCovers.Tube.cell_eq _).symm)⟩
  refine (e.hasSum_iff.2 (c.hasSum_mass (.sym 1) z h (FormsAsCovers.Tube.fits (level_bell pos).dvd))).congr_fun fun u => ?_
  simp [e, FormsAsCovers.Tube.point_eq, bell_apply pos]

open Classical in
theorem hasSum_mass_sub (z : c.z = 0) (h : t ∈ c.times 1) (pos : 0 < w) :
    HasSum (fun u : points c t => if u = 0 then 0 else exp (-π * (‖u.1‖ / w) ^ 2)) (c.mass 1 t (bell n w) - 1) := by
  simpa using hasSum_ite_sub_hasSum (hasSum_mass z h pos) 0

theorem one_le_mass (z : c.z = 0) (h : t ∈ c.times 1) (pos : 0 < w) : 1 ≤ c.mass 1 t (bell n w) :=
  sub_nonneg.1 ((hasSum_mass_sub z h pos).nonneg fun _ => by positivity)

variable (n) in
def crowd (ρ w : ℝ) : ℝ := exp ((n + 2) ^ 2) * (2 * (2 * w * ρ⁻¹ + 1) ^ n)

theorem sum_le_crowd {A : Type} [AddCommGroup A] (f : A →+ Euc (Fin n)) (r : 0 < ρ) (long : ∀ a, ‖f a‖ ≤ ρ → a = 0) (pos : 0 < w) (s : Finset A) :
    ∑ a ∈ s, exp (-π * (‖f a‖ / w) ^ 2) ≤ crowd n ρ w := by
  have h := Entry.sum_le_of_apart (s := s) (p := fun u => w⁻¹ • f u) (d := n) 0 (by simp) (div_pos r pos) fun u _ v _ ne => by
    beta_reduce
    rw [← smul_sub, ← map_sub, norm_smul, norm_of_nonneg (inv_pos.2 pos).le, inv_mul_eq_div]
    gcongr
    exact le_of_not_ge fun k => ne (sub_eq_zero.1 (long _ k))
  rw [show 2 / (ρ / w) = 2 * w * ρ⁻¹ by field_simp] at h
  grw [crowd, ← h, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [sub_zero, norm_smul, norm_of_nonneg (inv_pos.2 pos).le, inv_mul_eq_div, le_mul_inv_iff₀ (by positivity)]
  have p : 0 ≤ ‖f u‖ / w := by positivity
  generalize ‖f u‖ / w = b at p
  grw [add_comm 1, add_one_le_exp b, ← exp_nat_mul, ← exp_add]
  gcongr; push_cast; nlinarith [two_le_pi, sq_nonneg (b - (n + 2)), sq_nonneg b]

theorem mass_le (z : c.z = 0) (a : Tidy c ρ x) (r : 0 < ρ) (l : t < x) (pos : 0 < w) : c.mass 1 t (bell n w) ≤ crowd n ρ w :=
  hasSum_le_of_sum_le (hasSum_mass z (a t l).1 pos) (sum_le_crowd (points c t).subtype r (fun u k => Subtype.ext ((a t l).2 u u.2 k)) pos)

theorem mirror_bell (pos : 0 < w) : Test.mirror (bell n w) = w ^ n • bell n w⁻¹ := by
  rw [bell, FormsAsCovers.Blur.Hodge.mirror_widen pos, FormsAsCovers.Blur.Hodge.mirror_bell, bell]

theorem bell_nonneg (pos : 0 < w) (v) : 0 ≤ bell n w v := by rw [bell_apply pos]; positivity

theorem bell_mono (pos : 0 < w) (l : w ≤ W) (v) : bell n w v ≤ bell n W v := by
  simp only [bell_apply pos, bell_apply (pos.trans_le l), neg_mul]; have := pos.trans_le l; split_ifs <;> gcongr

variable (n) in
def horo (w W : ℝ) : Test (Fin n) ℝ := (w ^ n)⁻¹ • bell n w - (W ^ n)⁻¹ • bell n W

theorem mirror_horo (pos : 0 < w) (pos' : 0 < W) : Test.mirror (horo n w W) = bell n w⁻¹ - bell n W⁻¹ := by
  rw [horo, map_sub, map_smul, map_smul, mirror_bell pos, mirror_bell pos', inv_smul_smul₀ (by positivity), inv_smul_smul₀ (by positivity)]

theorem early_eq : early c x w = ∫ t in Iio x, (c.mass 1 t (bell n w) - 1) := by simp [early, Chain.before, integral_Iic_eq_integral_Iio]

namespace Tidy
variable (a : Tidy c ρ x) (z : c.z = 0) (r : 0 < ρ) (pos : 0 < w)
include a z pos

theorem early_nonneg : 0 ≤ early c x w :=
  early_eq (c := c) ▸ setIntegral_nonneg measurableSet_Iio fun t l => sub_nonneg.2 (one_le_mass z (a t l).1 pos)

include r

theorem integrable : IntegrableOn (fun t => c.mass 1 t (bell n w) - 1) (Iio x) := by
  rw [← Iic_union_Ioo_eq_Iio (sub_one_lt x)]
  refine .union (by simpa using c.integrableOn_Iic 1 (a _ (sub_one_lt x)).1 (bell n w)) ?_
  refine Measure.integrableOn_of_bounded (M := crowd n ρ w) (by simp) ((c.measurable_mass 1 _).sub_const 1).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t m
  rw [norm_of_nonneg (sub_nonneg.2 (one_le_mass z (a t m.2).1 pos))]
  linarith [mass_le z a r m.2 pos]

theorem early_sub (l : y ≤ x) : early c x w - early c y w = ∫ t in Ico y x, (c.mass 1 t (bell n w) - 1) := by
  rw [early_eq, early_eq, ← Iio_sdiff_Iio, setIntegral_sdiff measurableSet_Iio (a.integrable z r pos) (Iio_subset_Iio l)]

theorem le_early_sub (l : y ≤ x) {b} (h : ∀ t ∈ Ico y x, b ≤ c.mass 1 t (bell n w) - 1) : b * (x - y) ≤ early c x w - early c y w := by
  rw [a.early_sub z r pos l]
  simpa [l, mul_comm] using setIntegral_ge_of_const_le_real measurableSet_Ico (by simp) h ((a.integrable z r pos).mono_set Ico_subset_Iio_self)

theorem early_mono (l : y ≤ x) : early c y w ≤ early c x w := by
  simpa using a.le_early_sub z r pos l fun t m => sub_nonneg.2 (one_le_mass z (a t m.2).1 pos)

theorem early_sub_le (l : y ≤ x) : x + early c x w - (y + early c y w) ≤ crowd n ρ w * (x - y) := by
  have := setIntegral_mono_on (g := fun _ => crowd n ρ w - 1) ((a.integrable z r pos).mono_set (Ico_subset_Iio_self (a := y))) (by simp) measurableSet_Ico
    fun t m => sub_le_sub_right (mass_le z a r m.2 pos) 1
  rw [← a.early_sub z r pos l, setIntegral_const, volume_real_Ico_of_le l, smul_eq_mul] at this
  linarith

theorem after_sub (l : y ≤ x) : after c y w - after c x w ∈ Icc 0 ((w ^ n)⁻¹ * crowd n ρ w * (x - y)) := by
  rw [show after c y w - after c x w = (w ^ n)⁻¹ * (x + early c x w - (y + early c y w)) by unfold after early; ring, mul_assoc]
  exact ⟨mul_nonneg (by positivity) (by linarith [a.early_mono z r pos l]), by gcongr; exact a.early_sub_le z r pos l⟩

theorem horo_anti (k : w ≤ W) (l : y ≤ x) : after c x w - after c x W ≤ after c y w - after c y W := by
  have p := pos.trans_le k
  have int {w} (p : 0 < w) : IntegrableOn (fun t => c.mass 1 t (bell n w)) (Ico y x) :=
    integrable_add_const_iff.1 ((a.integrable z r p).mono_set Ico_subset_Iio_self)
  have e {w} (p : 0 < w) : after c y w - after c x w = ∫ t in Ico y x, (w ^ n)⁻¹ * c.mass 1 t (bell n w) := by
    have := a.early_sub z r p l
    rw [integral_sub (int p) (integrable_const _), setIntegral_const, volume_real_Ico_of_le l, smul_eq_mul, early, early] at this
    rw [integral_const_mul, after, after]; linear_combination (w ^ n)⁻¹ * this
  have := integral_mono ((int p).const_mul (W ^ n)⁻¹) ((int pos).const_mul (w ^ n)⁻¹) fun t => by
    simpa [horo] using c.mass_nonneg_of_mirror 1 t (φ := horo n w W) fun v => by
      simpa [mirror_horo pos p] using bell_mono (inv_pos.2 p) (inv_anti₀ pos k) v
  linarith [e pos, e p]

theorem horocycle_sub_before_eq_after_sub_after (p : 0 < W) : c.G (horo n w W) - c.before 1 x (horo n w W) = after c x w - after c x W := by
  have := integral_sub ((a.integrable z r pos).const_mul (w ^ n)⁻¹) ((a.integrable z r p).const_mul (W ^ n)⁻¹)
  rw [integral_const_mul, integral_const_mul] at this
  simp only [mul_sub, mul_one, sub_sub_sub_comm _ (w ^ n)⁻¹] at this
  simp only [horo, after, Chain.before, integral_Iic_eq_integral_Iio, map_sub, map_smul, Test.sub_apply, Test.smul_apply, bell_zero, smul_eq_mul, mul_one, this]
  ring

theorem age_le (m : u ∈ points c y) (ne : u ≠ 0) (short : ‖u‖ ≤ w) : x - y ≤ exp π * early c x w := by
  obtain l | l := le_total x y
  · exact (sub_nonpos.2 l).trans (mul_nonneg (exp_pos _).le (a.early_nonneg z pos))
  have := a.le_early_sub z r pos l (b := exp (-π)) fun t k =>
    (le_hasSum (hasSum_mass_sub z (a t k.2).1 pos) ⟨u, FormsAsCovers.Tube.points_mono c k.1 m⟩ fun _ _ => by positivity).trans' <| by
      simpa [ne, pi_pos, abs_of_nonneg (show 0 ≤ ‖u‖ / w by positivity)] using (div_le_one pos).2 short
  rw [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
  linarith [(a.mono le_rfl l).early_nonneg z pos]

theorem early_le (l : w ≤ W) : early c x w ≤ exp (π * ((ρ / W) ^ 2 - (ρ / w) ^ 2)) * early c x W := by
  have p := pos.trans_le l
  rw [early_eq, early_eq, ← integral_const_mul]
  refine setIntegral_mono_on (a.integrable z r pos) ((a.integrable z r p).const_mul _) measurableSet_Iio fun t m => ?_
  refine hasSum_le (fun u => ?_) (hasSum_mass_sub z (a t m).1 pos) ((hasSum_mass_sub z (a t m).1 p).mul_left _)
  split_ifs with ne
  · simp
  have long : ρ ≤ ‖u.1‖ := le_of_not_ge fun k => ne (Subtype.ext ((a t m).2 _ u.2 k))
  have : 0 ≤ π * ((‖u.1‖ ^ 2 - ρ ^ 2) * (w⁻¹ ^ 2 - W⁻¹ ^ 2)) := mul_nonneg pi_pos.le (mul_nonneg (sub_nonneg.2 (by gcongr)) (sub_nonneg.2 (by gcongr)))
  rw [← exp_add, exp_le_exp]
  linear_combination this

end Tidy

theorem mem_integralCovectors {ξ : Fin n → 𝔸} (m : finite ξ ∈ lattice (Fin n) 1) (h : ∀ v ∈ c.group 1 t, psi (ξ ⬝ᵥ v) = 1) : real ξ ∈ integralCovectors c t := by
  rintro _ ⟨v, k, rfl, f⟩
  have := h v k
  rw [psi_of_mem (by simpa [𝔸.dotProduct_eq] using dotProduct_mem m f), 𝔸.fourierChar_eq_one, FormsAsCovers.Graph.Horoball.re_dot] at this
  exact this.imp fun _ e => e.trans (Entry.inner_eq_dot (real ξ) (real v)).symm

theorem before_le_G {φ : Test (Fin n) ℝ} (zero : ∫ v, φ v = 0)
    (h : ∀ ξ, (finite ξ ∈ lattice (Fin n) 1 → real ξ ∈ integralCovectors c x) → 0 ≤ Test.mirror φ ξ) : c.before 1 x φ ≤ c.G φ := by
  have a := c.tailPart_nonneg zero fun ξ k => h ξ fun m => mem_integralCovectors m fun v l => k v (c.group_le_core 1 x l)
  have b : 0 ≤ ∫ t in Ioi x, c.mass 1 t φ := setIntegral_nonneg measurableSet_Ioi fun t (lt : x < t) =>
    c.mass_nonneg_of_group 1 t fun ξ k => h ξ fun m => mem_integralCovectors m fun v l => k v (c.group_mono 1 lt.le l)
  linarith [c.G_eq 1 x zero]

variable {r : ℝ} (tidy : Tidy c r x) (z : c.z = 0) (p : 0 < r)
include tidy z p

theorem Tidy.sum_after_nonneg {k : ℕ} (a w : Fin k → ℝ) (pos : ∀ i, 0 < w i) (zero : ∑ i, a i = 0)
    (h : ∀ l ∈ integralCovectors c x, l ≠ 0 → 0 ≤ ∑ i, a i * exp (-π * (‖l‖ * w i) ^ 2)) : 0 ≤ ∑ i, a i * after c x (w i) := by
  have e : Test.mirror (∑ i, a i • (w i ^ n)⁻¹ • bell n (w i)) = ∑ i, a i • bell n (w i)⁻¹ := (map_sum ..).trans <| Finset.sum_congr rfl fun i _ => by
    rw [map_smul, bell, ← spread, mirror_spread (pos i), FormsAsCovers.Blur.Hodge.mirror_bell, bell]
  have := before_le_G (c := c) (x := x) (φ := ∑ i, a i • (w i ^ n)⁻¹ • bell n (w i)) (by rw [← Test.mirror_apply_zero, e]; simpa) fun ξ k => by
    rw [e]
    by_cases m : finite ξ ∈ lattice (Fin n) 1
    swap; simp [bell_apply (inv_pos.2 (pos _)), m]
    by_cases o : real ξ = 0
    · simp [bell_apply (inv_pos.2 (pos _)), m, o, zero]
    simpa [bell_apply (inv_pos.2 (pos _)), m] using h _ (k m) o
  have lin : c.before 1 x (∑ i, a i • (w i ^ n)⁻¹ • bell n (w i)) = ∑ i, a i * ((w i ^ n)⁻¹ * c.before 1 x (bell n (w i))) := by
    simp only [Chain.before, integral_Iic_eq_integral_Iio, mul_add, Finset.sum_add_distrib, ← integral_const_mul, bell_zero]
    rw [← integral_finsetSum _ fun i _ => ((tidy.integrable z p (pos i)).const_mul _).const_mul _]
    simp [Finset.sum_mul, mul_sub, mul_assoc]
  simpa [after, mul_sub, lin] using this

theorem Tidy.after_anti (pos : 0 < w) (l : w ≤ W) : after c x W ≤ after c x w := by
  simpa using tidy.sum_after_nonneg z p ![1, -1] ![w, W] (by simp [pos, pos.trans_le l]) (by simp) fun v _ _ => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul, le_add_neg_iff_add_le, zero_add]
    gcongr

theorem Tidy.after_sub_le (a : Thick c ρ x) (r : 0 ≤ ρ) (pos : 0 < w) (l : w ≤ W) :
    after c x w - after c x W ≤ exp (-(ρ * w) ^ 2) * (after c x (w / 2) - after c x W) := by
  have := tidy.sum_after_nonneg z p ![exp (-(ρ * w) ^ 2), -1, 1 - exp (-(ρ * w) ^ 2)] ![w / 2, w, W]
    (by simp [Fin.forall_fin_succ, pos, pos.trans_le l]) (by simp [Fin.sum_univ_three]; ring) fun v m ne => by
      have long : (ρ * w) ^ 2 ≤ (‖v‖ * w) ^ 2 := by gcongr; exact le_of_not_ge fun k => ne (a v m k)
      have h : exp (-π * (‖v‖ * w) ^ 2) ≤ exp (-(ρ * w) ^ 2) * exp (-π * (‖v‖ * (w / 2)) ^ 2) := by
        rw [← exp_add, exp_le_exp]; nlinarith [two_le_pi, sq_nonneg (‖v‖ * w)]
      have k := mul_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg (ρ * w))))) (exp_pos (-π * (‖v‖ * W) ^ 2)).le
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      linarith
  simp only [Fin.sum_univ_three, Matrix.cons_val] at this
  linarith

end GaussianTensorProducts.Hodge
