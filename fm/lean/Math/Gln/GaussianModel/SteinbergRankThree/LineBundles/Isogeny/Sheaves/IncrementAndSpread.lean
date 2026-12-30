import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Classes
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.IntegerLineCone
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.ConvexCone
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub MeasureTheory Filter Topology
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι α : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {A B S T : Subsheaf K ν ι} {Z Z' : Cls ν} {u v c : ℝ}

theorem deg_of_sub (M M' Z : Cls ν) : (M - M').deg Z = M.deg Z - M'.deg Z := (against Z).map_sub ..

theorem deg_of_smul (c : ℝ) (M Z : Cls ν) : (c • M).deg Z = c * M.deg Z := (against Z).map_smul ..

theorem deg_of_sum (s : Finset α) (M : α → Cls ν) (Z : Cls ν) : (∑ i ∈ s, M i).deg Z = ∑ i ∈ s, (M i).deg Z := map_sum (against Z) ..

def moveGain (d r v t u : ℝ) : ℝ := (if u ≤ t then d - u * r else 0) - if u ≤ v then d - u * r else 0

theorem integral_moveGain (d r v t : ℝ) : Integrable (moveGain d r v t) ∧ ∫ u, moveGain d r v t u = (t - v) * (d - v * r) - (t - v) ^ 2 * r / 2 := by
  wlog l : v ≤ t
  · obtain ⟨i, e⟩ := this d r t v (le_of_not_ge l)
    rw [show moveGain d r v t = fun u => -moveGain d r t v u from funext fun _ => (neg_sub ..).symm, integral_neg, e]
    exact ⟨i.neg, by ring⟩
  have : moveGain d r v t = (Set.Ioc v t).indicator fun u => d - u * r := by ext u; simp only [moveGain, Set.indicator]; grind
  rw [this, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le l]
  refine ⟨Continuous.integrableOn_Ioc (by fun_prop), ?_⟩
  rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) ..)]; simp; ring

variable (V A B Z) in
def energy (v : ℝ) : ENNReal :=
  2 * ∫⁻ u : ℝ, .ofReal (gain V A B Z u - if u ≤ v then (cls V B - cls V A).deg Z - u * (rk B - rk A) else 0)

theorem gain_le (a : Algebraic V A) (l : A ≤ B) (h : ∀ S ∈ between V A B, (cls V S - cls V A).deg Z - u * (rk S - rk A) ≤ c) : gain V A B Z u ≤ c :=
  csSup_le ⟨_, A, ⟨a, le_rfl, l⟩, rfl⟩ (Set.forall_mem_image.2 h)

theorem deg_div_mul (l : A ≤ B) (Z : Cls ν) : (cls V B - cls V A).deg Z / (rk B - rk A) * (rk B - rk A) = (cls V B - cls V A).deg Z :=
  div_mul_cancel_of_imp fun h => by rw [eq_of_le_of_rk_le l (sub_eq_zero.1 h).le, deg_of_sub, sub_self]

theorem gain_smul (h : 0 ≤ c) (u) : gain V A B (c • Z) (c * u) = c * gain V A B Z u := by
  simp only [gain, sSup_image', Real.mul_iSup_of_nonneg h, Cls.deg_smul, mul_assoc, ← mul_sub]

variable [Complete K]

theorem le_gain (z : Z.Nonneg) (h : S ∈ between V A B) (u) : (cls V S - cls V A).deg Z - u * (rk S - rk A) ≤ gain V A B Z u := by
  obtain ⟨b, l⟩ := Finite.exists_le fun i => (V i).cls.deg Z
  refine le_csSup ⟨|b - u| * Nat.card ι - (cls V A).deg Z + u * rk A, Set.forall_mem_image.2 fun T t => ?_⟩ ⟨S, h, rfl⟩
  rw [deg_of_sub]; linarith [t.1.deg_le z l, mul_le_mul (le_abs_self (b - u)) (rk_le_card T) (rk_nonneg T) (abs_nonneg _)]

theorem gain_nonneg (a : Algebraic V A) (l : A ≤ B) (z : Z.Nonneg) (u) : 0 ≤ gain V A B Z u := by
  simpa only [deg_of_sub, sub_self (G := ℝ), mul_zero] using le_gain z ⟨a, le_rfl, l⟩ u

theorem antitone_gain (a : Algebraic V A) (l : A ≤ B) (z : Z.Nonneg) : Antitone (gain V A B Z) := fun u _ h =>
  gain_le a l fun _ s => by nlinarith [le_gain z s u, rk_mono s.2.1]

theorem gain_le_add (a : Algebraic V A) (l : A ≤ B) (z : Z.Nonneg) (h : u ≤ v) : gain V A B Z u ≤ gain V A B Z v + (v - u) * (rk B - rk A) :=
  gain_le a l fun _ s => by nlinarith [le_gain z s v, rk_mono s.2.2]

theorem gain_add (a : Algebraic V A) (l : A ≤ B) (z : Z.Nonneg) (z' : Z'.Nonneg) (u v) :
    gain V A B (Z + Z') (u + v) ≤ gain V A B Z u + gain V A B Z' v :=
  gain_le a l fun _ s => by rw [Cls.deg_add]; linarith [le_gain z s u, le_gain z' s v]

theorem convexOn_gain (a : Algebraic V A) (l : A ≤ B) (z : Z.Nonneg) : ConvexOn ℝ .univ (gain V A B Z) :=
  ⟨convex_univ, fun u _ v _ x y p q e => by
    have := gain_add a l (z.smul p) (z.smul q) (x * u) (y * v)
    rwa [← add_smul, e, one_smul, gain_smul p, gain_smul q] at this⟩

theorem continuous_gain (a : Algebraic V A) (l : A ≤ B) (z : Z.Nonneg) : Continuous (gain V A B Z) :=
  (LipschitzWith.of_le_add_mul' (rk B - rk A) fun u v => by
    have := antitone_gain a l z (show v - |u - v| ≤ u by linarith [neg_abs_le (u - v)])
    rw [Real.dist_eq]; linarith [gain_le_add a l z (sub_le_self v (abs_nonneg (u - v)))]).continuous

omit [Scalars K] [Complete K] in
theorem rk_inf_sup_sub {X : Type*} [Lattice X] [OrderBot X] [RankLattice X] {A B : X} (l : A ≤ B) (S : X) :
    rk (S ⊓ B ⊔ A) - rk A = rk (S ⊓ B) - rk (S ⊓ A) := by
  have := rk_sup_add_inf (S ⊓ B) A; rw [inf_assoc, inf_eq_right.2 l] at this; linarith

theorem deg_inf_sub_le (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (z : Z.Nonneg) (s : Algebraic V S) :
    (cls V (S ⊓ B) - cls V (S ⊓ A)).deg Z ≤ (cls V (S ⊓ B ⊔ A) - cls V A).deg Z := by
  have := (s.inf b).super a z; rw [inf_assoc, inf_eq_right.2 l] at this; simp only [deg_of_sub]; linarith

theorem inf_le_gain (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (z : Z.Nonneg) (s : Algebraic V S) (u) :
    (cls V (S ⊓ B) - cls V (S ⊓ A)).deg Z - u * (rk (S ⊓ B) - rk (S ⊓ A)) ≤ gain V A B Z u := by
  rw [← rk_inf_sup_sub l]
  linarith [deg_inf_sub_le a b l z s, le_gain z ⟨(s.inf b).sup a, le_sup_right, sup_le inf_le_right l⟩ u]

theorem gain_split (a : Algebraic V A) (b : Algebraic V B) (s : S ∈ between V A B) (z : Z.Nonneg) (u) :
    gain V A B Z u ≤ gain V A S Z u + gain V S B Z u := gain_le a (s.2.1.trans s.2.2) fun T t => by
  have := add_le_add (inf_le_gain a s.1 s.2.1 z t.1 u) (inf_le_gain s.1 b s.2.2 z t.1 u)
  simp only [inf_eq_right.2 t.2.1, inf_eq_left.2 t.2.2, deg_of_sub] at this ⊢; linarith

variable (V A B Z) in
def netGain (v u : ℝ) : ℝ := gain V A B Z u - if u ≤ v then (cls V B - cls V A).deg Z - u * (rk B - rk A) else 0

omit [Complete K] in
theorem energy_def : energy V A B Z v = 2 * ∫⁻ u, .ofReal (netGain V A B Z v u) := rfl

theorem netGain_nonneg (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (z : Z.Nonneg) (v u) : 0 ≤ netGain V A B Z v u := by
  rw [netGain, sub_nonneg]; split; exacts [le_gain z ⟨b, l, le_rfl⟩ u, gain_nonneg a l z u]

theorem measurable_netGain (a : Algebraic V A) (l : A ≤ B) (z : Z.Nonneg) (v) : Measurable fun u => ENNReal.ofReal (netGain V A B Z v u) :=
  ((continuous_gain a l z).measurable.sub (.ite measurableSet_Iic (by fun_prop) measurable_const)).ennreal_ofReal

omit [Complete K] in
theorem max_eq_ite_slope (l : A ≤ B) (u) : max ((cls V B - cls V A).deg Z - u * (rk B - rk A)) 0 =
    if u ≤ (cls V B - cls V A).deg Z / (rk B - rk A) then (cls V B - cls V A).deg Z - u * (rk B - rk A) else 0 := by
  have e := deg_div_mul (V := V) l Z; have r := rk_mono l
  split; exacts [max_eq_left (by nlinarith), max_eq_right (by nlinarith)]

omit [Complete K] in
theorem spread_eq_energy (l : A ≤ B) : spread V A B Z = energy V A B Z ((cls V B - cls V A).deg Z / (rk B - rk A)) := by
  simp only [spread, energy, max_eq_ite_slope l]

theorem energy_eq (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (z : Z.Nonneg) (v) :
    energy V A B Z v = spread V A B Z + .ofReal (((cls V B - cls V A).deg Z - v * (rk B - rk A)) ^ 2 / (rk B - rk A)) := by
  have m := max_eq_ite_slope (V := V) (Z := Z) l; have e := deg_div_mul (V := V) l Z
  rw [spread_eq_energy l, energy_def, energy_def]
  set d := (cls V B - cls V A).deg Z; set r := rk B - rk A; generalize d / r = t at m e
  obtain ⟨i, j⟩ := integral_moveGain d r v t
  have p (u) : 0 ≤ moveGain d r v t u := by rw [moveGain, ← m, sub_nonneg]; split <;> simp
  have : (d - v * r) ^ 2 / r = 2 * ∫ u, moveGain d r v t u := by
    rw [j, ← e]; rcases eq_or_ne r 0 with h | h; · simp [h]
    field_simp; ring
  rw [this, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_add, ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ p),
    ← lintegral_add_left (measurable_netGain a l z t)]
  simp only [← ENNReal.ofReal_add (netGain_nonneg a b l z t _) (p _)]
  congr! 4; exact (sub_add_sub_cancel ..).symm

theorem spread_le_energy (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (z : Z.Nonneg) (v) : spread V A B Z ≤ energy V A B Z v :=
  le_self_add.trans (energy_eq a b l z v).ge

omit [Complete K] in
theorem integral_le_energy {f : ℝ → ℝ} (i : Integrable f) (h : ∀ u, f u ≤ netGain V A B Z v u) : .ofReal (2 * ∫ u, f u) ≤ energy V A B Z v := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, energy_def]; gcongr
  refine (ENNReal.ofReal_le_ofReal (integral_mono i i.pos_part fun _ => le_max_left ..)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal i.pos_part (ae_of_all _ fun _ => le_max_right ..)]
  exact lintegral_mono fun u => by simpa using ENNReal.ofReal_le_ofReal (h u)

omit [Complete K] in
theorem sum_le_energy (s : Finset α) (t d r : α → ℝ) (hd : ∑ k ∈ s, d k = (cls V B - cls V A).deg Z) (hr : ∑ k ∈ s, r k = rk B - rk A)
    (h : ∀ u, ∑ k ∈ s with u ≤ t k, (d k - u * r k) ≤ gain V A B Z u) (v) :
    .ofReal (∑ k ∈ s, (2 * (t k - v) * (d k - v * r k) - (t k - v) ^ 2 * r k)) ≤ energy V A B Z v := by
  have i (k) := integral_moveGain (d k) (r k) v (t k)
  refine le_trans (le_of_eq ?_) (integral_le_energy (integrable_finsetSum s fun k _ => (i k).1) fun u => ?_)
  · rw [integral_finsetSum s fun k _ => (i k).1, Finset.mul_sum]; congr! 2 with k; rw [(i k).2]; ring
  · simp only [moveGain]; rw [Finset.sum_sub_distrib, ← Finset.sum_filter, netGain]
    exact sub_le_sub (h u) (by split <;> simp [← Finset.mul_sum, hd, hr])

theorem gain_sq_le (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (z : Z.Nonneg) (u) :
    .ofReal ((gain V A B Z u - max ((cls V B - cls V A).deg Z - u * (rk B - rk A)) 0) ^ 2 / (rk B - rk A)) ≤ spread V A B Z := by
  rcases (sub_nonneg.2 (rk_mono l)).eq_or_lt' with p | p; · simp [p]
  rw [spread_eq_energy l, max_eq_ite_slope l, ← netGain]
  have e := deg_div_mul (V := V) l Z; generalize (cls V B - cls V A).deg Z / (rk B - rk A) = t at e
  obtain ⟨x, q, f⟩ : ∃ x ≥ 0, netGain V A B Z t u = x * (rk B - rk A) := ⟨_, div_nonneg (netGain_nonneg a b l z t u) p.le, by field_simp⟩
  obtain ⟨i, j⟩ := integral_moveGain ((u + x) * (rk B - rk A)) (rk B - rk A) u (u + x)
  refine le_trans (le_of_eq ?_) (integral_le_energy i fun w => ?_)
  · rw [j, f]; congr 1; field_simp; ring
  have n := netGain_nonneg a b l z t w
  unfold moveGain; split_ifs with h k k <;> try linarith
  have := gain_le_add a l z (le_of_not_ge k)
  unfold netGain at f ⊢; split_ifs at f ⊢ <;> nlinarith
