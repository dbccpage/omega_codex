import Gln.GaussianModel.QuaternionForms.ValuedField.Defs
import Gln.GaussianModel.QuaternionForms.ValuedField.Field

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {E E' K : Type} [VField E] [VField E'] [OpField K] {a b c d e f : E} {s s' r r' ε : ℝ} {t : EReal} {n : ℕ}
  {β ι : Type*} [MulAction 𝔖 β] {z : β}

theorem le_v_sub (h : t ≤ v a) (k : t ≤ v b) : t ≤ v (a - b) := sub_eq_add_neg a b ▸ le_v_add h (by simpa)
theorem lt_v_add (h : t < v a) (k : t < v b) : t < v (a + b) := (lt_min h k).trans_le (VField.isValuation.add a b)
theorem lt_v_sub (h : t < v a) (k : t < v b) : t < v (a - b) := sub_eq_add_neg a b ▸ lt_v_add h (by simpa)
theorem v_sub_comm (a b : E) : v (a - b) = v (b - a) := by rw [← v_neg, neg_sub]

theorem v_add_of_lt (h : v a < v b) : v (a + b) = v a :=
  le_antisymm (not_lt.1 fun k => by simpa using lt_v_sub k h) (le_v_add le_rfl h.le)

theorem le_v_sum {S : Finset ι} {f : ι → E} (h : ∀ i ∈ S, t ≤ v (f i)) : t ≤ v (∑ i ∈ S, f i) :=
  Finset.sum_induction f (t ≤ v ·) (fun _ _ => le_v_add) (by simp) h

theorem le_v_of_le (h : s ≤ v a) (l : r ≤ s) : r ≤ v a := (EReal.coe_le_coe l).trans h
theorem le_v_mul_of_le (h : s ≤ v a) (k : s' ≤ v b) (l : r ≤ s + s') : r ≤ v (a * b) := le_v_of_le (le_v_mul h k) l
theorem v_mul_nonneg (h : 0 ≤ v a) (k : 0 ≤ v b) : 0 ≤ v (a * b) := k.trans (v_le_mul_left h b)

theorem le_v_pow (h : s ≤ v a) (n : ℕ) : (n * s : ℝ) ≤ v (a ^ n) := by
  induction n with
  | zero => simp
  | succ n i => rw [pow_succ]; exact le_v_mul_of_le i h (by simp [add_mul])

theorem IsPow.le_v (p : IsPow a n b) (h : s ≤ v a) : (n * s : ℝ) ≤ v b := by
  induction p with
  | zero => simp
  | succ g _ _ i => exact le_v_mul_of_le (s' := s) i (by simpa) (by simp [add_mul])

theorem IsPow.v_nonneg (p : IsPow a n b) (h : 0 ≤ v a) : 0 ≤ v b := by simpa using p.le_v (s := 0) h
theorem le_v_of_forall_lt (h : ∀ r : ℝ, r < s → r ≤ v a) : s ≤ v a := EReal.ge_of_forall_gt_iff_ge.1 fun r l => h r (mod_cast l)

theorem exists_bounded (a : E) (p : 0 < ε) : ∃ (b : E) (s : ℝ), s ≤ v b ∧ ‖a - b‖ < ε := by
  obtain ⟨b, h, k⟩ := VField.isValuation.dense.exists_dist_lt a p
  obtain ⟨s, -, l⟩ := EReal.exists_between_coe_real h
  exact ⟨b, s, l.le, by rwa [← dist_eq_norm]⟩

namespace Valued.Basic

theorem lt_v_mul (h : s ≤ v a) (k : r < v b) : (s + r : ℝ) < v (a * b) :=
  let ⟨x, l, m⟩ := EReal.exists_between_coe_real k
  lt_of_lt_of_le (EReal.coe_lt_coe (by simpa using l)) (le_v_mul h m.le)

theorem lt_v_mul' (h : s < v a) (k : r ≤ v b) : (s + r : ℝ) < v (a * b) :=
  let ⟨x, l, m⟩ := EReal.exists_between_coe_real h
  lt_of_lt_of_le (EReal.coe_lt_coe (by simpa using l)) (le_v_mul m.le k)

theorem le_v_mid (h : 0 ≤ v a) (l : t ≤ v b) (k : 0 ≤ v c) : t ≤ v (a * b * c) := (l.trans (v_le_mul_left h b)).trans (v_le_mul_right k _)
theorem int_one_sub (h : 0 ≤ v a) : 0 ≤ v (1 - a) := le_v_sub (by simp) h

theorem inverse_eq (i : a * b = 1) : Ring.inverse a = b :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel a (.of_mul_eq_one b i)) i

end Valued.Basic
open Valued.Basic

theorem within_of_mul_eq_one (i : a * b = 1) (h : s ≤ v a) (k : (-s' : ℝ) ≤ v b) : Within s s' a := ⟨.of_mul_eq_one b i, h, inverse_eq i ▸ k⟩

theorem Valued.Basic.exists_inv (h : Within s s' a) : ∃ b, a * b = 1 ∧ b * a = 1 ∧ (-s' : ℝ) ≤ v b :=
  ⟨_, Ring.mul_inverse_cancel a h.unit, Ring.inverse_mul_cancel a h.unit, h.inv⟩

theorem Valued.Basic.exists_int_inv (h : Within 0 0 a) : ∃ b, a * b = 1 ∧ b * a = 1 ∧ 0 ≤ v b := by simpa using exists_inv h

theorem within_one : Within 0 0 (1 : E) := within_of_mul_eq_one (mul_one 1) (by simp) (by simp)

theorem 𝒪.isUnit_iff_within {a : 𝒪 E} : IsUnit a ↔ Within 0 0 (a : E) := by
  refine ⟨fun u => ?_, fun h => ?_⟩
  · obtain ⟨b, i⟩ := u.exists_right_inv
    exact within_of_mul_eq_one (b := (b : E)) (congrArg val i) (by simp) (by simp)
  · obtain ⟨b, i, j, k⟩ := exists_int_inv h
    exact isUnit_iff_exists.2 ⟨mk b k, ext i, ext j⟩

theorem within_const (m : a ∈ consts E) (u : IsUnit a) : Within 0 0 a :=
  𝒪.isUnit_iff_within.1 (((Const.isUnit_coe (c := .mk a m)).1 u).map (𝒪.ofConst E))

instance 𝒪.nontrivial : Nontrivial (𝒪 E) := (𝒪.incl E).toRingHom.domain_nontrivial
instance 𝒪.dedekind : IsDedekindFiniteMonoid (𝒪 E) := ⟨fun {a b} h => 𝒪.ext (mul_eq_one_symm (a := (a : E)) (b := b) (congrArg 𝒪.val h))⟩

theorem Within.v_le (h : Within s s' a) : v a ≤ s' := by
  obtain ⟨b, i, -, k⟩ := exists_inv h
  exact not_lt.1 fun l => by simpa [i] using lt_v_mul' l k

theorem Within.le_bound (h : Within s s' a) : s ≤ s' := mod_cast h.le.trans h.v_le
theorem Within.mono (h : Within s s' a) (l : r ≤ s) (l' : s' ≤ r') : Within r r' a := ⟨h.unit, le_v_of_le h.le l, le_v_of_le h.inv (neg_le_neg l')⟩

theorem Within.mul (h : Within s s' a) (k : Within r r' b) : Within (s + r) (s' + r') (a * b) := by
  obtain ⟨x, i, -, p⟩ := exists_inv h
  obtain ⟨y, j, -, q⟩ := exists_inv k
  exact within_of_mul_eq_one (b := y * x) (by rw [mul_assoc, ← mul_assoc b, j, one_mul, i]) (le_v_mul h.le k.le) (le_v_mul_of_le q p (by simp))

theorem Within.inverse (h : Within s s' a) : Within (-s') (-s) (Ring.inverse a) :=
  within_of_mul_eq_one (Ring.inverse_mul_cancel a h.unit) h.inv (by simpa using h.le)

theorem Within.neg (h : Within s s' a) : Within s s' (-a) := by simpa using (within_const (neg_mem (one_mem (consts E))) isUnit_one.neg).mul h

theorem Within.smul (h : Within s s' a) (g : 𝔖) : Within s s' (g • a) := by
  obtain ⟨x, i, -, p⟩ := exists_inv h
  exact within_of_mul_eq_one (b := g • x) (by rw [← smul_mul', i, smul_one]) (by simpa using h.le) (by rwa [v_smul])

theorem Within.pow (h : Within s s' a) (n : ℕ) : Within (n * s) (n * s') (a ^ n) := by
  induction n with
  | zero => simpa using within_one
  | succ n i => simpa [pow_succ, add_mul] using i.mul h

theorem Within.isPow (h : Within s s' a) (p : IsPow a n b) : Within (n * s) (n * s') b := by
  induction p with
  | zero => simpa using within_one
  | succ g _ _ i => simpa [add_mul] using i.mul (h.smul g)

theorem Valued.Basic.le_add_of_neg {x y : EReal} (h : (-s : ℝ) + x ≤ y) : x ≤ s + y := by
  have := add_le_add (le_refl (s : EReal)) h
  rwa [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add] at this

theorem Within.v_mul_left (h : Within s s a) (b : E) : v (a * b) = s + v b := by
  obtain ⟨x, -, i, p⟩ := exists_inv h
  refine le_antisymm (le_add_of_neg ((add_le_add p le_rfl).trans ?_)) ((add_le_add h.le le_rfl).trans (v_add_v_le a b))
  simpa [← mul_assoc, i] using v_add_v_le x (a * b)

theorem Within.v_mul_right (h : Within s s a) (b : E) : v (b * a) = s + v b := by
  obtain ⟨x, i, -, p⟩ := exists_inv h
  refine le_antisymm (le_add_of_neg ((add_le_add p le_rfl).trans ?_)) ((add_le_add h.le le_rfl).trans (add_comm (v a) _ ▸ v_add_v_le b a))
  simpa [mul_assoc, i, add_comm] using v_add_v_le (b * a) x

@[simp] theorem rks_nonneg (s : ℝ) (a : E) : 0 ≤ rks s a := Real.iInf_nonneg fun _ => norm_nonneg _

theorem rks_le (h : s < v b) (a : E) : rks s a ≤ ‖a - b‖ :=
  ciInf_le (f := fun b : {b : E // s < v b} => ‖a - b‖) ⟨0, forall_mem_range.2 fun _ => norm_nonneg _⟩ ⟨b, h⟩

theorem Valued.Basic.le_rks (h : ∀ b, s < v b → ε ≤ ‖a - b‖) : ε ≤ rks s a :=
  have : Nonempty {b : E // s < v b} := ⟨0, by simp⟩
  le_ciInf fun b => h b b.2

theorem Valued.Basic.le_rks_add (h : ∀ x y, s < v x → r < v y → ε ≤ ‖a - x‖ + ‖b - y‖) : ε ≤ rks s a + rks r b :=
  sub_le_iff_le_add.1 (le_rks fun x p => sub_le_comm.1 (le_rks fun y q => sub_le_iff_le_add'.2 (h x y p q)))

theorem exists_of_rks_lt (h : rks s a < ε) : ∃ b, s < v b ∧ ‖a - b‖ < ε := by contrapose! h; exact le_rks h
theorem rks_le_rank (s : ℝ) (a : E) : rks s a ≤ ‖a‖ := by simpa using rks_le (s := s) (b := 0) (by simp) a
@[simp] theorem rks_le_one (s : ℝ) (a : E) : rks s a ≤ 1 := (rks_le_rank s a).trans (rank_le_one a)
@[gcongr] theorem rks_mono (a : E) (l : s ≤ r) : rks s a ≤ rks r a := le_rks fun _ h => rks_le ((EReal.coe_le_coe l).trans_lt h) a
theorem monotone_rks (a : E) : Monotone (rks · a) := fun _ _ => rks_mono a
@[fun_prop] theorem measurable_rks (a : E) : Measurable (rks · a) := (monotone_rks a).measurable
theorem rks_eq_zero (h : s < v a) : rks s a = 0 := le_antisymm (by simpa using rks_le h a) (rks_nonneg s a)
theorem rks_eq_zero_of_le (h : r ≤ v a) (l : s < r) : rks s a = 0 := rks_eq_zero ((EReal.coe_lt_coe l).trans_le h)
@[simp] theorem rks_zero : rks s (0 : E) = 0 := rks_eq_zero (by simp)

theorem rks_mul_le_of_left (h : r ≤ v a) (s : ℝ) (b : E) : rks s (a * b) ≤ rks (s - r) b := le_rks fun x k =>
  (rks_le (b := a * x) (by simpa only [add_sub_cancel] using lt_v_mul h k) _).trans (mul_sub a b x ▸ rank_mul_le_right ..)

theorem rks_mul_le_of_right (h : r ≤ v b) (s : ℝ) (a : E) : rks s (a * b) ≤ rks (s - r) a := le_rks fun x k =>
  (rks_le (b := x * b) (by simpa only [sub_add_cancel] using lt_v_mul' k h) _).trans (sub_mul a x b ▸ rank_mul_le_left ..)

theorem rks_int_mul_le (h : 0 ≤ v a) (s : ℝ) (b : E) : rks s (a * b) ≤ rks s b := by simpa using rks_mul_le_of_left (r := 0) h s b
theorem rks_mul_int_le (h : 0 ≤ v b) (s : ℝ) (a : E) : rks s (a * b) ≤ rks s a := by simpa using rks_mul_le_of_right (r := 0) h s a

@[simp] theorem rks_neg : rks s (-a) = rks s a := by
  have h (a : E) : rks s (-a) ≤ rks s a := by simpa using rks_int_mul_le (a := -1) (by simp) s a
  exact (h a).antisymm (by simpa using h (-a))

theorem rks_sub_comm (s : ℝ) (a b : E) : rks s (a - b) = rks s (b - a) := by rw [← rks_neg, neg_sub]

@[simp] theorem rks_smul (g : 𝔖) : rks s (g • a) = rks s a := by
  have h (g : 𝔖) (a : E) : rks s (g • a) ≤ rks s a := le_rks fun x k => by simpa [← smul_sub] using rks_le (s := s) (b := g • x) (by simpa) (g • a)
  exact (h g a).antisymm (by simpa using h g⁻¹ (g • a))

theorem rks_add_le (s : ℝ) (a b : E) : rks s (a + b) ≤ rks s a + rks s b :=
  le_rks_add fun x y p q => (rks_le (lt_v_add p q) _).trans (add_sub_add_comm a b x y ▸ norm_add_le ..)

theorem rks_sub_le (s : ℝ) (a b : E) : rks s (a - b) ≤ rks s a + rks s b := by simpa [sub_eq_add_neg] using rks_add_le s a (-b)

theorem rks_sum_le (s : ℝ) (S : Finset ι) (f : ι → E) : rks s (∑ i ∈ S, f i) ≤ ∑ i ∈ S, rks s (f i) :=
  Finset.le_sum_of_subadditive (rks s) rks_zero.le (rks_add_le s) S f

theorem abs_rks_sub_le (s : ℝ) (a b : E) : |rks s a - rks s b| ≤ rks s (a - b) :=
  abs_sub_le_iff.2 ⟨by simpa using rks_add_le s (a - b) b, by simpa [rks_sub_comm s a] using rks_add_le s (b - a) a⟩

@[fun_prop] theorem continuous_rks (s : ℝ) : Continuous (rks s : E → ℝ) := LipschitzWith.continuous (K := 1) <| .mk_one fun a b => by
  simpa [dist_eq_norm] using (abs_rks_sub_le s a b).trans (rks_le_rank ..)

theorem rks_mul_le (s r : ℝ) (a b : E) : rks (s + r) (a * b) ≤ rks s a + rks r b :=
  le_rks_add fun _ _ p q => (rks_le (lt_v_mul p.le q) _).trans (rank_mul_sub_le ..)

theorem rks_add_of_rks_eq_zero (h : rks s b = 0) (a : E) : rks s (a + b) = rks s a := by simpa [h, sub_eq_zero] using abs_rks_sub_le s (a + b) a

theorem tendsto_rks_atBot (a : E) : Tendsto (rks · a) atBot (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x h => .of_forall fun s => h.trans_le (rks_nonneg s a), fun ε p => ?_⟩
  obtain ⟨b, s, h, k⟩ := exists_bounded a p
  exact (eventually_lt_atBot s).mono fun r l => (rks_le ((EReal.coe_lt_coe l).trans_le h) a).trans_lt k

theorem tendsto_rks_right (s : ℝ) (a : E) : Tendsto (rks · a) (𝓝[≥] s) (𝓝 (rks s a)) := by
  refine tendsto_order.2 ⟨fun x h => eventually_nhdsWithin_of_forall fun r l => h.trans_le (rks_mono a l), fun ε p => ?_⟩
  obtain ⟨b, h, k⟩ := exists_of_rks_lt p
  exact nhdsWithin_le_nhds (((continuous_coe_real_ereal.tendsto s).eventually_lt_const h).mono fun r l => (rks_le l a).trans_lt k)

@[refl, simp] theorem Divides.refl (a : E) : a ∣ᵥ a := ⟨1, by simp⟩

@[trans] theorem Divides.trans (h : a ∣ᵥ b) (k : b ∣ᵥ c) : a ∣ᵥ c := by
  obtain ⟨⟨x, p, rfl⟩, y, q, rfl⟩ := And.intro h k
  exact ⟨_, v_mul_nonneg p q, mul_assoc ..⟩

@[simp] theorem Divides.zero (a : E) : a ∣ᵥ 0 := ⟨0, by simp⟩

theorem Divides.add (h : a ∣ᵥ b) (k : a ∣ᵥ c) : a ∣ᵥ b + c := by
  obtain ⟨⟨x, p, rfl⟩, y, q, rfl⟩ := And.intro h k
  exact ⟨_, le_v_add p q, (mul_add ..).symm⟩

theorem Divides.mul_right (h : a ∣ᵥ b) (k : 0 ≤ v c) : a ∣ᵥ b * c := h.trans ⟨c, k, rfl⟩
theorem Divides.sub (h : a ∣ᵥ b) (k : a ∣ᵥ c) : a ∣ᵥ b - c := by simpa [sub_eq_add_neg] using h.add (k.mul_right (c := -1) (by simp))
theorem Divides.mul_left (h : a ∣ᵥ b) (c : E) : c * a ∣ᵥ c * b := Exists.imp (fun _ k => ⟨k.1, by rw [k.2, mul_assoc]⟩) h
theorem Divides.smul (h : a ∣ᵥ b) (g : 𝔖) : g • a ∣ᵥ g • b := let ⟨x, p, e⟩ := h; ⟨g • x, by simpa, by simp [e]⟩
theorem Divides.map (h : a ∣ᵥ b) (φ : E →ᵥ E') : φ a ∣ᵥ φ b := let ⟨x, p, e⟩ := h; ⟨φ x, by simpa, by simp [e]⟩

theorem Divides.exists_apart (h : a ∣ᵥ b) (p : a ⫫ z) (q : b ⫫ z) : ∃ c, 0 ≤ v c ∧ b = a * c ∧ c ⫫ z := by
  obtain ⟨x, l, e⟩ := h
  obtain ⟨g, i, k⟩ := (p.prod q).exists_copy x
  obtain ⟨i, j⟩ : g • a = a ∧ g • b = b := Prod.ext_iff.1 i
  exact ⟨g • x, by simpa, by rw [← j, e, smul_mul', i], k⟩

theorem Divides.tensor (h : a ∣ᵥ b) (k : c ∣ᵥ d) (p : a ⫫ d) (q : b ⫫ d) : a * c ∣ᵥ b * d := by
  obtain ⟨x, l, rfl, w⟩ := h.exists_apart p q
  rw [w.commute.right_comm]; exact (k.mul_left a).mul_right l

theorem Divides.v_le (h : a ∣ᵥ b) : v a ≤ v b := let ⟨_, p, e⟩ := h; e ▸ v_le_mul_right p a
theorem Divides.rks_le (h : a ∣ᵥ b) (s : ℝ) : rks s b ≤ rks s a := let ⟨_, p, e⟩ := h; e ▸ rks_mul_int_le p s a

@[simp, norm_cast] theorem 𝒪.coe_divides {a b : 𝒪 E} : (a : E) ∣ᵥ b ↔ a ∣ b :=
  ⟨fun ⟨x, p, e⟩ => ⟨mk x p, ext e⟩, fun ⟨x, e⟩ => ⟨x, x.v_nonneg, congrArg val e⟩⟩

theorem divides_iff_inverse (u : IsUnit a) : a ∣ᵥ b ↔ 0 ≤ v (Ring.inverse a * b) :=
  ⟨fun ⟨x, p, e⟩ => by rwa [e, Ring.inverse_mul_cancel_left _ _ u], fun h => ⟨_, h, (Ring.mul_inverse_cancel_left _ _ u).symm⟩⟩

theorem Within.divides (h : Within s s' a) (k : s' ≤ v b) : a ∣ᵥ b := (divides_iff_inverse h.unit).2 (le_v_mul_of_le (r := 0) h.inv k (by simp))

end QuaternionForms
