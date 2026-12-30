import Gln.GaussianModel.QuaternionForms.Specialisation.Place.Fractions

noncomputable section
namespace QuaternionForms.Special
open GaussianFoundations.Laurent Set Function Filter Topology Place

variable {L E E' : Type} [CField L] [OpField E] [OpField E'] {a b p q r s γ ρ : L} {R : CSubring L} {β ι : Type*} [MulAction 𝔖 β] {w : β}
  (z : Special L E)

def Place.res : z.finite.Ty →ᵣ E := z.restrict le_rfl

theorem Place.apply_coe (a : z.finite.Ty) : z a = res z a := rfl

@[simp] protected theorem map_zero : z 0 = 0 := map_zero (res z)

@[simp] protected theorem map_neg (a : L) : z (-a) = -z a := by
  by_cases h : a ∈ z.finite
  · exact map_neg (res z) (.mk a h)
  · rw [z.junk h, z.junk (by simpa), neg_zero]

protected theorem map_sub (h : a ∈ z.finite) (k : b ∈ z.finite) : z (a - b) = z a - z b := map_sub (res z) (.mk a h) (.mk b k)
protected theorem map_pow (h : a ∈ z.finite) (n : ℕ) : z (a ^ n) = z a ^ n := map_pow (res z) (.mk a h) n

protected theorem map_sum {S : Finset ι} {f : ι → L} (h : ∀ i ∈ S, f i ∈ z.finite) : z (∑ i ∈ S, f i) = ∑ i ∈ S, z (f i) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S _ e => rw [Finset.forall_mem_cons] at h; rw [Finset.sum_cons, Finset.sum_cons, z.map_add h.1 (sum_mem h.2), e h.2]

scoped macro "take_values" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := member) only [Special.map_mul, Special.map_add, Special.map_sub, Special.map_neg, Special.map_one] $[$loc]?)

theorem apart (h : a ⫫ w) : z a ⫫ w := h.of fun g e => by rw [← z.map_smul, e]
theorem mem_of_ne_zero (h : z a ≠ 0) : a ∈ z.finite := by_contra fun n => h (z.junk n)

theorem Place.mem_iff : a ∈ z.finite ↔ z (a + 1) = z a + 1 :=
  ⟨fun _ => by take_values, fun e => by_contra fun n => by simp [z.junk n, z.junk (mt (add_mem_cancel_right (one_mem _)).1 n)] at e⟩

@[ext] theorem ext {z z' : Special L E} (h : ∀ a, z a = z' a) : z = z' := by
  have : z.finite = z'.finite := by ext; simp only [mem_iff, h]
  cases z; cases z'; congr; exact funext h

theorem Place.map_eq_one (h : a ∈ z.finite) (k : b ∈ z.finite) (e : a * b = 1) : z a * z b = 1 := by rw [← z.map_mul h k, e, z.map_one]

theorem isUnit_iff : IsUnit (z a) ↔ a ∈ z.finite ∧ IsUnit a ∧ Ring.inverse a ∈ z.finite :=
  ⟨fun u => let ⟨_, m, e⟩ := z.exists_inverse u; ⟨z.mem_of_ne_zero u.ne_zero, .of_mul_eq_one _ e, inverse_eq e ▸ m⟩,
    fun ⟨h, u, k⟩ => .of_mul_eq_one _ (map_eq_one z h k (Ring.mul_inverse_cancel a u))⟩

theorem map_inverse (h : IsUnit (z a)) : z (Ring.inverse a) = Ring.inverse (z a) :=
  let ⟨h, u, k⟩ := z.isUnit_iff.1 h; (inverse_eq (map_eq_one z h k (Ring.mul_inverse_cancel a u))).symm

theorem rank_le (a : L) : ‖z a‖ ≤ ‖a‖ := by
  by_cases h : a ∈ z.finite
  exacts [rank_map_le z.resolves (res z) (.mk a h), by simp [z.junk h]]

theorem rank_idem (h : p ∈ z.finite) (i : p * p = p) : ‖z p‖ = ‖p‖ := rank_map_idem z.resolves (res z) (p := .mk p h) (CSubring.Ty.ext i)

@[irreducible] def const (z : Special L E) : Const L →ₒ E := ((res z).comp z.finite.ofConst).toOpHom

@[simp] theorem const_apply (c : Const L) : z.const c = z c := by unfold const; rfl
theorem rank_const (h : a ∈ consts L) : ‖z a‖ = ‖a‖ := z.const_apply (.mk a h) ▸ z.const.rank_map (.mk a h)

theorem continuousOn : ContinuousOn z z.finite :=
  (LipschitzOnWith.mk_one fun a h b k => by simpa only [dist_eq_norm, z.map_sub h k] using z.rank_le (a - b)).continuousOn

theorem Place.rank_quasi (h : a ∈ z.finite) (k : b ∈ z.finite) (q : b * a * b = b) : ‖z a * z b‖ = ‖b‖ := by
  rw [← z.map_mul h k, z.rank_idem (mul_mem h k) (by rw [← mul_assoc, assoc' q]), rank_quasi_mul q]

theorem exists_quasi (h : a ∈ z.finite) : ∃ b ∈ z.finite, b * a * b = b ∧ z (a * b * a) = z a ∧ ‖b‖ = ‖z a‖ := by
  suffices ∃ b ∈ z.finite, b * a * b = b ∧ ‖z a‖ ≤ ‖b‖ by
    obtain ⟨b, k, q, l⟩ := this
    have r := rank_quasi z h k q
    have e := congrArg z q
    refine ⟨b, k, q, ?_, l.antisymm' (r ▸ rank_mul_le_left ..)⟩
    take_values at e ⊢
    have := norm_le_zero_iff.1 ((rank_one_sub_mul (e := z a * z b) (by rw [← mul_assoc, assoc' e]) rfl).trans_le (by linarith))
    linear_combination (norm := noncomm_ring) -this
  obtain ⟨e, γ, δ, i, -, r, k⟩ := exists_block z.finite.serves (res z) (.mk a h)
  change ‖z (e * γ * a * δ * e)‖ = ‖z a‖ at k
  change ‖(e : L)‖ = ‖z a‖ at r
  replace i : (e : L) * e = e := mod_cast i
  have j := congrArg z i
  obtain ⟨u, m, c⟩ := z.exists_inverse (a := e * γ * a * δ * e + (1 - e)) <| isUnit_iff_rank.2 <| by
    take_values at j k ⊢
    rw [rank_add_of_blocks (e := z e) (f := z e), k, rank_one_sub j, z.rank_const e.mem, r] <;> simp [← mul_assoc, mul_sub, sub_mul, j, assoc j]
  replace c : e * γ * a * (δ * e * u) = e := by simpa [← mul_assoc, mul_add, mul_sub, i] using congrArg ((e : L) * ·) c
  have d : e * γ * a * (δ * e * u * e * γ) = e * γ := by rw [← mul_assoc, ← mul_assoc, c, i]
  refine ⟨δ * e * u * e * γ, by member, by simpa only [mul_assoc] using congrArg (δ * e * u * ·) d, ?_⟩
  calc ‖z a‖ = ‖e * γ * (a * (δ * e * u))‖ := by rw [← mul_assoc, c, r]
    _ ≤ _ := by nth_rw 1 [← d]; exact rank_mul_le_mid ..

namespace Vanishes

variable {z}

@[simp] theorem zero : z.Vanishes 0 := ⟨zero_mem _, z.map_zero⟩
theorem add (h : z.Vanishes a) (k : z.Vanishes b) : z.Vanishes (a + b) := ⟨add_mem h.1 k.1, by simp [z.map_add h.1 k.1, h.2, k.2]⟩
theorem neg (h : z.Vanishes a) : z.Vanishes (-a) := ⟨neg_mem h.1, by simp [h.2]⟩
theorem sub (h : z.Vanishes a) (k : z.Vanishes b) : z.Vanishes (a - b) := sub_eq_add_neg a b ▸ h.add k.neg
theorem mul_left (h : z.Vanishes a) (k : b ∈ z.finite) : z.Vanishes (b * a) := ⟨mul_mem k h.1, by simp [z.map_mul k h.1, h.2]⟩
theorem mul_right (h : z.Vanishes a) (k : b ∈ z.finite) : z.Vanishes (a * b) := ⟨mul_mem h.1 k, by simp [z.map_mul h.1 k, h.2]⟩
theorem smul (h : z.Vanishes a) (g : 𝔖) : z.Vanishes (g • a) := ⟨z.finite.smul_mem g h.1, by simp [h.2]⟩

theorem exists_inverse (h : z.Vanishes a) : ∃ b ∈ z.finite, (1 - a) * b = 1 ∧ b * (1 - a) = 1 :=
  let ⟨b, m, e⟩ := z.exists_inverse (a := 1 - a) (by simp [z.map_sub (one_mem _) h.1, h.2]); ⟨b, m, e, mul_eq_one_symm e⟩

theorem eq_zero_of_idem (h : z.Vanishes p) (i : p * p = p) : p = 0 := by simpa [h.2] using (z.rank_idem h.1 i).symm

end Vanishes

@[simp] theorem pol_nonneg (a : L) : 0 ≤ z.pol a := Metric.infDist_nonneg
theorem pol_le (h : b ∈ z.finite) (a : L) : z.pol a ≤ ‖a - b‖ := dist_eq_norm a b ▸ Metric.infDist_le_dist_of_mem h
theorem pol_le_rank (a : L) : z.pol a ≤ ‖a‖ := by simpa using z.pol_le (zero_mem _) a

theorem Place.le_pol {t : ℝ} (h : ∀ b ∈ z.finite, t ≤ ‖a - b‖) : t ≤ z.pol a :=
  (Metric.le_infDist ⟨0, zero_mem _⟩).2 fun b m => dist_eq_norm a b ▸ h b m

theorem Place.le_pol_add {t : ℝ} (h : ∀ p ∈ z.finite, ∀ q ∈ z.finite, t ≤ ‖a - p‖ + ‖b - q‖) : t ≤ z.pol a + z.pol b :=
  sub_le_iff_le_add.1 (le_pol z fun p m => sub_le_comm.1 (le_pol z fun q n => sub_le_iff_le_add'.2 (h p m q n)))

@[simp] theorem pol_neg : z.pol (-a) = z.pol a := by
  have le (a) : z.pol (-a) ≤ z.pol a := le_pol z fun b m => (z.pol_le (neg_mem m) _).trans_eq (by rw [neg_sub_neg, norm_sub_rev])
  exact (le a).antisymm (by simpa using le (-a))

@[simp] theorem pol_smul (g : 𝔖) : z.pol (g • a) = z.pol a := by
  have le (g : 𝔖) (a) : z.pol (g • a) ≤ z.pol a := le_pol z fun b m => (z.pol_le (z.finite.smul_mem g m) _).trans_eq (by simp [← smul_sub])
  exact (le g a).antisymm (by simpa using le g⁻¹ (g • a))

theorem pol_add_le (a b : L) : z.pol (a + b) ≤ z.pol a + z.pol b :=
  le_pol_add z fun p m q n => (z.pol_le (add_mem m n) _).trans (add_sub_add_comm a b p q ▸ norm_add_le ..)

theorem pol_mul_le (a b : L) : z.pol (a * b) ≤ z.pol a + z.pol b := le_pol_add z fun _ m _ n => (z.pol_le (mul_mem m n) _).trans (rank_mul_sub_le ..)

theorem abs_pol_sub_le (a b : L) : |z.pol a - z.pol b| ≤ ‖a - b‖ := by
  simpa [dist_eq_norm, pol] using (Metric.lipschitz_infDist_pt (z.finite : Set L)).dist_le_mul a b

@[fun_prop] theorem continuous_pol : Continuous z.pol := Metric.continuous_infDist_pt _

theorem Place.exists_idem (h : q ∈ z.finite) (k : a * q ∈ z.finite) : ∃ p ∈ z.finite, p * p = p ∧ a * p ∈ z.finite ∧ ‖1 - p‖ = 1 - ‖z q‖ := by
  obtain ⟨b, m, e, -, r⟩ := z.exists_quasi h
  have i : q * b * (q * b) = q * b := by rw [← mul_assoc, assoc' e]
  exact ⟨_, mul_mem h m, i, mul_assoc a q b ▸ mul_mem k m, by rw [rank_one_sub i, rank_quasi_mul e, r]⟩

theorem Place.pol_le_right (h : q ∈ z.finite) (k : a * q ∈ z.finite) : z.pol a ≤ 1 - ‖z q‖ := by
  obtain ⟨p, -, -, m, e⟩ := exists_idem z h k
  grw [z.pol_le m, ← mul_one_sub, rank_mul_le_right, e]

theorem pol_of_right (hq : q ∈ z.finite) (hp : p ∈ z.finite) (hr : r ∈ z.finite) (hs : s ∈ z.finite) (e : a * q = p) (c : r * q + s * p = 1) :
    z.pol a = 1 - ‖z q‖ := by
  refine (pol_le_right z hq (e ▸ hp)).antisymm (le_pol z fun b m => sub_le_iff_le_add'.2 ?_)
  calc 1 = ‖z ((r + s * b) * q + s * (p - b * q))‖ := by rw [show _ + _ = (1 : L) by rw [← c]; noncomm_ring]; simp
    _ = ‖z (r + s * b) * z q + z (s * (p - b * q))‖ := by take_values
    _ ≤ _ := by grw [norm_add_le, rank_mul_le_right, z.rank_le (s * _), rank_mul_le_right, ← e, ← sub_mul, rank_mul_le_left]

theorem pol_of_left (hq : q ∈ z.finite) (hp : p ∈ z.finite) (hr : r ∈ z.finite) (hs : s ∈ z.finite) (e : q * a = p) (c : q * r + p * s = 1) :
    z.pol a = 1 - ‖z q‖ := by
  refine le_antisymm ?_ (le_pol z fun b m => sub_le_iff_le_add'.2 ?_)
  · obtain ⟨b, m, i, -, k⟩ := z.exists_quasi hq
    grw [z.pol_le (mul_mem m hp), ← e, ← mul_assoc, ← one_sub_mul, rank_mul_le_left, rank_one_sub (by rw [← mul_assoc, i]), rank_mul_quasi i, k]
  calc 1 = ‖z (q * (r + b * s) + (p - q * b) * s)‖ := by rw [show _ + _ = (1 : L) by rw [← c]; noncomm_ring]; simp
    _ = ‖z q * z (r + b * s) + z ((p - q * b) * s)‖ := by take_values
    _ ≤ _ := by grw [norm_add_le, rank_mul_le_left, z.rank_le (_ * s), rank_mul_le_left, ← e, ← mul_sub, rank_mul_le_right]

theorem Place.exists_graph (a : L) : ∃ γ ∈ z.finite, ∃ ρ ∈ z.finite, a * ρ = 1 + γ * ρ ∧ z.pol a = 1 - ‖z ρ‖ :=
  let ⟨γ, ρ, e, _⟩ := exists_resolvent z.resolves a
  ⟨γ, γ.mem, ρ, ρ.mem, e, z.pol_of_right ρ.mem (by member) (-γ).mem (one_mem _) e (by simp)⟩

theorem Place.pol_resolvent (h : γ ∈ z.finite) (k : ρ ∈ z.finite) (e : (a - γ) * ρ = 1) : z.pol a = 1 - ‖z ρ‖ :=
  z.pol_of_right (p := 1 + γ * ρ) k (by member) (neg_mem h) (one_mem _) (by simp [← e, sub_mul]) (by simp)

theorem Place.mem_iff_resolvent (h : γ ∈ z.finite) (k : ρ ∈ z.finite) (e : (a - γ) * ρ = 1) : a ∈ z.finite ↔ IsUnit (z ρ) :=
  ⟨fun m => .of_mul_eq_one _ (map_eq_one z k (sub_mem m h) (mul_eq_one_symm e)),
    fun u => by simpa [inverse_eq (mul_eq_one_symm e)] using add_mem (z.isUnit_iff.1 u).2.2 h⟩

@[simp] theorem pol_eq_zero : z.pol a = 0 ↔ a ∈ z.finite := by
  obtain ⟨γ, h, ρ, k, e⟩ := z.resolves a
  rw [pol_resolvent z (z.finite.const_mem h) k e, mem_iff_resolvent z (z.finite.const_mem h) k e, isUnit_iff_rank, sub_eq_zero, eq_comm]

theorem isClosed_finite : IsClosed (z.finite : Set L) := by simpa using isClosed_eq z.continuous_pol (continuous_const (y := 0))

theorem isClosed_vanishes : IsClosed {a | z.Vanishes a} := by
  convert z.continuousOn.preimage_isClosed_of_isClosed z.isClosed_finite (isClosed_singleton (x := 0))
  exact Set.ext fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem exists_idem_pol (a : L) : ∃ p ∈ z.finite, p * p = p ∧ a * p ∈ z.finite ∧ ‖1 - p‖ = z.pol a := by
  obtain ⟨γ, _, ρ, m, e, r⟩ := exists_graph z a
  exact r ▸ exists_idem z m (by rw [e]; member)

theorem pol_inverse (h : a ∈ z.finite) (u : IsUnit a) : z.pol (Ring.inverse a) = 1 - ‖z a‖ :=
  pol_resolvent z (zero_mem _) h (by simp [Ring.inverse_mul_cancel a u])

theorem pol_add_pol_le (i : a * b = 1) : z.pol a + z.pol b ≤ 1 := by
  obtain ⟨γ, _, ρ, m, e, r⟩ := exists_graph z a
  have l := pol_le_right z (a := b) (q := 1 + γ * ρ) (by member) (by rwa [← e, ← mul_assoc, mul_eq_one_symm i, one_mul])
  take_values at l
  have := norm_sub_le (1 + z γ * z ρ) (z γ * z ρ)
  simp only [add_sub_cancel_right, norm_one] at this
  linarith [rank_mul_le_right (z γ) (z ρ)]

theorem Place.le_pol_of_vanishes (h : z.Vanishes q) (k : a * q ∈ z.finite) : ‖z (a * q)‖ ≤ z.pol a := le_pol z fun b m => by
  simpa [sub_mul, z.map_sub k (h.mul_left m).1, (h.mul_left m).2] using (z.rank_le _).trans (rank_mul_le_left (a - b) q)

theorem Place.exists_vanishes (h : a ⫫ w) : ∃ q, (z.Vanishes q ∧ a * q ∈ z.finite ∧ ‖z (a * q)‖ = z.pol a) ∧ q ⫫ w := by
  refine h.exists_fresh ?_ fun g e q k => ⟨k.1.smul g, by rw [← e, ← smul_mul']; simpa [-smul_mul'] using k.2⟩
  obtain ⟨γ, _, ρ, m, e, r⟩ := exists_graph z a
  obtain ⟨b, n, q, c, k⟩ := z.exists_quasi m
  have i : b * ρ * (b * ρ) = b * ρ := by rw [← mul_assoc, q]
  have o : z.Vanishes (ρ * (1 - b * ρ)) := ⟨by member, by take_values at c ⊢; simp [mul_sub, ← mul_assoc, c]⟩
  refine ⟨_, o, by rw [← mul_assoc, e]; member, ?_⟩
  rw [← mul_assoc, e, add_mul, mul_assoc, z.map_add (by member) (by member), (o.mul_left ‹γ ∈ _›).2, add_zero, one_mul,
    z.rank_idem (by member) (IsIdempotentElem.one_sub i), rank_one_sub i, rank_mul_quasi q, k, r]

theorem Place.rank_tensor (h : a ⫫ b) (m : a ∈ z.finite) (n : b ∈ z.finite) : ‖z (a * b)‖ = ‖z a‖ * ‖z b‖ := by
  rw [z.map_mul m n, (z.apart (z.apart h.symm).symm).rank_mul]

theorem le_pol_tensor (h : a ⫫ b) : z.pol a * z.pol b ≤ z.pol (a * b) := by
  obtain ⟨p, ⟨o, m, e⟩, k⟩ := exists_vanishes z h
  obtain ⟨q, ⟨o', n, e'⟩, k'⟩ := exists_vanishes z (h.prod k).symm
  rw [← e, ← e', ← rank_tensor z (by apart!) m n, k.comm.mul_mul_mul_comm]
  exact le_pol_of_vanishes z (o.mul_right o'.1) (k.comm.mul_mul_mul_comm a q ▸ mul_mem m n)

theorem pol_tensor_le (h : a ⫫ b) : z.pol (a * b) ≤ 1 - (1 - z.pol a) * (1 - z.pol b) := by
  have ex {a : L} {w : L × L} (h : a ⫫ w) : ∃ q, (q ∈ z.finite ∧ a * q ∈ z.finite ∧ ‖z q‖ = 1 - z.pol a) ∧ q ⫫ w :=
    let ⟨γ, _, ρ, m, e, r⟩ := exists_graph z a
    h.exists_fresh ⟨ρ, m, by rw [e]; member, by simp [r]⟩ fun g e q k => by rw [← e, ← smul_mul']; simpa [-smul_mul'] using k
  obtain ⟨p, ⟨o, m, e⟩, k⟩ := ex (h.symm.prod h.symm).symm
  replace k := (apart_prod.1 k).1
  obtain ⟨q, ⟨o', n, e'⟩, k'⟩ := ex (h.prod k).symm
  rw [← e, ← e', ← rank_tensor z (apart_prod.1 k').2.symm o o']
  exact pol_le_right z (mul_mem o o') (k.comm.mul_mul_mul_comm a q ▸ mul_mem m n)

theorem pol_tensor_idem (h : a ⫫ p) (f : p ∈ z.finite) (i : p * p = p) : z.pol (a * p) = z.pol a * ‖p‖ := by
  apply le_antisymm
  · obtain ⟨q, -, -, m, e⟩ := z.exists_idem_pol a
    obtain ⟨g, o, k⟩ := h.exists_copy (a * q)
    grw [z.pol_le (mul_mem (z.finite.smul_mem g m) f), ← sub_mul, (h.sub k).rank_mul, ← e]
    nth_rw 1 [← o]; grw [← smul_sub, rank_smul, ← mul_one_sub, rank_mul_le_right]
  · obtain ⟨q, ⟨o, m, e⟩, k⟩ := exists_vanishes z h
    rw [← e, ← z.rank_idem f i, ← rank_tensor z (h.mul k) m f, k.comm.right_comm]
    exact le_pol_of_vanishes z o (k.comm.right_comm a ▸ mul_mem m f)

end QuaternionForms.Special

namespace QuaternionForms
macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply Special.apart)
end QuaternionForms
