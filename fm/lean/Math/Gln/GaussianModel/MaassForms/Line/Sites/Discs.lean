import Gln.GaussianModel.MaassForms.Line.Plane
import Gln.GaussianModel.MaassForms.Adelic.Matrix

noncomputable section
namespace Maass.Line
open Adelic Filter Topology Matrix
open scoped Pointwise
attribute [-simp] Padic.eq_padicNorm Matrix.GeneralLinearGroup.fin_two_smul
variable {ℓ : ℕ} [Fact ℓ.Prime] {r R : ℤ} {a b c : Fin 2 → ℚ}

theorem one_lt_prime : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
theorem prime_pos : (0 : ℝ) < ℓ := one_pos.trans one_lt_prime
theorem disc_mono : Monotone (disc ℓ) := fun _ _ l _ h i => (h i).trans (zpow_le_zpow_right₀ one_lt_prime.le l)

theorem eventually_mem_disc (a) : ∀ᶠ r in atTop, a ∈ disc ℓ r := eventually_all.2 fun i => by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt ‖(a i : ℚ_[ℓ])‖ (one_lt_prime (ℓ := ℓ))
  exact (eventually_ge_atTop (n : ℤ)).mono fun r l => h.le.trans (zpow_natCast (ℓ : ℝ) n ▸ zpow_le_zpow_right₀ one_lt_prime.le l)

theorem zpow_smul_mem_disc (j : ℤ) : (ℓ : ℚ) ^ j • a ∈ disc ℓ r ↔ a ∈ disc ℓ (r + j) := forall_congr' fun i => by
  have := prime_pos (ℓ := ℓ)
  simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast, norm_mul, Padic.norm_p_zpow]
  rw [_root_.zpow_neg, inv_mul_le_iff₀' (by positivity), zpow_add₀ this.ne']

theorem intCast_mem_disc (n : Fin 2 → ℤ) : (fun i => n i : Fin 2 → ℚ) ∈ disc ℓ 0 := fun i => by simpa using Padic.norm_int_le_one (p := ℓ) (n i)

theorem addr_injective : Function.Injective (addr ℓ) := (algebraMap ℚ (𝔸 ℓ)).injective.comp_left

theorem addr_mulVec (γ : GL (Fin 2) ℚ) (a) : addr ℓ (γ.1 *ᵥ a) = rationalAdelicGL (ℓ := ℓ) γ • addr ℓ a := funext (RingHom.map_mulVec (algebraMap ℚ (𝔸 ℓ)) γ.1 a)

variable (ℓ) in
def centres (r R : ℤ) : Finset (Fin 2 → ℚ) :=
  Fintype.piFinset fun _ => (Finset.range (ℓ ^ (R - r).toNat)).image fun n : ℕ => n / (ℓ : ℚ) ^ R

omit [Fact ℓ.Prime] in
theorem mem_centres : c ∈ centres ℓ r R ↔ ∀ i, ∃ n < ℓ ^ (R - r).toNat, (n : ℕ) / (ℓ : ℚ) ^ R = c i := by
  simp only [centres, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_range]

theorem card_centres : (centres ℓ r R).card = ℓ ^ (2 * (R - r).toNat) := by
  rw [centres, Fintype.card_piFinset_const, Finset.card_image_of_injective, Finset.card_range, pow_mul']
  exact fun m n h => Nat.cast_injective ((div_left_inj' (zpow_ne_zero _ (NeZero.ne _))).1 h)

theorem cast_card_centres (h : r ≤ R) : ((centres ℓ r R).card : ℝ) = (ℓ : ℝ) ^ (2 * R) / (ℓ : ℝ) ^ (2 * r) := by
  rw [card_centres, Nat.cast_pow, ← zpow_natCast, ← zpow_sub₀ prime_pos.ne']; congr 1; omega

private theorem norm_div_le (q : ℚ) : ‖((q / (ℓ : ℚ) ^ R : ℚ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ r ↔ ‖(q : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (r - R) := by
  have := prime_pos (ℓ := ℓ)
  push_cast; rw [norm_div, Padic.norm_p_zpow, div_le_iff₀ (by positivity), ← zpow_add₀ this.ne', sub_eq_add_neg]

theorem mem_disc_of_centre (h : c ∈ centres ℓ r R) : c ∈ disc ℓ R := fun i => by
  obtain ⟨n, -, e⟩ := mem_centres.1 h i
  rw [← e, norm_div_le]; simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] n

theorem centre_unique (h : b ∈ centres ℓ r R) (k : c ∈ centres ℓ r R) (e : b - c ∈ disc ℓ r) : b = c := funext fun i => by
  obtain ⟨m, l, x⟩ := mem_centres.1 h i
  obtain ⟨n, l', y⟩ := mem_centres.1 k i
  have e := e i
  rw [Pi.sub_apply, ← x, ← y, ← sub_div, norm_div_le] at e
  suffices n = m by rw [← x, ← y, this]
  obtain p | p := le_total R r
  · rw [show (R - r).toNat = 0 by omega, pow_zero] at l l'; omega
  · refine Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 ?_) l' l
    rw [Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd]; simpa [p] using e

theorem exists_centre (r) (h : a ∈ disc ℓ R) : ∃ c ∈ centres ℓ r R, a - c ∈ disc ℓ r := by
  let x i : ℤ_[ℓ] := ⟨((ℓ : ℚ) ^ R * a i : ℚ), (zpow_smul_mem_disc (r := 0) R).2 (by simpa) i⟩
  refine ⟨fun i => (x i).appr (R - r).toNat / (ℓ : ℚ) ^ R, mem_centres.2 fun i => ⟨_, (x i).appr_lt _, rfl⟩, fun i => ?_⟩
  rw [Pi.sub_apply, sub_div' (zpow_ne_zero _ (NeZero.ne _)), norm_div_le, mul_comm, Rat.cast_sub]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 ((x i).appr_spec (R - r).toNat)).trans (zpow_le_zpow_right₀ one_lt_prime.le (by omega))

open Classical in
theorem sum_filter_centres {M : Type*} [AddCommMonoid M] (r) {n : (Fin 2 → ℚ) →₀ M} (h : ∀ a, n a ≠ 0 → a ∈ disc ℓ R) :
    ∑ c ∈ centres ℓ r R, n.filter (· - c ∈ disc ℓ r) = n := by
  ext a; simp only [Finsupp.finsetSum_apply, Finsupp.filter_apply]
  by_cases z : n a = 0; · simp [z]
  obtain ⟨c, m, e⟩ := exists_centre r (h a z)
  rw [Finset.sum_eq_single_of_mem c m fun b k ne => ite_eq_right fun d => ne (centre_unique k m (by simpa using sub_mem e d)), ite_eq_left e]

variable {K : Set (Plane ℓ)}

theorem eventually_rat_eq_zero {K : Set (𝔸 ℓ)} (h : IsCompact K) :
    ∀ᶠ r : ℤ in atBot, ∀ q : ℚ, ‖(q : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ r → algebraMap ℚ _ q ∈ K → q = 0 := by
  obtain ⟨n, d, k⟩ := exists_box_subset (ℓ := ℓ) <| h.eventually_forall_of_forall_eventually (P := fun x y => x * y.2 ∈ Zhat ℓ) fun y _ =>
    (continuous_fst.mul continuous_snd.snd).continuousAt (isOpen_Zhat.mem_nhds (by simp))
  obtain ⟨B, b⟩ := h.exists_bound_of_continuousOn (f := fun y => n * y.1) (by fun_prop)
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt B (one_lt_prime (ℓ := ℓ))
  filter_upwards [eventually_le_atBot (-j : ℤ)] with r le q s m
  have s : ‖((n * q : ℚ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-j : ℤ) := by
    push_cast; grw [norm_mul, IsUltrametricDist.norm_natCast_le_one, one_mul, s]; exact zpow_le_zpow_right₀ one_lt_prime.le le
  obtain ⟨z, e⟩ := exists_int (s.trans (zpow_le_one_of_nonpos₀ one_lt_prime.le (by simp))) (by rw [map_mul]; exact k self_mem_box _ m)
  rw [e, Rat.cast_intCast, Padic.norm_int_le_pow_iff_dvd] at s
  have t : |((n * q : ℚ) : ℝ)| < ℓ ^ j := by push_cast; exact (b _ m).trans_lt l
  rw [e] at t
  rw [Int.eq_zero_of_abs_lt_dvd s (mod_cast t)] at e
  exact (mul_eq_zero.1 e).resolve_left fun z => d (by simp [Nat.cast_eq_zero.1 z])

theorem eventually_site_eq_zero (h : IsCompact K) : ∀ᶠ r in atBot, ∀ a ∈ disc ℓ r, addr ℓ a ∈ K → a = 0 :=
  (eventually_all.2 fun i => eventually_rat_eq_zero (h.image (continuous_apply i))).mono fun _ h _ d m => funext fun i => h i _ (d i) ⟨_, m, rfl⟩

theorem eventually_separated (h : IsCompact K) : ∀ᶠ r in atBot, ∀ u a b, u + addr ℓ a ∈ K → u + addr ℓ b ∈ K → a - b ∈ disc ℓ r → a = b :=
  (eventually_site_eq_zero ((h.prod h).image continuous_sub)).mono fun _ h u a b x y d =>
    sub_eq_zero.1 (h _ d ⟨(_, _), ⟨x, y⟩, by simp only [add_sub_add_left_eq_sub, map_sub]⟩)

theorem exists_card_sites_le (h : IsCompact K) : ∃ C : ℕ, ∀ (r : ℤ) u c (s : Finset (Fin 2 → ℚ)),
    (∀ a ∈ s, a - c ∈ disc ℓ r ∧ u + addr ℓ a ∈ K) → s.card ≤ C * ℓ ^ (2 * r.toNat) := by
  obtain ⟨j, h⟩ := (eventually_separated h).exists
  refine ⟨ℓ ^ (2 * (-j).toNat), fun r u c s m => le_trans (b := (centres ℓ j r).card) ?_ ?_⟩
  · exact Finset.card_le_card_of_forall_subsingleton (fun a b => a - c - b ∈ disc ℓ j) (fun a k => exists_centre j (m a k).1)
      fun b _ a x a' y => h u _ _ (m a x.1).2 (m a' y.1).2 (by simpa using sub_mem x.2 y.2)
  · rw [card_centres, ← pow_add]; exact Nat.pow_le_pow_right (NeZero.pos ℓ) (by omega)

theorem finite_sites (h : IsCompact K) (r u) : {a | a ∈ disc ℓ r ∧ u + addr ℓ a ∈ K}.Finite := Set.not_infinite.1 fun i => by
  obtain ⟨C, h⟩ := exists_card_sites_le h
  obtain ⟨s, l, e⟩ := i.exists_subset_card_eq (C * ℓ ^ (2 * r.toNat) + 1)
  have := h r u 0 s fun a m => by rw [sub_zero]; exact l m
  omega

namespace Quadratic
variable {E : Type} [NormedField E] (F : Quadratic ℓ E)
include F

theorem norm_ratCast (q : ℚ) : ‖(q : E)‖ = ‖(q : ℚ_[ℓ])‖ := by simpa using F.norm_eq q 0
theorem norm_prime : ‖(ℓ : E)‖ = (ℓ : ℝ)⁻¹ := by simpa using F.norm_ratCast ℓ
theorem norm_z : ‖F.z‖ = 1 := by simpa using F.norm_eq 0 1

variable [CharZero E]

theorem norm_pos (a) : ‖F.pos a‖ = max ‖(a 0 : ℚ_[ℓ])‖ ‖(a 1 : ℚ_[ℓ])‖ := F.norm_eq _ _
@[simp] theorem pos_eq_zero : F.pos a = 0 ↔ a = 0 := by rw [← norm_le_zero_iff, norm_pos]; simp [funext_iff]
theorem pos_injective : Function.Injective F.pos := (injective_iff_map_eq_zero' _).2 fun _ => F.pos_eq_zero
theorem norm_pos_le : ‖F.pos a‖ ≤ (ℓ : ℝ) ^ r ↔ a ∈ disc ℓ r := by simp [norm_pos, mem_disc]
theorem norm_pos_sub_le : ‖F.pos a - F.pos b‖ ≤ (ℓ : ℝ) ^ r ↔ a - b ∈ disc ℓ r := by rw [← map_sub, norm_pos_le]

theorem le_norm_pos : (ℓ : ℝ) ^ (r + 1) ≤ ‖F.pos a‖ ↔ a ∉ disc ℓ r := by
  rw [← not_lt, not_iff_not]; simp [norm_pos, mem_disc, Padic.norm_le_pow_iff_norm_lt_pow_add_one]

theorem exists_norm_pos (h : a ≠ 0) : ∃ r : ℤ, ‖F.pos a‖ = (ℓ : ℝ) ^ r := by
  obtain ⟨r, l, u⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 (F.pos_eq_zero.not.2 h)) (one_lt_prime (ℓ := ℓ))
  exact ⟨_, u.antisymm (F.le_norm_pos.2 (F.norm_pos_le.not.1 l.not_ge))⟩

theorem pos_smul (q : ℚ) (a) : F.pos (q • a) = q * F.pos a := by simp [pos_apply]; ring

theorem pos_matrix (a) : F.pos (F.matrix ℚ *ᵥ a) = F.z * F.pos a := by
  simp [pos_apply, matrix, mulVec, dotProduct]; linear_combination (a 1 : E) * F.root

theorem exists_separated (h : IsCompact K) : ∃ δ > 0, ∀ u a b, u + addr ℓ a ∈ K → u + addr ℓ b ∈ K → a ≠ b → δ ≤ ‖F.pos a - F.pos b‖ :=
  let ⟨r, h⟩ := (eventually_separated h).exists
  ⟨_, zpow_pos prime_pos r, fun u a b x y n => le_of_not_ge fun l => n (h u a b x y (F.norm_pos_sub_le.1 l))⟩

end Quadratic
end Maass.Line
