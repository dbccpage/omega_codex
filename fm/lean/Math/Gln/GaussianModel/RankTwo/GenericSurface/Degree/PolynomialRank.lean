import Gln.GaussianModel.RankTwo.GenericSurface.Degree.PolynomialCoefficients
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace RankTwoForms.Degree
open GaussianFoundations Maass Planes Polynomial Filter Finset
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {v v' n m θ : ℝ} {a z ζ : ℤ} {q : ℕ} {Z Z' : Finset ℤ} {T : τ → ℤ[X] → ℤ[X]}

theorem excess_le_of_map [Ranked L] (Φ : L.Map ι κ) {P K P' K'} (H : ∀ y ∈ P, Φ y ∈ P' ∧ (Φ y ∈ K' → y ∈ K)) :
    exc (P : L.Sub ι) K ≤ exc (P' : L.Sub κ) K' := by
  grw [← Φ.excess_preimage_le₄, ← excess_inf_right_le (Φ.preimage P') _ P]
  exact excess_mono₃ (fun y h => by simp [h, H]) fun y h => (H y h.2).2 (by simpa using (Lin.Sub.mem_inf.1 h).1)

theorem excess_image_eq_preimage [Ranked L] (Φ : L.Map ι κ) (K A) : exc (Φ.image K) A = exc K (Φ.preimage A) := by
  have := Φ.rk_exact (K ⊓ Φ.preimage A)
  rw [inf_assoc, ← Φ.preimage_inf, inf_bot_eq, Φ.image_inf_preimage] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [Φ.rk_exact K]

theorem frobenius (p : q.Prime) (z : ℤ) : C (q : ℤ) ∣ (X + C z) ^ q - (X ^ q + C z) := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq p X (C z)
  obtain ⟨k, h⟩ := Int.prime_dvd_pow_self_sub p z
  exact ⟨X * C z * r + C k, by rw [e, ← C_pow, eq_add_of_sub_eq h]; simp; ring⟩

theorem form_lines {k l : ℕ} (x y : ℤ[X]) (a b c d : ℤ) :
    form (k + l) x y ((C a * X + C b) ^ k * (C c * X + C d) ^ l) = (C a * x + C b * y) ^ k * (C c * x + C d * y) ^ l := by
  have h (a b : ℤ) k := ((MvPolynomial.isHomogeneous_C_mul_X a (0 : Fin 2)).add (MvPolynomial.isHomogeneous_C_mul_X b 1)).pow k
  simp only [one_mul] at h
  rw [form, homogenize_eq_of_isHomogeneous ((h a b k).mul (h c d l))] <;> simp

theorem dvd_form (v k : ℕ) (x y g : ℤ[X]) : x ^ k ∣ form v x y (X ^ k * g) := by
  rw [form, homogenize, map_sum]
  refine dvd_sum fun p _ => ?_
  rw [coeff_X_pow_mul']; split
  · simpa [MvPolynomial.aeval_monomial] using ((pow_dvd_pow x ‹_›).mul_right _).mul_left _
  · simp

namespace Act
variable (𝒜 : Act τ L) {A A' : ℤ → L.Sub ι} {y : Blocks v × ι → L.M}

abbrev jet (v n : ℝ) (z : ℤ) : L.Map (Blocks v × ι) (Blocks n × ι) := 𝒜.op v n fun _ f => taylor z f

def kern (v n : ℝ) (Z : Finset ℤ) (A : ℤ → L.Sub ι) : L.Sub (Blocks v × ι) := 𝒜.polys v ⊤ ⊓ Z.inf fun z => (𝒜.jet v n z).preimage (𝒜.polys n (A z))

theorem mem_kern {𝒜 : Act τ L} : y ∈ 𝒜.kern v n Z A ↔ y ∈ 𝒜.polys v ⊤ ∧ ∀ z ∈ Z, 𝒜.jet v n z y ∈ 𝒜.polys n (A z) := by simp [kern]

theorem sum_parts (o : q ≠ 0) (t : Tame T) (y : Blocks (q * v) × ι → L.M) :
    ∑ j ∈ range q, 𝒜.op v n (fun i f => T i (X ^ j * f.comp (X ^ q))) (𝒜.op _ v (fun _ => part q j) y) = 𝒜.op _ n T y := by
  have s j := t.comp (.mul (.const (X ^ j)) (.subst (X ^ q)))
  have u j := (s j).comp ((Tame.cut (dim v)).comp (.part o fun _ => j))
  simp only [𝒜.op_op (s _) (.part o fun _ => _), 𝒜.op_sum _ u]
  refine 𝒜.op_congr (.sum _ u) t fun i k l => ?_
  rw [sum_eq_single_of_mem _ (mem_range.2 (k.mod_lt (by omega))) fun j m e => ?_]
  · have := part_X_pow (k := k / q) (j := k % q) o
    rw [Nat.div_add_mod'] at this
    rw [this, cut_eq (by simpa using Nat.div_lt_of_lt_mul (l.trans_le (dim_mul i)))]
    simp [← pow_mul, ← pow_add, Nat.mod_add_div]
  · rw [part_eq_zero o fun l h => e (by simp [← h, Nat.mod_eq_of_lt (mem_range.1 m)])]
    simpa [cut] using t.map_sub i 0 0

variable [Ranked L]

def rank (v n : ℝ) (Z : Finset ℤ) (A : ℤ → L.Sub ι) : ℝ := exc (𝒜.polys v ⊤) (𝒜.kern v n Z A)

theorem rk_polys_top (p : 0 ≤ v) : rk (𝒜.polys v (⊤ : L.Sub ι)) = v * Nat.card ι := by simp [polys, 𝒜.acts.rk_sub (space v) (t := v) (by simpa only [Fintype.card_fin] using ratio_dim (τ := τ) p), mul_comm]

theorem rank_eq (p : 0 ≤ v) : 𝒜.rank v n Z A = v * Nat.card ι - rk (𝒜.kern v n Z A) := 𝒜.rk_polys_top (ι := ι) p ▸ excess_of_ge₂ inf_le_left

@[simp] theorem rank_empty : 𝒜.rank v n ∅ A = 0 := by simp [rank, kern]

theorem rank_insert : 𝒜.rank v n (insert z Z) A = 𝒜.rank v n Z A + exc ((𝒜.jet v n z).image (𝒜.kern v n Z A)) (𝒜.polys n (A z)) := by
  rw [excess_image_eq_preimage]; simp only [rank, excess_eq_rank_sub_rank_inf₂, sub_add_sub_cancel, kern, inf_insert, inf_left_idem]; ac_rfl

variable (s : ∀ z, 𝒜.acts.Stable (A z))
include s

theorem rank_mono (l : v ≤ v') (k : n ≤ m) : 𝒜.rank v n Z A ≤ 𝒜.rank v' m Z A := by
  refine excess_le_of_map (𝒜.op v v' fun _ f => f) fun y h => ⟨𝒜.op_top .id, fun H => mem_kern.2 ⟨h, fun z i => ?_⟩⟩
  replace H := (mem_kern.1 H).2 z i
  rw [jet, 𝒜.op_incl (.taylor z) l] at H
  exact (𝒜.kills_zero (c := 0)).mem (m := n) (s z) .id (.taylor z) H (.of_forall fun i _ => null_of_dvd ((pow_dvd_pow _ (dim_mono k i)).mul_right _))

variable {𝒜}

theorem Kills.rank_le_mul (k : 𝒜.Kills (q ^ dim θ ·)) (p : q.Prime) (n0 : 0 ≤ n) (o : 0 ≤ θ) (l : n + θ < m) :
    𝒜.rank (q * v) (q * n) Z A ≤ q * 𝒜.rank v m Z A := by
  refine (excess_le_of_map (.tuple fun j : Fin q => 𝒜.op (q * v) v fun _ => part q j) (P' := (𝒜.polys v ⊤).right _) (K' := (𝒜.kern v m Z A).right _)
    fun y h => ⟨by simpa using fun j : Fin q => 𝒜.op_top (n := v) (y := y) (.part p.ne_zero fun _ => j), fun H => mem_kern.2 ⟨h, fun z i => ?_⟩⟩).trans (by simp [rank])
  rw [jet, ← 𝒜.sum_parts p.ne_zero (.taylor z)]
  refine sum_mem fun j lt => ?_
  convert k.mem (m := q * n) (s z) (.mul (.const ((X + C z) ^ j)) (.subst ((X + C z) ^ q - C z))) (.taylor z)
    ((mem_kern.1 (Lin.Sub.mem_right.1 H ⟨j, mem_range.1 lt⟩)).2 z i) ?_ using 4
  · simp [taylor_apply, comp_assoc]
  · rfl
  filter_upwards [eventually_dim (k := 1) (m := m) n0 o (by simpa)] with i l g
  rw [mul_comp, X_pow_comp]
  refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.span_le.2 (Set.pair_subset (null_of_C_dvd dvd_rfl) (null_of_dvd ?_))
    (pow_mem_span (g := X ^ q) (by convert frobenius p z using 1; ring) ((one_mul _).ge.trans l))))
  rw [← pow_mul]; exact pow_dvd_pow _ (dim_mul i)

theorem Kills.mul_rank_le (k : 𝒜.Kills (q ^ dim θ ·)) (p : q.Prime) (v0 : 0 ≤ v) (n0 : 0 ≤ n) (o : 0 ≤ θ) (l : q * (n + θ) < m) :
    q * 𝒜.rank v n Z A ≤ 𝒜.rank (q * v) m Z A := by
  have q0 := p.ne_zero
  suffices h : 𝒜.kern (q * v) m Z A ≤ (Lin.Map.cotuple fun j : Fin q => 𝒜.op v _ fun _ f => X ^ j.1 * f.comp (X ^ q)).image ((𝒜.kern v n Z A).right _) by
    rw [𝒜.rank_eq v0, 𝒜.rank_eq (by positivity)]; grw [h, Lin.Map.rk_image_le]; simp [mul_sub, mul_assoc]
  refine fun y h => Lin.Map.mem_image.2 ⟨fun x => 𝒜.op _ v (fun _ => part q x.1) y x.2,
    Lin.Sub.mem_right.2 fun j => mem_kern.2 ⟨𝒜.op_top (y := y) (.part q0 fun _ => j), fun z i => ?_⟩, ?_⟩; swap
  · conv_rhs => rw [← 𝒜.op_id (mem_kern.1 h).1, ← 𝒜.sum_parts q0 .id]
    ext; simp [Finset.sum_range]
  have t := (Tame.taylor z).comp (.part q0 fun _ : τ => j)
  erw [𝒜.op_op_eq (.taylor z) (.part q0 fun _ => j) t fun i k l => ⟨?_, rfl⟩]; swap
  · replace l := l.trans_le (dim_mul i)
    obtain ⟨k, rfl⟩ | e := exists_or_forall_not (· * q + j = k)
    · rw [part_X_pow q0, natDegree_X_pow]; nlinarith
    · simpa [part_eq_zero q0 e] using Nat.pos_of_mul_pos_left l.pos
  simpa [taylor_taylor] using k.mem (m := n) (s z) (t.comp (.taylor (-z))) (.taylor z) ((mem_kern.1 h).2 z i) <| by
    filter_upwards [eventually_dim n0 o l] with i l g
    obtain ⟨f, g, e⟩ := Ideal.mem_span_pair.1 (Ideal.mem_of_dvd _ (b := taylor (-z) (X ^ dim m i * g))
      (by rw [← pow_mul, taylor_mul, taylor_X_pow]; exact (pow_dvd_pow _ l).mul_right _) (pow_mem_span (frobenius p (-z)) le_rfl))
    have a (c f) : part q j (f * C c) = part q j f * C c := by ext; simp only [coeff_part q0, coeff_mul_C]
    have b k : part q j (g * (X ^ q + C (-z)) ^ k) = part q j g * (X + C (-z)) ^ k := by
      induction k with
      | zero => simp
      | succ k h =>
        rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc, ← h]
        ext (_ | k) <;> simp [coeff_part q0, mul_add, coeff_mul_X_pow', j.2.not_ge, add_mul, add_right_comm _ q]
    rw [← e, t.1 i, a, b]
    exact add_mem (null_of_C_dvd (by simp [taylor_apply])) (null_of_dvd (by simp [taylor_apply]))

theorem Kills.rank_le_image (k : 𝒜.Kills (a ^ dim θ ·)) (γ : Fin 2 → Fin 2 → ℤ) {Δ : ℤ} (det : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = Δ) (ne : Δ ≠ 0)
    (unit : ∀ e, Short e → 𝒜.R ((Δ : GaussianFoundations.Motives.Qbar)⁻¹ ^ e ·)) {φ : ℤ → ℤ} (d : ∀ z ∈ Z, a ∣ γ 0 0 * z + γ 0 1 - φ z * (γ 1 0 * z + γ 1 1))
    (v0 : 0 ≤ v) (n0 : 0 ≤ n) (o : 0 ≤ θ) (l : n + θ < m) : 𝒜.rank v n Z (fun z => A (φ z)) ≤ 𝒜.rank v m (Z.image φ) A := by
  have short := (short_dim v).mono (.of_forall fun i : τ => Nat.sub_le _ 1)
  have t := Tame.form short
  let x (i : Fin 2) := C (γ i 0) * X + C (γ i 1)
  have key {S U n} (s : Tame S) (u : Tame U) (y : _ × ι → _) (H : ∀ i k l, dim v i - 1 = k + l → S i (x 0 ^ k * x 1 ^ l) = U i (X ^ k)) :
      𝒜.op v n S (𝒜.op v v (fun i => form (dim v i - 1) (x 0) (x 1)) y) = 𝒜.op v n U y := 𝒜.op_op_eq s (t ..) u fun i k l => by
    rw [form_X_pow (by omega)]
    exact ⟨by grw [natDegree_mul_le, natDegree_pow_le, natDegree_pow_le, natDegree_linear_le, natDegree_linear_le]; omega, H _ _ _ (by omega)⟩
  rw [𝒜.rank_eq v0, 𝒜.rank_eq v0]
  gcongr _ - ?_
  rw [← excess_bot₂, ← excess_bot₂]
  refine excess_le_of_map _ fun y h => ⟨mem_kern.2 ⟨𝒜.op_top (y := y) (t (x 0) (x 1)), fun z i => ?_⟩, fun zero => ?_⟩
  · have u := t (taylor z (x 0 - C (φ z) * x 1)) (taylor z (x 1))
    rw [jet, key (.taylor z) (u.comp (.taylor (φ z))) y fun i k l e => ?_]
    · refine k.mem (s _) u (.taylor _) ((mem_kern.1 h).2 _ (mem_image_of_mem φ i)) ?_
      filter_upwards [eventually_dim (k := 1) (m := m) n0 o (by simpa)] with j l g
      exact Ideal.mem_of_dvd _ (dvd_form ..) (pow_null (by simpa [x] using d z i) ((one_mul _).ge.trans l))
    · simpa [e, taylor_apply] using (form_lines (k := k) (l := l) (taylor z (x 0 - C (φ z) * x 1)) (taylor z (x 1)) 1 (φ z) 0 1).symm
  have eq := key (n := v) (t (C (γ 1 1) * X - C (γ 0 1)) (C (γ 0 0) - C (γ 1 0) * X)) (Tame.id.mul (.pow (C Δ) short)) y fun i k l e => by
    rw [e, form_lines, ← det, C_sub, C_mul, C_mul, pow_add, mul_right_comm, ← mul_pow]; congr 2 <;> ring
  rw [Lin.Sub.mem_bot.1 zero, map_zero] at eq
  have := k.cancel (A := ⊥) (g := C Δ) (y := y) ne (short_dim θ) short unit (by simp) 𝒜.acts.Stable.bot .id (eq ▸ zero_mem _)
  rw [𝒜.op_id (mem_kern.1 h).1] at this
  simpa [polys] using this

end Act
end RankTwoForms.Degree
