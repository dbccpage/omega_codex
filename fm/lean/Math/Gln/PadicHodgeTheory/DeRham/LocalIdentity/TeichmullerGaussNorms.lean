import Gln.PadicHodgeTheory.DeRham.LocalIdentity.ElementaryModifications
import Gln.PadicHodgeTheory.DeRham.Cyclotomic.CharacterSurjective

noncomputable section

namespace DeRhamLocal.ChainAux

open WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "φ" => (WittVector.frobenius : Ainf p →+* Ainf p)

def tc (n : ℕ) (a : Ainf p) : ℝ := nrm (rt n (a.coeff n))

theorem teichmullerTerm_nonneg (n : ℕ) (a : Ainf p) : 0 ≤ tc n a := nrm_nonneg _

theorem nrm_zero : nrm (0 : Flat p) = 0 := nrm_eq_zero.2 rfl

theorem phi_succ (j : ℕ) (a : Ainf p) : (φ ^ (j + 1)) a = φ ((φ ^ j) a) := by
  rw [pow_succ']; rfl

theorem coeff_phi_pow (j n : ℕ) (a : Ainf p) : ((φ ^ j) a).coeff n = a.coeff n ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [phi_succ, coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]

theorem phi_pow_surjective (j : ℕ) : Function.Surjective (φ ^ j : Ainf p →+* Ainf p) := by
  rw [RingHom.coe_pow]
  exact (frobenius_bijective p (Flat p)).2.iterate j

theorem teichmullerTerm_frobenius_pow (j n : ℕ) (a : Ainf p) : tc n ((φ ^ j) a) = tc n a ^ p ^ j := by
  rw [tc, coeff_phi_pow, map_pow, nrm_pow, tc]

theorem phi_pow_teichmuller (j : ℕ) (f : Flat p) : (φ ^ j) (teichmuller p f) = teichmuller p (f ^ p ^ j) := by
  ext1 n
  rw [coeff_phi_pow]
  rcases n.eq_zero_or_pos with rfl | h
  · rw [teichmuller_coeff_zero, teichmuller_coeff_zero]
  · rw [teichmuller_coeff_pos p _ n h, teichmuller_coeff_pos p _ n h,
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

theorem coeff_teichmuller_mul (f : Flat p) (n : ℕ) (a : Ainf p) :
    (teichmuller p f * a).coeff n = f ^ p ^ n * a.coeff n := by
  induction n generalizing a with
  | zero => rw [mul_coeff_zero, teichmuller_coeff_zero, pow_zero, pow_one]
  | succ n ih =>
    obtain ⟨b, e, hb⟩ := exists_eq_teichmuller_add a
    have e' : teichmuller p f * a = teichmuller p (f * a.coeff 0) + (teichmuller p f * b) * p := by
      rw [map_mul]; linear_combination teichmuller p f * e
    have h1 : rt 1 (a.coeff (n + 1)) ^ p = a.coeff (n + 1) := by simpa using root_pow₂ 1 (a.coeff (n + 1))
    rw [e', coeff_add_of_disjoint, teichmuller_coeff_pos p _ _ n.succ_pos, zero_add, mul_charP_coeff_succ, ih,
      hb, mul_pow, h1, ← pow_mul, ← pow_succ]
    intro m
    rcases m.eq_zero_or_pos with rfl | h
    · exact .inr (mul_charP_coeff_zero _)
    · exact .inl (teichmuller_coeff_pos p _ m h)

theorem teichmullerTerm_teichmuller_mul (f : Flat p) (n : ℕ) (a : Ainf p) : tc n (teichmuller p f * a) = nrm f * tc n a := by
  rw [tc, coeff_teichmuller_mul, map_mul, map_pow, root_pow₂, nrm_mul, tc]

theorem teichmuller_dvd {f : Flat p} {y : Ainf p} (h : ∀ n, tc n y ≤ nrm f) : teichmuller p f ∣ y := by
  choose c hc using fun n => flat_dvd_iff.2 (h n)
  refine ⟨mk p fun n => c n ^ p ^ n, ?_⟩
  ext1 n
  rw [coeff_teichmuller_mul, coeff_mk, ← mul_pow, ← hc, root_pow₂]

theorem root_add_pow₃ (m k : ℕ) (y : Flat p) : rt (m + k) y ^ p ^ k = rt m y := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, root_succ_pow₃, ih]

theorem teichmullerTerm_add_p_pow_mul (m k : ℕ) (x : Ainf p) : tc (m + k) ((p : Ainf p) ^ k * x) = tc m x := by
  rw [tc, mul_comm, mul_pow_charP_coeff_succ, map_pow, root_add_pow₃, tc]

theorem pow_dvd {k : ℕ} {y : Ainf p} (h : ∀ n < k, y.coeff n = 0) : (p : Ainf p) ^ k ∣ y :=
  Ideal.mem_span_singleton.1 ((mem_span_p_pow_iff_le_coeff_eq_zero y k).2 h)

theorem coeff_select_pos {P : ℕ → Prop} {n : ℕ} (h : P n) (a : Ainf p) : (select P a).coeff n = a.coeff n := by
  simp [select, h]

theorem coeff_select_neg {P : ℕ → Prop} {n : ℕ} (h : ¬ P n) (a : Ainf p) : (select P a).coeff n = 0 := by
  simp [select, h]

theorem teichmullerTerm_select_pos {P : ℕ → Prop} {n : ℕ} (h : P n) (a : Ainf p) : tc n (select P a) = tc n a := by
  rw [tc, coeff_select_pos h, tc]

theorem teichmullerTerm_select_neg {P : ℕ → Prop} {n : ℕ} (h : ¬ P n) (a : Ainf p) : tc n (select P a) = 0 := by
  rw [tc, coeff_select_neg h, map_zero, nrm_zero]

theorem isSmall_of_forall_lt_one {a : Ainf p} (h : ∀ n, tc n a < 1) : IsSmall a := fun n hn =>
  (h n).ne (flat_isUnit_iff.1 (hn.map (rt n)))

theorem rad_pos : 0 < rad p := q_pos.trans inv_lt_rad

def ev (j : ℕ) : Ainf p →+* ExtendedRobbaField p := (ainfToRobbaField p).comp (φ ^ j)

theorem res_leg (m : ℕ) (a : Ainf p) : res p (leg m a) = ev m a := rfl

theorem frob_leg' (m : ℕ) (a : Ainf p) : frob p (leg m a) = ev (m + 1) a := frob_leg m a

variable (p) in
def uu : Ainf p := (p : Ainf p) * teichmuller p (pF p)

theorem frobenius_pow_p_mul_teichmuller_pFlat (j : ℕ) : (φ ^ j) (uu p) = p * teichmuller p (pF p ^ p ^ j) := by
  rw [uu, map_mul, map_natCast, phi_pow_teichmuller]

theorem ev_p_mul_teichmuller_pFlat (j : ℕ) : ev j (uu p) = p * ainfToRobbaField p (teichmuller p (pF p ^ p ^ j)) := by
  rw [ev, RingHom.comp_apply, frobenius_pow_p_mul_teichmuller_pFlat, map_mul, map_natCast]

theorem norm_ev_p_mul_teichmuller_pFlat (j : ℕ) : ‖ev j (uu p)‖ = 𝐪 * (𝐪 ^ rad p) ^ p ^ j := by
  rw [ev_p_mul_teichmuller_pFlat, norm_mul, norm_p_B, map_pow, map_pow, norm_pow, norm_toRobba_teichmuller, tiltNorm_pFlat]

theorem norm_ev_p_mul_teichmuller_pFlat_pos (j : ℕ) : 0 < ‖ev j (uu p)‖ := by
  rw [norm_ev_p_mul_teichmuller_pFlat]
  exact mul_pos q_pos (pow_pos (Real.rpow_pos_of_pos q_pos _) _)

theorem ev_p_mul_teichmuller_pFlat_ne_zero (j : ℕ) : ev j (uu p) ≠ 0 := norm_pos_iff.1 (norm_ev_p_mul_teichmuller_pFlat_pos j)

theorem pFlat_ne_zero₂ : pF p ≠ 0 := fun h => (q_pos (p := p)).ne' (tiltNorm_pFlat.symm.trans (nrm_eq_zero.2 h))

theorem isUnit_leg_p_mul_teichmuller_pFlat (m : ℕ) : IsUnit (leg m (uu p)) := by
  rw [leg, RingHom.comp_apply, frobenius_pow_p_mul_teichmuller_pFlat, map_mul, map_natCast]
  refine IsUnit.mul ?_ (isUnit_toInterval_teichmuller (pow_ne_zero _ pFlat_ne_zero₂))
  have : IsUnit (p : ℚ_[p]) := Ne.isUnit (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  simpa using this.map (algebraMap ℚ_[p] (ExtendedRobbaInterval p))

def fr (j k : ℕ) (a : Ainf p) : ExtendedRobbaField p := ev j a / ev j (uu p) ^ k

theorem fr_add (j k : ℕ) (a b : Ainf p) : fr j k (a + b) = fr j k a + fr j k b := by
  rw [fr, map_add, add_div, fr, fr]

theorem fr_mul (j k l : ℕ) (a : Ainf p) : fr j (k + l) (a * uu p ^ l) = fr j k a := by
  rw [fr, fr, map_mul, map_pow, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ (ev_p_mul_teichmuller_pFlat_ne_zero j))]

def wt (n k : ℕ) (a : Ainf p) : ℝ := (tc n a / 𝐪 ^ k) ^ rad p

theorem wt_nonneg (n k : ℕ) (a : Ainf p) : 0 ≤ wt n k a :=
  Real.rpow_nonneg (div_nonneg (teichmullerTerm_nonneg _ _) (pow_pos q_pos _).le) _

theorem norm_fr_le_iff (j k : ℕ) (a : Ainf p) (c : ℝ) :
    ‖fr j k a‖ ≤ c ↔ ∀ n, 𝐪 ^ n / 𝐪 ^ k * wt n k a ^ p ^ j ≤ c := by
  have pos := pow_pos (norm_ev_p_mul_teichmuller_pFlat_pos (p := p) j) k
  rw [fr, norm_div, norm_pow, div_le_iff₀ pos, ev, RingHom.comp_apply, norm_toRobba_le_iff]
  refine forall_congr' fun n => ?_
  change 𝐪 ^ n * tc n _ ^ rad p ≤ c * ‖ev j (uu p)‖ ^ k ↔ _
  rw [← div_le_iff₀ pos, teichmullerTerm_frobenius_pow, norm_ev_p_mul_teichmuller_pFlat, wt, Real.div_rpow (teichmullerTerm_nonneg _ _) (pow_pos q_pos _).le,
    ← Real.rpow_pow_comm (teichmullerTerm_nonneg _ _), ← Real.rpow_pow_comm q_pos.le, mul_pow, div_pow, pow_right_comm,
    div_mul_div_comm]

theorem norm_fr_select_le {j k : ℕ} {a : Ainf p} {c : ℝ} {P : ℕ → Prop} (pos : 0 ≤ c)
    (h : ∀ n, P n → 𝐪 ^ n / 𝐪 ^ k * wt n k a ^ p ^ j ≤ c) : ‖fr j k (select P a)‖ ≤ c := by
  refine (norm_fr_le_iff ..).2 fun n => ?_
  by_cases hn : P n
  · rw [wt, teichmullerTerm_select_pos hn]; exact h n hn
  · rwa [wt, teichmullerTerm_select_neg hn, zero_div, Real.zero_rpow rad_pos.ne',
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]

theorem exists_split {i k : ℕ} {c : Ainf p} {η : ℝ} (h : ‖fr i k c‖ ≤ η) :
    ∃ c₁ c₂, c₁ + c₂ = c ∧ (∀ j ≤ i, ‖fr j k c₁‖ ≤ η) ∧ ∀ j, i ≤ j → ‖fr j k c₂‖ ≤ η := by
  have pos := (norm_nonneg _).trans h
  have hp := (Fact.out : p.Prime).pos
  have nn (n : ℕ) : 0 ≤ 𝐪 ^ n / 𝐪 ^ k := (div_pos (pow_pos q_pos _) (pow_pos q_pos _)).le
  rw [norm_fr_le_iff] at h
  refine ⟨_, _, select_add_select_not (fun n => 1 ≤ wt n k c) c, fun j hj => ?_, fun j hj => ?_⟩
  · exact norm_fr_select_le pos fun n hn => (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hn (Nat.pow_le_pow_right hp hj)) (nn n)).trans (h n)
  · exact norm_fr_select_le pos fun n hn => (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (wt_nonneg ..) (not_le.1 hn).le (Nat.pow_le_pow_right hp hj)) (nn n)).trans (h n)

theorem res_eq_fr {m k : ℕ} {a : Ainf p} {b : ExtendedRobbaInterval p} (e : leg m (uu p) ^ k * b = leg m a) :
    res p b = fr m k a ∧ frob p b = fr (m + 1) k a := by
  constructor
  · rw [fr, eq_div_iff (pow_ne_zero _ (ev_p_mul_teichmuller_pFlat_ne_zero _)), ← res_leg, ← res_leg, ← e, map_mul, map_pow, mul_comm]
  · rw [fr, eq_div_iff (pow_ne_zero _ (ev_p_mul_teichmuller_pFlat_ne_zero _)), ← frob_leg', ← frob_leg', ← e, map_mul, map_pow, mul_comm]

theorem norm_sub_le_iff {m k : ℕ} {a : Ainf p} {b' : ExtendedRobbaInterval p} (e : leg m (uu p) ^ k * b' = leg m a) (b : ExtendedRobbaInterval p) (η : ℝ) :
    ‖b - b'‖ ≤ η ↔ ‖res p b - fr m k a‖ ≤ η ∧ ‖frob p b - fr (m + 1) k a‖ ≤ η := by
  rw [norm_robbaInterval_eq_max, max_le_iff, map_sub, map_sub, (res_eq_fr e).1, (res_eq_fr e).2]

theorem exists_leg_near (m : ℕ) (b : ExtendedRobbaInterval p) {η : ℝ} (pos : 0 < η) :
    ∃ (a : Ainf p) (k : ℕ), ‖res p b - fr m k a‖ ≤ η ∧ ‖frob p b - fr (m + 1) k a‖ ≤ η := by
  obtain ⟨a₀, k, b', e, le⟩ := exists_fraction_norm_sub_le_robbaInterval b pos
  obtain ⟨a, ha⟩ := phi_pow_surjective m (a₀ * (teichmuller p (pF p) ^ (p ^ m - 1)) ^ k)
  refine ⟨a, k, (norm_sub_le_iff (b' := b') ?_ b η).1 le⟩
  have : (φ ^ m) (uu p) = p * teichmuller p (pF p) * teichmuller p (pF p) ^ (p ^ m - 1) := by
    rw [frobenius_pow_p_mul_teichmuller_pFlat, map_pow, mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)]
  rw [leg, RingHom.comp_apply, RingHom.comp_apply, ha, this, map_mul (ainfToRobbaInterval p) a₀, ← e, map_mul (ainfToRobbaInterval p) (_ * _),
    map_pow (ainfToRobbaInterval p) _ k]
  ring

theorem norm_add_le' {x y : ExtendedRobbaField p} {η : ℝ} (hx : ‖x‖ ≤ η) (hy : ‖y‖ ≤ η) : ‖x + y‖ ≤ η :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le' {x y : ExtendedRobbaField p} {η : ℝ} (hx : ‖x‖ ≤ η) (hy : ‖y‖ ≤ η) : ‖x - y‖ ≤ η := by
  rw [sub_eq_add_neg]; exact norm_add_le' hx (by rwa [norm_neg])

theorem exists_fr_near {z : ℕ → ExtendedRobbaInterval p} {η : ℝ} (pos : 0 < η) (M : ℕ)
    (glue : ∀ m < M, frob p (z m) = res p (z (m + 1))) : ∃ (a : Ainf p) (k : ℕ), ∀ m ≤ M,
      ‖res p (z m) - fr m k a‖ ≤ η ∧ ‖frob p (z m) - fr (m + 1) k a‖ ≤ η := by
  induction M with
  | zero =>
    obtain ⟨a, k, h⟩ := exists_leg_near 0 (z 0) pos
    exact ⟨a, k, fun m hm => by rwa [Nat.le_zero.1 hm]⟩
  | succ M ih =>
    obtain ⟨a₀, k₀, h⟩ := ih fun m hm => glue m (hm.trans M.lt_succ_self)
    obtain ⟨a₁, k₁, h'⟩ := exists_leg_near (M + 1) (z (M + 1)) pos
    simp only [← fr_mul _ k₀ k₁ a₀] at h
    rw [← fr_mul _ k₁ k₀ a₁, ← fr_mul _ k₁ k₀ a₁, add_comm k₁] at h'
    generalize a₀ * uu p ^ k₁ = a at h
    generalize a₁ * uu p ^ k₀ = a' at h'
    generalize k₀ + k₁ = k at h h'
    obtain ⟨c, rfl⟩ : ∃ c, a' = a + c := ⟨a' - a, by ring⟩
    have hc : ‖fr (M + 1) k c‖ ≤ η := by
      have := norm_sub_le' (h M le_rfl).2 h'.1
      rw [glue M M.lt_succ_self, fr_add] at this
      convert this using 2; ring
    obtain ⟨c₁, c₂, rfl, h₁, h₂⟩ := exists_split hc
    refine ⟨a + c₁, k, fun m hm => ?_⟩
    rcases hm.eq_or_lt with rfl | lt
    · rw [← add_assoc a, fr_add, fr_add _ _ _ c₂] at h'
      constructor
      · convert norm_add_le' h'.1 (h₂ _ le_rfl) using 2; ring
      · convert norm_add_le' h'.2 (h₂ _ (Nat.le_succ _)) using 2; ring
    · rw [fr_add, fr_add, ← sub_sub, ← sub_sub]
      have := h m (Nat.lt_succ_iff.1 lt)
      exact ⟨norm_sub_le' this.1 (h₁ _ hm), norm_sub_le' this.2 (h₁ _ lt)⟩

end DeRhamLocal.ChainAux
