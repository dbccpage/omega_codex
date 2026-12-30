import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
section

namespace PhiModuleTheory.C.AinfTeichmullerDigits
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

noncomputable def dg (a : Ainf p) (n : ℕ) : Fl p :=
  ((frobeniusEquiv (Fl p) p).symm ^ n) (a.coeff n)

theorem root_pow (n : ℕ) (x : Fl p) : (((frobeniusEquiv (Fl p) p).symm ^ n) x) ^ p ^ n = x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ n, RingAut.mul_apply, pow_succ, pow_mul, ih]
    exact (frobenius_def p _).symm.trans (frobenius_apply_frobeniusEquiv_symm (Fl p) p x)

theorem digit_pow_eq_coeff (a : Ainf p) (n : ℕ) : dg a n ^ p ^ n = a.coeff n := root_pow n _

theorem pow_inj (n : ℕ) {x y : Fl p} (h : x ^ p ^ n = y ^ p ^ n) : x = y :=
  (bijective_iterateFrobenius (Fl p) p n).1 (by simpa [iterateFrobenius_def] using h)

theorem digit_eq_of_pow_eq_coeff {a : Ainf p} {n : ℕ} {y : Fl p} (h : y ^ p ^ n = a.coeff n) : dg a n = y :=
  pow_inj n ((digit_pow_eq_coeff a n).trans h.symm)

theorem ext_of_digit_eq {a b : Ainf p} (h : ∀ n, dg a n = dg b n) : a = b := by
  ext n
  rw [← digit_pow_eq_coeff a n, ← digit_pow_eq_coeff b n, h]

noncomputable def mkD (x : ℕ → Fl p) : Ainf p := WittVector.mk p fun n => x n ^ p ^ n

theorem digit_mkD (x : ℕ → Fl p) (n : ℕ) : dg (mkD x) n = x n := digit_eq_of_pow_eq_coeff rfl

theorem digit_zero₂ (n : ℕ) : dg (0 : Ainf p) n = 0 :=
  digit_eq_of_pow_eq_coeff (by simp [(Fact.out : p.Prime).ne_zero])

theorem cong_iff {a b : Ainf p} {n : ℕ} :
    (p : Ainf p) ^ n ∣ a - b ↔ ∀ i < n, dg a i = dg b i := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  refine ⟨fun h i hi => digit_eq_of_pow_eq_coeff ?_ |>.trans rfl, fun h i hi => ?_⟩
  · rw [digit_pow_eq_coeff, h i hi]
  · rw [← digit_pow_eq_coeff a i, ← digit_pow_eq_coeff b i, h i hi]

theorem digit_teichmuller_add_zero (x : Fl p) (b : Ainf p) : dg (tm x + (p : Ainf p) * b) 0 = x := by
  have h := (cong_iff (n := 1) (a := tm x + (p : Ainf p) * b) (b := tm x)).1
    ⟨b, by simp⟩ 0 (by norm_num)
  rw [h]
  exact digit_eq_of_pow_eq_coeff (by simp)

theorem digit_teichmuller_add_succ (x : Fl p) (b : Ainf p) (n : ℕ) :
    dg (tm x + (p : Ainf p) * b) (n + 1) = dg b n := by
  refine digit_eq_of_pow_eq_coeff ?_
  have hv : (p : Ainf p) * b = WittVector.verschiebung (WittVector.frobenius b) := by
    rw [WittVector.verschiebung_frobenius, mul_comm]
  rw [hv, WittVector.coeff_add_of_disjoint]
  · rw [WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos n), zero_add,
      WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, pow_succ, pow_mul,
      digit_pow_eq_coeff]
  · intro k
    cases k with
    | zero => right; simp
    | succ k => left; exact WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos k)

theorem exists_shift (a : Ainf p) : ∃ x s, a = tm x + (p : Ainf p) * s := by
  have h : (p : Ainf p) ^ 1 ∣ a - tm (dg a 0) := by
    refine cong_iff.2 fun i hi => ?_
    obtain rfl : i = 0 := by omega
    exact (digit_eq_of_pow_eq_coeff (by simp)).symm
  obtain ⟨s, hs⟩ := h
  exact ⟨dg a 0, s, by rw [pow_one] at hs; rw [← hs]; ring⟩

theorem digit_teichmuller_mul₂ (x : Fl p) (a : Ainf p) (n : ℕ) : dg (tm x * a) n = x * dg a n := by
  induction n generalizing a with
  | zero =>
    obtain ⟨y, s, rfl⟩ := exists_shift a
    have e : tm x * (tm y + (p : Ainf p) * s) = tm (x * y) + (p : Ainf p) * (tm x * s) := by
      rw [tiltTeichmuller_mul]; ring
    rw [e, digit_teichmuller_add_zero, digit_teichmuller_add_zero]
  | succ n ih =>
    obtain ⟨y, s, rfl⟩ := exists_shift a
    have e : tm x * (tm y + (p : Ainf p) * s) = tm (x * y) + (p : Ainf p) * (tm x * s) := by
      rw [tiltTeichmuller_mul]; ring
    rw [e, digit_teichmuller_add_succ, digit_teichmuller_add_succ, ih]

theorem digit_p_mul_zero (b : Ainf p) : dg ((p : Ainf p) * b) 0 = 0 := by
  have := digit_teichmuller_add_zero (0 : Fl p) b
  rwa [show tm (0 : Fl p) = 0 from WittVector.teichmuller_zero p, zero_add] at this

theorem digit_p_mul_succ (b : Ainf p) (n : ℕ) : dg ((p : Ainf p) * b) (n + 1) = dg b n := by
  have := digit_teichmuller_add_succ (0 : Fl p) b n
  rwa [show tm (0 : Fl p) = 0 from WittVector.teichmuller_zero p, zero_add] at this

theorem digit_p_pow_mul_add (i : ℕ) (b : Ainf p) (n : ℕ) : dg ((p : Ainf p) ^ i * b) (n + i) = dg b n := by
  induction i generalizing b with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ← add_assoc, digit_p_mul_succ, ih]

theorem digit_p_pow_mul_of_lt {i n : ℕ} (b : Ainf p) (h : n < i) : dg ((p : Ainf p) ^ i * b) n = 0 := by
  have := (cong_iff (n := i) (a := (p : Ainf p) ^ i * b) (b := 0)).1 ⟨b, by simp⟩ n h
  rw [this, digit_zero₂]

theorem teichmuller_dvd_iff_dvd_digit (c : Fl p) (a : Ainf p) : tm c ∣ a ↔ ∀ n, c ∣ dg a n := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨b, rfl⟩ n
    rw [digit_teichmuller_mul₂]
    exact dvd_mul_right _ _
  · choose e he using h
    refine ⟨mkD e, ext_of_digit_eq fun n => ?_⟩
    rw [digit_teichmuller_mul₂, digit_mkD, he]

theorem norm_digit_add_le (a b : Ainf p) (n : ℕ) (M : ℝ)
    (ha : ∀ i ≤ n, nF (dg a i) ≤ M) (hb : ∀ i ≤ n, nF (dg b i) ≤ M) :
    nF (dg (a + b) n) ≤ M := by
  classical
  set S : Finset (Fl p) := (Finset.range (n + 1)).image (dg a) ∪ (Finset.range (n + 1)).image (dg b)
  have hS : S.Nonempty := ⟨dg a 0, Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.succ_pos n)))⟩
  obtain ⟨c, hc, hmax⟩ := S.exists_max_image nF hS
  have hcM : nF c ≤ M := by
    rcases Finset.mem_union.1 hc with h | h <;> obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    · exact ha i (by simpa [Nat.lt_succ_iff] using hi)
    · exact hb i (by simpa [Nat.lt_succ_iff] using hi)
  have key : ∀ f : ℕ → Fl p, (∀ i ≤ n, f i ∈ S) → tm c ∣ mkD fun i => if i ≤ n then f i else 0 := by
    intro f hf
    refine (teichmuller_dvd_iff_dvd_digit _ _).2 fun i => ?_
    rw [digit_mkD]
    split_ifs with h
    · exact (fl1.dvd _ _).2 (hmax _ (hf i h))
    · exact dvd_zero _
  have tr : ∀ f : Ainf p, (p : Ainf p) ^ (n + 1) ∣ f - mkD fun i => if i ≤ n then dg f i else 0 := by
    intro f
    refine cong_iff.2 fun i hi => ?_
    rw [digit_mkD, if_pos (by omega)]
  have h1 := key (dg a) fun i hi => Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have h2 := key (dg b) fun i hi => Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have h3 := (teichmuller_dvd_iff_dvd_digit _ _).1 (dvd_add h1 h2) n
  have h4 := cong_iff.1 (by
    have := dvd_add (tr a) (tr b)
    rwa [sub_add_sub_comm] at this) n (Nat.lt_succ_self n)
  rw [h4]
  exact ((fl1.dvd _ _).1 h3).trans hcM

theorem digit_sum_teichmuller_expansion (n : ℕ) (x : ℕ → Fl p) (b : Ainf p) (i : ℕ) (h : i < n) :
    dg (∑ k ∈ Finset.range n, tm (x k) * (p : Ainf p) ^ k + (p : Ainf p) ^ n * b) i = x i := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    have e : ∑ k ∈ Finset.range (n + 1), tm (x k) * (p : Ainf p) ^ k + (p : Ainf p) ^ (n + 1) * b =
        tm (x 0) + (p : Ainf p) * (∑ k ∈ Finset.range n, tm (x (k + 1)) * (p : Ainf p) ^ k +
          (p : Ainf p) ^ n * b) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum,
        Finset.sum_congr rfl fun k _ => show tm (x (k + 1)) * (p : Ainf p) ^ (k + 1) =
          (p : Ainf p) * (tm (x (k + 1)) * (p : Ainf p) ^ k) by ring]
      ring
    rw [e]
    cases i with
    | zero => exact digit_teichmuller_add_zero _ _
    | succ i => rw [digit_teichmuller_add_succ, ih (fun k => x (k + 1)) i (by omega)]

theorem exists_teichmuller_digit_expansion (a : Ainf p) (n : ℕ) : ∃ b,
    a = ∑ k ∈ Finset.range n, tm (dg a k) * (p : Ainf p) ^ k + (p : Ainf p) ^ n * b := by
  have h : (p : Ainf p) ^ n ∣ a - ∑ k ∈ Finset.range n, tm (dg a k) * (p : Ainf p) ^ k := by
    have := cong_iff (a := a) (b := ∑ k ∈ Finset.range n, tm (dg a k) * (p : Ainf p) ^ k +
      (p : Ainf p) ^ n * 0) (n := n)
    rw [mul_zero, add_zero] at this
    refine this.2 fun i hi => ?_
    have := digit_sum_teichmuller_expansion n (dg a) 0 i hi
    rw [mul_zero, add_zero] at this
    exact this.symm
  obtain ⟨b, hb⟩ := h
  exact ⟨b, by rw [← hb]; ring⟩

theorem digit_phi (a : Ainf p) (n : ℕ) : dg (φA a) n = dg a n ^ p := by
  refine digit_eq_of_pow_eq_coeff ?_
  rw [← pow_mul, mul_comm, pow_mul, digit_pow_eq_coeff]
  show _ = (WittVector.map (frobenius (Fl p) p) a).coeff n
  rw [WittVector.map_coeff]
  rfl

end PhiModuleTheory.C.AinfTeichmullerDigits
end
section

namespace PhiModuleTheory.C.AinfGaussNorm
open PadicHodge PhiModuleTheory.C.AinfTeichmullerDigits
variable {p : ℕ} [Fact p.Prime]

noncomputable def gN (ρ : ℝ) (a : Ainf p) : ℝ := ⨆ n, nF (dg a n) * ρ ^ n

section
variable {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
include h0 h1

theorem term_le (x : Fl p) (n : ℕ) : nF x * ρ ^ n ≤ 1 :=
  mul_le_one₀ (tiltNorm_le_one₃ _) (pow_nonneg h0.le _) (pow_le_one₀ h0.le h1.le)

theorem bdd (a : Ainf p) : BddAbove (Set.range fun n => nF (dg a n) * ρ ^ n) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact term_le h0 h1 _ _⟩

theorem norm_digit_mul_pow_le_gaussNorm (a : Ainf p) (n : ℕ) : nF (dg a n) * ρ ^ n ≤ gN ρ a :=
  le_ciSup (f := fun n => nF (dg a n) * ρ ^ n) (bdd h0 h1 a) n

omit h0 h1 in
theorem gN_le_of_digit_le {a : Ainf p} {C : ℝ} (h : ∀ n, nF (dg a n) * ρ ^ n ≤ C) : gN ρ a ≤ C :=
  ciSup_le h

theorem zero_le_gN (a : Ainf p) : 0 ≤ gN ρ a :=
  (mul_nonneg (tiltNorm_nonneg₄ _) (pow_nonneg h0.le _)).trans (norm_digit_mul_pow_le_gaussNorm h0 h1 a 0)

theorem gN_apply_le_one (a : Ainf p) : gN ρ a ≤ 1 := gN_le_of_digit_le fun _ => term_le h0 h1 _ _

theorem gN_eq_zero_iff (a : Ainf p) : gN ρ a = 0 ↔ a = 0 := by
  refine ⟨fun h => ext_of_digit_eq fun n => ?_, ?_⟩
  · have := norm_digit_mul_pow_le_gaussNorm h0 h1 a n
    rw [h] at this
    have h2 : nF (dg a n) ≤ 0 := by
      by_contra h3
      exact absurd this (not_le.2 (mul_pos (not_le.1 h3) (pow_pos h0 _)))
    rw [digit_zero₂]
    exact (tiltNorm_eq_zero_iff _).1 (le_antisymm h2 (tiltNorm_nonneg₄ _))
  · rintro rfl
    refine le_antisymm (gN_le_of_digit_le fun n => ?_) (zero_le_gN h0 h1 _)
    rw [digit_zero₂, tiltNorm_zero, zero_mul]

theorem gN_add_le_max (a b : Ainf p) : gN ρ (a + b) ≤ max (gN ρ a) (gN ρ b) := by
  refine gN_le_of_digit_le fun n => ?_
  have hp : 0 < ρ ^ n := pow_pos h0 _
  have aux : ∀ c : Ainf p, gN ρ c ≤ max (gN ρ a) (gN ρ b) → ∀ i ≤ n,
      nF (dg c i) ≤ max (gN ρ a) (gN ρ b) / ρ ^ n := by
    intro c hc i hi
    rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1.le hi) (tiltNorm_nonneg₄ _)).trans
      ((norm_digit_mul_pow_le_gaussNorm h0 h1 c i).trans hc)
  have := norm_digit_add_le a b n _ (aux a (le_max_left _ _)) (aux b (le_max_right _ _))
  rwa [le_div_iff₀ hp] at this

theorem gN_sum_le {ι : Type} (s : Finset ι) (f : ι → Ainf p) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k ∈ s, gN ρ (f k) ≤ C) : gN ρ (∑ k ∈ s, f k) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, (gN_eq_zero_iff h0 h1 _).2 rfl]
    exact hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (gN_add_le_max h0 h1 _ _).trans (max_le (h _ (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem gN_teichmuller_mul_pow_mul (x : Fl p) (i : ℕ) (a : Ainf p) :
    gN ρ (tm x * (p : Ainf p) ^ i * a) = nF x * ρ ^ i * gN ρ a := by
  have hc : 0 ≤ nF x * ρ ^ i := mul_nonneg (tiltNorm_nonneg₄ _) (pow_nonneg h0.le _)
  have hd : ∀ m, dg (tm x * (p : Ainf p) ^ i * a) (m + i) = x * dg a m := fun m => by
    rw [mul_assoc, digit_teichmuller_mul₂, digit_p_pow_mul_add]
  refine le_antisymm (gN_le_of_digit_le fun n => ?_) ?_
  · rcases lt_or_ge n i with h | h
    · rw [mul_assoc, digit_teichmuller_mul₂, digit_p_pow_mul_of_lt _ h, mul_zero, tiltNorm_zero, zero_mul]
      exact mul_nonneg hc (zero_le_gN h0 h1 _)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [hd, tiltNorm_mul₂, pow_add]
      calc nF x * nF (dg a m) * (ρ ^ m * ρ ^ i)
          = nF x * ρ ^ i * (nF (dg a m) * ρ ^ m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_digit_mul_pow_le_gaussNorm h0 h1 a m) hc
  · rw [gN, Real.mul_iSup_of_nonneg hc]
    refine ciSup_le fun m => ?_
    have := norm_digit_mul_pow_le_gaussNorm h0 h1 (tm x * (p : Ainf p) ^ i * a) (m + i)
    rw [hd, tiltNorm_mul₂, pow_add] at this
    calc nF x * ρ ^ i * (nF (dg a m) * ρ ^ m)
        = nF x * nF (dg a m) * (ρ ^ m * ρ ^ i) := by ring
      _ ≤ _ := this

theorem gN_one_eq_one : gN ρ (1 : Ainf p) = 1 := by
  refine le_antisymm (gN_apply_le_one h0 h1 _) ?_
  have := norm_digit_mul_pow_le_gaussNorm h0 h1 (1 : Ainf p) 0
  rwa [digit_eq_of_pow_eq_coeff (y := 1) (by simp), tiltNorm_one₃, pow_zero, one_mul] at this

theorem gN_mul_le (a b : Ainf p) : gN ρ (a * b) ≤ gN ρ a * gN ρ b := by
  refine gN_le_of_digit_le fun n => ?_
  obtain ⟨a', ha⟩ := exists_teichmuller_digit_expansion a (n + 1)
  obtain ⟨b', hb⟩ := exists_teichmuller_digit_expansion b (n + 1)
  set A := ∑ k ∈ Finset.range (n + 1), tm (dg a k) * (p : Ainf p) ^ k with hA
  set B := ∑ k ∈ Finset.range (n + 1), tm (dg b k) * (p : Ainf p) ^ k with hB
  have hc : dg (a * b) n = dg (A * B) n := by
    refine (cong_iff (n := n + 1)).1 ⟨A * b' + a' * B + (p : Ainf p) ^ (n + 1) * a' * b', ?_⟩ n (by omega)
    rw [ha, hb]
    ring
  have hn : 0 ≤ gN ρ a * gN ρ b := mul_nonneg (zero_le_gN h0 h1 _) (zero_le_gN h0 h1 _)
  have hAB : gN ρ (A * B) ≤ gN ρ a * gN ρ b := by
    rw [hA, hB, Finset.sum_mul_sum]
    refine gN_sum_le h0 h1 _ _ hn fun k _ => gN_sum_le h0 h1 _ _ hn fun l _ => ?_
    have e : tm (dg a k) * (p : Ainf p) ^ k * (tm (dg b l) * (p : Ainf p) ^ l) =
        tm (dg a k * dg b l) * (p : Ainf p) ^ (k + l) * 1 := by
      rw [tiltTeichmuller_mul, pow_add]; ring
    rw [e, gN_teichmuller_mul_pow_mul h0 h1, gN_one_eq_one h0 h1, tiltNorm_mul₂, pow_add]
    calc nF (dg a k) * nF (dg b l) * (ρ ^ k * ρ ^ l) * 1
        = (nF (dg a k) * ρ ^ k) * (nF (dg b l) * ρ ^ l) := by ring
      _ ≤ _ := mul_le_mul (norm_digit_mul_pow_le_gaussNorm h0 h1 a k) (norm_digit_mul_pow_le_gaussNorm h0 h1 b l)
          (mul_nonneg (tiltNorm_nonneg₄ _) (pow_nonneg h0.le _)) (zero_le_gN h0 h1 _)
  rw [hc]
  exact (norm_digit_mul_pow_le_gaussNorm h0 h1 _ n).trans hAB

theorem gN_neg_eq (a : Ainf p) : gN ρ (-a) = gN ρ a := by
  have aux : ∀ c : Ainf p, gN ρ (-c) ≤ gN ρ c := fun c => by
    have := gN_mul_le h0 h1 (-1) c
    rw [neg_one_mul] at this
    exact this.trans (mul_le_of_le_one_left (zero_le_gN h0 h1 _) (gN_apply_le_one h0 h1 _))
  refine le_antisymm (aux a) ?_
  simpa using aux (-a)

theorem gN_phi_eq_pow (a : Ainf p) : gN (ρ ^ p) (φA a) = gN ρ a ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have g0 : 0 < ρ ^ p := pow_pos h0 _
  have g1 : ρ ^ p < 1 := pow_lt_one₀ h0.le h1 hp
  have hd : ∀ n, nF (dg (φA a) n) * (ρ ^ p) ^ n = (nF (dg a n) * ρ ^ n) ^ p := fun n => by
    rw [digit_phi, tiltNorm_pow₃, mul_pow, ← pow_mul, ← pow_mul, mul_comm n]
  refine le_antisymm (gN_le_of_digit_le fun n => ?_) ?_
  · rw [hd]
    exact pow_le_pow_left₀ (mul_nonneg (tiltNorm_nonneg₄ _) (pow_nonneg h0.le _)) (norm_digit_mul_pow_le_gaussNorm h0 h1 a n) _
  · have hM := zero_le_gN g0 g1 (φA a)
    have : gN ρ a ≤ gN (ρ ^ p) (φA a) ^ ((p : ℝ)⁻¹) := gN_le_of_digit_le fun n => by
      have h2 := norm_digit_mul_pow_le_gaussNorm g0 g1 (φA a) n
      rw [hd] at h2
      have h3 := Real.rpow_le_rpow (pow_nonneg (mul_nonneg (tiltNorm_nonneg₄ _) (pow_nonneg h0.le _)) p) h2
        (inv_nonneg.2 (Nat.cast_nonneg p))
      rwa [Real.pow_rpow_inv_natCast (mul_nonneg (tiltNorm_nonneg₄ _) (pow_nonneg h0.le _)) hp] at h3
    have h4 := pow_le_pow_left₀ (zero_le_gN h0 h1 a) this p
    rwa [Real.rpow_inv_natCast_pow hM hp] at h4

end

end PhiModuleTheory.C.AinfGaussNorm

namespace PhiModuleTheory.C
open PadicHodge PhiModuleTheory.C.AinfTeichmullerDigits PhiModuleTheory.C.AinfGaussNorm

theorem tNorm (p : ℕ) [Fact p.Prime] : T.AinfGaussNormTheorem p := ⟨gN, {
  nonneg := fun _ a h0 h1 => ⟨zero_le_gN h0 h1 a, gN_apply_le_one h0 h1 a⟩
  zero := fun _ a h0 h1 => gN_eq_zero_iff h0 h1 a
  neg := fun _ a h0 h1 => gN_neg_eq h0 h1 a
  add := fun _ a b h0 h1 => gN_add_le_max h0 h1 a b
  mul := fun _ a b h0 h1 => gN_mul_le h0 h1 a b
  trm := fun _ x i a h0 h1 => gN_teichmuller_mul_pow_mul h0 h1 x i a
  one := fun _ h0 h1 => gN_one_eq_one h0 h1
  phi := fun _ a h0 h1 => gN_phi_eq_pow h0 h1 a
  orth := fun ρ n x b i h0 h1 hi => by
    have := norm_digit_mul_pow_le_gaussNorm h0 h1 (∑ k ∈ Finset.range n, PadicHodge.tm (x k) * (p : Ainf p) ^ k + (p : Ainf p) ^ n * b) i
    rwa [digit_sum_teichmuller_expansion n x b i hi] at this
  dig := fun a => ⟨dg a, exists_teichmuller_digit_expansion a⟩
  existsDigitZero := fun n c s => by
    refine (p_dvd_iff _).2 ?_
    rw [map_sub, map_sum, coeffZero_teichmuller, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_intCast, coeffZero_teichmuller] }⟩

end PhiModuleTheory.C
end
section

open Polynomial

namespace PhiModuleTheory.C.TiltFractionField
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem map_ne {b : Fl p} (h : b ≠ 0) : algebraMap (Fl p) (Cfl p) b ≠ 0 := fun e =>
  h (IsFractionRing.injective (Fl p) (Cfl p) (by rw [e, map_zero]))

theorem exists_frac (x : Cfl p) : ∃ a b : Fl p, b ≠ 0 ∧
    algebraMap (Fl p) (Cfl p) a / algebraMap (Fl p) (Cfl p) b = x := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := Fl p) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h⟩

noncomputable def vF (x : Cfl p) : ℝ :=
  nF (Classical.choose (exists_frac x)) /
    nF (Classical.choose (Classical.choose_spec (exists_frac x)))

theorem tiltNorm_ne_zero {b : Fl p} (h : b ≠ 0) : nF b ≠ 0 := fun e => h ((fl1.zero b).1 e)

theorem fractionNorm_eq_div {x : Cfl p} {a b : Fl p} (hb : b ≠ 0)
    (h : algebraMap (Fl p) (Cfl p) a / algebraMap (Fl p) (Cfl p) b = x) :
    vF x = nF a / nF b := by
  subst h
  obtain ⟨hd, hc⟩ := Classical.choose_spec (Classical.choose_spec (exists_frac
    (algebraMap (Fl p) (Cfl p) a / algebraMap (Fl p) (Cfl p) b)))
  rw [vF]
  set c := Classical.choose (exists_frac (algebraMap (Fl p) (Cfl p) a / algebraMap (Fl p) (Cfl p) b))
  set d := Classical.choose (Classical.choose_spec (exists_frac
    (algebraMap (Fl p) (Cfl p) a / algebraMap (Fl p) (Cfl p) b)))
  rw [div_eq_div_iff (map_ne hd) (map_ne hb), ← map_mul, ← map_mul] at hc
  have e := IsFractionRing.injective (Fl p) (Cfl p) hc
  rw [div_eq_div_iff (tiltNorm_ne_zero hd) (tiltNorm_ne_zero hb), ← fl1.mul, ← fl1.mul]
  exact congrArg nF e

theorem fractionNorm_algebraMap (a : Fl p) : vF (algebraMap (Fl p) (Cfl p) a) = nF a := by
  rw [fractionNorm_eq_div (a := a) (b := 1) one_ne_zero (by simp), tiltNorm_one₃, div_one]

theorem fractionNorm_add_le_max (x y : Cfl p) : vF (x + y) ≤ max (vF x) (vF y) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac x
  obtain ⟨c, d, hd, rfl⟩ := exists_frac y
  rw [fractionNorm_eq_div (x := _ + _) (a := a * d + b * c) (b := b * d) (mul_ne_zero hb hd)
      (by rw [div_add_div _ _ (map_ne hb) (map_ne hd)]; simp only [map_add, map_mul]),
    fractionNorm_eq_div hb rfl, fractionNorm_eq_div hd rfl]
  have hb' : 0 < nF b := lt_of_le_of_ne (tiltNorm_nonneg₄ _) (tiltNorm_ne_zero hb).symm
  have hd' : 0 < nF d := lt_of_le_of_ne (tiltNorm_nonneg₄ _) (tiltNorm_ne_zero hd).symm
  rw [fl1.mul b d, div_le_iff₀ (mul_pos hb' hd')]
  refine (fl1.add _ _).trans (max_le ?_ ?_)
  · rw [fl1.mul]
    calc nF a * nF d = nF a / nF b * (nF b * nF d) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hb' hd').le
  · rw [fl1.mul]
    calc nF b * nF c = nF c / nF d * (nF b * nF d) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos hb' hd').le

variable (p) in
noncomputable def av : AbsoluteValue (Cfl p) ℝ where
  toFun := vF
  map_mul' x y := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac x
    obtain ⟨c, d, hd, rfl⟩ := exists_frac y
    rw [fractionNorm_eq_div (x := _ * _) (a := a * c) (b := b * d) (mul_ne_zero hb hd)
      (by simp only [map_mul]; rw [div_mul_div_comm]), fractionNorm_eq_div hb rfl, fractionNorm_eq_div hd rfl, fl1.mul, fl1.mul,
      div_mul_div_comm]
  nonneg' x := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac x
    rw [fractionNorm_eq_div hb rfl]
    exact div_nonneg (tiltNorm_nonneg₄ _) (tiltNorm_nonneg₄ _)
  eq_zero' x := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac x
    rw [fractionNorm_eq_div hb rfl, div_eq_zero_iff, div_eq_zero_iff, fl1.zero, fl1.zero]
    simp [hb, map_ne hb]
  add_le' x y := by
    have h0 : ∀ z : Cfl p, 0 ≤ vF z := fun z => by
      obtain ⟨a, b, hb, rfl⟩ := exists_frac z
      rw [fractionNorm_eq_div hb rfl]
      exact div_nonneg (tiltNorm_nonneg₄ _) (tiltNorm_nonneg₄ _)
    exact (fractionNorm_add_le_max x y).trans (max_le (le_add_of_nonneg_right (h0 _)) (le_add_of_nonneg_left (h0 _)))

theorem alg_closed : IsAlgClosed (Cfl p) := by
  refine IsAlgClosed.of_exists_root _ fun P hP hirr => ?_
  have hn : 0 < P.natDegree := hirr.natDegree_pos
  obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (Fl p)) (P.coeffs : Finset (Cfl p))
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  set s := algebraMap (Fl p) (Cfl p) b with hs
  have hs0 : s ≠ 0 := map_ne hb0
  have hl : P.scaleRoots s ∈ Polynomial.lifts (algebraMap (Fl p) (Cfl p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    by_cases hc : P.coeff i = 0
    · exact ⟨0, by rw [hc, zero_mul, map_zero]⟩
    have hle := Polynomial.le_natDegree_of_ne_zero hc
    rcases hle.eq_or_lt with he | hlt
    · exact ⟨1, by rw [he, hP.coeff_natDegree, Nat.sub_self, pow_zero, one_mul, map_one]⟩
    obtain ⟨m, hm⟩ : ∃ m, P.natDegree - i = m + 1 := ⟨P.natDegree - i - 1, by omega⟩
    obtain ⟨y, hy⟩ := hint _ (Polynomial.coeff_mem_coeffs hc)
    refine ⟨y * b ^ m, ?_⟩
    rw [map_mul, hy, hm, map_pow, Algebra.smul_def, pow_succ]
    show s * _ * s ^ m = _
    ring
  obtain ⟨Q, hQ, hd, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl
    ((Polynomial.monic_scaleRoots_iff s).2 hP)
  obtain ⟨x, hx⟩ := fl1.root Q hm (by rw [hd, Polynomial.natDegree_scaleRoots]; exact hn)
  refine ⟨algebraMap (Fl p) (Cfl p) x / s, ?_⟩
  have h1 := Polynomial.scaleRoots_eval_mul P (algebraMap (Fl p) (Cfl p) x / s) s
  have h2 : (Q.map (algebraMap (Fl p) (Cfl p))).eval (algebraMap (Fl p) (Cfl p) x) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.IsRoot.def.1 hx, map_zero]
  rw [mul_div_cancel₀ _ hs0, ← hQ, h2] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hs0)

variable (p) in
noncomputable abbrev nf : NontriviallyNormedField (Cfl p) :=
  { (av p).toNormedField with
    non_trivial := ⟨algebraMap (Fl p) (Cfl p) 1 / algebraMap (Fl p) (Cfl p) (pb p), by
      show 1 < vF _
      rw [fractionNorm_eq_div pFlat_ne_zero₇ rfl, tiltNorm_one₃, tiltNorm_pFlat₄]
      exact (one_lt_div norm_p_padicComplex_pos).2 norm_p_lt⟩ }

end PhiModuleTheory.C.TiltFractionField

namespace PhiModuleTheory.C
open PadicHodge PhiModuleTheory.C.TiltFractionField

theorem tTilt (p : ℕ) [Fact p.Prime] : T.TTilt p := by
  let N := nf p
  refine ⟨Cfl p, N, ?_, ?_, ?_, algebraMap (Fl p) (Cfl p), ?_, ?_⟩
  · exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fractionNorm_add_le_max
  · exact alg_closed
  · infer_instance
  · intro x
    exact fractionNorm_algebraMap x
  · intro y hy
    obtain ⟨a, b, hb, rfl⟩ := exists_frac y
    have h : vF _ ≤ 1 := hy
    rw [fractionNorm_eq_div hb rfl, div_le_one (lt_of_le_of_ne (tiltNorm_nonneg₄ _) (tiltNorm_ne_zero hb).symm)] at h
    obtain ⟨c, rfl⟩ := (fl1.dvd _ _).2 h
    exact ⟨c, by rw [map_mul, mul_div_cancel_left₀ _ (map_ne hb)]⟩

end PhiModuleTheory.C
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C
noncomputable section

namespace ExtensionIndexTransport
variable {p : ℕ} {F : Type} [NormedField F] {A A' : AnnulusRings p F} {m : ℕ}

def stretch (_hm : 0 < m) (x : ℤ →₀ F) : ℤ →₀ F :=
  x.mapDomain fun i => (m : ℤ) * i

theorem mul_inj (hm : 0 < m) : Function.Injective fun i : ℤ => (m : ℤ) * i := by
  intro a b h
  have : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  exact mul_left_cancel₀ this h

theorem stretch_mul (hm : 0 < m) (x : ℤ →₀ F) (k : ℤ) : stretch hm x ((m : ℤ) * k) = x k :=
  Finsupp.mapDomain_apply_of_injective (mul_inj hm) x k

theorem stretch_of_ne (hm : 0 < m) (x : ℤ →₀ F) (n : ℤ) (h : stretch hm x n ≠ 0) :
    ∃ k, n = (m : ℤ) * k := by
  by_contra hc
  push Not at hc
  apply h
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k, rfl⟩
  exact hc k rfl

theorem beta_pi (X : RootExtensionData A A' m) (i : ℤ) :
    X.β ((A.π ^ i : A.Bˣ) : A.B) = ((A'.π ^ ((m : ℤ) * i) : A'.Bˣ) : A'.B) := by
  have h0 : Units.map (X.β : A.B →* A'.B) A.π = A'.π ^ m := by
    ext
    simpa using X.π
  have h1 : Units.map (X.β : A.B →* A'.B) (A.π ^ i) = A'.π ^ ((m : ℤ) * i) := by
    rw [map_zpow, h0, zpow_mul, zpow_natCast]
  exact congrArg Units.val h1

theorem rootExtension_map_digitSum (X : RootExtensionData A A' m) (x : ℤ →₀ F) :
    X.β (A.ds x) = A'.ds (stretch X.hm x) := by
  unfold AnnulusRings.ds teichmullerDigitSum stretch
  rw [Finsupp.sum_mapDomain_index_inj (mul_inj X.hm), Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, X.tm, beta_pi]

theorem rad_pow (X : RootExtensionData A A' m) (k : ℤ) :
    (A'.ρ ^ p) ^ ((m : ℤ) * k) = (A.ρ ^ p) ^ k := by
  rw [zpow_mul, ← X.hρ]
  congr 1
  rw [zpow_natCast, ← pow_mul, ← pow_mul, mul_comm]

theorem rad_pos' : 0 < A'.ρ ^ p := pow_pos A'.ρ0 p

theorem index1 (hA : A.Side A.a1 (A.ρ ^ p)) (hA' : A'.Side A'.a1 (A'.ρ ^ p))
    (X : RootExtensionData A A' m) (f : A.B1) (hf : f ≠ 0) :
    A'.lo1 (X.β1 f) = m * A.lo1 f ∧ A'.hi1 (X.β1 f) = m * A.hi1 f := by
  have hf0 : 0 < ‖f‖ := norm_pos_iff.mpr hf
  obtain ⟨x, hx⟩ := A.dense1 f ‖f‖ hf0
  have hn : ‖f‖ = ‖X.β1 f‖ := (X.n1 f).symm
  have hx' : ‖X.β1 f - A'.a1 (A'.ds (stretch X.hm x))‖ < ‖X.β1 f‖ := by
    rw [← rootExtension_map_digitSum, X.a1, ← map_sub, X.n1, X.n1]
    exact hx
  have hxA : ‖f - A.a1 (A.ds x)‖ < ‖f‖ := hx
  obtain ⟨s1, s2, s3⟩ := hA.spec f x hxA
  obtain ⟨t1, t2, t3⟩ := hA'.spec (X.β1 f) _ hx'
  have back : ∀ n, ‖stretch X.hm x n‖ * (A'.ρ ^ p) ^ n = ‖X.β1 f‖ →
      ∃ k, n = (m : ℤ) * k ∧ ‖x k‖ * (A.ρ ^ p) ^ k = ‖f‖ := by
    intro n hn'
    have hne : stretch X.hm x n ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_mul, ← hn] at hn'
      exact hf0.ne hn'
    obtain ⟨k, rfl⟩ := stretch_of_ne X.hm x n hne
    refine ⟨k, rfl, ?_⟩
    rw [stretch_mul, rad_pow X, ← hn] at hn'
    exact hn'
  have fwd : ∀ k, ‖x k‖ * (A.ρ ^ p) ^ k = ‖f‖ →
      ‖stretch X.hm x ((m : ℤ) * k)‖ * (A'.ρ ^ p) ^ ((m : ℤ) * k) = ‖X.β1 f‖ := by
    intro k hk
    rw [stretch_mul, rad_pow X, ← hn]
    exact hk
  have hm0 : (0 : ℤ) < m := by exact_mod_cast X.hm
  obtain ⟨k1, e1, d1⟩ := back _ t1
  obtain ⟨k2, e2, d2⟩ := back _ t2
  have l1 := (s3 k1 d1).1
  have l2 := (s3 k2 d2).2
  have u1 := (t3 _ (fwd _ s1)).1
  have u2 := (t3 _ (fwd _ s2)).2
  have g1 : A'.lo A'.a1 (A'.ρ ^ p) (X.β1 f) = m * A.lo A.a1 (A.ρ ^ p) f := by
    apply le_antisymm u1
    rw [e1]
    exact mul_le_mul_of_nonneg_left l1 hm0.le
  have g2 : A'.hi A'.a1 (A'.ρ ^ p) (X.β1 f) = m * A.hi A.a1 (A.ρ ^ p) f := by
    apply le_antisymm _ u2
    rw [e2]
    exact mul_le_mul_of_nonneg_left l2 hm0.le
  exact ⟨g1, g2⟩

def identityRootExtension (A : AnnulusRings p F) : RootExtensionData A A 1 where
  hm := one_pos
  β := RingHom.id _
  β1 := RingHom.id _
  β2 := RingHom.id _
  he := (mul_one _).symm
  hρ := pow_one _
  a1 _ := rfl
  a2 _ := rfl
  φ _ := rfl
  tm _ := rfl
  π := (pow_one _).symm
  n1 _ := rfl
  n2 _ := rfl
  bij := by
    constructor
    · intro a b h
      funext j
      have : j = 0 := Subsingleton.elim _ _
      subst this
      simpa using h
    · intro y
      exact ⟨fun _ => y, by simp⟩
  bij1 := by
    constructor
    · intro a b h
      funext j
      have : j = 0 := Subsingleton.elim _ _
      subst this
      simpa using h
    · intro y
      exact ⟨fun _ => y, by simp⟩
  bij2 := by
    constructor
    · intro a b h
      funext j
      have : j = 0 := Subsingleton.elim _ _
      subst this
      simpa using h
    · intro y
      exact ⟨fun _ => y, by simp⟩
  co1 b i := by
    have : i = 0 := Subsingleton.elim _ _
    subst this
    simp
  co2 b i := by
    have : i = 0 := Subsingleton.elim _ _
    subst this
    simp
end ExtensionIndexTransport

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tExtI (h1 : T.AnnulusIndexTheory p F) : T.RootExtensionIndices p F := fun A A' _ X f hf =>
  ExtensionIndexTransport.index1 (h1 A).s1 (h1 A').s1 X f hf

theorem tExtR : T.RootExtensionRefl p F := fun A => ⟨ExtensionIndexTransport.identityRootExtension A⟩

end
end PhiModuleTheory.C
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C
noncomputable section

namespace ExtensionComposition

section ring
variable {R0 R1 R2 : Type} [CommRing R0] [CommRing R1] [CommRing R2]
  (f : R0 →+* R1) (g : R1 →+* R2) (u : R1) (v : R2) {m n : ℕ}

theorem sum_split (huv : g u = v ^ n) (b : Fin (m * n) → R0) :
    ∑ k, (g.comp f) (b k) * v ^ (k : ℕ) =
      ∑ j', g (∑ j, f (b (finProdFinEquiv (j, j'))) * u ^ (j : ℕ)) * v ^ (j' : ℕ) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, huv, finProdFinEquiv_apply_val, pow_add, pow_mul]
  simp only [RingHom.comp_apply]
  ring

theorem bij_comp (huv : g u = v ^ n)
    (hX : Function.Bijective fun b : Fin m → R0 => ∑ j, f (b j) * u ^ (j : ℕ))
    (hY : Function.Bijective fun b : Fin n → R1 => ∑ j, g (b j) * v ^ (j : ℕ)) :
    Function.Bijective fun b : Fin (m * n) → R0 => ∑ k, (g.comp f) (b k) * v ^ (k : ℕ) := by
  constructor
  · intro b b' h
    simp only [sum_split f g u v huv] at h
    have h1 := hY.1 h
    funext k
    obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective k
    have h2 := hX.1 (congrFun h1 j')
    exact congrFun h2 j
  · intro y
    obtain ⟨c, hc⟩ := hY.2 y
    choose b hb using fun j' => hX.2 (c j')
    refine ⟨fun k => b (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1, ?_⟩
    simp only [sum_split f g u v huv, Equiv.symm_apply_apply]
    rw [← hc]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← hb j']
end ring

section norm
variable {R0 R1 R2 : Type} [NormedCommRing R0] [NormedCommRing R1] [NormedCommRing R2]
  (f : R0 →+* R1) (g : R1 →+* R2) (u : R1) (v : R2) {m n : ℕ}

theorem co_comp (huv : g u = v ^ n) (r s : ℝ) (hs : 0 ≤ s) (hr : s ^ n = r)
    (hX : ∀ (b : Fin m → R0) (i : Fin m), ‖b i‖ * r ^ (i : ℕ) ≤ ‖∑ j, f (b j) * u ^ (j : ℕ)‖)
    (hY : ∀ (b : Fin n → R1) (i : Fin n), ‖b i‖ * s ^ (i : ℕ) ≤ ‖∑ j, g (b j) * v ^ (j : ℕ)‖)
    (b : Fin (m * n) → R0) (k : Fin (m * n)) :
    ‖b k‖ * s ^ (k : ℕ) ≤ ‖∑ k, (g.comp f) (b k) * v ^ (k : ℕ)‖ := by
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [sum_split f g u v huv]
  refine le_trans ?_ (hY _ j')
  have h1 := hX (fun j => b (finProdFinEquiv (j, j'))) j
  have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hs (j' : ℕ))
  refine le_trans (le_of_eq ?_) h2
  rw [finProdFinEquiv_apply_val, pow_add, pow_mul, hr]
  ring
end norm

variable {p : ℕ} {F : Type} [NormedField F] {A A' A'' : AnnulusRings p F} {m m' : ℕ}

def compositeRootExtension (X : RootExtensionData A A' m) (Y : RootExtensionData A' A'' m') : RootExtensionData A A'' (m * m') where
  hm := Nat.mul_pos X.hm Y.hm
  β := Y.β.comp X.β
  β1 := Y.β1.comp X.β1
  β2 := Y.β2.comp X.β2
  he := by rw [Y.he, X.he, mul_assoc]
  hρ := by rw [pow_mul', Y.hρ, X.hρ]
  a1 f := by simp only [RingHom.comp_apply, Y.a1, X.a1]
  a2 f := by simp only [RingHom.comp_apply, Y.a2, X.a2]
  φ f := by simp only [RingHom.comp_apply, Y.φ, X.φ]
  tm x := by simp only [RingHom.comp_apply, X.tm, Y.tm]
  π := by
    simp only [RingHom.comp_apply, X.π, map_pow, Y.π]
    rw [← pow_mul, mul_comm]
  n1 f := by simp only [RingHom.comp_apply, Y.n1, X.n1]
  n2 f := by simp only [RingHom.comp_apply, Y.n2, X.n2]
  bij := bij_comp X.β Y.β (A'.π : A'.B) (A''.π : A''.B) Y.π X.bij Y.bij
  bij1 := bij_comp X.β1 Y.β1 (A'.a1 A'.π) (A''.a1 A''.π)
    (by rw [← Y.a1, Y.π, map_pow]) X.bij1 Y.bij1
  bij2 := bij_comp X.β2 Y.β2 (A'.a2 A'.π) (A''.a2 A''.π)
    (by rw [← Y.a2, Y.π, map_pow]) X.bij2 Y.bij2
  co1 b i := co_comp X.β1 Y.β1 (A'.a1 A'.π) (A''.a1 A''.π) (by rw [← Y.a1, Y.π, map_pow])
    (A'.ρ ^ p) (A''.ρ ^ p) (pow_nonneg A''.ρ0.le p)
    (by rw [← pow_mul, mul_comm, pow_mul, Y.hρ]) X.co1 Y.co1 b i
  co2 b i := co_comp X.β2 Y.β2 (A'.a2 A'.π) (A''.a2 A''.π) (by rw [← Y.a2, Y.π, map_pow])
    A'.ρ A''.ρ A''.ρ0.le Y.hρ X.co2 Y.co2 b i
end ExtensionComposition

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tExtT : T.RootExtensionTrans p F :=
  fun _ _ _ _ _ X Y => ⟨ExtensionComposition.compositeRootExtension X Y, rfl, rfl, rfl⟩

end
end PhiModuleTheory.C
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C
noncomputable section

namespace PushforwardDeterminant
variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F} {m : ℕ}

def sg (hm : 0 < m) (c : ℤ) (i : Fin m) : Fin m :=
  ⟨(((i : ℤ) - c) % m).toNat, by
    have h0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have h1 := Int.emod_nonneg ((i : ℤ) - c) h0
    have h2 := Int.emod_lt_of_pos ((i : ℤ) - c) (by exact_mod_cast hm : (0 : ℤ) < m)
    omega⟩

def qt (m : ℕ) (c : ℤ) (i : Fin m) : ℤ := ((i : ℤ) - c) / m

theorem cyclicShift_val₂ (hm : 0 < m) (c : ℤ) (i : Fin m) : (((sg hm c i : Fin m) : ℕ) : ℤ) = ((i : ℤ) - c) % m := by
  have h0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 := Int.emod_nonneg ((i : ℤ) - c) h0
  simp only [sg]
  omega

theorem sub_eq_mul_quot_add_cyclicShift (hm : 0 < m) (c : ℤ) (i : Fin m) :
    (i : ℤ) - c = m * qt m c i + ((sg hm c i : Fin m) : ℕ) := by
  rw [cyclicShift_val₂, qt]
  exact (Int.mul_ediv_add_emod _ _).symm

theorem cyclicShift_injective (hm : 0 < m) (c : ℤ) : Function.Injective (sg hm c) := by
  intro a b h
  have h1 : ((a : ℤ) - c) % m = ((b : ℤ) - c) % m := by
    rw [← cyclicShift_val₂ hm, ← cyclicShift_val₂ hm, h]
  have h2 : (m : ℤ) ∣ ((a : ℤ) - c) - ((b : ℤ) - c) := Int.ModEq.dvd h1.symm
  have h3 : (m : ℤ) ∣ (a : ℤ) - b := by simpa using h2
  have ha := a.isLt
  have hb := b.isLt
  have h4 : (a : ℤ) - b = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h3
    rw [abs_lt]
    omega
  ext
  omega

def sgP (hm : 0 < m) (c : ℤ) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (sg hm c) (Finite.injective_iff_bijective.mp (cyclicShift_injective hm c))

theorem cyclicShiftPerm_apply (hm : 0 < m) (c : ℤ) (i : Fin m) : sgP hm c i = sg hm c i := rfl

theorem push_apply (hm : 0 < m) (c : ℤ) (i j : Fin m) :
    A.push m c i j = if sg hm c i = j then A.pw (qt m c i) else 0 := by
  simp only [AnnulusRings.push, Matrix.of_apply, qt]
  by_cases h : sg hm c i = j
  · rw [if_pos h, if_pos]
    rw [← cyclicShift_val₂ hm, h]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    ext
    have := cyclicShift_val₂ hm c i
    omega

theorem iter_val (hm : 0 < m) (c : ℤ) (j : Fin m) (l : ℕ) :
    ((((sg hm c)^[l] j : Fin m) : ℕ) : ℤ) = ((j : ℤ) - l * c) % m := by
  induction l with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, sub_zero]
    rw [Int.emod_eq_of_lt (by omega) (by have := j.isLt; omega)]
  | succ l ih =>
    rw [Function.iterate_succ_apply', cyclicShift_val₂, ih, Int.emod_sub_emod]
    congr 1
    push_cast
    ring

theorem iter_m (hm : 0 < m) (c : ℤ) (j : Fin m) : (sg hm c)^[m] j = j := by
  ext
  have h := iter_val hm c j m
  have h1 : ((j : ℤ) - m * c) % m = j := by
    rw [Int.sub_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by have := j.isLt; omega)
  rw [h1] at h
  exact_mod_cast h

theorem sum_quot_iterate_cyclicShift (hm : 0 < m) (c : ℤ) (j : Fin m) :
    ∑ l ∈ Finset.range m, qt m c ((sg hm c)^[l] j) = -c := by
  have h0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  apply mul_left_cancel₀ h0
  rw [Finset.mul_sum]
  have h1 : ∀ l ∈ Finset.range m, (m : ℤ) * qt m c ((sg hm c)^[l] j) =
      (((sg hm c)^[l] j : Fin m) : ℤ) - (((sg hm c)^[l + 1] j : Fin m) : ℤ) - c := by
    intro l _
    have := sub_eq_mul_quot_add_cyclicShift hm c ((sg hm c)^[l] j)
    rw [Function.iterate_succ_apply']
    linarith
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun l => (((sg hm c)^[l] j : Fin m) : ℤ))]
  simp [iter_m hm c j]

theorem sum_shiftQuot_eq_neg (hm : 0 < m) (c : ℤ) : ∑ i, qt m c i = -c := by
  have h0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  apply mul_left_cancel₀ h0
  rw [Finset.mul_sum]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)), (m : ℤ) * qt m c i =
      (i : ℤ) - (((sgP hm c i : Fin m) : ℕ) : ℤ) - c := by
    intro i _
    have := sub_eq_mul_quot_add_cyclicShift hm c i
    rw [cyclicShiftPerm_apply]
    linarith
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp (sgP hm c) (fun i : Fin m => ((i : ℕ) : ℤ))]
  simp

theorem uniformizerPow_zero₃ : A.pw 0 = 1 := by
  simp [AnnulusRings.pw]

theorem uniformizerPow_add₃ (a b : ℤ) : A.pw (a + b) = A.pw a * A.pw b := by
  simp only [AnnulusRings.pw, zpow_add, Units.val_mul, map_mul]

theorem prod_uniformizerPow {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, A.pw (f i) = A.pw (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [uniformizerPow_zero₃]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, uniformizerPow_add₃]

theorem isUnit_uniformizerPow₂ (k : ℤ) : IsUnit (A.pw k) :=
  (Units.isUnit (A.π ^ k)).map A.a1

theorem uniformizerPow_ne_zero (hI : A.HasIndexTheory) (k : ℤ) : A.pw k ≠ 0 := by
  have := hI.dom1
  exact (isUnit_uniformizerPow₂ k).ne_zero

theorem digitTerm_one (k : ℤ) : A.trm 1 k = ((A.π ^ k : A.Bˣ) : A.B) := by
  simp [AnnulusRings.trm]

theorem lowIndex_uniformizerPow (hI : A.HasIndexTheory) (k : ℤ) : A.lo1 (A.pw k) = k := by
  have := (hI.s1.trm 1 k one_ne_zero).1
  rwa [digitTerm_one] at this

theorem push_eq (hm : 0 < m) (c : ℤ) :
    A.push m c = Matrix.diagonal (fun i => A.pw (qt m c i)) * (sgP hm c).permMatrix A.B1 := by
  ext i j
  rw [Matrix.diagonal_mul, push_apply hm]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, cyclicShiftPerm_apply]
  split_ifs <;> simp_all

theorem det_push (hm : 0 < m) (c : ℤ) :
    (A.push m c).det = ((Equiv.Perm.sign (sgP hm c) : ℤˣ) : A.B1) * A.pw (-c) := by
  rw [push_eq hm, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation, prod_uniformizerPow,
    sum_shiftQuot_eq_neg hm, mul_comm]

theorem push_det (hI : A.HasIndexTheory) (hm : 0 < m) (c : ℤ) :
    IsUnit (A.push m c).det ∧ A.phiModuleDegree (A.push m c) = c := by
  have := hI.dom1
  rw [AnnulusRings.phiModuleDegree, det_push hm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (sgP hm c)) with h | h
  · simp only [h, Units.val_one, Int.cast_one, one_mul]
    exact ⟨isUnit_uniformizerPow₂ _, by rw [lowIndex_uniformizerPow hI]; ring⟩
  · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    refine ⟨(isUnit_uniformizerPow₂ _).neg, ?_⟩
    have h1 : A.lo1 (-A.pw (-c)) = A.lo1 (A.pw (-c)) := (hI.s1.neg _).1
    rw [h1, lowIndex_uniformizerPow hI]
    ring

end PushforwardDeterminant
end
end PhiModuleTheory.C
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C
noncomputable section

namespace PushforwardBaseChange₂
open PushforwardDeterminant
variable {p : ℕ} {F : Type} [NormedField F] {A A' : AnnulusRings p F} {m : ℕ}

theorem rootExtension_map_uniformizerPow (X : RootExtensionData A A' m) (k : ℤ) : X.β1 (A.pw k) = A'.pw ((m : ℤ) * k) := by
  rw [AnnulusRings.pw, ← X.a1, ExtensionIndexTransport.beta_pi, AnnulusRings.pw]

theorem frobenius_rootExtension_map (X : RootExtensionData A A' m) (f : A.B) : A'.fa (X.β f) = X.β1 (A.fa f) := by
  show A'.φ (A'.a2 (X.β f)) = X.β1 (A.φ (A.a2 f))
  rw [X.a2, X.φ]

theorem frobenius_uniformizer₂ : A'.fa (A'.π : A'.B) = A'.a1 A'.π := A'.φπ

theorem uniformizerPow_natCast (k : ℕ) : A'.pw (k : ℤ) = A'.a1 A'.π ^ k := by
  simp [AnnulusRings.pw]

theorem a1_coord (X : RootExtensionData A A' m) {ι : Type} [Fintype ι] (b : ι → A.B) (e : ι → ℕ) :
    A'.a1 (∑ j, X.β (b j) * (A'.π : A'.B) ^ e j) =
      ∑ j, X.β1 (A.a1 (b j)) * A'.pw (e j : ℤ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, X.a1, uniformizerPow_natCast]

theorem frobenius_sum_coord (X : RootExtensionData A A' m) {ι : Type} [Fintype ι] (b : ι → A.B) (e : ι → ℕ) :
    A'.fa (∑ j, X.β (b j) * (A'.π : A'.B) ^ e j) =
      ∑ j, X.β1 (A.fa (b j)) * A'.pw (e j : ℤ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, frobenius_rootExtension_map, frobenius_uniformizer₂, uniformizerPow_natCast]

theorem vec_push (X : RootExtensionData A A' m) (c : ℤ) (v : Fin m → A.B1) :
    ∑ j, X.β1 ((v ᵥ* A.push m c) j) * A'.pw ((j : ℕ) : ℤ) =
      A'.pw (-c) * ∑ k, X.β1 (v k) * A'.pw ((k : ℕ) : ℤ) := by
  have hm := X.hm
  have h1 : ∀ k : Fin m, ∑ j, X.β1 (v k * A.push m c k j) * A'.pw ((j : ℕ) : ℤ) =
      A'.pw (-c) * (X.β1 (v k) * A'.pw ((k : ℕ) : ℤ)) := by
    intro k
    rw [Finset.sum_eq_single (sg hm c k)]
    · rw [push_apply hm, if_pos rfl, map_mul, rootExtension_map_uniformizerPow]
      have : A'.pw ((m : ℤ) * qt m c k) * A'.pw (((sg hm c k : Fin m) : ℕ) : ℤ) =
          A'.pw (-c) * A'.pw ((k : ℕ) : ℤ) := by
        rw [← uniformizerPow_add₃, ← uniformizerPow_add₃, ← sub_eq_mul_quot_add_cyclicShift hm]
        congr 1
        ring
      rw [mul_assoc, this]
      ring
    · intro j _ hj
      rw [push_apply hm, if_neg (Ne.symm hj), mul_zero, map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.vecMul, dotProduct, map_sum, Finset.sum_mul]

theorem push_vec (X : RootExtensionData A A' m) (c : ℤ) (w : Fin m → A.B1) :
    ∑ i, X.β1 ((A.push m c *ᵥ w) i) * A'.pw ((((m - 1 - (i : ℕ)) : ℕ)) : ℤ) =
      A'.pw (-c) * ∑ j, X.β1 (w j) * A'.pw ((((m - 1 - (j : ℕ)) : ℕ)) : ℤ) := by
  have hm := X.hm
  have h1 : ∀ i : Fin m, X.β1 ((A.push m c *ᵥ w) i) * A'.pw ((((m - 1 - (i : ℕ)) : ℕ)) : ℤ) =
      A'.pw (-c) * (X.β1 (w (sgP hm c i)) *
        A'.pw ((((m - 1 - ((sgP hm c i : Fin m) : ℕ)) : ℕ)) : ℤ)) := by
    intro i
    have h2 : (A.push m c *ᵥ w) i = A.pw (qt m c i) * w (sg hm c i) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (sg hm c i)]
      · rw [push_apply hm, if_pos rfl]
      · intro j _ hj
        rw [push_apply hm, if_neg (Ne.symm hj), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h3 : A'.pw ((m : ℤ) * qt m c i) * A'.pw ((((m - 1 - (i : ℕ)) : ℕ)) : ℤ) =
        A'.pw (-c) * A'.pw ((((m - 1 - ((sg hm c i : Fin m) : ℕ)) : ℕ)) : ℤ) := by
      rw [← uniformizerPow_add₃, ← uniformizerPow_add₃]
      congr 1
      have e := sub_eq_mul_quot_add_cyclicShift hm c i
      have i1 := i.isLt
      have i2 := (sg hm c i).isLt
      omega
    rw [h2, map_mul, rootExtension_map_uniformizerPow, cyclicShiftPerm_apply]
    linear_combination (X.β1 (w (sg hm c i))) * h3
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (sgP hm c)
    (fun j : Fin m => X.β1 (w j) * A'.pw ((((m - 1 - (j : ℕ)) : ℕ)) : ℤ))

theorem push_hom (X : RootExtensionData A A' m) {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) A.B1) (c : ℤ)
    (x : Fin n → A'.B) (hx : x ≠ 0) (hS : A'.Sect (𝒜.map X.β1) c x) :
    ∃ U, U ≠ 0 ∧ A.Homo (A.push m c) 𝒜 U := by
  choose U hU using fun i => X.bij.2 (x i)
  have hU' : ∀ i, ∑ j, X.β (U i j) * (A'.π : A'.B) ^ (j : ℕ) = x i := hU
  refine ⟨Matrix.of U, ?_, ?_⟩
  · intro h0
    apply hx
    funext i
    rw [← hU' i]
    have : ∀ j, U i j = 0 := fun j => by simpa using congrFun (congrFun h0 i) j
    simp [this]
  · unfold AnnulusRings.Homo
    ext i j
    refine congrFun (X.bij1.1 ?_) j
    simp only []
    simp only [← uniformizerPow_natCast]
    have hS' := congrFun hS i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hS'
    have hR : ∀ y, ((Matrix.of U).map A.a1 * A.push m c) i y =
        ((fun k => A.a1 (U i k)) ᵥ* A.push m c) y := by
      intro y
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    simp only [hR]
    rw [vec_push X c, ← a1_coord X (U i) (fun j => (j : ℕ)), hU' i, ← hS']
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hU' k, frobenius_sum_coord X (U k) (fun j => (j : ℕ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem phiModuleDegree_baseChange (hI : A.HasIndexTheory) (X : RootExtensionData A A' m)
    (hE : ∀ f : A.B1, f ≠ 0 → A'.lo1 (X.β1 f) = m * A.lo1 f) {n : ℕ}
    (𝒜 : Matrix (Fin n) (Fin n) A.B1) (h : IsUnit 𝒜.det) :
    IsUnit (𝒜.map X.β1).det ∧ A'.phiModuleDegree (𝒜.map X.β1) = m * A.phiModuleDegree 𝒜 := by
  have := hI.dom1
  have hd : (𝒜.map X.β1).det = X.β1 𝒜.det := (RingHom.map_det X.β1 𝒜).symm
  refine ⟨hd ▸ h.map X.β1, ?_⟩
  rw [AnnulusRings.phiModuleDegree, AnnulusRings.phiModuleDegree, hd, hE _ h.ne_zero]
  ring

end PushforwardBaseChange₂
end
end PhiModuleTheory.C
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C
noncomputable section

namespace QuotientSlopeBound
open PushforwardDeterminant
variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F} {m ν : ℕ}

def xs (S : Matrix (Fin ν) (Fin m) A.B) (s : Fin ν → Fin m) : A.B := (S.submatrix id s).det

theorem det_submatrix_map_eq_map_minor {R : Type} [CommRing R] (f : A.B →+* R) (S : Matrix (Fin ν) (Fin m) A.B)
    (s : Fin ν → Fin m) : ((S.map f).submatrix id s).det = f (xs S s) := by
  rw [xs, RingHom.map_det]
  rfl

theorem det_expand (S : Matrix (Fin ν) (Fin m) A.B) (S' : Matrix (Fin m) (Fin ν) A.B) :
    (S * S').det = ∑ s : Fin ν → Fin m, (∏ i, S' (s i) i) * xs S s := by
  rw [Matrix.det_apply']
  simp only [Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, xs, Matrix.det_apply',
    Matrix.submatrix_apply, id_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem exists_maximalMinor_ne_zero (hI : A.HasIndexTheory) (S : Matrix (Fin ν) (Fin m) A.B)
    (S' : Matrix (Fin m) (Fin ν) A.B) (h : S * S' = 1) : ∃ s, xs S s ≠ 0 := by
  have := hI.dom
  by_contra hc
  push Not at hc
  have h1 := det_expand S S'
  rw [h, Matrix.det_one] at h1
  simp [hc] at h1

theorem minor_eq (hm : 0 < m) (c : ℤ) (𝒞 : Matrix (Fin ν) (Fin ν) A.B1)
    (S : Matrix (Fin ν) (Fin m) A.B) (hH : A.Homo (A.push m c) 𝒞 S) (s : Fin ν → Fin m) :
    𝒞.det * A.fa (xs S (sg hm c ∘ s)) = A.pw (∑ l, qt m c (s l)) * A.a1 (xs S s) := by
  have h1 : 𝒞 * (S.map A.fa).submatrix id (sg hm c ∘ s) =
      (S.map A.a1).submatrix id s * Matrix.diagonal fun l => A.pw (qt m c (s l)) := by
    ext i l
    have h2 := congrFun (congrFun hH i) (sg hm c (s l))
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply] at h2 ⊢
    rw [h2, Finset.sum_eq_single (s l)]
    · rw [push_apply hm, if_pos rfl]
    · intro k _ hk
      rw [push_apply hm, if_neg (fun e => hk (cyclicShift_injective hm c e)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h3 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, det_submatrix_map_eq_map_minor, det_submatrix_map_eq_map_minor, prod_uniformizerPow] at h3
  rw [h3, mul_comm]

theorem frobenius_ne_zero₂ (hI : A.HasIndexTheory) {x : A.B} (hx : x ≠ 0) : A.fa x ≠ 0 := by
  intro h
  apply hx
  have h1 : A.a2 x = 0 := by
    have h2 : A.φ (A.a2 x) = 0 := h
    simpa using h2
  exact hI.s2.inj (h1.trans (map_zero A.a2).symm)

theorem a1_ne (hI : A.HasIndexTheory) {x : A.B} (hx : x ≠ 0) : A.a1 x ≠ 0 := fun h =>
  hx (hI.s1.inj (h.trans (map_zero A.a1).symm))

theorem lowIndex_frobenius (hI : A.HasIndexTheory) (x : A.B) : A.lo1 (A.fa x) = A.lo2 (A.a2 x) := (hI.phi _).1

theorem lo_le_lo (hI : A.HasIndexTheory) {x : A.B} (hx : x ≠ 0) :
    A.lo1 (A.a1 x) ≤ A.lo2 (A.a2 x) :=
  (hI.s1.lo_le _ (a1_ne hI hx)).trans (hI.cross x hx)

theorem quo_bound (hI : A.HasIndexTheory) (hm : 0 < m) (c : ℤ) (𝒞 : Matrix (Fin ν) (Fin ν) A.B1)
    (S : Matrix (Fin ν) (Fin m) A.B) (S' : Matrix (Fin m) (Fin ν) A.B) (hd : IsUnit 𝒞.det)
    (hH : A.Homo (A.push m c) 𝒞 S) (hS : S * S' = 1) : c * ν ≤ m * A.phiModuleDegree 𝒞 := by
  have := hI.dom1
  obtain ⟨s, hs⟩ := exists_maximalMinor_ne_zero hI S S' hS
  let t : ℕ → Fin ν → Fin m := fun l => (sg hm c)^[l] ∘ s
  have hstep : ∀ l, t (l + 1) = sg hm c ∘ t l := by
    intro l
    funext u
    exact Function.iterate_succ_apply' _ _ _
  have hne : ∀ l, xs S (t l) ≠ 0 := by
    intro l
    induction l with
    | zero => exact hs
    | succ l ih =>
      intro h0
      have h1 := minor_eq hm c 𝒞 S hH (t l)
      rw [← hstep, h0, map_zero, mul_zero] at h1
      exact mul_ne_zero (uniformizerPow_ne_zero hI _) (a1_ne hI ih) h1.symm
  have key : ∀ l, A.lo1 𝒞.det + A.lo2 (A.a2 (xs S (t (l + 1)))) =
      ∑ u, qt m c (t l u) + A.lo1 (A.a1 (xs S (t l))) := by
    intro l
    have h1 := congrArg A.lo1 (minor_eq hm c 𝒞 S hH (t l))
    rw [← hstep] at h1
    have h2 : A.lo1 (𝒞.det * A.fa (xs S (t (l + 1)))) = _ :=
      hI.s1.lo_mul _ _ hd.ne_zero (frobenius_ne_zero₂ hI (hne _))
    have h3 : A.lo1 (A.pw (∑ u, qt m c (t l u)) * A.a1 (xs S (t l))) = _ :=
      hI.s1.lo_mul _ _ (uniformizerPow_ne_zero hI _) (a1_ne hI (hne _))
    have h4 : A.lo A.a1 (A.ρ ^ p) (A.pw (∑ u, qt m c (t l u))) = _ := lowIndex_uniformizerPow hI _
    have h5 : A.lo A.a1 (A.ρ ^ p) (A.fa (xs S (t (l + 1)))) = _ := lowIndex_frobenius hI _
    rw [h2, h3] at h1
    rw [h4, h5] at h1
    exact h1
  have hm' : t m = s := by
    funext u
    exact iter_m hm c (s u)
  have hsum := Finset.sum_congr (rfl : Finset.range m = Finset.range m) fun l _ => key l
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    Finset.sum_comm] at hsum
  have hq : ∑ u, ∑ l ∈ Finset.range m, qt m c (t l u) = ∑ _u : Fin ν, -c :=
    Finset.sum_congr rfl fun u _ => sum_quot_iterate_cyclicShift hm c (s u)
  rw [hq] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e1 := Finset.sum_range_succ (fun l => A.lo2 (A.a2 (xs S (t l)))) m
  have e2 := Finset.sum_range_succ' (fun l => A.lo2 (A.a2 (xs S (t l)))) m
  have e3 : t 0 = t m := by rw [hm']; rfl
  have e4 : ∑ l ∈ Finset.range m, A.lo1 (A.a1 (xs S (t l))) ≤
      ∑ l ∈ Finset.range m, A.lo2 (A.a2 (xs S (t l))) :=
    Finset.sum_le_sum fun l _ => lo_le_lo hI (hne l)
  simp only [e3] at e2
  rw [AnnulusRings.phiModuleDegree]
  nlinarith
end QuotientSlopeBound

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tPush (h1 : T.AnnulusIndexTheory p F) (h2 : T.RootExtensionIndices p F) (_h3 : T.LineBundleCohomologyTheorem p F) : T.PushforwardBaseChangeTheorem p F :=
  fun A A' m X =>
  { bc := fun _ 𝒜 h => PushforwardBaseChange₂.phiModuleDegree_baseChange (h1 A) X (fun f hf => (h2 A A' m X f hf).1) 𝒜 h
    det := fun c => PushforwardDeterminant.push_det (h1 A) X.hm c
    hom := fun _ 𝒜 c x hx hS => PushforwardBaseChange₂.push_hom X 𝒜 c x hx hS
    quo := fun _ 𝒞 c S S' hd hH hS => QuotientSlopeBound.quo_bound (h1 A) X.hm c 𝒞 S S' hd hH hS }

end
end PhiModuleTheory.C
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C
noncomputable section

namespace PushforwardCoefficientMatrix
open PushforwardDeterminant PushforwardBaseChange₂
variable {p : ℕ} {F : Type} [NormedField F] {A A' : AnnulusRings p F} {m n : ℕ}

def cf (X : RootExtensionData A A' m) (w : Fin m → A.B1) : A'.B1 :=
  ∑ i, X.β1 (w i) * A'.pw ((((m - 1 - (i : ℕ)) : ℕ)) : ℤ)

theorem cf_eq_sum_rev (X : RootExtensionData A A' m) (w : Fin m → A.B1) :
    cf X w = ∑ j, X.β1 (w (Fin.rev j)) * A'.a1 A'.π ^ (j : ℕ) := by
  rw [cf, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : m - 1 - ((Fin.rev j : Fin m) : ℕ) = j := by
    have := j.isLt
    simp only [Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, this, uniformizerPow_natCast]

theorem rootExtension_combination_injective (X : RootExtensionData A A' m) {w w' : Fin m → A.B1} (h : cf X w = cf X w') : w = w' := by
  rw [cf_eq_sum_rev, cf_eq_sum_rev] at h
  have h1 : (fun j => w (Fin.rev j)) = fun j => w' (Fin.rev j) := X.bij1.1 h
  funext i
  have := congrFun h1 (Fin.rev i)
  simpa using this

theorem exists_coord (X : RootExtensionData A A' m) (y : A'.B) :
    ∃ z : Fin m → A.B, ∑ i, X.β (z i) * (A'.π : A'.B) ^ (m - 1 - (i : ℕ)) = y := by
  obtain ⟨b, hb⟩ := X.bij.2 y
  refine ⟨fun i => b (Fin.rev i), ?_⟩
  rw [← hb, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : m - 1 - ((Fin.rev j : Fin m) : ℕ) = j := by
    have := j.isLt
    simp only [Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, this, Fin.rev_rev]

theorem map_add' {R : Type} [CommRing R] {a b : ℕ} (g : A.B →+* R) (M N : Matrix (Fin a) (Fin b) A.B) :
    (M + N).map g = M.map g + N.map g := by
  ext i j
  simp

theorem sect_build {k l : ℕ} (𝒦 : Matrix (Fin k) (Fin k) A.B1) (𝒜 : Matrix (Fin n) (Fin n) A.B1)
    (L : Matrix (Fin l) (Fin l) A.B1) (I : Matrix (Fin n) (Fin k) A.B)
    (Q : Matrix (Fin l) (Fin n) A.B) (R : Matrix (Fin k) (Fin n) A.B)
    (S : Matrix (Fin n) (Fin l) A.B) (hI : A.Homo 𝒦 𝒜 I) (hQ : A.Homo 𝒜 L Q)
    (hQS : Q * S = 1) (hIR : I * R + S * Q = 1)
    (Z : Matrix (Fin k) (Fin 1) A.B) (W : Matrix (Fin l) (Fin 1) A.B)
    (E1 : 𝒦 * Z.map A.fa + (R.map A.a1 * 𝒜 * S.map A.fa) * W.map A.fa = Z.map A.a1)
    (E2 : L * W.map A.fa = W.map A.a1) :
    𝒜 * (I * Z + S * W).map A.fa = (I * Z + S * W).map A.a1 := by
  have one1 : I.map A.a1 * R.map A.a1 + S.map A.a1 * Q.map A.a1 = 1 := by
    have := congrArg (fun M => M.map A.a1) hIR
    simpa [map_add', Matrix.map_mul] using this
  have one2 : Q.map A.fa * S.map A.fa = 1 := by
    have := congrArg (fun M => M.map A.fa) hQS
    simpa [Matrix.map_mul] using this
  have hI' : 𝒜 * I.map A.fa = I.map A.a1 * 𝒦 := hI
  have hQ' : L * Q.map A.fa = Q.map A.a1 * 𝒜 := hQ
  have hS : 𝒜 * S.map A.fa = I.map A.a1 * (R.map A.a1 * 𝒜 * S.map A.fa) + S.map A.a1 * L := by
    calc 𝒜 * S.map A.fa
        = (I.map A.a1 * R.map A.a1 + S.map A.a1 * Q.map A.a1) * (𝒜 * S.map A.fa) := by
          rw [one1, Matrix.one_mul]
      _ = I.map A.a1 * (R.map A.a1 * 𝒜 * S.map A.fa) +
          S.map A.a1 * ((Q.map A.a1 * 𝒜) * S.map A.fa) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [← hQ', Matrix.mul_assoc L, one2, Matrix.mul_one]
  rw [map_add', map_add', Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
    Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hI', hS, ← E1, ← E2]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

theorem cf_add_mul_eq (X : RootExtensionData A A' m) (g b : Fin m → A.B1) (c : A.B1) :
    cf X (fun i => g i + b i * c) = cf X g + cf X b * X.β1 c := by
  simp only [cf, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem pw_neg_one_mul_pw_one : A.pw (-1) * A.pw 1 = 1 := by
  rw [← uniformizerPow_add₃]
  simpa using uniformizerPow_zero₃

theorem key_mat (X : RootExtensionData A A' m) (𝒜 : Matrix (Fin n) (Fin n) A.B1)
    (I : Matrix (Fin n) (Fin m) A.B) (Q : Matrix (Fin 1) (Fin n) A.B)
    (hE : A.IsShortExactPhiModules (A.push m (-1)) 𝒜 (A.line 1) I Q)
    (hK : ∀ a : A'.B1, ∃ (f : A.B) (z : A'.B), f ≠ 0 ∧ A.fa f = A.pw 1 * A.a1 f ∧
      X.β1 (A.a1 f) * a = A'.a1 z - A'.pw 1 * A'.fa z) :
    ∃ x, x ≠ 0 ∧ A.Sect 𝒜 0 x := by
  obtain ⟨hI, hQ, R, S, -, hQS, hQI, -, hIR⟩ := hE
  obtain ⟨f, y, hf0, hf, hy⟩ := hK (X.β1 (A.pw 1) *
    cf X fun i => (R.map A.a1 * 𝒜 * S.map A.fa) i 0)
  obtain ⟨z, hz⟩ := exists_coord X y
  have ha : A'.a1 y = cf X fun i => A.a1 (z i) := by
    rw [← hz]
    exact a1_coord X z fun i => m - 1 - (i : ℕ)
  have hb : A'.fa y = cf X fun i => A.fa (z i) := by
    rw [← hz]
    exact frobenius_sum_coord X z fun i => m - 1 - (i : ℕ)
  have hc : cf X (A.push m (-1) *ᵥ fun i => A.fa (z i)) =
      A'.pw 1 * cf X fun i => A.fa (z i) := by
    have := push_vec X (-1) fun i => A.fa (z i)
    rwa [neg_neg] at this
  have hE : (fun i => (A.push m (-1) *ᵥ fun i => A.fa (z i)) i +
      (R.map A.a1 * 𝒜 * S.map A.fa) i 0 * A.fa f) = fun i => A.a1 (z i) := by
    apply rootExtension_combination_injective X
    rw [cf_add_mul_eq, hc, ← ha, ← hb, hf, map_mul]
    linear_combination hy
  let Z : Matrix (Fin m) (Fin 1) A.B := fun i _ => z i
  let W : Matrix (Fin 1) (Fin 1) A.B := fun _ _ => f
  have E1 : A.push m (-1) * Z.map A.fa + (R.map A.a1 * 𝒜 * S.map A.fa) * W.map A.fa =
      Z.map A.a1 := by
    ext i j
    have h1 := congrFun hE i
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp only [Matrix.mulVec, dotProduct] at h1
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply (M := R.map A.a1 * 𝒜 * S.map A.fa),
      Fin.sum_univ_one]
    exact h1
  have E2 : A.line 1 * W.map A.fa = W.map A.a1 := by
    ext i j
    rw [AnnulusRings.line, Matrix.diagonal_mul]
    show A.pw (-1) * A.fa f = A.a1 f
    rw [hf, ← mul_assoc, pw_neg_one_mul_pw_one, one_mul]
  have h := sect_build _ 𝒜 _ I Q R S hI hQ hQS hIR Z W E1 E2
  refine ⟨fun i => (I * Z + S * W) i 0, ?_, ?_⟩
  · intro h0
    apply hf0
    have h1 : I * Z + S * W = 0 := by
      ext i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact congrFun h0 i
    have h2 := congrArg (fun M => Q * M) h1
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hQI, hQS, Matrix.zero_mul, Matrix.one_mul,
      zero_add, Matrix.mul_zero] at h2
    exact congrFun (congrFun h2 0) 0
  · unfold AnnulusRings.Sect
    funext i
    have h1 := congrFun (congrFun h i) 0
    rw [Matrix.mul_apply] at h1
    simp only [neg_zero, uniformizerPow_zero₃, one_smul]
    exact h1
end PushforwardCoefficientMatrix

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tKeyM (_h1 : T.AnnulusIndexTheory p F) (h2 : T.RootExtensionExists p F) (h3 : T.TKey p F) : T.TKeyM p F := by
  intro A m n 𝒜 I Q hm hE
  obtain ⟨A', ⟨X⟩⟩ := h2 A m hm
  exact PushforwardCoefficientMatrix.key_mat X 𝒜 I Q hE (h3 A A' m X)

end
end PhiModuleTheory.C
end
