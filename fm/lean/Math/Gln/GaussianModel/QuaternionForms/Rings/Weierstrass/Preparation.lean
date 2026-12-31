import Gln.GaussianModel.QuaternionForms.Rings.Weierstrass.OneVariable

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function PowerSeries Series

variable {B : Type} [Ring B] {γ : Type*} [MulAction 𝔖 γ] {z : γ} {m : ℕ}

theorem division_linear {p β : B} (i : p * p = p) (l : p * β = β) (r : β * p = β) (c : Contracts (β * ·)) :
    Division (C (1 - p - β) + C p * X) (fun _ : Unit => p) fun _ => C p := by
  obtain ⟨ev, I, one, lin, x, -, ker⟩ := Contracts.exists_ideal (B := B) (T := DistribSMul.toLinearMap Bᵐᵒᵖ B β) c p
  replace x (f) : ev (X * f) = β * ev f := x f
  have const (b) : ev (C b) = p * b := by simpa [one] using lin 1 b
  have idem (f) : p * ev f = ev f := by rw [← tail_zero f, tail_eq 0]; simp [x, const, mul_add, ← mul_assoc, i, l]
  have span (f) : f - ∑ _ : Unit, C p * C (ev f) ∈ I := by simp [ker, lin, const, i, idem]
  have k : IsBasisMod C I (fun _ : Unit => p) fun _ => C p :=
    ⟨fun _ => i, by simp [← map_mul, i], fun f => ⟨_, span f⟩, by simp +contextual [ker, lin, const, i]⟩
  have e (b) : (C (1 - p - β) + C p * X) * C b = C (b - p * b - β * b) + X * C (p * b) := by simp [add_mul, sub_mul, (commute_X (C p)).eq, mul_assoc]
  obtain rfl : I = img (C (1 - p - β) + C p * X) := by
    refine (k.le_of_hasSums (hasSums_img _) (mem_img.2 ⟨C (1 - p), ?_⟩) fun _ => mem_img.2 ⟨C p, ?_⟩).antisymm ?_
    · rw [e]; simp [k.rem_eq (span _), one, ← map_mul, mul_sub, i, r]
    · rw [e]; simp [k.rem_eq (span _), x, const, ← map_mul, i, r, l, neg_add_eq_sub]
    · simp [ker, one, const, (commute_X (C p)).eq, x, i, l, r]
  refine ⟨k, regular_of_const fun f z => ?_⟩
  have k (n) := congrArg (coeff n) z
  simp only [add_mul, map_add, mul_assoc, coeff_C_mul, map_zero] at k
  have u := Contracts.eq_zero (T := .mulLeft β) c (q := fun n => p * coeff n f) (fun n => by
    simpa [mul_add, ← mul_assoc, mul_sub, i, l, r, neg_add_eq_sub, sub_eq_zero] using congrArg (p * ·) (k (n + 1))) 0
  have w := k 0
  rw [← r] at w; simpa [-coeff_zero_eq_constantCoeff, coeff_zero_X_mul, sub_mul, mul_assoc, u] using w

theorem Series.coeff_basis {F : ℕ → B} (z : ∀ i ≥ m, F i = 0) (r : Fin m → B) (n) :
    coeff n (∑ i : Fin m, monomial i (F i) * C (r i)) = F n * if h : n < m then r ⟨n, h⟩ else 0 := by
  simp only [map_sum, coeff_mul_C, coeff_monomial]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨n, h⟩ (by grind)]; simp
  · rw [z n (by omega), zero_mul]; exact Finset.sum_eq_zero (by grind)

theorem IsBasisMod.exists_generator {I : RIdeal B⟦X⟧} {e : Fin m → B} (h : IsBasisMod C I e fun i => monomial i (e i)) (n : NestedIdempotents e) :
    ∃ a, img a = I ∧ (∀ i > m, coeff i a = 0) ∧ Division a e fun i => monomial i (e i) := by
  obtain ⟨F, one, zero, rfl, mul⟩ : ∃ F : ℕ → B, F 0 = 1 ∧ (∀ i ≥ m, F (i + 1) = 0) ∧ (fun i : Fin m => F (i + 1)) = e ∧ ∀ i j, F i * F j = F (max i j) := by
    refine ⟨fun | 0 => 1 | i + 1 => if l : i < m then e ⟨i, l⟩ else 0, rfl, by grind, by simp, ?_⟩
    rintro (_ | i) (_ | j) <;> try simp
    by_cases i < m <;> by_cases j < m <;> simp [*]; exact n ..
  have big : ∀ i > m, F i = 0 | i + 1, l => zero i (by omega)
  have co := coeff_basis (F := fun i => F (i + 1)) zero
  have free {g} (m : g ∈ I) (k : ∀ i, F (i + 1) * coeff i g = coeff i g) : g = 0 := by
    have e : g = ∑ i : Fin _, monomial i (F (i + 1)) * C (coeff i g) := ext fun i => by
      rw [co]; split; exacts [(k i).symm, by rw [← k i, zero i (by omega)]; simp]
    rw [e] at m ⊢; exact h.eq_zero m
  obtain ⟨a, mem, ha⟩ : ∃ a ∈ I, ∀ i, ∃ r, coeff i a = F i - F (i + 1) * r := ⟨_, h.sub_rem (.mk F), fun i => ⟨_, by rw [map_sub, co, coeff_mk]⟩⟩
  choose r ha using ha
  have top (i) : F i * coeff i a = coeff i a := by simp [ha, mul_sub, ← mul_assoc, mul]
  have lead (i) : (1 - F (i + 1)) * coeff i a = F i - F (i + 1) := by simp [ha, mul_sub, sub_mul, ← mul_assoc, mul]
  have dvd {g} (n : g ∈ I) (k : ∀ i, F i * coeff i g = coeff i g) : g ∈ img a := by
    refine mem_img.2 ⟨C (∑ j ∈ .range (m + 1), (F j - F (j + 1)) * coeff j g), sub_eq_zero.1 (free (sub_mem n (RIdeal.mul_mem mem _)) fun i => ?_)⟩
    rw [eq_comm, ← sub_eq_zero, ← one_sub_mul, map_sub, coeff_mul_C, mul_sub, ← mul_assoc, lead, Finset.mul_sum, Finset.sum_eq_single i]
    · simp [← mul_assoc, sub_mul, mul_sub, mul, k]
    · intro j _ d
      rw [← mul_assoc]; refine mul_eq_zero_of_left ?_ _
      obtain l | l := d.lt_or_gt <;> simp (disch := omega) [sub_mul, mul_sub, mul, max_eq_left, max_eq_right]
    · intro l; rw [Finset.mem_range] at l; simp [big i (by omega), zero i (by omega)]
  have rest (f) (k : ∀ i, F i * coeff i f = coeff i f) := dvd (h.sub_rem f) fun i => by rw [map_sub, co, mul_sub, k, ← mul_assoc, mul]; simp
  obtain rfl : I = img a := (h.le_of_hasSums (hasSums_img a) (rest _ (by rintro (_ | i) <;> simp [one]))
    fun j => rest _ (by rintro (_ | i); simp; by_cases e : i = j <;> simp [coeff_monomial, e, mul])).antisymm (by simpa)
  refine ⟨a, rfl, fun i l => by rw [← top, big i l, zero_mul], h, regular_of_const fun f z => ?_⟩
  have t := free (mul_tail z ▸ mul_mem_img a (tail 1 f)) fun i => by simp [tail, ← mul_assoc, add_comm 1, top]
  have k : ∀ i, coeff i a * coeff 0 f = 0
    | 0 => by simpa using congrArg constantCoeff z
    | i + 1 => by simpa [tail, add_comm 1] using congrArg (coeff i) t
  have : (∑ i ∈ .range (m + 1), (F i - F (i + 1))) * coeff 0 f = 0 := by simp only [Finset.sum_mul, ← lead, mul_assoc, k]; simp
  rwa [Finset.sum_range_sub', one, zero m le_rfl, sub_zero, one_mul] at this

namespace Series
variable {k : Type} [OpField k]

theorem exists_colon (ξ : k⟦X⟧) (n : ℕ) : ∃ η, ∀ f, ξ ∣ X ^ n * f ↔ η ∣ f := by
  induction n with
  | zero => exact ⟨ξ, by simp⟩
  | succ n i => ?_
  obtain ⟨a, e⟩ := i
  obtain ⟨y, r⟩ := OpField.regular (constantCoeff a)
  obtain ⟨η, h⟩ : X ∣ a * (C (1 - y * constantCoeff a) + X * C (y * constantCoeff a)) := by simp [X_dvd_iff, mul_sub, ← mul_assoc, r]
  refine ⟨η, fun f => ?_⟩
  rw [pow_succ, mul_assoc, e]
  refine ⟨fun ⟨g, e⟩ => ?_, fun d => (Dvd.intro _ h).trans (mul_dvd_mul_left X d)⟩
  obtain ⟨u, w⟩ : X ∣ C (y * constantCoeff a) * g := by simpa [X_dvd_iff, mul_assoc] using (congrArg (y * constantCoeff ·) e).symm
  have i : C (y * constantCoeff a) * C (y * constantCoeff a) = C (y * constantCoeff a) := by rw [← map_mul, mul_assoc, ← mul_assoc _ y, r]
  rw [map_sub, map_one] at h
  generalize C (y * constantCoeff a) = p at *
  have pu : p * u = u := X_mul_cancel (by rw [← (commute_X p).left_comm, ← w, ← mul_assoc, i])
  refine ⟨(1 - p) * g + u, X_mul_cancel ?_⟩
  rw [← mul_assoc, ← h, e, mul_assoc]; congr 1
  linear_combination (norm := noncomm_ring) w + (X - 1) * i * g + (1 - X) * pu

theorem exists_nested (b : ℕ → k) (d : ∀ n, b (n + 1) ∣ b n) : ∃ F : ℕ → k, (∀ i j, F i * F j = F (max i j)) ∧ ∀ i c, F i * c = 0 ↔ b i ∣ c := by
  have step (d b : k) (i : d * d = d) (l : ∀ c, d * c = 0 → b ∣ c) : ∃ e, (e * e = e ∧ ∀ c, e * c = 0 ↔ b ∣ c) ∧ d * e = e ∧ e * d = e := by
    obtain ⟨y, r⟩ := OpField.regular (d * b)
    have z : (d - d * b * y * d) * b = 0 := by rw [sub_mul, mul_assoc _ d, r, sub_self]
    have w : (d - d * b * y * d) * d = d - d * b * y * d := by simp [sub_mul, mul_assoc, i]
    refine ⟨_, ⟨?_, fun c => ⟨fun e => ?_, fun ⟨c, e⟩ => by rw [e, ← mul_assoc, z, zero_mul]⟩⟩, by simp [mul_sub, ← mul_assoc, i], w⟩
    · linear_combination (norm := noncomm_ring) w * (1 - b * y * d) - z * (y * d)
    · simpa using (l (c - b * (y * d * c)) (by linear_combination (norm := noncomm_ring) e)).add (dvd_mul_right b (y * d * c))
  choose! S s t using step
  obtain ⟨F, zero, succ⟩ : ∃ F : ℕ → k, F 0 = S 1 (b 0) ∧ ∀ n, F (n + 1) = S (F n) (b (n + 1)) := ⟨Nat.rec _ fun n e => S e (b (n + 1)), rfl, fun _ => rfl⟩
  have h (n) : F n * F n = F n ∧ ∀ c, F n * c = 0 ↔ b n ∣ c := by
    induction n with
    | zero => exact zero ▸ s 1 _ (by simp) (by simp)
    | succ n i => exact succ n ▸ s _ _ i.1 fun c e => (d n).trans ((i.2 c).1 e)
  have le {i j} (l : i ≤ j) : F i * F j = F j ∧ F j * F i = F j := by
    induction j, l using Nat.le_induction with
    | base => simp [(h i).1]
    | succ n _ e =>
      obtain ⟨p, q⟩ := succ n ▸ t _ _ (h n).1 fun c e => (d n).trans (((h n).2 c).1 e)
      exact ⟨by rw [← p, ← mul_assoc, e.1], by rw [← q, mul_assoc, e.2]⟩
  exact ⟨F, fun i j => by obtain l | l := le_total i j <;> simp [l, le l], fun i => (h i).2⟩

end Series

theorem exists_division {k : Type} [OpField k] {ξ : k⟦X⟧} (d : ξ ∣ X ^ m) (h : ξ ⫫ z) :
    ∃ e : Fin m → k, e ⫫ z ∧ NestedIdempotents e ∧ Division ξ e fun i => monomial i (e i) := by
  refine (h.exists_fresh ?_ fun g f e p => ⟨fun i j => by simpa using congrArg (g • ·) (p.1 i j), ?_⟩).imp fun _ => And.symm
  swap
  · have : Division (g • ξ) (g • e) fun i => g • monomial i (e i) := p.2.map_of_dvd (MulSemiringAction.toRingHom 𝔖 k g) d
    simpa [f] using this
  choose η col using exists_colon ξ
  obtain ⟨F, mul, ker⟩ := exists_nested (fun n => constantCoeff (η n)) fun n => map_dvd _ ((col _ _).1 (by
    rw [pow_succ, mul_assoc, col]; exact ⟨X, (commute_X _).symm⟩))
  have zero (i) (l : i ≥ m) : F i = 0 := by simpa using (ker i _).2 (map_dvd constantCoeff ((col i 1).1 (by simpa using d.trans (pow_dvd_pow _ l))))
  have co := coeff_basis zero
  have n : NestedIdempotents fun i : Fin m => F i := fun _ _ => mul ..
  have b : IsBasisMod C (img ξ) (fun i : Fin m => F i) fun i => monomial i (F i) := by
    refine ⟨by simp [mul], fun i => by ext; simp [coeff_monomial, mul], fun f => ?_, fun r mem i => ?_⟩
    · have (n : ℕ) : ∃ g, ξ ∣ f - g ∧ ∀ i < n, F i * coeff i g = coeff i g := by
        induction n with
        | zero => exact ⟨f, by simp⟩
        | succ n i =>
          obtain ⟨g, d, e⟩ := i
          obtain ⟨c, w⟩ := (ker n (coeff n g - F n * coeff n g)).1 (by simp [mul_sub, ← mul_assoc, mul])
          refine ⟨g - X ^ n * (η n * C c), sub_add f .. ▸ d.add ((col ..).2 (dvd_mul_right ..)), Nat.forall_lt_succ_right.2 ⟨fun i l => ?_, ?_⟩⟩
          · simp [coeff_X_pow_mul', l.not_ge, e i l]
          · simp [coeff_X_pow_mul', ← w, ← mul_assoc (F n), mul]
      obtain ⟨g, u, e⟩ := this m
      exact ⟨fun i => coeff i g, mem_img.2 (sub_add_sub_cancel f g _ ▸ u.add (d.trans (X_pow_dvd_iff.2 fun i l => by rw [map_sub, co]; simp [l, e i l])))⟩
    suffices ∀ n, coeff n (∑ i : Fin m, monomial i (F i) * C (r i)) = 0 by simpa using (co r i).symm.trans (this i)
    intro n
    induction n using Nat.strong_induction_on with | _ n i
    obtain ⟨g, e⟩ := X_pow_dvd_iff.2 i
    have := (ker n _).2 (map_dvd constantCoeff ((col n g).1 (e ▸ mem_img.1 mem)))
    rwa [show constantCoeff g = coeff n (X ^ n * g) by simp [coeff_X_pow_mul'], ← e, co, ← mul_assoc, mul, max_self, ← co] at this
  obtain ⟨a, e, -, k⟩ := b.exists_generator n
  obtain ⟨⟨w, e⟩, u, rfl⟩ := img_eq_img.1 e
  have o : u * w = 1 := sub_eq_zero.1 (k.regular (by rw [mul_sub, ← mul_assoc, ← e]; simp))
  refine ⟨_, n, k.mul_unit (isUnit_iff_constantCoeff.2 (isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm ?_)))⟩
  simpa [← map_mul, o] using rank_mul_le_left (constantCoeff u) (constantCoeff w)

end QuaternionForms
