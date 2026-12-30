import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Register.PolynomialBoxes

noncomputable section

open Real Set Filter FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Size
open scoped Pointwise

namespace FontaineMazurTheory.DeRham.Algebraic

open Register

variable {R : Rep} {d ω : ℕ}

theorem exists_le_pow_of_moderate {f : ℕ → ℕ} (h : IsModerate f) : ∃ k, ∀ S, 2 ≤ S → f S ≤ S ^ k := by
  obtain ⟨k, h⟩ := h
  exact ⟨2 * k, fun S two => by grw [h, pow_mul]; gcongr; nlinarith⟩

theorem Stage.two_le_S (s : Stage R d ω) : 2 ≤ s.S := le_of_add_le_right s.large

theorem Stage.pow_mono (s : Stage R d ω) {a b : ℕ} (h : a ≤ b) : s.S ^ a ≤ s.S ^ b :=
  Nat.pow_le_pow_right (two_pos.trans_le s.two_le_S) h

theorem Stage.L_pos (s : Stage R d ω) : 0 < s.L := (s.pow_mono ω.zero_le).trans s.pow_le

structure Register (s : Stage R d ω) (C H m : ℕ) where
  Λ : ℕ
  W : ℕ
  n : ℕ
  ξ : Fin m → ℤ_[R.ℓ]
  S_le : s.S ≤ H
  L_le : s.L ≤ m
  m_le : m ≤ s.L ^ 3
  large : 4 * C + R.ℓ + R.first + d + 100 ≤ ω
  le_Λ : H ≤ Λ
  le_W : H * Λ ^ (C + 1) ≤ W
  W_le : W ≤ s.L
  le_n : m * W ^ (d + 1) ≤ n
  n_le : 100 * n ≤ Λ * (m * W ^ (d + 1))
  n_le_mul : n ≤ m * s.L
  rank : m * (H * (H + 1) * (H * W + 2) ^ d) * (10 * H ^ 2) * Λ ^ (C + 1) ≤ n
  fits : ∀ {t D w}, D ≤ H → w ≤ H * W → Fits n ξ (part s.toFreeOrder t D w)

theorem exists_register (R : Rep) (d C : ℕ) {H : ℕ → ℕ} (moderate : IsModerate H) :
    ∃ k, ∀ᶠ ω in atTop, ∀ (s : Stage R d ω) (m : ℕ) (a : ℤ_[R.ℓ]), s.S ≤ H s.S → s.L ≤ m → m ≤ s.L ^ 3 →
      ∃ r : Register s C (H s.S) m, (d + 2) * (r.W + 1) ≤ s.S ^ k ∧ ∀ x y : Fin m → ℤ_[R.ℓ],
        (∀ j, x j ∈ part s.toFreeOrder .univ (H s.S) (r.W + 1)) →
        (∀ j, y j ∈ part s.toFreeOrder .univ (H s.S) (r.W + 1)) →
        residue r.n r.ξ (a • x) = residue r.n r.ξ y → ∀ j, (R.ℓ : ℤ_[R.ℓ]) ^ m ∣ a * x j - y j := by
  obtain ⟨N, mN, hN⟩ : ∃ N, IsModerate N ∧ ∀ S, N S = 2 * (H S * (H S + 1) * (H S + 3) ^ (d + 1) + 2) :=
    ⟨_, by moderate, fun _ => rfl⟩
  obtain ⟨W, mW, hW⟩ : ∃ W, IsModerate W ∧ ∀ S, W S = 10 * H S ^ 2 * (100 * N S) ^ (C + 1) :=
    ⟨_, by moderate, fun _ => rfl⟩
  obtain ⟨k, hk⟩ := exists_le_pow_of_moderate (f := fun S =>
    (d + 2) * (H S * W S + 1) + N S * W S ^ (d + 1) + (S + H S + H S * W S + 2)) (by moderate)
  refine ⟨k, ?_⟩
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (4 * C + R.ℓ + R.first + d + 100)]
    with ω kω large s m a SH Lm mL
  have two := s.two_le_S
  have pow := s.pow_mono kω
  have SL := s.pow_le
  have ℓ2 := R.prime.out.two_le
  specialize hN s.S; specialize hW s.S; specialize hk s.S two
  clear mN mW moderate
  generalize N s.S = N at *; generalize W s.S = W at *; generalize H s.S = H at *
  have H0 : 0 < H := by omega
  have HN : H ≤ N := by
    have : H * 1 * 1 ≤ H * (H + 1) * (H + 3) ^ (d + 1) := by gcongr <;> [omega; exact Nat.one_le_pow _ _ (by omega)]
    omega
  have N0 : 0 < N := by omega
  have W0 : 0 < W := by rw [hW]; positivity
  have HW : H ≤ H * W := Nat.le_mul_of_pos_right _ W0
  have WH : W + 1 ≤ H * W := by nlinarith only [W0, two, SH]
  set T := H * (H + 1) * ((H + 3) * W) ^ (d + 1) with hT
  have level : 2 * (m * (T + 2)) ≤ m * (N * W ^ (d + 1)) := by
    rw [mul_left_comm, hN, hT, mul_pow]
    exact Nat.mul_le_mul_left _ (by nlinarith only [Nat.one_le_pow (d + 1) W W0])
  let U := part s.toFreeOrder .univ H (H * W + 1)
  have card : U.ncard ≤ R.ℓ ^ T := ncard_part_le.trans <| by
    rw [hT]; gcongr
    exacts [by omega, s.card_le.trans SH, by nlinarith only [W0]]
  obtain ⟨ξ, generic⟩ := exists_generic (m := m) (ι := Option (Finset s.ι × Fin (H + 1) × Fin (H * W + 1)))
    (fun i => i.elim (a • U - U) fun x => part s.toFreeOrder x.1 x.2.1 x.2.2 - part s.toFreeOrder x.1 x.2.1 x.2.2)
    (by rintro (_ | _); exacts [finite_part.smul_set.sub finite_part, finite_part.sub finite_part]) (by
      simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      calc _ ≤ 2 ^ s.S * (2 ^ H * 2 ^ (H * W)) + 1 := by
            gcongr; exacts [s.card_le, Nat.lt_two_pow_self, Nat.lt_two_pow_self]
        _ < 2 ^ (s.S + (H + H * W) + 2) := by
            rw [← pow_add, ← pow_add, pow_add _ _ 2]; have := Nat.two_pow_pos (s.S + (H + H * W)); omega
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega))
  refine ⟨⟨100 * N, W, m * (N * W ^ (d + 1)), ξ, SH, Lm, mL, large, by omega, ?_, by omega, ?_, le_of_eq (by ring),
    by gcongr; omega, ?_, fun {t D w} hD hw => ?_⟩, ?_, fun x y hx hy e => ?_⟩
  · rw [hW]; exact Nat.mul_le_mul_right _ (by nlinarith only [H0])
  · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ N0)
  · rw [mul_assoc _ (10 * H ^ 2), ← hW, mul_assoc m]
    refine level.trans' ((Nat.mul_le_mul_left m (le_add_right ?_)).trans (Nat.le_mul_of_pos_left _ two_pos))
    rw [hT, pow_succ _ d, ← mul_assoc _ (_ ^ d)]
    exact Nat.mul_le_mul (by gcongr; nlinarith only [W0]) (by nlinarith only [W0])
  · have sub : part s.toFreeOrder t D w - part s.toFreeOrder t D w ⊆ U := part_sub_part.trans (part_mono hD (by omega))
    refine ⟨finite_part, generic (some (t, ⟨D, by omega⟩, ⟨w, by omega⟩)), fun x hx dvd => ?_, level.trans' ?_⟩
    · exact s.free ((holds_of_mem_part (sub hx) (by omega)).mono (by omega) (by omega)) ((pow_dvd_pow _ Lm).trans dvd)
    · gcongr; exact Nat.clog_le_of_le_pow ((ncard_le_ncard sub finite_part).trans card)
  · exact (Nat.mul_le_mul_left _ (WH.trans (Nat.le_add_right _ 1))).trans (by omega)
  · have sub : part s.toFreeOrder .univ H (W + 1) ⊆ U := part_mono le_rfl (by omega)
    refine generic none (T + T) ?_ (a • x - y) (fun j => sub_mem_sub (smul_mem_smul_set (sub (hx j))) (sub (hy j))) ?_
    · rw [pow_add]
      exact (natCard_sub_le (s := a • U) (t := U)).trans (Nat.mul_le_mul ((ncard_image_le finite_part).trans card) card)
    · rw [map_sub]
      exact (pow_dvd_pow _ (level.trans' (by nlinarith only [m.zero_le]))).trans (toZModPow_eq_iff.1 e)

namespace Register

variable {s : Stage R d ω} {C C' H m D D' w h c : ℕ} (r : Register s C H m) {t : Finset s.ι} {a b : ℤ_[R.ℓ]}

def set (t : Finset s.ι) (D w : ℕ) : Set (ZMod (R.ℓ ^ r.n)) := copies r.n r.ξ (part s.toFreeOrder t D w)

def unit (_ : Register s C H m) (w : ℕ) : ℝ := m * (w + 1) ^ (d + 1) * log 2

def error : ℝ := r.n / r.Λ ^ (C + 1)

theorem sizes : 4 * C + R.ℓ + R.first + d + 100 ≤ ω ∧ ω + 2 ≤ s.S ∧ s.S ≤ H ∧ H ≤ r.Λ ∧ 100 * r.Λ ≤ r.W ∧
    100 * r.W ≤ H * r.W ∧ r.W ≤ s.L ∧ s.L ≤ m ∧ m ≤ r.n := by
  have := r.large; have := s.large; have := r.S_le; have := r.le_Λ
  have le : 100 * r.Λ ≤ r.W := r.le_W.trans' (Nat.mul_le_mul (by omega) (Nat.le_self_pow (by omega) _))
  exact ⟨‹_›, ‹_›, ‹_›, ‹_›, le, by gcongr; omega, r.W_le, r.L_le,
    r.le_n.trans' (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))⟩

theorem Λ_pos : 0 < r.Λ := by have := r.sizes; omega

theorem pow_le_W (le : C' ≤ C + 1) : r.Λ ^ C' ≤ r.W :=
  (Nat.pow_le_pow_right r.Λ_pos le).trans (r.le_W.trans' (Nat.le_mul_of_pos_left _ (by have := r.sizes; omega)))

theorem pow_le_n (le : C' ≤ C + 1) : (r.Λ : ℝ) ^ C' ≤ r.n :=
  mod_cast (r.pow_le_W le).trans (by have := r.sizes; omega)

theorem n_pow_le (le : C' ≤ C + 10) : r.n ^ C' ≤ s.L ^ ω := by
  grw [r.n_le_mul.trans (Nat.mul_le_mul_right _ r.m_le), ← pow_succ, ← pow_mul]
  exact Nat.pow_le_pow_right s.L_pos (by have := r.large; omega)

theorem n_le_pow : r.n ≤ s.L ^ ω := by simpa using r.n_pow_le (C' := 1) (by omega)

theorem error_nonneg : 0 ≤ r.error := by unfold error; positivity

theorem error_le (le : C' ≤ C + 1) : r.error ≤ r.n / r.Λ ^ C' := by
  have := r.Λ_pos
  unfold error; gcongr; exact mod_cast this

theorem unit_pos : 0 < r.unit w := by
  have : 0 < m := s.L_pos.trans_le r.L_le
  unfold unit; positivity

theorem div_le_unit (le : r.W ≤ w) : r.n / r.Λ ≤ r.unit w := by
  have := r.Λ_pos
  have h : (100 * r.n : ℝ) ≤ r.Λ * (m * (w + 1) ^ (d + 1)) := mod_cast r.n_le.trans (by gcongr; omega)
  rw [div_le_iff₀ (by positivity), unit]
  nlinarith [log_two_gt_d9, r.n.cast_nonneg (α := ℝ)]

theorem error_le_unit (le : r.W ≤ w) : r.error ≤ r.unit w :=
  (r.error_le (C' := 1) (by omega)).trans (by simpa using r.div_le_unit le)

theorem le_error {x : ℕ} (le : x ≤ H * (H + 1) * (H * r.W + 2) ^ d * (10 * H ^ 2)) : m * x ≤ r.error := by
  have := r.Λ_pos
  rw [error, le_div_iff₀ (by positivity)]
  exact mod_cast r.rank.trans' (by rw [mul_assoc m _ (10 * _)]; gcongr)

theorem slack_le (hD : D ≤ H) (hw : w ≤ H * r.W) :
    m * ((Fintype.card s.ι * ((D + 1) * (w + 1) ^ d) : ℕ) + 3 * log R.ℓ) ≤ r.error := by
  have := r.sizes
  have pos : 0 < H := by omega
  grw [log_le_self (by positivity)]
  refine (r.le_error (x := H * (H + 1) * (H * r.W + 2) ^ d + 3 * H) ?_).trans' ?_
  · have : 1 ≤ H * (H + 1) * (H * r.W + 2) ^ d := Nat.succ_le_of_lt (by positivity)
    grw [← show 1 + 3 * H ≤ 10 * H ^ 2 by nlinarith only [pos]]
    nlinarith only [this, pos]
  · norm_cast; rw [mul_assoc H]; have := s.card_le; gcongr <;> omega

theorem isSeed (le : C' ≤ C + 1) (hD : D ≤ H) (hw : w ≤ H * r.W) : IsSeed (r.n / r.Λ ^ C') (r.set t D w) :=
  (r.fits hD hw).isSeed doubling_part ((r.slack_le hD hw).trans (r.error_le le))

theorem zero_mem_set : 0 ∈ r.set t D w := (doubling_copies _ doubling_part).1

theorem le_log (hD : D ≤ H) (hw : w ≤ H * r.W) : t.card * (D + 1) * r.unit w ≤ log (r.set t D w).ncard := by
  grw [set, (r.fits hD hw).log_copies, ← log_mono_nat le_ncard_part, unit]
  exact le_of_eq (by simp; ring)

theorem log_le (hD : D ≤ H) (hw : w + 5 * H ≤ H * r.W) :
    m * log (part s.toFreeOrder .univ D (w + 5 * H)).ncard ≤ Fintype.card s.ι * (D + 1) * r.unit w + r.error := by
  have := r.sizes
  have diff (x y k : ℕ) : (x + y) ^ (k + 1) ≤ x ^ (k + 1) + (x + y) ^ k * ((k + 1) * y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have : x ^ (k + 1) * y ≤ (x + y) ^ (k + 1) * y := by gcongr; omega
      linear_combination (x + y) * ih + this
  have e := r.le_error (x := Fintype.card s.ι * (D + 1) * (w + 1 + (5 * H + 1)) ^ d * ((d + 1) * (5 * H + 1))) (by
    rw [show 10 * H ^ 2 = H * (10 * H) by ring]
    have := s.card_le
    gcongr ?_ * ?_ * ?_ ^ d * (?_ * ?_) <;> omega)
  replace e := (mul_le_of_le_one_right (b := log 2) (by positivity) (by linarith [log_two_lt_d9])).trans e
  grw [log_mono_nat ncard_part_le, Nat.cast_pow, log_pow, show w + 5 * H + 2 = w + 1 + (5 * H + 1) by ring, diff, ← e, unit]
  exact le_of_eq (by simp; ring)

theorem gain_le {g : Poly d} (near : (R.ℓ : ℤ_[R.ℓ]) ^ r.n ∣ a - b) (ne : g ≠ 0) (hg : Bounded g h h)
    (deg : g.degreeOf 0 ≤ c) (holds : s.order.Holds (s.θ g * b) h h) (hD : D + (h + s.S) ≤ D' + c) (hD' : D' + c ≤ H)
    (hw : w + 5 * H ≤ H * r.W) : gain a (r.set t D w) (r.set .univ D' w) ≤ s.S * c * r.unit w + r.error := by
  have := r.sizes
  have card : (part s.toFreeOrder .univ D' w + b • part s.toFreeOrder t D w).ncard ≤
      (part s.toFreeOrder .univ (D' + c) (w + 5 * H)).ncard := by
    refine ncard_le_ncard_of_injOn (s.θ g * ·) ?_ (mul_right_injective₀ (s.order.θ_ne_zero ne)).injOn finite_part
    rintro _ ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    simp only [smul_eq_mul, mul_add, ← mul_assoc]
    exact part_mono le_rfl (by omega) (add_mem_part (w := w + 4 * H)
      (part_mono le_rfl (by omega) (θ_mul_mem_part hg deg hx)) (part_mono hD (by omega) (mul_mem_part s holds hy)))
  have pos := r.unit_pos (w := w)
  refine (gain_copies_le r.ξ near finite_part finite_part).trans ?_
  grw [log_mono_nat card, r.log_le hD' hw, ← set, ← r.le_log (by omega) (by omega), ← s.card_le]
  exact le_of_eq (by simp; ring)

theorem isStable {a : ℕ → ℤ_[R.ℓ]} (le : C' ≤ C) (small : ∀ {p}, R.Good p → p ≤ s.L ^ ω → s.IsNearFraction (a p) (s.L ^ ω) s.S)
    (hD : D + 2 * s.S ≤ H) (ge : r.W ≤ w) (hw : w + 5 * H ≤ H * r.W) {J : ℝ} (hJ : 3 * s.S ^ 2 * r.unit w ≤ J) :
    IsStable R C' r.Λ J a (r.set .univ D w) := by
  have := r.sizes
  have pos := r.unit_pos (w := w)
  have one : r.unit w ≤ s.S ^ 2 * r.unit w := le_mul_of_one_le_left pos.le (mod_cast s.pow_mono (Nat.zero_le 2))
  refine ⟨by norm_cast; omega, r.pow_le_n (by omega), by linarith [r.div_le_unit ge],
    r.isSeed (by omega) (by omega) (by omega), fun p good hp => ?_⟩
  obtain ⟨b, ⟨g, ne, hg, holds⟩, near⟩ := small good (hp.trans (r.n_pow_le (by omega)))
  grw [r.gain_le ((pow_dvd_pow _ r.n_le_pow).trans near) ne hg (c := 2 * s.S) ((hg.1 0).trans (by omega)) holds
    (by omega) hD hw, r.error_le_unit ge]
  push_cast; linarith

theorem exists_of_mem_sub {z} (h : z ∈ r.set t D w - r.set t D w) :
    ∃ y, (∀ j, y j ∈ part s.toFreeOrder .univ D (w + 1)) ∧ z = residue r.n r.ξ y := by
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := h
  exact ⟨x - y, fun j => part_sub_part (sub_mem_sub (hx j trivial) (hy j trivial)), by simp⟩

theorem exists_relation {Ψ} (le : r.set {s.one} c w ⊆ Ψ) (lt : gain a Ψ (r.set t D w) < log (r.set {s.one} c w).ncard) :
    ∃ x y, (∀ j, x j ∈ part s.toFreeOrder .univ c (w + 1)) ∧ (∀ j, y j ∈ part s.toFreeOrder .univ D (w + 1)) ∧
      residue r.n r.ξ (a • x) = residue r.n r.ξ y ∧ ∃ j, ∃ g ∈ box d c (w + 1), g ≠ 0 ∧ x j = s.θ g := by
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, ne, mem⟩ := exists_of_gain_lt le r.zero_mem_set r.zero_mem_set lt
  obtain ⟨y, hy, e⟩ := r.exists_of_mem_sub mem
  obtain ⟨j, ne⟩ := Function.ne_iff.1 (ne_of_apply_ne _ ne)
  obtain ⟨g, hg, eg⟩ := part_one.subset (hx j trivial)
  obtain ⟨g', hg', eg'⟩ := part_one.subset (hx' j trivial)
  exact ⟨x - x', y, fun j => part_sub_part (sub_mem_sub (hx j trivial) (hx' j trivial)), hy,
    by rwa [residue_smul, map_sub], j, g - g', sub_mem_box hg hg', sub_ne_zero.2 (by grind), by simp [eg, eg']⟩

theorem smul_eq {x y} (near : (R.ℓ : ℤ_[R.ℓ]) ^ r.n ∣ a - b) (fraction : s.IsFraction b h)
    (hx : ∀ j, x j ∈ part s.toFreeOrder t D w) (hy : ∀ j, y j ∈ part s.toFreeOrder .univ D' w)
    (e : residue r.n r.ξ (a • x) = residue r.n r.ξ y) (hD : D + (h + s.S) ≤ H) (hD' : D' + h ≤ H)
    (hw : w + 4 * H ≤ H * r.W) : b • x = y := by
  obtain ⟨g, ne, hg, holds⟩ := fraction
  refine smul_right_injective _ (r := s.θ g) (s.order.θ_ne_zero ne) ((r.fits (t := .univ) le_rfl le_rfl).injOn
    (fun j _ => ?_) (fun j _ => part_mono hD' (by omega) (θ_mul_mem_part hg (hg.1 0) (hy j))) ?_)
  · simpa [mul_assoc] using part_mono (w' := H * r.W) hD (by omega) (mul_mem_part s holds (hx j))
  · simp only [residue_smul, ← e, toZModPow_eq_iff.2 near]

end Register

end FontaineMazurTheory.DeRham.Algebraic
