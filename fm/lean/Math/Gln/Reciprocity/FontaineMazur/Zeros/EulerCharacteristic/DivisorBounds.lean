import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.Defs
import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.NearlyNull

namespace FontaineMazurTheory.Zeros.Bounded

open Cover Filter

variable {K : Type} [Group K] [SheetGroup K] {Q : Form K} {A B A' B' t ε : ℝ} {D D' : Pt K → ℝ}

theorem of_half {N : ℝ → ℝ} (hD : IsTestDivisor D) (pair : ∀ x, Q D x ≤ A * x.freq + B) (hN : Weil.IsNullDivisor N)
    (le : D ≤ base N) (hA : 2 * Weil.deg N ≤ A) (hB : 2 * Weil.wt N ≤ B) : Bounded Q A B D :=
  ⟨hD, pair, (2 : ℝ) • N, hN.smooth.smul 2, (hN.smul zero_le_two).isNull, fun x => by simpa using le x,
    by rwa [Weil.deg_smul], by rwa [Weil.wt_smul]⟩

theorem exists_half (h : Bounded Q A B D) : ∃ N, Weil.IsNullDivisor N ∧ D ≤ base N ∧ 2 * Weil.deg N ≤ A ∧ 2 * Weil.wt N ≤ B := by
  obtain ⟨a, smooth, null, le, hA, hB⟩ := h.exists_null
  exact ⟨(2⁻¹ : ℝ) • a, .smul ⟨smooth, null, fun u => (mul_nonneg zero_le_two (h.nonneg ⟨u, 1⟩)).trans (le _)⟩ (by simp),
    fun x => (le_inv_mul_iff₀ two_pos).2 (le x), by simpa [Weil.deg_smul], by simpa [Weil.wt_smul]⟩

protected theorem zero (hA : 0 ≤ A) (hB : 0 ≤ B) : Bounded Q A B 0 :=
  of_half .zero (fun x => by rw [show Q 0 x = 0 by simpa using Q.map_smul .zero 0 x]; positivity) .zero le_rfl (by simpa) (by simpa)

theorem mono (h : Bounded Q A B D) (hA : A ≤ A') (hB : B ≤ B') : Bounded Q A' B' D :=
  let ⟨_, hN, le, a, b⟩ := h.exists_half
  of_half h.1 (fun x => (h.pairing_le x).trans (by gcongr)) hN le (a.trans hA) (b.trans hB)

protected theorem add (h : Bounded Q A B D) (h' : Bounded Q A' B' D') : Bounded Q (A + A') (B + B') (D + D') := by
  obtain ⟨N, hN, le, a, b⟩ := h.exists_half
  obtain ⟨N', hN', le', a', b'⟩ := h'.exists_half
  refine of_half (h.1.add h'.1) (fun x => ?_) (hN.add hN') (add_le_add le le') ?_ ?_
  · linarith [Q.map_add h.1.1 h'.1.1 x, h.pairing_le x, h'.pairing_le x]
  · linarith [Weil.deg_add hN.regular hN'.regular]
  · linarith [Weil.wt_add hN.regular hN'.regular]

protected theorem smul (h : Bounded Q A B D) (ht : 0 ≤ t) : Bounded Q (t * A) (t * B) (t • D) := by
  obtain ⟨N, hN, le, a, b⟩ := h.exists_half
  refine of_half (h.1.smul ht) (fun x => ?_) (hN.smul ht) (smul_le_smul_of_nonneg_left le ht) ?_ ?_
  · rw [Q.map_smul h.1.1]; nlinarith [h.pairing_le x]
  · rw [Weil.deg_smul]; nlinarith
  · rw [Weil.wt_smul]; nlinarith

protected theorem left (h : Bounded Q A B D) (x : Pt K) : Bounded Q A (x.freq * B) (left x D) := by
  obtain ⟨N, hN, le, a, b⟩ := h.exists_half
  have := x.frequency_pos₂
  refine of_half (h.1.left x) (fun y => ?_) (hN.translate x.u) (left_base x N ▸ left_mono x le) (by rwa [Weil.deg_translate]) ?_
  · rw [pairing_left Q h.1.1]
    refine (mul_le_mul_of_nonneg_left (h.pairing_le _) this.le).trans_eq ?_
    simp; field_simp
  · rw [Weil.wt_translate, ← Pt.freq]; nlinarith

theorem deg_le (h : Bounded Q A B D) : deg D ≤ A := by
  obtain ⟨N, hN, le, a, -⟩ := h.exists_half
  linarith [deg_mono h.integrable (integrable_base hN.integrable) le, deg_base (K := K) N, Weil.deg_nonneg hN.nonneg]

protected theorem reflect (h : Bounded Q A B D) : Bounded Q B A (reflect D) := by
  obtain ⟨N, hN, le, a, b⟩ := h.exists_half
  refine of_half h.1.reflect (fun x => ?_) hN.reflect (reflect_base (K := K) N ▸ reflect_mono le) (by rwa [Weil.deg_reflect])
    (by rwa [Weil.wt_reflect])
  have := x.frequency_pos₂
  rw [pairing_reflect Q h.1.1]
  refine (mul_le_mul_of_nonneg_left (h.pairing_le _) this.le).trans_eq ?_
  simp; field_simp; ring

theorem wt_le (h : Bounded Q A B D) : wt D ≤ B := deg_reflect D ▸ h.reflect.deg_le

theorem isSlight (h : Bounded Q A B D) (lt : A < 1) : IsSlight D :=
  let ⟨_, hN, le, a, _⟩ := h.exists_half
  ⟨h.1, .of_le_base le hN.integrable (by linarith)⟩

theorem exists_nearlyNull (h : Bounded Q A B D) (pos : 0 < ε) : ∃ D', D ≤ D' ∧ Bounded Q A B D' ∧ NearlyNull Q ε D' := by
  rcases eq_or_ne D 0 with rfl | ne
  · exact ⟨0, le_rfl, h, NearlyNull.zero.weaken pos.le⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ne
  have hA := (h.isBump.deg_pos hx).trans_le h.deg_le
  have hB := (h.reflect.isBump.deg_pos (x := x⁻¹) (by simpa [x.frequency_pos₂.ne'] using hx)).trans_le h.reflect.deg_le
  obtain ⟨N, hN, le, a, b⟩ := h.exists_half
  obtain ⟨η, lim, null⟩ := exists_nearlyNull_cutoff Q hN
  obtain ⟨n, le, small⟩ := ((eventually_le_base_cutoff h.1.1 hN.nonneg le).and
    (lim.eventually_le_const (lt_min pos (lt_min (half_pos hA) (half_pos hB))))).exists
  simp only [le_min_iff] at small
  have cut := Weil.cutoff_le hN.nonneg n
  refine ⟨_, le, of_half (isTestDivisor_base (hN.smooth.isTest_cutoff n) (Weil.cutoff_nonneg hN.nonneg n)) (fun y => ?_) hN
    (base_mono cut) a b, (null n).weaken small.1⟩
  have := (abs_le.1 (null n y)).1
  rw [deg_base, wt_base] at this
  nlinarith [y.frequency_pos₂, Weil.deg_mono (hN.regular.cutoff n) hN.regular cut, Weil.wt_mono (hN.regular.cutoff n) hN.regular cut]

theorem _root_.FontaineMazurTheory.Zeros.exists_bounded (off : ∀ D x, IsTestDivisor D → D x = 0 → 0 ≤ Q D x) (hD : IsTestDivisor D) :
    ∃ β > 0, Bounded Q β β D := by
  obtain ⟨C, pos, le⟩ := exists_abs_le_bell hD.1
  replace le : D ≤ base (C • Weil.bell) := fun x => (le_abs_self _).trans (le x)
  have hN := Weil.isNullDivisor_bell.smul pos.le
  obtain ⟨c, η, hc, above, null⟩ : ∃ c η, IsTestDivisor c ∧ D ≤ c ∧ NearlyNull Q η c := by
    obtain ⟨n, le⟩ := (eventually_le_base_cutoff hD.1 hN.nonneg le).exists
    obtain ⟨η, -, null⟩ := exists_nearlyNull_cutoff Q hN
    exact ⟨_, _, isTestDivisor_base (hN.smooth.isTest_cutoff n) (Weil.cutoff_nonneg hN.nonneg n), le, null n⟩
  obtain ⟨M, hM⟩ := IsCompact.bddAbove_image hc.hasCompactSupport (Q.continuous hD.1).continuousOn
  obtain ⟨β, h⟩ : ∃ β, 2 * C ⊔ M ⊔ (deg c + η) ⊔ (wt c + η) ≤ β := ⟨_, le_rfl⟩
  simp only [sup_le_iff] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨β, by linarith, of_half hD (fun x => ?_) hN le (by simpa [Weil.deg_smul]) (by simpa [Weil.wt_smul])⟩
  have := x.frequency_pos₂
  by_cases hx : c x = 0
  · have add := Q.map_add (hc.1.sub hD.1) hD.1 x
    rw [sub_add_cancel] at add
    have := off _ x (hc.sub hD above) (by simpa [hx] using le_antisymm (hx ▸ above x) (hD.apply_nonneg x))
    nlinarith [(abs_le.1 (null x)).1]
  · nlinarith [hM ⟨x, subset_tsupport _ hx, rfl⟩]

end FontaineMazurTheory.Zeros.Bounded
