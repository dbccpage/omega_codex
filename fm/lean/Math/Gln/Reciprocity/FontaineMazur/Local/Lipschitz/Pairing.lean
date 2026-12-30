import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Mollification
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Defs

noncomputable section

open MeasureTheory Set Filter Topology

namespace FontaineMazurTheory.Local.Lipschitz

open Cover

variable {K : Type} [Group K] [SheetGroup K] {len D D' : Pt K → ℝ} {A A' M a t ε : ℝ} {F F' : ℕ → Pt K → ℝ} {Q : Form K}

structure Modest (len : Pt K → ℝ) (Q : Form K) (M : ℝ) : Prop where
  abs_u_le : ∀ x, |x.u| ≤ len x
  tame : ∀ {D}, IsTestDivisor D → ∃ C, Kernel.Tame Q C D
  le : ∀ {D} {t : ℝ}, 1 ≤ t → IsTestDivisor D → D ≤ 1 → Lip len (t ^ 2) D → -(M * t) ≤ Q D 1

theorem form_sub (Q : Form K) (h : IsTest D) (h' : IsTest D') (x : Pt K) : Q (D - D') x = Q D x - Q D' x := by
  have := Q.map_add (h.sub h') h' x
  rw [sub_add_cancel] at this
  linarith

theorem nonneg_of_tame {C : ℝ} (h : Kernel.Tame Q C D) : 0 ≤ C := le_trans (h.nonneg 1) (h.le 1)

def extend (len : Pt K → ℝ) (Q : Form K) (D : Pt K → ℝ) (x : Pt K) : ℝ :=
  limUnder atTop fun n => Q (Classical.epsilon (fun F => ∃ A, Approx len A D F) n) x

namespace Modest

variable (m : Modest len Q M)
include m

theorem len_nonneg : 0 ≤ len := fun x => (abs_nonneg _).trans (m.abs_u_le x)

theorem exists_lip_base {c : ℝ → ℝ} (h : Weil.IsTest c) : ∃ k, 0 ≤ k ∧ Lip len k (base c) := by
  obtain ⟨k, lip⟩ := h.exists_lipschitzWith
  refine ⟨k, k.2, fun x y => (lip.dist_le_mul x.u y.u).trans (mul_le_mul_of_nonneg_left ?_ k.2)⟩
  simpa [Real.dist_eq, abs_sub_comm, neg_add_eq_sub] using m.abs_u_le (x⁻¹ * y)

theorem le_pairing (ha : 0 < a) (ht : 1 ≤ t) (h : IsTestDivisor D) (le : ∀ x, D x ≤ a) (lip : Lip len (a * t ^ 2) D)
    (x : Pt K) : -(a * M * t * x.freq) ≤ Q D x := by
  have l : Lip len (a * t ^ 2) (left x⁻¹ D) := lip.mul_left _
  have := m.le ht ((h.left x⁻¹).smul (inv_pos.2 ha).le) (fun y => inv_mul_le_one_of_le₀ (le _) ha.le)
    (by simpa only [inv_mul_cancel_left₀ ha.ne'] using l.smul (inv_pos.2 ha).le)
  have e := Q.map_left (h.left x⁻¹).1 x 1
  rw [left_left, mul_inv_cancel, left_one, mul_one] at e
  rw [Q.map_smul (h.left _).1, le_inv_mul_iff₀ ha] at this
  nlinarith [x.frequency_pos₂]

theorem exists_abs_le {R : ℝ} (hR : 0 < R) : ∃ B > 0, ∀ {D a t}, 0 < a → 1 ≤ t → IsTest D → LivesNear 0 R D →
    (∀ x, |D x| ≤ a) → Lip len (a * t ^ 2) D → ∀ x, |Q D x| ≤ B * a * t * (1 + x.freq) := by
  obtain ⟨c, test, nonneg, le_one, one⟩ : ∃ c, Weil.IsTest c ∧ 0 ≤ c ∧ (∀ u, c u ≤ 1) ∧ ∀ u, |u| ≤ R → c u = 1 :=
    ⟨_, Weil.isTest_plateau one_pos (-R - 1) R, Weil.plateau_nonneg one_pos (by linarith), Weil.plateau_le_one _ _ _,
      fun u h => Weil.plateau_eq_one one_pos (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2⟩
  obtain ⟨k, hk, lipc⟩ := m.exists_lip_base test
  obtain ⟨C, tame⟩ := m.tame (isTestDivisor_base test nonneg)
  have hC := nonneg_of_tame tame
  refine ⟨(2 + k) * (|M| + 1) + C, by positivity, fun {D a t} ha ht => ?_⟩
  have key {D} (h : IsTest D) (lives : LivesNear 0 R D) (le : ∀ x, |D x| ≤ a) (lip : Lip len (a * t ^ 2) D) (x : Pt K) :
      -(((2 + k) * (|M| + 1) + C) * a * t * (1 + x.freq)) ≤ Q D x := by
    have sq : 1 ≤ t ^ 2 := one_le_pow₀ ht
    have := m.le_pairing (a := (2 + k) * a) (D := a • base c + D) (by positivity) ht
      ⟨((isTest_base test).smul a).add h, fun y => show 0 ≤ a * c y.u + D y by
        by_cases zero : D y = 0
        · rw [zero, add_zero]; exact mul_nonneg ha.le (nonneg _)
        · rw [one _ (by simpa using lives y zero)]; linarith [(abs_le.1 (le y)).1]⟩
      (fun y => show a * c y.u + D y ≤ _ by nlinarith [(abs_le.1 (le y)).2, le_one y.u])
      (((lipc.smul ha.le).add lip).mono m.len_nonneg (by nlinarith [mul_nonneg ha.le hk])) x
    rw [Q.map_add ((isTest_base test).smul a) h, Q.map_smul (isTest_base test)] at this
    have h1 : (2 + k) * a * M * t * x.freq ≤ (2 + k) * a * (|M| + 1) * t * (1 + x.freq) := by
      gcongr <;> linarith [le_abs_self M]
    have h2 : a * Q (base c) x ≤ a * (C * (1 + x.freq) * t) :=
      mul_le_mul_of_nonneg_left ((abs_le.1 (tame.pairing x)).2.trans (le_mul_of_one_le_right (by positivity) ht)) ha.le
    linarith
  refine fun h lives le lip x => abs_le.2 ⟨key h lives le lip x, ?_⟩
  have := key h.neg lives.neg (by simpa using le) lip.neg x
  rw [← neg_one_smul ℝ D, Q.map_smul h] at this
  linarith

theorem eventually_tame (hD : IsBump D) (A : ℝ) :
    ∀ᶠ C in atTop, ∀ {F}, IsTestDivisor F → F ≤ D → Lip len A F → Kernel.Tame Q C F := by
  obtain ⟨R, hR, lives⟩ := hD.exists_livesNear
  obtain ⟨a, ha, bound⟩ := hD.exists_le
  obtain ⟨B, -, hB⟩ := m.exists_abs_le hR
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop a, eventually_ge_atTop (B * max a A * 1)]
    with C h1 h2 h3 F h le lip
  have l := lives.of_le h.nonneg le
  refine ⟨h, l.mono h1, fun x => ((le x).trans (bound x)).trans h2, fun x => le_trans ?_
    (mul_le_mul_of_nonneg_right h3 (by positivity))⟩
  exact hB (lt_max_of_lt_left ha) le_rfl h.1 l
    (fun x => le_max_of_le_left ((abs_of_nonneg (h.nonneg x)).trans_le ((le x).trans (bound x))))
    (lip.mono m.len_nonneg (by simp)) x

theorem cauchy (h : Approx len A D F) (h' : Approx len A' D F') (pos : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ x, |Q (F i) x - Q (F' j) x| ≤ ε * (1 + x.freq) := by
  obtain ⟨R, hR, lives⟩ := h.isBump.exists_livesNear
  obtain ⟨B, hB, bound⟩ := m.exists_abs_le hR
  obtain ⟨t, ht, large⟩ := exists_ge_ge 1 ((A + A') * B / ε)
  have ha : 0 < ε / (B * t) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.near _ ha).and (h'.near _ ha))
  refine ⟨N, fun i hi j hj x => ?_⟩
  rw [← form_sub Q (h.test i).1 (h'.test j).1]
  refine (bound ha ht ((h.test i).1.sub (h'.test j).1)
    ((lives.of_le (h.test i).nonneg (h.le i)).sub (lives.of_le (h'.test j).nonneg (h'.le j)))
    (fun y => abs_sub_le_iff.2 ⟨by linarith [(hN j hj).2 y, h.le i y], by linarith [(hN i hi).1 y, h'.le j y]⟩)
    (((h.lip i).sub (h'.lip j)).mono m.len_nonneg ?_) x).trans_eq (by field_simp)
  rw [div_le_iff₀ pos] at large
  field_simp
  linarith

theorem eventually_near (h : Approx len A D F) (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, |Q (F n) x - extend len Q D x| ≤ ε * (1 + x.freq) := by
  obtain ⟨A', h'⟩ := Classical.epsilon_spec (p := fun F => ∃ A, Approx len A D F) ⟨F, A, h⟩
  obtain ⟨N, hN⟩ := m.cauchy h h' pos
  refine eventually_atTop.2 ⟨N, fun i hi x => le_of_tendsto ((CauchySeq.tendsto_limUnder ?_).const_sub _).abs
    (eventually_atTop.2 ⟨N, fun j hj => hN i hi j hj x⟩)⟩
  refine Metric.cauchySeq_iff.2 fun e he => ?_
  obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt he (1 + x.freq)
  exact (m.cauchy h' h' hη).imp fun _ k i hi j hj => (k i hi j hj x).trans_lt (by linarith)

theorem eventually_near_of_le (h : Approx len A D F) (pos : 0 < ε) (b : ℝ) :
    ∀ᶠ n in atTop, ∀ x, x.freq ≤ b → |Q (F n) x - extend len Q D x| < ε :=
  have ⟨_, hη, lt⟩ := exists_pos_mul_lt pos (1 + b)
  (m.eventually_near h hη).mono fun _ k x le => (k x).trans_lt (by nlinarith)

theorem tendsto (h : Approx len A D F) (x : Pt K) : Tendsto (fun n => Q (F n) x) atTop (𝓝 (extend len Q D x)) :=
  Metric.tendsto_nhds.2 fun _ pos => (m.eventually_near_of_le h pos _).mono fun _ k => k x le_rfl

theorem continuous_extend (h : Approx len A D F) : Continuous (extend len Q D) :=
  TendstoLocallyUniformly.continuous (F := fun n => Q (F n)) (p := atTop) (Metric.tendstoLocallyUniformly_iff.2
    fun _ pos x => ⟨_, (Pt.continuous_frequency.tendsto x).eventually_le_const (lt_add_one _),
      (m.eventually_near_of_le h pos (x.freq + 1)).mono fun _ k y hy => (dist_comm ..).trans_lt (k y hy)⟩)
    (.of_forall fun n => Q.continuous (h.test n).1)

theorem extend_add (h : Approx len A D F) (h' : Approx len A' D' F') (x : Pt K) :
    extend len Q (D + D') x = extend len Q D x + extend len Q D' x :=
  tendsto_nhds_unique ((m.tendsto (h.add h') x).congr fun n => Q.map_add (h.test n).1 (h'.test n).1 x)
    ((m.tendsto h x).add (m.tendsto h' x))

theorem extend_smul (h : Approx len A D F) (ha : 0 ≤ a) (x : Pt K) : extend len Q (a • D) x = a * extend len Q D x :=
  tendsto_nhds_unique ((m.tendsto (h.smul ha) x).congr fun n => Q.map_smul (h.test n).1 a x) ((m.tendsto h x).const_mul a)

theorem extend_base {c : ℝ → ℝ} (h : Weil.IsTest c) (nonneg : 0 ≤ c) (x : Pt K) :
    extend len Q (base c) x = Weil.pairing c x.u :=
  have ⟨_, _, lip⟩ := m.exists_lip_base h
  (tendsto_nhds_unique (m.tendsto (.const (isTestDivisor_base h nonneg) lip) x) tendsto_const_nhds).trans (Q.map_base h x)

theorem le_extend (h : Approx len 1 D F) (le : D ≤ 1) (x : Pt K) : -(M * x.freq) ≤ extend len Q D x :=
  ge_of_tendsto' (m.tendsto h x) fun n => by
    simpa using m.le_pairing one_pos le_rfl (h.test n) ((h.le n).trans le) (by simpa using h.lip n) x

end Modest

end FontaineMazurTheory.Local.Lipschitz
