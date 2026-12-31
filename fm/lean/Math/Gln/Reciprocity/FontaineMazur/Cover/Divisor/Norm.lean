import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {D D' : Pt K → ℝ} {a d u R R' τ τ' ε : ℝ} {ι : Type*}

namespace NormLE

protected theorem abs_le (h : NormLE τ D) (x : Pt K) : |D x| ≤ τ := (h x).1
theorem le (h : NormLE τ D) (x : Pt K) : D x ≤ τ := (le_abs_self _).trans (h x).1
theorem nonneg (h : NormLE τ D) : 0 ≤ τ := (abs_nonneg _).trans (h 1).1
theorem mono (h : NormLE τ D) (le : τ ≤ τ') : NormLE τ' D := fun x =>
  let ⟨a, ℓ, b, c⟩ := h x
  ⟨a.trans le, ℓ, b.trans le, fun y => (c y).trans (by gcongr)⟩
protected theorem zero (h : 0 ≤ τ) : NormLE τ (0 : Pt K → ℝ) := fun _ => ⟨by simpa, 0, by simpa, fun _ => by simp; positivity⟩
protected theorem add (h : NormLE τ D) (h' : NormLE τ' D') : NormLE (τ + τ') (D + D') := fun x => by
  obtain ⟨a, ℓ, b, c⟩ := h x
  obtain ⟨a', ℓ', b', c'⟩ := h' x
  refine ⟨(abs_add_le ..).trans (add_le_add a a'), ℓ + ℓ', norm_add_le_of_le b b', fun y => ?_⟩
  rw [add_mul]
  refine le_trans (le_of_eq ?_) ((abs_add_le ..).trans (add_le_add (c y) (c' y)))
  congr 1; simp; ring
theorem smul_abs (h : NormLE τ D) (a : ℝ) : NormLE (|a| * τ) (a • D) := fun x => by
  obtain ⟨le, ℓ, b, c⟩ := h x
  refine ⟨by simp; gcongr, a • ℓ, by rw [norm_smul, norm_eq_abs]; gcongr, fun y => ?_⟩
  rw [mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (c y) (abs_nonneg a))
  rw [← abs_mul]; congr 1; simp; ring
protected theorem smul (h : NormLE τ D) (ha : 0 ≤ a) : NormLE (a * τ) (a • D) := by simpa [abs_of_nonneg ha] using h.smul_abs a
protected theorem neg (h : NormLE τ D) : NormLE τ (-D) := by simpa using h.smul_abs (-1)
protected theorem sub (h : NormLE τ D) (h' : NormLE τ' D') : NormLE (τ + τ') (D - D') := sub_eq_add_neg D D' ▸ h.add h'.neg
protected theorem left (h : NormLE τ D) (x : Pt K) : NormLE τ (left x D) := fun y => by simpa [mul_assoc] using h (x⁻¹ * y)

protected theorem sum {s : Finset ι} {τ : ι → ℝ} {F : ι → Pt K → ℝ} (h : ∀ i ∈ s, NormLE (τ i) (F i)) :
    NormLE (∑ i ∈ s, τ i) (∑ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact .zero le_rfl
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

protected theorem right_central (h : NormLE τ D) (u : ℝ) : NormLE (exp u * τ) (right (.central u) D) :=
  right_central D u ▸ (h.left _).smul (exp_pos u).le

end NormLE

section Taylor

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

def secondJetSize (g : B → ℝ) (b : B) : ℝ := max |g b| (max ‖fderiv ℝ g b‖ ‖fderiv ℝ (fderiv ℝ g) b‖)

theorem contDiff_partialDeriv {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] {g : A → B → C}
    (h : ContDiff ℝ ∞ fun p : A × B => g p.1 p.2) : ContDiff ℝ ∞ fun p : A × B => fderiv ℝ (g p.1) p.2 :=
  ContDiff.fderiv (m := ∞) (f := fun p : A × B => g p.1) (h.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)

theorem continuous_secondJetSize {g : A → B → ℝ} (h : ContDiff ℝ ∞ fun p : A × B => g p.1 p.2) :
    Continuous fun p : A × B => secondJetSize (g p.1) p.2 :=
  h.continuous.abs.max ((contDiff_partialDeriv h).continuous.norm.max
    (contDiff_partialDeriv (g := fun a => fderiv ℝ (g a)) (contDiff_partialDeriv h)).continuous.norm)

theorem abs_taylor_le {g : B → ℝ} (h : ContDiff ℝ ∞ g) {b₀ b : B}
    (le : ∀ z ∈ Metric.closedBall b₀ ‖b - b₀‖, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ τ) :
    |g b - g b₀ - fderiv ℝ g b₀ (b - b₀)| ≤ τ * ‖b - b₀‖ ^ 2 := by
  obtain ⟨d₁, h₁⟩ := contDiff_infty_iff_fderiv.1 h
  have mem : b₀ ∈ Metric.closedBall b₀ ‖b - b₀‖ := by simp
  rw [sq, ← mul_assoc]
  refine (convex_closedBall b₀ _).norm_image_sub_le_of_norm_fderiv_le' (fun z _ => d₁ z) (fun z hz => ?_) mem
    (mem_closedBall_iff_norm.2 le_rfl)
  exact ((convex_closedBall b₀ _).norm_image_sub_le_of_norm_fderiv_le (fun z _ => h₁.differentiable (by simp) z) le mem hz).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) ((norm_nonneg _).trans (le _ mem)))

end Taylor

theorem LivesNear.normLE_of_local (near : LivesNear 0 R D) (h0 : 0 ≤ τ) (h : ∀ x : Pt K, |x.u| ≤ R + 1 →
    ∃ g, ContDiff ℝ ∞ g ∧ (∀ y : Pt K, D (x * y) = g y.coord) ∧
      ∀ b ∈ Metric.closedBall (Pt.coord (1 : Pt K)) 1, secondJetSize g b ≤ τ) : NormLE (3 * τ) D := by
  have key (x : Pt K) : |D x| ≤ τ ∧ ∃ ℓ : Pt.Ambient K →L[ℝ] ℝ, ‖ℓ‖ ≤ τ ∧ ∀ y : Pt K, ‖y.coord - Pt.coord (1 : Pt K)‖ ≤ 1 →
      |D (x * y) - D x - ℓ (y.coord - Pt.coord 1)| ≤ τ * ‖y.coord - Pt.coord (1 : Pt K)‖ ^ 2 := by
    rcases le_or_gt |x.u| (R + 1) with le | gt
    · obtain ⟨g, hg, e, size⟩ := h x le
      simp only [secondJetSize, max_le_iff] at size
      rw [show D x = g (Pt.coord 1) by simpa using e 1]
      have at_one := size _ (Metric.mem_closedBall_self zero_le_one)
      exact ⟨at_one.1, _, at_one.2.1, fun y hy => e y ▸ abs_taylor_le hg fun z hz => (size z (le_trans hz hy)).2.2⟩
    · rw [near.eq_zero (x := x) (by simp; linarith)]
      refine ⟨by simpa, 0, by simpa, fun y hy => ?_⟩
      have : |y.u| ≤ 1 := by simpa [Pt.coord] using (norm_fst_le _).trans hy
      rw [near.eq_zero (x := x * y) (by simp; grind)]
      simp; positivity
  intro x
  obtain ⟨a, ℓ, b, c⟩ := key x
  refine ⟨by linarith, ℓ, by linarith, fun y => ?_⟩
  rcases le_total ‖y.coord - Pt.coord (1 : Pt K)‖ 1 with le | ge
  · exact (c y le).trans (by gcongr; linarith)
  · have l : |ℓ (y.coord - Pt.coord 1)| ≤ _ := ℓ.le_of_opNorm_le b (y.coord - Pt.coord 1)
    have := mul_le_mul_of_nonneg_left (le_self_pow₀ ge two_ne_zero) h0
    linarith [(key (x * y)).1, abs_sub (D (x * y)) (D x), abs_sub (D (x * y) - D x) (ℓ (y.coord - Pt.coord 1)),
      le_mul_of_one_le_right h0 ge]

theorem exists_continuous_normBound {f : Pt.Ambient K → Pt.Ambient K → ℝ}
    (hf : ContDiff ℝ ∞ fun p : Pt.Ambient K × Pt.Ambient K => f p.1 p.2) {F : Pt K → Pt K → ℝ}
    (e : ∀ k y, F k y = f k.coord y.coord) (R : ℝ) : ∃ σ : Pt K → ℝ, Continuous σ ∧
      (∀ k : Pt K, (∀ b, f k.coord b = 0) → σ k ≤ 0) ∧ ∀ k, LivesNear 0 R (F k) → NormLE (σ k) (F k) := by
  let g (a : Pt.Ambient K × Pt.Ambient K) (b : Pt.Ambient K) := f a.1 (Pt.ambientMul a.2 b)
  have hg : ContDiff ℝ ∞ fun p : _ × _ => g p.1 p.2 :=
    hf.comp (contDiff_fst.fst.prodMk (Pt.contDiff_ambientMul contDiff_fst.snd contDiff_snd))
  let s (k : Pt K) (q : Pt K × Pt.Ambient K) := secondJetSize (g (k.coord, q.1.coord)) q.2
  have hs : Continuous fun p : _ × _ => s p.1 p.2 := (continuous_secondJetSize hg).comp
    ((Pt.continuous_coord.fst'.prodMk Pt.continuous_coord.fst'.snd').prodMk continuous_snd.snd)
  have cpt := (Pt.isCompact_preimage_u (K := K) (isCompact_closedBall 0 (R + 1))).prod (isCompact_closedBall (Pt.coord (1 : Pt K)) 1)
  refine ⟨_, (cpt.continuous_sSup (f := s) hs).const_mul 3, fun k zero => ?_, fun k near => ?_⟩
  · refine mul_nonpos_of_nonneg_of_nonpos zero_le_three (Real.sSup_nonpos (forall_mem_image.2 fun q _ => ?_))
    simp [s, g, zero, secondJetSize]
  · refine near.normLE_of_local (Real.sSup_nonneg (forall_mem_image.2 fun _ _ => le_max_of_le_left (abs_nonneg _)))
      fun x hx => ⟨g (k.coord, x.coord), hg.comp (contDiff_prodMk_right _), by simp [g, e, Pt.coord_mul], fun b hb => ?_⟩
    exact le_csSup (cpt.bddAbove_image (hs.comp (Continuous.prodMk_right k)).continuousOn) ⟨(x, b), ⟨by simpa using hx, hb⟩, rfl⟩

theorem eventually_normLE_sub_of_family {f : Pt.Ambient K → Pt.Ambient K → ℝ}
    (hf : ContDiff ℝ ∞ fun p : Pt.Ambient K × Pt.Ambient K => f p.1 p.2) {F : Pt K → Pt K → ℝ}
    (e : ∀ k y, F k y = f k.coord y.coord) (near : ∀ k, LivesNear 0 (R + |k.u|) (F k)) (pos : 0 < ε) (k₀ : Pt K) :
    ∀ᶠ k in 𝓝 k₀, NormLE ε (F k - F k₀) := by
  obtain ⟨σ, cont, zero, le⟩ := exists_continuous_normBound (f := fun a b => f a b - f k₀.coord b)
    (hf.sub (hf.comp (contDiff_const.prodMk contDiff_snd))) (F := fun k => F k - F k₀) (by simp [e]) (R + (|k₀.u| + 1))
  filter_upwards [(cont.tendsto k₀).eventually_le_const ((zero k₀ (by simp)).trans_lt pos),
    (Pt.continuous_u.abs.tendsto k₀).eventually_le_const (lt_add_one _)] with k small close
  exact (le k (((near k).mono (by linarith)).sub ((near k₀).mono (by linarith)))).mono small

theorem eventually_pos_and_mul_lt (C : ℝ) (pos : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t * C < ε :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (((continuous_mul_const C).tendsto 0).eventually_lt_const (by simpa)))

theorem IsTest.exists_normLE_right (h : IsTest D) : ∃ τ > 0, ∀ k, NormLE (k.freq * τ) (right k D) := by
  obtain ⟨f, hf, e⟩ := h.1
  obtain ⟨R, -, near⟩ := h.exists_livesNear
  obtain ⟨σ, cont, -, le⟩ := exists_continuous_normBound (f := fun a b => exp a.1 * f (Pt.ambientMul b a)) (by fun_prop)
    (F := fun k => right k D) (fun k y => by rw [right_apply, e, Pt.coord_mul]; rfl) R
  obtain ⟨τ, bound⟩ := (isCompact_range (f := fun κ : K => σ ⟨0, κ⟩) (by fun_prop)).bddAbove
  refine ⟨max τ 1, by positivity, fun k => ?_⟩
  have := ((le ⟨0, k.sheet⟩ (by simpa using near.right ⟨0, k.sheet⟩)).mono
    ((bound ⟨k.sheet, rfl⟩).trans (le_max_left τ 1))).right_central k.u
  rwa [right_right, Pt.central_mul_sheet] at this

theorem IsTest.exists_normLE (h : IsTest D) : ∃ τ > 0, NormLE τ D :=
  h.exists_normLE_right.imp fun _ h => ⟨h.1, by simpa using h.2 1⟩

theorem IsTest.eventually_normLE_smul (h : IsTest D) (pos : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0, NormLE ε (t • D) :=
  let ⟨τ, _, le⟩ := h.exists_normLE
  (eventually_pos_and_mul_lt τ pos).mono fun _ ht => (le.smul ht.1.le).mono ht.2.le

theorem IsTest.eventually_normLE_right (h : IsTest D) (pos : 0 < ε) (k₀ : Pt K) :
    ∀ᶠ k in 𝓝 k₀, NormLE ε (right k D - right k₀ D) := by
  obtain ⟨f, hf, e⟩ := h.1
  obtain ⟨R, -, near⟩ := h.exists_livesNear
  exact eventually_normLE_sub_of_family (R := R) (f := fun a b => exp a.1 * f (Pt.ambientMul b a)) (by fun_prop)
    (F := fun k => right k D) (fun k y => by rw [right_apply, e, Pt.coord_mul]; rfl)
    (fun k => by simpa using (near.right k).recentre 0) pos k₀

theorem IsTest.eventually_normLE_left (h : IsTest D) (pos : 0 < ε) (x₀ : Pt K) :
    ∀ᶠ x in 𝓝 x₀, NormLE ε (left x D - left x₀ D) := by
  obtain ⟨f, hf, e⟩ := h.1
  obtain ⟨R, -, near⟩ := h.exists_livesNear
  exact eventually_normLE_sub_of_family (R := R) (f := fun a b => f (Pt.ambientMul (Pt.ambientInv a) b)) (by fun_prop)
    (F := fun k => left k D) (fun k y => by rw [left_apply, e, Pt.coord_mul, Pt.coord_inv])
    (fun k => by simpa using (near.left k).recentre 0) pos x₀

namespace IsSmall

protected theorem zero (h : 0 ≤ τ) : IsSmall u R τ (0 : Pt K → ℝ) := ⟨.zero, .zero, .zero h⟩

variable (h : IsSmall u R τ D)
include h

theorem mono (hR : R ≤ R') (hτ : τ ≤ τ') : IsSmall u R' τ' D := ⟨h.1, h.2.mono hR, h.3.mono hτ⟩
theorem recentre (v : ℝ) : IsSmall v (R + |u - v|) τ D := ⟨h.1, h.2.recentre v, h.3⟩
protected theorem add (h' : IsSmall u R τ' D') : IsSmall u R (τ + τ') (D + D') := ⟨h.1.add h'.1, h.2.add h'.2, h.3.add h'.3⟩
protected theorem sub (h' : IsSmall u R τ' D') (le : D' ≤ D) : IsSmall u R (τ + τ') (D - D') := ⟨h.1.sub h'.1 le, h.2.sub h'.2, h.3.sub h'.3⟩
protected theorem smul (ha : 0 ≤ a) : IsSmall u R (a * τ) (a • D) := ⟨h.1.smul ha, h.2.smul a, h.3.smul ha⟩
theorem smul_of_le_one (ha : 0 ≤ a) (le : a ≤ 1) : IsSmall u R τ (a • D) := (h.smul ha).mono le_rfl (mul_le_of_le_one_left h.3.nonneg le)
protected theorem left (x : Pt K) : IsSmall (x.u + u) R τ (left x D) := ⟨h.1.left x, h.2.left x, h.3.left x⟩
protected theorem right_central (v : ℝ) : IsSmall (u - v) R (exp v * τ) (right (.central v) D) := ⟨h.1.right _, h.2.right _, h.3.right_central v⟩
theorem admissible (hR : 0 ≤ R) (lt : 2 * R * τ < d) : Admissible d D := h.2.admissible hR h.3.le lt
theorem deg_le (hR : 0 ≤ R) : deg D ≤ 2 * R * τ := le_of_forall_gt fun _ lt => (h.admissible hR lt).deg_lt h.integrable

end IsSmall

theorem IsTestDivisor.exists_isSmall (h : IsTestDivisor D) : ∃ R > 0, ∃ τ > 0, IsSmall 0 R τ D :=
  let ⟨R, pos, near⟩ := h.exists_livesNear
  let ⟨τ, pos', le⟩ := h.exists_normLE
  ⟨R, pos, τ, pos', h, near, le⟩

variable (K) in
theorem exists_base_plateau (R : ℝ) : ∃ c, Weil.IsTest c ∧ 0 ≤ c ∧ c ≤ 1 ∧ (∀ u, |u| ≤ R → c u = 1) ∧ ∃ C > 0, ∀ u,
    IsSmall u (R + 1) C (base (translate u c) : Pt K → ℝ) ∧
    ∀ {τ} {D : Pt K → ℝ}, LivesNear u R D → NormLE τ D → D ≤ τ • base (translate u c) := by
  obtain ⟨χ, hχ, le, one, zero⟩ := exists_plateau_ball (1 : Pt K) (lt_add_one R)
  have e (u : ℝ) : dist (⟨u, 1⟩ : Pt K) 1 = |u| := by simp [Pt.dist_eq]
  have test : IsTestDivisor (base fun u => χ ⟨u, 1⟩ : Pt K → ℝ) := isTestDivisor_base (hχ.sheet 1) fun _ => hχ.apply_nonneg _
  obtain ⟨C, pos, bound⟩ := test.exists_normLE
  have small : IsSmall 0 (R + 1) C _ := ⟨test, fun x hx => by simpa [e] using (zero _ hx).le, bound⟩
  refine ⟨_, hχ.sheet 1, fun _ => hχ.apply_nonneg _, fun u => le ⟨u, 1⟩, fun u hu => one _ (by rwa [e]), C, pos,
    fun u => ⟨by simpa [left_base] using small.left (.central u), fun {τ D} near bound x => ?_⟩⟩
  change D x ≤ τ * χ ⟨x.u - u, 1⟩
  by_cases hx : D x = 0
  · exact hx.trans_le (mul_nonneg bound.nonneg (hχ.apply_nonneg _))
  · rw [one _ ((e _).trans_le (near x hx)), mul_one]; exact bound.le x

end FontaineMazurTheory.Cover
