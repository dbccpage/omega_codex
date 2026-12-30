import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.AdditionalVariables

noncomputable section

open MeasureTheory Set MetricLattice RealFiltration

namespace FontaineMazurTheory.Local.Principle

variable {X Y Z : Type} {s : Set X} {m : (X → ℝ) → ℝ}

def IsMean (s : Set X) (m : (X → ℝ) → ℝ) : Prop :=
  ∃ (ι : Type) (u : Finset ι) (p : ι → ℝ) (x : ι → X), (∀ i ∈ u, 0 ≤ p i ∧ x i ∈ s) ∧ ∑ i ∈ u, p i = 1 ∧
    ∀ f, m f = ∑ i ∈ u, p i * f (x i)

theorem isMean_div {ι : Type} {u : Finset ι} {p : ι → ℝ} {x : ι → X} {k : ℝ} (pos : 0 < k)
    (h : ∀ i ∈ u, 0 ≤ p i ∧ x i ∈ s) (total : ∑ i ∈ u, p i = k) : IsMean s fun f => (∑ i ∈ u, p i * f (x i)) / k :=
  ⟨ι, u, (p · / k), x, fun i hi => ⟨div_nonneg (h i hi).1 pos.le, (h i hi).2⟩,
    by rw [← Finset.sum_div, total, div_self pos.ne'], fun f => by simp [Finset.sum_div, div_mul_eq_mul_div]⟩

namespace IsMean

variable (h : IsMean s m) {f g : X → ℝ}
include h

theorem mono (le : ∀ x ∈ s, f x ≤ g x) : m f ≤ m g := by
  obtain ⟨ι, u, p, x, hp, -, e⟩ := h
  rw [e, e]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le _ (hp i hi).2) (hp i hi).1

theorem add (f g : X → ℝ) : (m fun x => f x + g x) = m f + m g := by
  obtain ⟨ι, u, p, x, -, -, e⟩ := h
  simp [e, mul_add, Finset.sum_add_distrib]

theorem sub (f g : X → ℝ) : (m fun x => f x - g x) = m f - m g := by
  obtain ⟨ι, u, p, x, -, -, e⟩ := h
  simp [e, mul_sub]

theorem const (c : ℝ) : (m fun _ => c) = c := by
  obtain ⟨ι, u, p, x, -, one, e⟩ := h
  rw [e, ← Finset.sum_mul, one, one_mul]

theorem const_mul (c : ℝ) (f : X → ℝ) : (m fun x => c * f x) = c * m f := by
  obtain ⟨ι, u, p, x, -, -, e⟩ := h
  simp [e, Finset.mul_sum, mul_left_comm]

theorem le_const {c : ℝ} (le : ∀ x ∈ s, f x ≤ c) : m f ≤ c := (h.mono le).trans (h.const c).le

theorem const_le {c : ℝ} (le : ∀ x ∈ s, c ≤ f x) : c ≤ m f := (h.const c).ge.trans (h.mono le)

theorem exists_le (f : X → ℝ) : ∃ x ∈ s, f x ≤ m f := by
  obtain ⟨ι, u, p, x, hp, one, e⟩ := h
  obtain ⟨i, hi, least⟩ := u.exists_min_image (f ∘ x) (Finset.nonempty_of_sum_ne_zero (one ▸ one_ne_zero))
  refine ⟨x i, (hp i hi).2, ?_⟩
  rw [e, ← one_mul (f (x i)), ← one, Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (least j hj) (hp j hj).1

theorem exists_ge (f : X → ℝ) : ∃ x ∈ s, m f ≤ f x := by
  obtain ⟨x, hx, le⟩ := h.exists_le fun x => -1 * f x
  rw [h.const_mul] at le
  exact ⟨x, hx, by linarith⟩

theorem map {t : Set Y} (k : X → Y) (maps : ∀ x ∈ s, k x ∈ t) : IsMean t fun f => m fun x => f (k x) := by
  obtain ⟨ι, u, p, x, hp, one, e⟩ := h
  exact ⟨ι, u, p, k ∘ x, fun i hi => ⟨(hp i hi).1, maps _ (hp i hi).2⟩, one, fun _ => e _⟩

theorem map₂ {t : Set Y} {r : Set Z} {n} (h' : IsMean t n) (k : X → Y → Z) (maps : ∀ x ∈ s, ∀ y ∈ t, k x y ∈ r) :
    IsMean r fun f => n fun y => m fun x => f (k x y) := by
  obtain ⟨ι, u, p, x, hp, one, e⟩ := h
  obtain ⟨κ, v, q, y, hq, one', e'⟩ := h'
  refine ⟨κ × ι, v ×ˢ u, fun a => q a.1 * p a.2, fun a => k (x a.2) (y a.1), fun a ha => ?_, ?_, fun f => ?_⟩
  · rw [Finset.mem_product] at ha
    exact ⟨mul_nonneg (hq _ ha.1).1 (hp _ ha.2).1, maps _ (hp _ ha.2).2 _ (hq _ ha.1).2⟩
  · simp [Finset.sum_product, ← Finset.mul_sum, one, one']
  · simp [e, e', Finset.sum_product, Finset.mul_sum, mul_assoc]

end IsMean

variable {Λ : DepthSpace} {G : Ground Λ} {R R' : ℝ} {f g : RealFiltration G.Sub → ℝ}

structure IsLovasz (R : ℝ) (f : RealFiltration G.Sub → ℝ) : Prop where
  lipschitz : ∀ S T, |f (.indicator S) - f (.indicator T)| ≤ R * dist S T
  eq : ∀ u, f u = u.lovasz fun S => f (.indicator S)

namespace IsLovasz

theorem integrable (h : IsLovasz R f) (u : RealFiltration G.Sub) :
    Integrable (layerCakeIntegrand (fun S => f (.indicator S)) u.step) :=
  u.integrable_layerCakeIntegrand (.of_dist_le' h.lipschitz)

theorem add (h : IsLovasz R f) (k : IsLovasz R' g) : IsLovasz (R + R') fun u => f u + g u where
  lipschitz S T := by
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le ..).trans (add_le_add (h.lipschitz S T) (k.lipschitz S T))
  eq u := by
    rw [h.eq u, k.eq u, lovasz, lovasz, ← integral_add (h.integrable u) (k.integrable u)]
    exact integral_congr_ae (.of_forall fun a => by simp only [layerCakeIntegrand]; ring)

theorem const_mul (h : IsLovasz R f) (c : ℝ) : IsLovasz (|c| * R) fun u => c * f u where
  lipschitz S T := by rw [← mul_sub, abs_mul, mul_assoc]; gcongr; exact h.lipschitz S T
  eq u := by rw [lovasz_const_mul, ← h.eq]

theorem sub (h : IsLovasz R f) (k : IsLovasz R' g) : IsLovasz (R + R') fun u => f u - g u := by
  simpa [sub_eq_add_neg] using h.add (k.const_mul (-1))

theorem mean {F : X → RealFiltration G.Sub → ℝ} (hm : IsMean s m) (h : ∀ x ∈ s, IsLovasz R (F x)) :
    IsLovasz R fun u => m (F · u) := by
  classical
  obtain ⟨ι, v, p, x, hp, one, e⟩ := hm
  suffices IsLovasz ((∑ i ∈ v, p i) * R) fun u => ∑ i ∈ v, p i * F (x i) u by simpa [e, one] using this
  clear one e
  induction v using Finset.induction with
  | empty => exact ⟨by simp, by simp [lovasz, layerCakeIntegrand]⟩
  | insert i v out ih =>
    have hi := hp i (by simp)
    simpa [out, add_mul, abs_of_nonneg hi.1] using
      ((h _ hi.2).const_mul (p i)).add (ih fun j hj => hp j (by simp [hj]))

theorem le_norm (h : IsLovasz R f) {e ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (small : e * R ≤ ε ^ 2)
    (le : ∀ T, f (.indicator T) ≤ e) (le' : ∀ T, f (.indicator T) - f (.indicator ⊤) ≤ e)
    (u : RealFiltration G.Sub) : f u ≤ 2 * ε * ‖u‖ := by
  have bot : f (.indicator ⊥) = 0 := by rw [h.eq, lovasz_indicator, sub_self]
  obtain rfl | ne := eq_or_ne u 0
  · rw [h.eq, lovasz_zero]; simp
  have norm : dist u 0 = ‖u‖ := rfl
  have pos : 0 < ‖u‖ := norm ▸ dist_pos.2 ne
  set M := R * ‖u‖ / (2 * ε) with hM
  have M0 : 0 < M := by positivity
  have each a : layerCakeIntegrand (fun S => f (.indicator S)) u.step a ≤
      (Icc (-M) M).indicator (fun _ => e) a + R / M * (a * layerCakeIntegrand val u.step a) := by
    have nonneg := mul_layerCakeIntegrand_nonneg (s := u.step) a
    by_cases ha : a ∈ Icc (-M) M
    · rw [indicator_of_mem ha]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      unfold layerCakeIntegrand
      split_ifs
      exacts [le' _, by simpa only [bot, sub_zero] using le _]
    · rw [indicator_of_notMem ha, zero_add, ← abs_of_nonneg nonneg, abs_mul]
      have : M ≤ |a| := (not_le.1 (mt abs_le.1 ha)).le
      refine (le_abs_self _).trans ((h.lipschitz _ _).trans ?_)
      rw [dist_eq_dist_val (by split_ifs <;> simp)]
      grw [← this]
      exact le_of_eq (by rw [Real.dist_eq, layerCakeIntegrand]; field_simp)
  have i₁ : Integrable ((Icc (-M) M).indicator fun _ : ℝ => e) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have sq := u.dist_zero_sq_eq_integral
  rw [h.eq, lovasz]
  refine (integral_mono (h.integrable u) (i₁.add (u.integrable_mul.const_mul (R / M))) each).trans ?_
  rw [integral_add' i₁ (u.integrable_mul.const_mul _), integral_const_mul, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
    show ∫ a, a * layerCakeIntegrand val u.step a = ‖u‖ ^ 2 / 2 by rw [← norm]; linarith, hM]
  field_simp
  nlinarith

end IsLovasz

theorem isLovasz_pairing {δ : Λ} (hδ : 0 < δ) {y : RealFiltration G.Sub} (hy : y.IsBounded R) (hR : 0 ≤ R) :
    IsLovasz R fun u => pairing δ u y / size δ := by
  have pos := size_pos hδ
  have : IsLovasz (R * size δ) fun u => pairing δ u y := by
    constructor <;> simp only [pairing_indicator_eq_vol hδ.le hy]
    · simpa using (boundedBy_filtLat hδ.le hy hR).abs_vol_sub_le
    · exact pairing_eq_lovasz_vol hδ.le hy
  convert this.const_mul (size δ)⁻¹ using 2
  · rw [abs_of_pos (by positivity)]; field_simp
  · ring

theorem pairing_top {δ : Λ} (hδ : 0 < δ) (y : RealFiltration G.Sub) : pairing δ (.indicator ⊤) y / size δ = y.mean := by
  have e : (.indicator ⊤ : RealFiltration G.Sub) = RealFiltration.translate 0 1 :=
    step_injective (funext fun a => by rw [step_indicator, step_translate, step_zero]; grind)
  rw [e, pairing_translate_left hδ.le, pairing_zero_left hδ.le]
  simp [(size_pos hδ).ne']

theorem pairing_div_le {δ : Λ} (hδ : 0 < δ) {ε : ℝ} {y y' : RealFiltration G.Sub} (near : dist y y' ≤ ε)
    (u : RealFiltration G.Sub) : pairing δ u y / size δ ≤ pairing δ u y' / size δ + ε * ‖u‖ := by
  have pos := size_pos hδ
  have := (le_abs_self _).trans (abs_pairing_sub_le hδ.le u u y y')
  have n : 0 ≤ ‖u‖ := dist_nonneg
  grw [dist_self, near] at this
  field_simp
  linarith

end FontaineMazurTheory.Local.Principle
