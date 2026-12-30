import Gln.GaussianModel.Foundations.CurveSquare.WidthIndependence.Ideal
import Gln.GaussianModel.Foundations.CurveSquare.Regular

noncomputable section
namespace GaussianFoundations.Rules.Flatness
open Filter Topology GaussianFoundations.Flow Set
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G : Factor C} {A B P X Y : L.Sub Unit} {N : ℕ → L.Sub Unit} {α ψ : Z → ℝ}
  {a d m w η : ℝ}

structure Tangent (e : ℝ → ℝ) (a d : ℝ) : Prop where
  le {b} : 0 ≤ b → e b ≤ e a + d * (b - a)
  near {η : ℝ} : 0 < η → ∃ τ > 0, τ ≤ a ∧ ∀ t > 0, t ≤ τ → e a - e (a - t) ≤ t * (d + η)

theorem exists_tangent {e : ℝ → ℝ} (c : ConcaveOn ℝ (Ici 0) e) (p : 0 < a) : ∃ d, Tangent e a d := by
  have m {x y} (hx : x ∈ Ico 0 a) (l : x ≤ y) (n : y ≠ a) : slope e a y ≤ slope e a x := c.slope_anti p.le ⟨hx.1, hx.2.ne⟩ ⟨hx.1.trans l, n⟩ l
  have n := (nonempty_Ico.2 p).image (slope e a)
  have lb {b} (l : a < b) : slope e a b ∈ lowerBounds (slope e a '' Ico 0 a) := forall_mem_image.2 fun x h => m h (h.2.trans l).le l.ne'
  refine ⟨sInf (slope e a '' Ico 0 a), fun {b} hb => ?_, fun hη => ?_⟩
  · obtain l | rfl | l := lt_trichotomy b a
    · have := csInf_le ⟨_, lb (lt_add_one a)⟩ (mem_image_of_mem _ ⟨hb, l⟩)
      rw [slope_def_field, le_div_iff_of_neg (sub_neg.2 l)] at this; linarith
    · simp
    · have := le_csInf n (lb l)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 l)] at this; linarith
  · obtain ⟨_, ⟨b, hb, rfl⟩, l⟩ := Real.lt_sInf_add_pos n hη
    refine ⟨a - b, sub_pos.2 hb.2, sub_le_self _ hb.1, fun t ht k => ?_⟩
    have := (m hb (y := a - t) (by linarith) (by linarith)).trans l.le
    rw [slope_def_field, div_le_iff_of_neg (by linarith)] at this; linarith

variable (C) in
def energy (ψ : Z → ℝ) (a : ℝ) : ℝ := limUnder atTop (C.defect ψ a)

section
variable [C.Wide] (f : C.Fin ψ)
include f

theorem energy_eq (p : 0 ≤ a) (l : mass ψ + a ≤ F.width) : energy C ψ a = F.width * ht (F.K ψ ⊓ F.T (mass ψ + a)) - a * comass ψ :=
  (F.tendsto_defect f.1 p l (F.bundle_kernel_inf_truncation f l).1).limUnder_eq

theorem tendsto_energy (p : 0 ≤ a) : Tendsto (C.defect ψ a) atTop (𝓝 (energy C ψ a)) :=
  let ⟨F, l⟩ := C.exists_wide (mass ψ + a)
  tendsto_nhds_limUnder ⟨_, F.tendsto_defect f.1 p l (F.bundle_kernel_inf_truncation f l).1⟩

theorem concave_energy : ConcaveOn ℝ (Ici 0) (energy C ψ) := by
  refine ⟨convex_Ici 0, fun a ha b hb s t hs ht e => le_of_tendsto_of_tendsto'
    (((tendsto_energy f ha).const_mul s).add ((tendsto_energy f hb).const_mul t)) (tendsto_energy f (convex_Ici 0 ha hb hs ht e)) fun v => ?_⟩
  obtain ⟨G, l⟩ := C.exists_wide (comass ψ + v)
  simp only [Square.defect, smul_eq_mul, ← C.V_adj f.1, ← G.h0_K_T f.1.adj l]
  generalize G.K _ ⊓ G.T _ = K
  have h := le_h0_bot (subbundle_peak K (mass ψ + (s * a + t * b))) (peak_le ..)
  obtain rfl := eq_sub_of_add_eq e
  have := G.width_pos
  linear_combination G.width * (h0_eq_peak K (mass ψ + ((1 - t) * a + t * b)) + (1 - t) * h (mass ψ + a) + t * h (mass ψ + b))

theorem exists_step (F : Factor C) (p : 0 < a) (T : Tangent (energy C ψ) a d) (hη : 0 < η) : ∃ (G : Factor C) (P : L.Sub Unit), ∃ t > 0,
    Disjoint F.sites G.sites ∧ C.Alg P ∧ On G.sites P ∧ P ≤ G.K (Z.adj ψ) ∧
      (∀ m ≤ t, m * rk P ≤ h0 ⊥ P (mass ψ + a) - h0 ⊥ P (mass ψ + a - m)) ∧ G.width * (1 - rk P) ≤ comass ψ + d + η ∧
        energy C ψ a - a * η < C.defect ψ a (G.width / 2 - comass ψ) := by
  obtain ⟨τ, hτ, l, h⟩ := T.near (η := η / 4) (by positivity)
  obtain ⟨v, hv⟩ := eventually_atTop.1 <| (((tendsto_energy f (a := a - τ / 2) (by linarith)).sub (tendsto_energy f (sub_nonneg.2 l))).eventually_lt_const
    (u := τ / 2 * (d + η)) (by linarith [h τ hτ le_rfl, T.le (b := a - τ / 2) (by linarith), mul_pos hτ hη])).and
      ((tendsto_energy f p.le).eventually_const_lt (sub_lt_self _ (mul_pos p hη)))
  obtain ⟨G, k, o⟩ := C.exists_factor F.countable (2 * (v + comass ψ))
  have := G.width_pos
  set P := peak (G.K (Z.adj ψ)) (mass ψ + (a - τ / 2))
  have b : Bdl P := subbundle_peak ..
  have e : _ = -ht P + _ * rk P := h0_eq_peak ..
  refine ⟨G, P, τ / 2, by positivity, o, C.alg_peak (G.alg_K _) _, on_peak (G.on_K _) _, peak_le .., fun m hm => ?_, ?_, (hv _ (by linarith)).2⟩
  · linarith [le_h0_bot b le_rfl (mass ψ + a), h0_le_add' P (v := mass ψ + (a - τ / 2)) (w := mass ψ + a - m) (by linarith),
      (h0_peak (G.K (Z.adj ψ)) le_rfl : h0 ⊥ P _ = _)]
  · have h := (hv (G.width - comass ψ) (by linarith)).1.le
    simp only [Square.defect, add_sub_cancel, ← C.V_adj f.1, ← G.h0_K f.1.adj] at h
    refine le_of_mul_le_mul_left ?_ (half_pos hτ)
    linear_combination h + G.width * (e + le_h0_bot b (peak_le ..) (mass ψ + (a - τ)))

end

def Cut (F : Factor C) (X : L.Sub Unit) (w : ℝ) : Prop := ∃ J, ∃ v ≤ F.width, X = F.van J ⊓ F.T v ∧ w = v - C.degree J

namespace Cut
variable (h : Cut F X w)
include h

theorem const : C.Const X := by obtain ⟨J, v, -, rfl, -⟩ := h; member
theorem on_sites : On F.sites X := by obtain ⟨J, v, -, rfl, -⟩ := h; member
theorem rk_eq : F.width * rk X = max w 0 := by obtain ⟨J, v, l, rfl, rfl⟩ := h; exact F.rk_van_T J l
theorem eq_bot (l : w ≤ 0) : X = ⊥ := (F.eq_of_le bot_le (by simp [h.rk_eq, l])).symm

theorem rk_Γ (o : F.Off A) : F.width * rk (F.Γ A ⊓ X) = h0 ⊥ A w := by
  obtain ⟨J, v, l, rfl, rfl⟩ := h; rw [← inf_assoc, F.rk_sections o.1 o.2 l]

theorem kernel [C.Wide] (f : C.Fin ψ) (a : ℝ) (p : 0 ≤ a) (e : w = mass ψ + a := by ring) :
    F.width * rk (F.K ψ ⊓ X) = a ∧ F.width * ht (F.K ψ ⊓ X) = a * comass ψ + energy C ψ a ∧
      ∀ v, F.width * h1 ⊥ (F.K ψ ⊓ X) v = energy C ψ a - C.defect ψ a (v - comass ψ) := by
  obtain ⟨J, v, l, rfl, rfl⟩ := h
  have l' := (sub_le_self v (C.degree_nonneg J)).trans l
  have r := F.rk_van_K J f.profile l
  have k := energy_eq f p (e ▸ l')
  rw [e, add_sub_cancel_left, max_eq_left p] at r
  rw [← e, ← (F.ht_van_K J f.1 l (F.bundle_kernel_inf_truncation f l').1).2] at k
  rw [inf_left_comm, ← inf_assoc]
  refine ⟨r, by linarith, fun x => ?_⟩
  rw [Square.defect, add_sub_cancel, ← e, ← F.h0_van_K J f.1 l]
  have := h0_sub_h1 ⊥ (F.van J ⊓ F.K ψ ⊓ F.T v) x
  rw [ht_bot, rk_bot] at this
  linear_combination -F.width * this - k - x * r

end Cut

def General (F : Factor C) (N : ℕ → L.Sub Unit) (m : ℝ) (X : L.Sub Unit) (w : ℝ) : Prop := ∀ s : Finset ℕ, Cut F (X ⊓ s.inf N) (w - s.card * m)

theorem General.cut (h : General F N m X w) : Cut F X w := by simpa using h ∅
theorem General.one (h : General F N m X w) (k : ℕ) : Cut F (X ⊓ N k) (w - m) := by simpa using h {k}
theorem General.point (h : General F N m ⊤ w) (k : ℕ) : Cut F (N k) (w - m) := by simpa using h {k}

def point (F : Factor C) (α : Z → ℝ) (y : C.Point) (k : ℕ) : L.Sub Unit := F.van (C.graph y (Z.shift (Z.real (3 * k)) α))

theorem Cut.general (h : Cut F X w) (t : Thin 1 1 α) : ∀ᶠ y in C.generic, General F (point F α y) (mass α) X w := by
  obtain ⟨J, v, l, rfl, rfl⟩ := h
  filter_upwards [F.val_K, F.van_add_graph J] with y k j s
  let β (k : ℕ) := Z.shift (Z.real (3 * k)) α
  have p k : IsProfile (β k) := t.1.shift _
  have q (s : Finset ℕ) : IsProfile (∑ k ∈ s, β k) := .sum fun k _ => p k
  suffices h : s.inf (point F α y) = F.van (C.graph y (∑ k ∈ s, β k)) ∧ mass (∑ k ∈ s, β k) = s.card * mass α from
    ⟨_, v, l, by rw [h.1, inf_right_comm, ← j _ (q s)], by rw [map_add, C.degree_graph y (q s), h.2, sub_sub]⟩
  induction s using Finset.cons_induction with
  | empty => simp [← (k 0 .zero).2]
  | cons i s n ih =>
    rw [Finset.sum_cons, mass_add (p i) (q s), ih.2, Finset.inf_cons, ih.1, Finset.card_cons]
    refine ⟨?_, by simp [β]; ring⟩
    have e : β i + ∑ k ∈ s, β k = β i ⊔ ∑ k ∈ s, β k := funext fun σ => by
      by_cases z : β i σ = 0
      · simpa [z] using (q s).1 σ
      have : ∑ k ∈ s, β k σ = 0 := Finset.sum_eq_zero fun k hk => by_contra fun z' => by
        have := (dist_triangle_left ..).trans (add_le_add ((t.shift _).near z) ((t.shift _).near z'))
        rw [one_mul, one_mul, Z.dist_real, ← mul_sub, abs_mul, ← Real.dist_eq, Nat.dist_cast_real, abs_of_pos three_pos] at this
        linarith [Nat.pairwise_one_le_dist (show i ≠ k by rintro rfl; exact n hk)]
      simpa [this] using (p i).1 σ
    rw [e, ← (k _ ((p i).sup (q s))).2, F.K_sup (p i) (q s), (C.val y).map_inf (k _ (p i)).1 (k _ (q s)).1, (k _ (p i)).2, (k _ (q s)).2]; rfl

theorem eventually_value (a : C.Alg P) (o : On G.sites P) (p : IsProfile α) : ∀ᶠ y in C.generic, ∀ k, ∃ Q : L.Sub Unit,
    On G.sites Q ∧ rk Q = rk P ∧ exc (F.Γ P) (point F α y k ⊔ Q) = exc (F.Γ P) (F.K α ⊔ P) := by
  refine eventually_countable_forall.2 fun k => ?_
  have a' := C.alg_tr (Z.real (3 * k)) a
  have c := F.const_Γ P
  filter_upwards [F.val_K, C.eventually_dom a', C.eventually_dom (C.const_alg c), C.val_const c, C.on_val a' (C.on_tr a o _)] with y v d d' e o
  obtain ⟨v, v'⟩ := v _ (p.shift (Z.real (3 * k)))
  refine ⟨_, o, by rw [(C.val y).rk_eq d, (C.tr _).rk_eq a], ?_⟩
  rw [← (C.tr (Z.real (3 * k))).exc_apply_apply (C.const_alg c) (Class.sup _ (F.alg_K α) a), C.tr_const _ c, (C.tr _).map_sup (F.alg_K α) a, F.tr_K p,
    ← (C.val y).exc_apply_apply d' (Class.sup _ v d), e, (C.val y).map_sup v d, v', point]

theorem h1_add_le (x : IsSubbundlePair X B) (y : IsSubbundlePair Y B) (e : X ⊔ Y = B) (w : ℝ) : h1 X B w + h1 Y B w ≤ h1 (X ⊓ Y) B w := by
  refine le_sub_iff_add_le.1 (h1_le x fun X' b l k => le_sub_comm.1 (h1_le y fun Y' b' l' k' => ?_))
  have h := le_h1 ⟨Bdl.inf x.1 y.1, x.2, by order⟩ (Bdl.inf b b') (inf_le_inf l l') (by order) w
  have s := ht_sup_add_inf b b'
  have r := rk_sup_add_inf X' Y'
  rw [show X' ⊔ Y' = B by order] at s r
  linear_combination h + s - w * r

theorem sum_h1_le {n : ℕ} (b : Bdl B) (c : ∀ k, Bdl (N k)) (r : ∀ s : Finset ℕ, s.card ≤ n → F.width * rk (B ⊓ s.inf N) = a - s.card * m) (w : ℝ)
    (s : Finset ℕ) (l : s.card ≤ n) : ∑ k ∈ s, h1 (B ⊓ N k) B w ≤ h1 (B ⊓ s.inf N) B w := by
  induction s using Finset.cons_induction with
  | empty => simp [b]
  | cons k s _ ih =>
    have e := r _ l
    rw [Finset.card_cons] at l e
    have e' := r {k} (by simp; omega)
    rw [Finset.inf_cons, inf_inf_distrib_left] at e ⊢
    rw [Finset.sum_cons]
    refine (add_le_add le_rfl (ih (by omega))).trans (h1_add_le ⟨by in_class, b, inf_le_left⟩ ⟨by in_class, b, inf_le_left⟩ (F.eq_of_le (by simp) ?_) w)
    have z := r ∅ (by simp)
    simp at e e' z
    linear_combination z + e - e' - r s (by omega) - F.width * rk_sup_add_inf (B ⊓ N k) (B ⊓ s.inf N)

namespace General
variable [C.Wide] (g : General F N m X (mass ψ + a)) (t : General F N m ⊤ F.width) (f : C.Fin ψ)
include g t f

theorem eventually_h1 {n : ℕ} (p : 0 < m) (e : n * m = a) (h : energy C ψ a - a * η < C.defect ψ a (w - comass ψ)) :
    ∀ᶠ k in atTop, F.width * h1 (F.K ψ ⊓ X ⊓ N k) (F.K ψ ⊓ X) w ≤ η * m := by
  by_contra z
  obtain ⟨s, l, rfl⟩ := (Nat.frequently_atTop_iff_infinite.1 (not_eventually.1 z)).exists_subset_card_eq n
  have b := Bdl.inf (F.bundle_kernel_of_finite f) (C.subbundle_of_const g.cut.const)
  have c k := C.subbundle_of_const (t.point k).const
  have h₁ := (sum_h1_le (n := s.card) b c (fun u l => inf_assoc (F.K ψ) .. ▸ ((g u).kernel f (a - u.card * m) (by rw [← e, sub_nonneg]; gcongr)).1) w s le_rfl).trans
    (h1_quot_le (isSubbundlePair_bot (by in_class)) ⟨by in_class, b, inf_le_left⟩ w)
  have h₂ := s.card_nsmul_le_sum _ (η * m) fun k hk => (not_le.1 (l hk)).le
  rw [← Finset.mul_sum, nsmul_eq_mul] at h₂
  subst e
  linarith [(g.cut.kernel f (s.card * m) (by positivity)).2.2 w, mul_le_mul_of_nonneg_left h₁ F.width_pos.le]

omit [C.Wide] in
theorem excess_value_le₂ {Q : L.Sub Unit} (d : Disjoint F.sites G.sites) (o : F.Off P) (l : P ≤ G.K (Z.adj ψ)) (q : On G.sites Q)
    (h : m * rk Q ≤ h0 ⊥ P (mass ψ + a) - h0 ⊥ P (mass ψ + a - m)) (k : ℕ) : exc Q (G.Γ (F.K ψ ⊓ X) ⊔ N k) ≤ exc (F.Γ P) (N k ⊔ Q) :=
  calc _ ≤ exc Q (F.Γ P ⊓ X ⊔ N k) := by
        rw [G.Γ_inf, G.Γ_eq X g.cut.const (On.compl g.cut.on_sites d.symm), Factor.symm d f.1]; gcongr
    _ ≤ exc (F.Γ P ⊓ X) (N k ⊔ Q) := by
        rw [← g.cut.rk_Γ o, ← (g.one k).rk_Γ o, ← inf_assoc] at h
        rw [exc, exc, sup_comm Q, sup_assoc, (On.indep (t.point k).on_sites q d).rk_sup]
        refine le_of_mul_le_mul_left ?_ F.width_pos
        linear_combination h - F.width * rk_sup_add_inf (F.Γ P ⊓ X) (N k) +
          mul_le_mul_of_nonneg_left ((le_max_left ..).trans (t.point k).rk_eq.ge) (rk_nonneg Q)
    _ ≤ _ := excess_mono₃ inf_le_left le_rfl

end General
end GaussianFoundations.Rules.Flatness
