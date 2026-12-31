import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Affine
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Ideal

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset MeasureTheory

theorem integrable_circle {f : Angle → ℝ} (c : Continuous f := by fun_prop) : Integrable f := c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem tendsto_avg {f : Angle → ℝ} (c : Continuous f) : Tendsto (fun d => avg d fun θ => f θ) atTop (𝓝 (∫ θ, f θ)) := by
  simpa only [avg, Angle.coe_node, smul_eq_mul, inv_mul_eq_div] using Angle.tendsto_riemann c

theorem integral_le_of_avg {f : Angle → ℝ} {b : ℝ} (c : Continuous f) (h : ∀ η > 0, ∀ᶠ i in grid, (avg i.1 fun θ => f θ) ≤ b + η) : ∫ θ, f θ ≤ b :=
  le_of_forall_pos_le_add fun η p => le_of_tendsto ((tendsto_avg c).comp tendsto_arcs) (h η p)

variable {τ : Scale} {F : Lin} [Tensor F] (𝒜 : Polys τ F) {𝔸 : Type} [Zero 𝔸] [Infinite 𝔸] {ι : Type} [Finite ι] {m : ℕ} {a b c : ℝ}

def below (X : F.Sub (Fin m × ι)) (a : ℝ) : ℝ := exc ⊤ (X ⊔ (𝒜.kernel (Fin m) m 0 a).left ι)

@[fun_prop] theorem continuous_below (a) : Continuous fun X : F.Sub (Fin m × ι) => below 𝒜 X a := continuous_excess₃ continuous_const (continuous_id.sup continuous_const)

theorem below_self (X : F.Sub (Fin m × ι)) : below 𝒜 X m = exc ⊤ X := by simp [below, kernel_self]

theorem kernel_zero (m : ℕ) (a) : 𝒜.kernel (Fin m) m 0 a = 𝒜.deep (Fin m) a := kernel_eq_ker ..

namespace Taylor
variable {𝒜} {Z : Cover 𝒜 𝔸} {A B : Angle × 𝔸 → F.Sub ι} {J J' : Jet F ι} (h : Z.Taylor b A J)
include h

omit [Infinite 𝔸] in
theorem continuous_below (m a) : Continuous fun θ => below 𝒜 (J m θ) a := continuous_excess₃ continuous_const ((h.continuous m).sup continuous_const)

omit [Infinite 𝔸] in
theorem below_add (θ) (p : 0 ≤ a) (q : 0 ≤ c) (l : c ≤ m) : below 𝒜 (J m θ) (a + c) ≤ below 𝒜 (J m θ) a + below 𝒜 (J m θ) c := by
  simp only [below, kernel_zero]
  refine (excess_triangle₄ _ (J m θ ⊔ (𝒜.deep _ a).left ι) _).trans (add_le_add le_rfl (le_trans ?_ (((𝒜.raise (Fin m) (Fin m) a).left ι).excess_image_le₄ ..)))
  rw [← 𝒜.range_raise_sup (κ := Fin m) p q (by simpa), left_sup, sup_left_comm, ← left_top (ι := Fin m), Lin.Map.image_left, Lin.Map.image_sup, Lin.Map.image_left]
  refine (excess_sup_le₂ ..).trans ?_
  rw [excess_self₃, add_zero]
  exact excess_mono₃ le_rfl (sup_le_sup (Lin.Map.image_le_iff.2 fun x n => Lin.Map.mem_preimage.2 (h.stable le_rfl (.X_pow (Width.short_len _ _)) θ x n))
    (left_mono (Lin.Map.image_le_iff.2 fun x n => Lin.Map.mem_preimage.2 (𝒜.raise_mem_deep p q n))))

theorem eventually_sections (p : 0 < m) {η} (q : 0 < η) : ∀ᶠ i in grid, ∃ Γ ≤ Z.glue m 0 i.1 m fun θ => J m θ, m * rankOf A ≤ rk Γ + b + η ∧
    exc (Z.glue m 0 i.1 m fun θ => J m θ) Γ ≤ b + η ∧ ∀ E ⊆ range i.1, ∀ a ∈ Set.Icc (0 : ℝ) m,
      rk (Γ ⊓ E.inf fun r => (Z.arc m 0 i.1 r a).left ι) ≤ (m - #E * (a / i.1)) * rankOf A + η := by
  have k := h.inside 0
  simp only [add_zero] at k
  obtain ⟨ξ, c, ξ0, l⟩ := ((Z.caps k.off k.steady (fun _ q => (k.tendsto.eventually_le_const (lt_add_of_pos_right _ q)).frequently) p q).and (eventually_small 1 q)).exists
  filter_upwards [c, k.out m p ξ ξ0, eventually_fine p] with i c ⟨Γ, f, r, s, e⟩ z
  exact ⟨Γ, s, by linarith, by linarith, fun E s a n => c (f.mono z.2.1.le le_rfl inf_le_left) E s a n fun r n => inf_le_of_right_le (Finset.inf_le n)⟩

theorem integral_excess (p : 0 < m) (n : a ∈ Set.Icc (0 : ℝ) m) : ∫ θ, max (below 𝒜 (J m θ) a - a * (Nat.card ι - rankOf A)) 0 ≤ b := by
  refine integral_le_of_avg (((h.continuous_below m a).sub continuous_const).max continuous_const) fun η q => ?_
  filter_upwards [h.eventually_sections p (half_pos q), eventually_fine p] with ⟨d, _⟩ ⟨Γ, l, r, _, c⟩ ⟨d0, _⟩
  dsimp only at *
  let E := (range d).filter fun r : ℕ => ¬below 𝒜 (J m (Angle.node d r)) a - a * (Nat.card ι - rankOf A) ≤ 0
  have s : E ⊆ range d := filter_subset ..
  have lt {r} (n : r ∈ E) := mem_range.1 (s n)
  have cells (X : ℕ → F.Sub (Fin m × ι)) : exc ⊤ (E.inf fun r => (Z.arc m 0 d r a).left ι ⊔ X r) = ∑ r ∈ E, exc ⊤ ((Z.arc m 0 d r a).left ι ⊔ X r) := by
    have : #E * (a / d) ≤ a := (mul_le_mul_of_nonneg_right (show (#E : ℝ) ≤ d by simpa using card_le_card s) (div_nonneg n.1 d.cast_nonneg)).trans_eq (by field_simp)
    simpa [Function.comp_def] using Z.corank_cells (d := d) (E.map ⟨Prod.mk 0, Prod.mk_right_injective 0⟩) (fun _ => a) (fun x => X x.2)
      (by simpa using fun _ => lt) (fun _ => n.1) (fun _ => n.2) (by simpa using this.trans n.2)
  have e := (cells fun r => J m (Angle.node d r)).trans (sum_congr rfl fun r k => Z.split (h.pure _ _) (lt k) n.1 n.2)
  have e' := (cells fun _ => ⊥).trans (sum_congr (g := fun _ => Nat.card ι * (a / d)) rfl fun r k => by rw [sup_bot_eq, ← left_top, excess_left₂, Z.corank_arc (lt k) n.1 n.2])
  have le : (Γ ⊔ E.inf fun r => (Z.arc m 0 d r a).left ι) ≤ E.inf fun r => (Z.arc m 0 d r a).left ι ⊔ J m (Angle.node d r) :=
    sup_le (Finset.le_inf fun r k => (l.trans (Z.glue_le (lt k))).trans (sup_le_sup_right (left_mono (Z.arc_le (lt k) n.1 n.2)) _)) (inf_mono_fun fun _ _ => le_sup_left)
  have sum : (avg d fun θ => max (below 𝒜 (J m θ) a - a * (Nat.card ι - rankOf A)) 0) = (∑ r ∈ E, (below 𝒜 (J m (Angle.node d r)) a - a * (Nat.card ι - rankOf A))) / d := by
    simp only [avg, E, sum_filter, max_def, ite_not]
  rw [sum, sum_sub_distrib, sub_div, sum_div]; simp only [below]; rw [← e, corank_eq]
  simp only [sup_bot_eq, corank_eq, sum_const, nsmul_eq_mul] at e' ⊢
  linear_combination e' + rk_mono le + c E s a n + r - rk_sup_add_inf Γ (E.inf fun r => (Z.arc m 0 d r a).left ι)

theorem integral_rk (p : 0 < m) : ∫ θ, rk (J m θ) ≤ m * rankOf A + b := integral_le_of_avg (continuous_rk.comp (h.continuous m)) fun η q => by
  filter_upwards [h.eventually_sections p (half_pos q), eventually_fine p] with i ⟨Γ, l, _, e, c⟩ z
  have := c ∅ (by simp) 0 (by simp)
  rw [excess_of_ge₂ l, Z.rk_marked (fun _ => h.pure _ _) z.1] at e; simp at this; linarith

attribute [local irreducible] below in
theorem integral_abs (m : ℕ) (n : a ∈ Set.Icc (0 : ℝ) m) : ∫ θ, |below 𝒜 (J m θ) a - a * (Nat.card ι - rankOf A)| ≤ 4 * b := by
  obtain rfl | p := m.eq_zero_or_pos
  · obtain rfl : a = 0 := by simpa using n
    simp only [below, kernel_zero]; simpa using h.sections.nonneg
  have n' : m - a ∈ Set.Icc (0 : ℝ) m := ⟨by linarith [n.2], by linarith [n.1]⟩
  have := h.continuous m
  refine (integral_mono (g := fun θ => 2 * max (below 𝒜 (J m θ) a - a * (Nat.card ι - rankOf A)) 0 +
    max (below 𝒜 (J m θ) (m - a) - (m - a) * (Nat.card ι - rankOf A)) 0 + rk (J m θ) - m * rankOf A) integrable_circle integrable_circle fun θ => ?_).trans ?_
  · have := h.below_add θ n.1 n'.1 n'.2
    rw [add_sub_cancel, below_self, corank_eq, Nat.card_prod, Nat.card_fin, Nat.cast_mul] at this
    have e := le_max_left (below 𝒜 (J m θ) (m - a) - (m - a) * (Nat.card ι - rankOf A)) 0
    have k := max_le_iff.1 (le_refl (max (below 𝒜 (J m θ) a - a * (Nat.card ι - rankOf A)) 0))
    exact abs_le.2 ⟨by dsimp only; linarith [k.1, k.2], by dsimp only; linarith [k.1, k.2]⟩
  · rw [integral_sub, integral_add, integral_add, integral_const_mul]
    · simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      linarith [h.integral_excess p n, h.integral_excess p n', h.integral_rk p]
    all_goals exact integrable_circle

theorem free_sup {b' r r'} (k : Z.Taylor b' B J') (f : ∀ (m : ℕ) θ, ∀ a ∈ Set.Icc (0 : ℝ) m, below 𝒜 (J m θ) a = a * r)
    (f' : ∀ (m : ℕ) θ, ∀ a ∈ Set.Icc (0 : ℝ) m, below 𝒜 (J' m θ) a = a * r') (e : Nat.card ι - rankOf (fun z => A z ⊔ B z) = c)
    (up : ∀ (m : ℕ) θ, ∀ a ∈ Set.Icc (0 : ℝ) m, below 𝒜 (J m θ ⊔ J' m θ) a ≤ a * c) (m : ℕ) (θ) (n : a ∈ Set.Icc (0 : ℝ) m) : below 𝒜 (J m θ ⊔ J' m θ) a = a * c := by
  have s := h.sup k
  suffices m * c - below 𝒜 (J m θ ⊔ J' m θ) m ≤ 0 by
    have n' : m - a ∈ Set.Icc (0 : ℝ) m := ⟨by linarith [n.2], by linarith [n.1]⟩
    have t := s.below_add θ n.1 n'.1 n'.2
    rw [add_sub_cancel] at t; linarith [up m θ _ n, up m θ _ n']
  have same {M} (l : m ≤ M) θ : below 𝒜 (J M θ ⊔ J' M θ) m = below 𝒜 (J m θ ⊔ J' m θ) m := by
    let T := 𝒜.raise (Fin M) (Fin m) 0
    have z : 𝒜.deep (Fin m) m = ⊥ := 𝒜.deep_eq_bot (by simp)
    have top : T.range = ⊤ := by simpa [z] using 𝒜.range_raise_sup (κ := Fin M) (κ' := Fin m) le_rfl m.cast_nonneg (by simpa)
    have ker : 𝒜.deep (Fin M) m = T.ker := eq_of_le_of_rk_le (fun x n => by simpa [z] using 𝒜.raise_mem_deep (κ' := Fin m) le_rfl m.cast_nonneg n)
      (by have := T.rk_ker_add_range; simp [top] at this; simp [𝒜.rk_deep m.cast_nonneg, l]; linarith)
    have rank X : below 𝒜 X m = exc ⊤ ((T.left ι).image X) := by
      rw [corank_eq, Lin.Map.rk_image, Lin.Map.ker, ← left_bot, Lin.Map.preimage_left, below, kernel_zero, corank_eq, exc, ← Lin.Map.ker, ← ker]
      simp [𝒜.rk_deep m.cast_nonneg, l]; ring
    have cut {b A r} {J : Jet F ι} (h : Z.Taylor b A J) (f : ∀ (m : ℕ) θ, ∀ a ∈ Set.Icc (0 : ℝ) m, below 𝒜 (J m θ) a = a * r) : (T.left ι).image (J M θ) = J m θ := by
      have := (f M θ m (by simpa)).trans (f m θ m (by simp)).symm
      rw [rank, below_self, corank_eq, corank_eq] at this
      exact eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x n => Lin.Map.mem_preimage.2 (h.stable l (.X_pow (Width.short_len _ _)) θ x n)) (by linarith)
    rw [rank, Lin.Map.image_sup, cut h f, cut k f', below_self]
  let D θ := max (m * c - below 𝒜 (J m θ ⊔ J' m θ) m) 0
  have cD : Continuous D := (continuous_const.sub (s.continuous_below ..)).max continuous_const
  have big (j : ℕ) : j * ∫ θ, D θ ≤ 4 * (b + b') := by
    rw [← integral_const_mul]
    refine le_trans (integral_mono integrable_circle (integrable_circle ((s.continuous_below ..).sub continuous_const).abs) fun θ => ?_)
      (s.integral_abs (a := j * m) (j * m + m) ⟨by positivity, by simp⟩)
    have (i : ℕ) : below 𝒜 (J (j * m + m) θ ⊔ J' (j * m + m) θ) (i * m) ≤ i * below 𝒜 (J m θ ⊔ J' m θ) m := by
      induction i with
      | zero => simp only [below, kernel_zero]; simp
      | succ i t =>
        rw [Nat.cast_succ, add_one_mul, add_one_mul]
        exact (s.below_add θ (by positivity) m.cast_nonneg (Nat.cast_le.2 le_add_self)).trans (add_le_add t (same le_add_self θ).le)
    dsimp only [D]; rw [e, mul_max_of_nonneg _ _ j.cast_nonneg]
    exact max_le (le_abs.2 (.inr (by dsimp; linarith [this j]))) (by simp)
  by_contra! p
  have p := cD.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (.of_compactSpace _) (fun _ => le_max_right ..) (lt_max_of_lt_left p).ne'
  obtain ⟨j, l⟩ := exists_nat_gt (4 * (b + b') / ∫ θ, D θ)
  exact ((div_lt_iff₀ p).1 l).not_ge (big j)

end Taylor
end RankTwoForms.Integers.Orbits.Cover
