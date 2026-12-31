import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Characters

open Filter Topology

namespace FontaineMazurTheory.Automorphy.CMFields.Independence

section

variable {G k k' : Type} [Group G] [TopologicalSpace G] [Field k] [Field k'] {H : Subgroup G} {χ χ' : G → k} {g : G}

theorem trivial (isOpen : IsOpen (H : Set G)) : IsFiniteCharacter H ((H : Set G).indicator (1 : G → k)) :=
  ⟨fun _ h => Set.indicator_of_notMem h _, (isOpen.eventually_mem H.one_mem).mono fun _ h => Set.indicator_of_mem h _,
    fun g hg h hh => by simp [hg, hh, H.mul_mem hg hh]⟩

theorem map (h : IsFiniteCharacter H χ) (f : k →+* k') : IsFiniteCharacter H (f ∘ χ) :=
  ⟨fun g hg => by simp [h.zero g hg], h.one.mono fun g e => by simp [e], fun a ha b hb => by simp [h.mul a ha b hb]⟩

theorem product (h : IsFiniteCharacter H χ) (h' : IsFiniteCharacter H χ') : IsFiniteCharacter H (χ * χ') :=
  ⟨fun g hg => by simp [h.zero g hg], (h.one.and h'.one).mono fun g e => by simp [e],
    fun a ha b hb => by simp [h.mul a ha b hb, h'.mul a ha b hb, mul_mul_mul_comm]⟩

theorem inv_mul (h : IsFiniteCharacter H χ) (mem : g ∈ H) : χ g⁻¹ * χ g = 1 := by
  rw [← h.mul _ (H.inv_mem mem) _ mem, inv_mul_cancel, h.one.self_of_nhds]

theorem ne_zero_iff (h : IsFiniteCharacter H χ) : χ g ≠ 0 ↔ g ∈ H :=
  ⟨not_imp_comm.1 (h.zero g), fun mem => right_ne_zero_of_mul_eq_one (inv_mul h mem)⟩

theorem mul_right (h : IsFiniteCharacter H χ) (a : G) (mem : g ∈ H) : χ (a * g) = χ a * χ g := by
  by_cases ha : a ∈ H
  · exact h.mul a ha g mem
  · rw [h.zero a ha, h.zero _ (mt (H.mul_mem_cancel_right mem).1 ha), zero_mul]

theorem conj_eq (h : IsFiniteCharacter H χ) {x y : G} (eq : (x : G ⧸ H) = y) (g : G) : χ (x⁻¹ * g * x) = χ (y⁻¹ * g * y) := by
  obtain ⟨a, mem, rfl⟩ : ∃ a ∈ H, y = x * a := ⟨_, QuotientGroup.eq.1 eq, by simp⟩
  rw [show (x * a)⁻¹ * g * (x * a) = a⁻¹ * (x⁻¹ * g * x) * a by group, mul_right h _ mem]
  by_cases hg : x⁻¹ * g * x ∈ H
  · rw [mul_right h _ hg, mul_right_comm (χ _), inv_mul h mem, one_mul]
  · rw [h.zero _ hg, h.zero _ (mt (H.mul_mem_cancel_left (H.inv_mem mem)).1 hg), zero_mul]

theorem isLocallyConstant [IsTopologicalGroup G] (h : IsFiniteCharacter H χ) : IsLocallyConstant χ :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
    rw [← map_mul_left_nhds_one a, eventually_map]
    exact h.one.mono fun g e => by rw [mul_right h a ((ne_zero_iff h).1 (by simp [e])), e, mul_one]

end

theorem mul_eq_zero_of_separates {X Y k : Type} [Field k] [TopologicalSpace X] [TopologicalSpace k] [IsTopologicalRing k] [T1Space k] [Fintype Y]
    {C : Set (Y → X → k)} (mul : ∀ a ∈ C, ∀ b ∈ C, a * b ∈ C) (cont : ∀ a ∈ C, ∀ y, Continuous (a y)) {z : Y}
    (separates : ∀ y ≠ z, ∀ a ∈ C, ∀ x, a z x ≠ 0 → ∃ᶠ x' in 𝓝 x, ∃ b ∈ C, b z x' ≠ b y x') {δ : Y → X → k} (hδ : Continuous (δ z))
    (relation : ∀ a ∈ C, ∀ x, ∑ y, a y x * δ y x = 0) : ∀ a ∈ C, ∀ x, a z x * δ z x = 0 := by
  classical
  simp only [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at relation
  have off := Finset.notMem_erase z Finset.univ
  generalize Finset.univ.erase z = S at relation off
  induction S using Finset.induction generalizing δ with
  | empty => simpa only [Finset.sum_empty, add_zero] using relation
  | insert y S hy ih =>
    intro a ha x
    by_contra ne
    obtain ⟨x', ⟨b, hb, differ⟩, ne'⟩ := ((separates y (by rintro rfl; simp at off) a ha x (left_ne_zero_of_mul ne)).and_eventually
      (((cont a ha z).fun_mul hδ).continuousAt.eventually_ne ne)).exists
    refine mul_ne_zero ne' (sub_ne_zero.2 differ) ((mul_assoc ..).trans (ih (δ := fun u x => δ u x * (b u x - b y x))
      (hδ.mul ((cont b hb z).sub (cont b hb y))) (fun c hc x => ?_) (mt Finset.mem_insert_of_mem off) a ha x'))
    have e₁ := relation _ (mul c hc b hb) x
    have e₂ := relation c hc x
    simp only [Finset.sum_insert hy, Pi.mul_apply, mul_right_comm (c _ x) (b _ x)] at e₁ e₂
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linear_combination e₁ - b y x * e₂

end FontaineMazurTheory.Automorphy.CMFields.Independence
