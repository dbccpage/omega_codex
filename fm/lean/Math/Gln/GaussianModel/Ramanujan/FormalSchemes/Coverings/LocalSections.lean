import Gln.GaussianModel.Ramanujan.Variety.Points.LocalTriviality

namespace RamanujanBound.Formal.Cover

open Filter Topology Variety

variable {k : Type} [CommRing k] {X : Variety k} [IsNoetherianRing X.A] {Γ : Type} [Group Γ] (C : X.Covering Γ) (x : X.Point)

theorem exists_link : ∃ c : X.Point → Γ, c x = 1 ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ C.Z, y ≤ z → c y * C.move y z = c z := by
  obtain ⟨s, c, -, hs, h⟩ := C.exists_trivial x
  refine ⟨fun y => (c x)⁻¹ * c y, inv_mul_cancel _, ?_⟩
  filter_upwards [s.isOpen_chart.mem_nhds hs] with z hz y hy l
  rw [mul_assoc, h y hy z l hz]

noncomputable def link : X.Point → Γ := (exists_link C x).choose

theorem link_self : link C x x = 1 := (exists_link C x).choose_spec.1

theorem link_move : ∀ᶠ z in 𝓝 x, ∀ y ∈ C.Z, y ≤ z → link C x y * C.move y z = link C x z := (exists_link C x).choose_spec.2

theorem eventually_common {Z : Set X.Point} (c : IsClosed Z) : ∀ᶠ z in 𝓝 x, z ∈ Z → ∃ y ∈ Z, y ≤ x ∧ y ≤ z := by
  obtain ⟨t, h⟩ := exists_finset_generic c
  have (y : X.Point) : ∀ᶠ z in 𝓝 x, ¬ y ≤ x → ¬ y ≤ z :=
    eventually_imp_distrib_left.2 fun n => (isClosed_Ici (a := y)).isOpen_compl.mem_nhds n
  filter_upwards [t.eventually_all.2 fun y _ => this y] with z H hz
  obtain ⟨y, m, l⟩ := (h z).1 hz
  exact ⟨y, (h y).2 ⟨y, m, le_rfl⟩, by_contra fun n => H y m n l, l⟩

theorem link_mul : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, z ∈ C.Z → link C x y * link C y z = link C x z := by
  filter_upwards [(link_move C x).eventually_nhds] with y h
  filter_upwards [h, link_move C y, eventually_common y (isClosed_zeros C.I)] with z a b c hz
  obtain ⟨w, hw, l, l'⟩ := c hz
  have e := (link_move C y).self_of_nhds w hw l
  rw [link_self, mul_eq_one_iff_eq_inv] at e
  rw [← a w hw l', ← b w hw l', ← h.self_of_nhds w hw l, e, mul_assoc, mul_inv_cancel_left]

variable {x} in
theorem link_of_le {y : X.Point} (h : x ∈ C.Z) (l : x ≤ y) : ∀ᶠ z in 𝓝 x, z ∈ C.Z → C.move x y * link C y z = link C x z := by
  filter_upwards [((link_mul C y).filter_mono (Point.le_iff_specializes.1 l)).self_of_nhds] with z a hz
  have e := (link_move C y).self_of_nhds x h l
  rw [link_self, mul_eq_one_iff_eq_inv] at e
  rw [← a hz, e, mul_inv_cancel_left]

end RamanujanBound.Formal.Cover
