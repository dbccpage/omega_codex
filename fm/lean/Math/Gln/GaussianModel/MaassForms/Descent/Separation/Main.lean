import Gln.GaussianModel.MaassForms.Descent.Separation.Defs
import Gln.GaussianModel.MaassForms.Descent.Separation.AsymptoticPoints
import Gln.GaussianModel.MaassForms.Descent.Separation.FixedPoints

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Filter Topology Separation

variable {k : Lin} [Tensor k] [Complete k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve k G P}

variable {x : P} (i : ∃ f : G, f • x = x ∧ ¬IsOfFinOrder f)
include i

theorem special_of_bounded (h : ∀ f : G, f • x = x → ¬IsOfFinOrder f → BoundedCrossings C f) : IsSpecial C x := isSpecial i fun f e o => by
  obtain ⟨ψ, ψ', p, p', E, h⟩ := h f e o
  obtain ⟨α, pos, b, b'⟩ := (thin_mass_pos.and ((eventually_isBox (P := P) p).and (eventually_isBox (P := P) p'))).exists
  obtain ⟨T, m, T', m', d, w, w', l⟩ := h (α.mass ^ 2 / 2) (by positivity) (E.mass + α.mass)
  exact ⟨α, 1, 1, E, T, m, T', m', T'.K E, d, pos, Subsingleton.pairwise, by linarith [E.mass_nonneg], by simpa, T'.on_K E,
    by simp [pos, T'.unit_pos], fun _ => ⟨ψ, ψ', fun y => by simpa using And.intro (b y) (b' y), (excess_mono₃ le_sup_right le_rfl).trans l⟩⟩

theorem special_of_shared (h : ∀ f : G, f • x = x → f ≠ 1 → SharedCrossings C f) : IsSpecial C x := isSpecial i fun f e o => by
  classical
  obtain ⟨α, c, z, h⟩ := h f e fun e => o (e ▸ .one)
  have pos := Divisor.mass_pos.2 z
  obtain ⟨n, large⟩ := exists_lt_nsmul (half_pos pos) c
  obtain ⟨y, orb, cells⟩ := Divisor.exists_disjoint_cells α (Points.unbounded x)
  choose g hg using orb
  obtain ⟨E, h⟩ := h ((Finset.range n).image g)
  obtain ⟨_, w', T, m, T', m', X, -, d, w, rfl, s, small, h⟩ := ((eventually_ge_atTop (E.mass + n * α.mass)).and h).exists
  have := T.unit_pos; have := T'.unit_pos
  refine ⟨α, n, (g ·), E, T, m, T', m', T'.K E ⊓ X, d, pos, fun a b ne => by simpa only [hg] using cells (Fin.val_injective.ne ne), w.le, w',
    (On _).inf (T'.on_K E) s, (excess_inf_le₂ ..).trans_lt ?_, fun a => ?_⟩
  · rw [excess_self₃, zero_add]
    exact ((excess_mono₃ (T'.K_le E) le_rfl).trans small).trans_lt (by gcongr; simpa [mul_div_assoc] using large)
  · obtain ⟨ψ, ψ', b, l⟩ := h (g a) (Finset.mem_image_of_mem _ (by simp))
    exact ⟨ψ, ψ', b, by rw [excess_eq_zero₂.2 l]; positivity⟩

end Maass.Descent
