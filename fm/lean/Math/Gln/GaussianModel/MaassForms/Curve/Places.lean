import Gln.GaussianModel.MaassForms.Curve.Places.Orders

namespace Maass.Curve.Var.IsFunctionFieldOf

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology MeasureTheory

variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  (W : v.IsFunctionFieldOf) {E : Divisor G P}

theorem ae_point (d : v.Div E) {s : Set (Divisor G P)} (c : s.Countable) (ds : ∀ A ∈ s, v.Div A) : ∀ᵐ p : Ω.Place, 0 < Places.order (W.div E) p →
    ∃ y, 0 < E y ∧ (∀ A ∈ s, Places.order (W.div A) p * E y = Places.order (W.div E) p * A y) ∧
      ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), Places.val p X = Places.val p (v.val y X) := by
  filter_upwards [Actual.ae_over W E, (ae_ball_iff c).2 fun A _ => Actual.ae_mul W A E] with p h m z
  obtain ⟨y, o, e⟩ := h z
  exact ⟨y, e, fun A a => m A a y o, o.val_eq (d y e.ne')⟩

theorem exists_near_div (d : v.Div E) {I : ℕ → Ω.Sheaf Unit} {J : Ω.Place → ℝ} (t : Sheaf.TendsTo I J) {ε : ℝ} (p : 0 < ε) :
    ∃ A ≤ E, ∫ p, |min (J p) (Places.order (W.div E) p) - Places.order (W.div A) p| ≤ ε := Actual.exists_near_div W d t p

theorem exists_lattices (E : Divisor G P) :
    ∃ I : ℕ → Ω.Sheaf Unit, (∀ n, Sheaf.images ⊤ (I n) ∧ Sheaf.sat (I n) = ⊤) ∧ Sheaf.TendsTo I (Places.order (W.div E)) := Actual.exists_lattices W E

end Maass.Curve.Var.IsFunctionFieldOf
