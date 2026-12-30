import Gln.GaussianModel.RationalPoints.Elliptic.Point
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Forms

noncomputable section
namespace GaussianFoundations.Points.VPoint
open Submodule
variable {k : Type} [Field k] [Ground k] {ι κ V : Type} [Finite ι] [Finite κ] [AddCommGroup V] [Module k V] (P : VPoint (M k) V)

private theorem maps_span {u : M k → ι → k} {F} (f : Mat ι κ) (h : Subbundle fun p => k ∙ u p) (h' : Subbundle F) {x} (m : x ∈ P fun p => k ∙ u p)
    (e : ∀ p, f.app (u p) ∈ F p) : f.app x ∈ P F := by
  refine act_toK (k := k) f x ▸ P.maps _ h h' (fun p v m => ?_) m
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 m
  rw [act_smul, act_toK]; exact smul_mem _ _ (e p)

theorem mem_pencil_iff {v} : v ∈ P pencil ↔ ∃ a ∈ P line, ∃ b ∈ P line, a 0 + b 1 = v 0 ∧ a 1 + b 2 = v 1 := by
  let f : Mat (Fin 4 ⊕ Fin 4) (Fin 2) := .pull ![.inl 0, .inl 1] + .pull ![.inr 1, .inr 2]
  have e {V : Type} [AddCommGroup V] [Module k V] (A : Submodule k (Fin 4 → V)) v :
      v ∈ (submoduleDirectSum A A).map (actₗ V (f.toK k)) ↔ ∃ a ∈ A, ∃ b ∈ A, a 0 + b 1 = v 0 ∧ a 1 + b 2 = v 1 :=
    ⟨by rintro ⟨x, m, rfl⟩; exact ⟨_, m.1, _, m.2, by simp [f]⟩, fun ⟨a, m, b, n, e⟩ => ⟨Sum.elim a b, ⟨m, n⟩, by simpa [f, funext_iff] using e⟩⟩
  rw [P.image_eq (f.toK k) (.subbundle_directSum .line .line) .pencil fun p => ?_, P.apply_submoduleDirectSum .line .line, e]
  ext v
  simp only [e, line, pencil, mem_span_singleton, exists_exists_eq_and]
  obtain _ | ⟨x, y, _⟩ := p
  · simp [coord, pen, funext_iff]
  · simp [coord, pen, funext_iff]; exact ⟨by grind, fun h => ⟨v 0, 0, by simpa⟩⟩

theorem eq_zero_of_line {v} (m : v ∈ P line) (h : v 0 = 0) (h' : v 2 = 0) : v = 0 := by
  simpa [m, h, h', funext_iff] using P.mem_ker (x := v) ((Mat.pull ![0, 2]).toK k) .line (.const ⊥) fun p v => ⟨by simp +contextual, fun ⟨m, e⟩ => by
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 m
    cases p <;> simp_all [coord, funext_iff]⟩

private def quartic (p : M k) (i : Fin 8) : k := coord p (![0, 0, 0, 1, 2, 3, 3, 3] i) * coord p (![0, 1, 2, 2, 2, 0, 1, 2] i)

private def five : Fin 5 → Fin 8 := ![0, 1, 2, 3, 4]

private theorem bundles : (Subbundle fun p : M k => k ∙ quartic p) ∧ Subbundle fun p : M k => k ∙ fun i => quartic p (five i) := by
  have f i : IsForm (X := M k) (.single () 2 + .single () 2) (quartic · i) := (IsForm.coord (X := M k) () _).mul (.coord (X := M k) () _)
  have n (p : M k) : (fun i => quartic p (five i)) ≠ 0 := by cases p <;> simp [quartic, five, coord, funext_iff, Fin.forall_fin_succ]
  exact ⟨.span ⟨_, f⟩ fun p z => n p (by rw [z]; rfl), .span ⟨_, fun i => f (five i)⟩ n⟩

private theorem exists_powers (b : P.base = ⊤) {x : V → V} (h : ∀ w, ![w, x w] ∈ P pencil) (w : V) :
    ∃ z ∈ P fun p => k ∙ quartic p, z 0 = w ∧ z 1 = x w ∧ z 2 = x (x w) ∧ z 3 = x (x (x w)) := by
  have m := (P.mem_comap (x := fun i : Fin 5 => x^[i] w) ((Mat.pull fun i : Fin 4 × Fin 2 => ![i.1.castSucc, i.1.succ] i.2).toK k)
    (.subbundle_familySum fun _ => .pencil) bundles.2 fun p v => by
      cases p <;> simp [pencil, mem_span_singleton, funext_iff, Fin.forall_fin_succ, quartic, five, coord, pen] <;> grind).2
    ⟨by simp [b], by
      rw [P.apply_dpi fun _ => .pencil, mem_piSubmodule]; intro i
      convert h (x^[i] w) using 2 with a; fin_cases a <;> simp [-Function.iterate_succ, Function.iterate_succ_apply']⟩
  obtain ⟨z, m, o⟩ := P.onto ((Mat.pull five).toK k) bundles.1 bundles.2 (by simp [map_span]) m
  rw [act_toK, Mat.pull_app, funext_iff] at o
  exact ⟨z, m, o 0, o 1, o 2, o 3⟩

theorem exists_quartic (b : P.base = ⊤) {x : V → V} (h : ∀ w, ![w, x w] ∈ P pencil) (w : V) : ∃ a b c,
    ![w, x w, x (x w), a] ∈ P line ∧ ![x w, x (x w), x (x (x w)), b] ∈ P line ∧ ![a, b, c, x (x (x w)) - x w] ∈ P line := by
  obtain ⟨z, m, o₀, o₁, o₂, o₃⟩ := P.exists_powers b h w
  rw [← o₃, ← o₂, ← o₁, ← o₀]
  have key (F : ∀ {V : Type} [AddCommGroup V], (Fin 8 → V) → Fin 4 → V) (n) (a) (e : ∀ (p : M k) i, coord p a * coord p i = F (quartic p) i) :=
    P.maps_span (.of @F n) bundles.1 .line m fun p => mem_span_singleton.2 ⟨coord p a, (funext (e p)).trans (Mat.of_app ..).symm⟩
  simp only [Mat.of_app] at key
  refine ⟨z 5, z 6, z 7, key (fun z => ![z 0, z 1, z 2, z 5]) ?_ 0 ?_, key (fun z => ![z 1, z 2, z 3, z 6]) ?_ 1 ?_,
    key (fun z => ![z 5, z 6, z 7, z 3 - z 1]) ?_ 3 ?_⟩
  any_goals (intro _ _ _ _ g z i; fin_cases i <;> first | rfl | exact (map_sub ..).symm)
  all_goals
    intro p i
    have := coord_eq_pencil_mul p
    have := coord_three_sq p
    fin_cases i <;> dsimp [quartic] <;> grind only

end GaussianFoundations.Points.VPoint
