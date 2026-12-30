import Gln.GaussianModel.Foundations.SlidingFunctions.AllResults

namespace GaussianFoundations.Fourth
open GaussianFoundations.SlidingFunctions

theorem main : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : GaussianFoundations.Integers.Theta L) (F : Motives.Frobenii Θ.primes),
    GaussianFoundations.Integers.Large L ∧ Motives.Appendix Θ F ∧ FrobeniusSystemProperties Θ F ∧ Consequences.HasFieldsOfMotives Θ F ∧
    ∀ (Z : Flow) (N : GaussianFoundations.Integers.Cover Θ Z) (L' : Lin) [World L'] [Sheaves L'] [Places L'] (R : GaussianFoundations.Integers.Realisation N L') (p),
      (R.ext.weak.primes Θ.primes).ord p =ᵐ[MeasureTheory.volume] R.curve.ord p := by
  obtain ⟨L, _, _, _, Θ, F, l, r, e, s⟩ := Curves.exists_supplies
  have G : Ground Θ F := ⟨l, r, s.appendix, e, fun E =>
    let ⟨T, a, b, M, c, d⟩ := Curves.exists_tower s.spread E; ⟨T, a, b, M, c, fun _ q h => (d _ q h).2⟩⟩
  have := G.sections.2.2
  obtain ⟨_, E, _⟩ := G.exists_of_finally G.finally_packets
  exact ⟨L, _, _, _, Θ, F, l, s.appendix, G.mainTheorems, Consequences.hasFieldsOfMotives G E, fun _ _ _ _ _ _ R => s.spread.ord_eq R⟩

theorem field_of_motives : Consequences.FieldOfMotives :=
  let ⟨L, _, _, _, Θ, F, l, a, m, f, _⟩ := main
  let ⟨Z, M, h⟩ := m.extensions
  let ⟨⟨E, e⟩, t⟩ := h Z M le_rfl
  ⟨L, _, _, _, Θ, F, l, a, ⟨Z, E, t E e⟩, f⟩

private theorem all : IntegerTraces ∧ Weights ∧ Consequences.Theorems ∧ Consequences.LFunctions := by
  obtain ⟨L, _, _, _, Θ, F, G⟩ := exists_ground
  obtain ⟨i, -, w⟩ := G.sections
  obtain ⟨_, E, _⟩ := G.exists_of_finally G.finally_packets
  exact ⟨i, w, Consequences.theorems G E i, Consequences.hasLFunctions G E⟩

theorem integer_traces : IntegerTraces := all.1

theorem trace_fields : TraceFields := all.2.1.traceFields

theorem purity : Purity := all.2.1.purity

theorem basics : Basics := SlidingFunctions.basics

theorem sato_tate : SatoTate.Orthogonality ∧ SatoTate.SatoTateLawOneWeight := have := all.2.1; ⟨SatoTate.orthogonality, SatoTate.law integer_traces⟩

theorem consequences : Consequences.Theorems := all.2.2.1

theorem riemann : Consequences.RiemannForMotives ∧ Consequences.RiemannForSystems := ⟨consequences.motives, consequences.systems⟩

theorem elliptic_curves : EllipticCurves.Theorems := have := all.2.2.2; Elliptic.theorems consequences.choices purity sato_tate.1

theorem first_example : EllipticCurves.FirstExample := have := all.2.2.2; Elliptic.firstExample consequences.choices purity sato_tate.1

theorem tate_modules : TateModules := Elliptic.tateModules

end GaussianFoundations.Fourth
