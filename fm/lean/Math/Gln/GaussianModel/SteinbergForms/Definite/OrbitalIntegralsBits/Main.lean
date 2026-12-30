import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.GeometricExpansion
import Gln.GaussianModel.SteinbergForms.Definite.Cells.Main

namespace SteinbergForms.Definite
open MeasureTheory
open scoped ENNReal NNReal

theorem Orbits.tsum_match {I X Y : Type*} {p : I → X} {q : I → Y} {a a' : Y → ℝ≥0∞} {b : X → ℝ≥0∞} (e : ∀ i j, p i = p j ↔ q i = q j)
    (h : ∀ i, a (q i) = a' (q i) + b (p i)) (k : ∀ y ∉ Set.range q, a y = a' y) (z : ∀ x ∉ Set.range p, b x = 0) : ∑' y, a y = ∑' y, a' y + ∑' x, b x := by
  classical
  have (y : Y) : a y = a' y + ∑' x, if ∃ i, p i = x ∧ q i = y then b x else 0 := by
    obtain ⟨i, rfl⟩ | m := em (y ∈ Set.range q)
    · rw [tsum_eq_single (p i) (by grind), ite_eq_left ⟨i, rfl, rfl⟩, h]
    · simp [k y m, not_exists.1 m]
  rw [tsum_congr this, ENNReal.tsum_add, ENNReal.tsum_comm]
  refine congrArg _ (tsum_congr fun x => ?_)
  obtain ⟨i, rfl⟩ | m := em (x ∈ Set.range p)
  · rw [tsum_eq_single (q i) (by grind), ite_eq_left ⟨i, rfl, rfl⟩]
  · simp [z x m]

variable [Datum] {p : ℕ} [Fact p.Prime] {P : SplitPrime D p} {ψ : LeafGroup → ℝ≥0∞}

open Definite.Orbits in
theorem trace_eq {c : ℝ≥0} (haar : volume.map Full.toGc = c • volume) (meas : Measurable ψ) (stable : Stable ψ) (regular : Regular P ψ) :
    c * ∑ S ∈ faces 0, traceAt S ψ = c * ∑ S ∈ faces 1, traceAt S ψ + trace ψ := by
  obtain ⟨I, p, q, h, e, onto⟩ := exists_matching stable
  have m (γ : Γ) : Measurable fun g => ψ (G.toGc (g⁻¹ * Γ.toG γ * g)) := meas.comp (Continuous.measurable (by fun_prop))
  have per (γ : Γ) (z x) := congrArg (fun g => ψ (G.toGc g)) (conj_centraliser Γ.toG γ z x)
  choose w k s using exists_share meas
  rw [trace_eq_tsum haar meas, ← mul_add, ← tsum_share meas, ← tsum_share meas]
  refine congrArg _ (tsum_match (p := fun i => .mk (p i)) (q := fun i => .mk (q i)) (by simpa only [ConjClasses.mk_eq_mk_iff_isConj]) (fun i => ?_)
    (ConjClasses.forall_isConj.2 fun γ no => ?_) (ConjClasses.forall_isConj.2 fun γ no => ?_))
  · obtain ⟨v, t, e⟩ := (h i).exists_weight meas
    have l := (elliptic_iff (h i).irreducible').2 ⟨_, (h i).eq.symm⟩
    simp only [s, e, (k _ _).mass_eq_card t (m _) (per _), ← (finite_fixedCells l _).cast_ncard_eq, ncard_fixedCells l, ENat.toENNReal_coe]
    rw [Nat.cast_succ, add_one_mul]
  · by_cases i : Irreducible (baseReducedCharpoly γ.1.1)
    · obtain ⟨j, red⟩ := not_forall.1 (mt (elliptic_iff i).1 fun ⟨δ, e⟩ => no (((onto δ (e ▸ i)).2 γ e.symm).imp fun _ => congrArg _))
      obtain ⟨f, b, t⟩ := exists_pairing (charpoly_matL .. ▸ i.separable.map) red
      rw [s, s]
      exact (k γ 0).mass_eq_of_bijOn (k γ 1) (m γ) (per γ) b fun z => t _ ((commute_centraliser γ z).map Γ.toSL)
    have z (x : AllPlacesGroup) : ψ (G.toGc (x⁻¹ * Γ.diag γ * x).1) = 0 := by_contra fun z => i (copy'.irreducible regular (g := Γ.toG γ) (u := G.toGc x.1) rfl z)
    simp only [s, mass, show ∀ g, ψ (G.toGc (g⁻¹ * Γ.toG γ * g)) = 0 from fun g => z (g, 1), mul_zero, lintegral_zero, tsum_zero]
  · obtain ⟨u, -, e⟩ := (isWeight_domain ofD).exists_term γ
    have z (x) : ψ (x⁻¹ * ofD γ * x) = 0 := by_contra fun z =>
      no ((onto γ (copy.irreducible regular (g := Full.toG (NormOneGroup.of FullAdeleRing γ)) (Full.addr_of _) z)).1.imp fun _ => congrArg _)
    simp only [e _ meas, z, mul_zero, lintegral_zero]

end SteinbergForms.Definite
