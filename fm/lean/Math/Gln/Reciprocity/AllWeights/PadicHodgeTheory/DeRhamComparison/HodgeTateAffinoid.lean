import Gln.Reciprocity.AllWeights.PadicHodgeTheory.ToricChart.FaltingsComputation
import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.FiniteEtaleTwist
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.PadicCompletion
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.AbhyankarCover
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.AchingerNoetherNormalisation

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem NearFinite.hasTwist {R₀ R : Type} [CommRing R₀] [CommRing R] [Algebra ℤ_[p] R₀] [Algebra ℤ_[p] R] [IsNoetherianRing R₀]
    {f : R₀ →ₐ[ℤ_[p]] R} (h : NearFinite p f.toRingHom) (j : ℤ) (q : ℕ) :
    (HasTwist j (PointsCohomology p R₀ q) → HasTwist j (PointsCohomology p R q)) ∧ (Splits f.toRingHom → HasTwist j (PointsCohomology p R q) → HasTwist j (PointsCohomology p R₀ q)) := by
  obtain ⟨R₁, R', _, _, _, φ₀, φ, sq, s₀, s, fe, sp⟩ := h.exists_finiteEtale
  let _ : Algebra ℤ_[p] R₁ := (φ₀.comp (algebraMap ℤ_[p] R₀)).toAlgebra
  let _ : Algebra ℤ_[p] R' := (φ.comp (algebraMap ℤ_[p] R)).toAlgebra
  have : IsScalarTower ℤ_[p] R₁ R' := .of_algebraMap_eq fun a =>
    (congrArg φ (f.commutes a).symm).trans (RingHom.congr_fun sq (algebraMap ℤ_[p] R₀ a))
  have i₀ := SamePoints.hasTwist_iff (φ := (⟨φ₀, fun _ => rfl⟩ : R₀ →ₐ[ℤ_[p]] R₁)) s₀ j q
  have i := SamePoints.hasTwist_iff (φ := (⟨φ, fun _ => rfl⟩ : R →ₐ[ℤ_[p]] R')) s j q
  exact ⟨fun t => i.2 (fe.up (i₀.1 t)), fun a t => i₀.2 (fe.down (sp a) (i.1 t))⟩

theorem Framed.hasTwist {d : ℕ} {R : Type} [CommRing R] [Algebra ℤ_[p] R] (h : Framed p d R) (q : ℕ) :
    HasTwist (-q : ℤ) (PointsCohomology p R q) := by
  obtain ⟨R₁, _, _, u, z, unit, et, near, sp⟩ := exists_torus (p := p) d
  obtain ⟨K, z', same, near'⟩ := h.exists_nearFinite
  exact (SamePoints.hasTwist_iff (φ := Ideal.Quotient.mkₐ ℤ_[p] K) same _ q).2
    ((near'.hasTwist _ q).1 ((near.hasTwist _ q).2 sp (hasTwist_of_chart ⟨unit, et⟩ q)))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
