import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.EnsembleMembers
import Gln.GaussianModel.RationalPoints.Construction.Family.Quotient.Main

namespace GaussianFoundations.Points.Construction.GaussianMixingBounds.Sheaf
open Finset Filter SlopeInstability Plane FamSheaf
variable {k : Type} [Field k] [Ground k] [Uncountable k] {L : Lin} [World L] [Module k L.M] [Scalars k L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}
  [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N} (S : Sheaf k e) {Q : Mixture (Dir e S.I)}

theorem fast (t) : Fam.Fast t S.lo := S.step_empty ▸ tendsto_const_nhds.congr' ((S.R.count_step ∅ t).mono fun _ h => by simp only [h]; ring)

theorem bounded_step (pos : Q.Positive (dirs e _).forms) (s) : ((S.sheaf.probeFibreDegree Q).mix S.ι (vectorsOf Q)).Bounded (S.R.step s) := by
  have := S.charZero
  have h (v : Dir e S.I) : ∃ K ≥ 0, ∀ X, S.vars.AllFin S.probe X →
      S.vars.dirDeg S.probe v X ≤ S.vars.dirDeg S.probe v (S.R.step s) + 0 + K * dist X (S.R.step s) := by
    rcases v with x | t
    exacts [(S.R.bounded_degreeAlongProbe_step s _).imp fun _ p => ⟨p.2, fun _ m => p.le (m.1 x)⟩, (S.R.bounded_step s t).imp fun _ p => ⟨p.2, fun _ m => p.le (m.2 t)⟩]
  choose K p h using h
  refine ⟨Q.eval K, (mem_iff pos).2 (S.fin_step s), Q.eval_nonneg p, fun {X} m => ?_⟩
  rw [mem_iff pos] at m
  grw [d_eq m, d_eq (S := S.sheaf) (S.fin_step s), Q.eval_mono fun v => h v X m]
  simp [Mixture.eval_fun_add, Mixture.eval_mul_const]

theorem good_of_bounded {Y} (pos : Q.Positive (dirs e _).forms) (b : ((S.sheaf.probeFibreDegree Q).mix S.ι (vectorsOf Q)).Bounded Y) {σ : Type} [Fintype σ]
    (P : Peel.Mixture c σ) (p : ∀ i, P.v i ∈ Set.range S.probe) : (S.vars.fibreDeg k P).Good Y := by
  have := S.charZero
  have all {κ : Type} [Finite κ] {Y : (Fam (S.I → M k) L).Sub κ} (h : (S.sheaf.probeFibreDegree Q).All Y) : (S.vars.fibreDeg k P).All Y :=
    have a := (mem_iff (S := S.sheaf) pos).1 ⟨h.1, h.2, fun _ => h.3 _⟩
    ⟨Vars.fibreDeg_fam.2 ⟨a.sh, fun i => (p i).elim fun x e => e ▸ (a.1 x).fin⟩, h.2, h.3⟩
  have g := FibreDeg.good_of_bounded b fun t => by
    simp only [Directions.sum_forms, probeDirections_forms, vectors_forms] at pos
    exact (pos.span_inr t).imp fun _ => .imp_right fun m => Submodule.span_mono (by intro v h; exact ⟨⟨v, mem_toRight.2 h⟩, rfl⟩) m
  exact ⟨all g.1, fun t _ _ _ _ b => all (g.2 t b)⟩

theorem good {X} (pos : Q.Positive (dirs e _).forms) (f : S.V.Fin X) (b : Bounded S.V.Fin (S.V.along ((dirs e _).mix Q)) X) {σ : Type} [Fintype σ]
    (P : Peel.Mixture c σ) (p : ∀ i, P.v i ∈ Set.range S.probe) : (S.vars.fibreDeg k P).Good X.1 := by
  have := S.charZero
  obtain ⟨K, b⟩ := b.of_tilt (-(dirs e _).mix Q S.centre)
  rw [V, DegreeData.untwist_along, tilt_tilt, neg_add_cancel, tilt_zero] at b
  have lo := S.bounded_step pos ∅; have hi := S.bounded_step pos univ
  rw [S.step_empty] at lo; rw [S.step_univ] at hi
  refine S.good_of_bounded pos (lo.of_between hi ((mem_iff pos).2 f) (S.sheaf.lo_le X) X.le (K := K) fun T m l u => ?_) P p
  rw [mem_iff pos] at m
  have d {X : S.Sub} (f : S.sheaf.data.Fin X) : S.sheaf.data.along ((dirs e _).mix Q) X =
      Q.eval (S.vars.dirDeg S.probe · X.1) - Q.eval (S.vars.dirDeg S.probe · S.lo) := by
    rw [DegreeData.along_mix, ← Mixture.eval_fun_sub]; exact congrArg _ (funext (ev_deg f))
  have := b ⟨T, inf_le_of_left_le l, u⟩ m
  rw [d f, d (X := ⟨T, _, u⟩) m, ← Flag.Between.isometry.dist_eq] at this
  rw [d_eq m, d_eq (S := S.sheaf) f]; linarith

theorem good_split {σ : Type} [Fintype σ] (P : Peel.Mixture c σ) (p : ∀ i, P.v i ∈ Set.range S.probe) (j) : (S.vars.fibreDeg k P).Good (S.split j).1 := by
  obtain ⟨Q, pos⟩ : ∃ Q : Mixture (Dir e S.I), Q.Positive (dirs e _).forms := by
    simpa only [Directions.sum_forms, probeDirections_forms, vectors_forms] using ⟨_, Mixture.positive_real.sum Mixture.positive_basis⟩
  rw [val_split]; exact S.good_of_bounded pos (S.bounded_step pos _) P p

end GaussianFoundations.Points.Construction.GaussianMixingBounds.Sheaf
