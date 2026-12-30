import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.ChernFormApproximation
import Gln.GaussianModel.RationalPoints.Construction.Instability.BoundedChains

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane.Limit
open Filter Topology Matrix Zeros SlopeInstability Mixture
variable {Z : Flow} {S : Spectrum Z} {e : S.N} {Ω : Type*} {I α : Ω → Type*} [∀ ω, Fintype (I ω)] [∀ ω, DecidableEq (I ω)] [∀ ω, Lattice (α ω)]
  [∀ ω, BoundedOrder (α ω)] [∀ ω, RankLattice (α ω)] [∀ ω, CompleteSpace (α ω)] {M : ∀ ω, Member e (I ω) (α ω)} {W : ℕ → Mixture (View M)} {D η : ℝ}

theorem exists_bounded_view (p : View M) {Q : Mixture _} (pos : Q.Positive (dirs e (I p.ω)).forms) (ηpos : 0 < η) : ∃ c f,
    (∀ j, SlopeInstability.Bounded (M p.ω).V.Fin ((M p.ω).V.along ((dirs e _).mix Q)) (Chain.step c j)) ∧
    (∀ a, p.Rational → (⟨p.ω, c, f, p.L⟩ : View M).instabilityAt (test a) ≤ p.instabilityAt (test a) + η) ∧
    ∀ σ τ i j k l, let φ g := entry σ (unit i) (unit j) g * entry τ (unit k) (unit l) g; |p.extra φ - (⟨p.ω, c, f, p.L⟩ : View M).extra φ| ≤ η := by
  classical
  choose! R e using fun a (h : p.Rational) => h.exists_test a
  obtain ⟨y, -, fin, bdd, lim, le⟩ := (M p.ω).cools.exists_bounded (Finset.univ.image R) pos p.finite
  have H (a b : Module.Dual ℝ (Forms _ (Fin 2))) := Metric.tendsto_nhds.1 (lim ((LinearMap.mul ℝ ℝ).compl₁₂ (a ∘ₗ pull p.L) (b ∘ₗ pull p.L)))
  refine Exists.imp' y (fun n h => ⟨fin n, bdd n, h⟩) (Eventually.exists (f := atTop) ?_)
  simp only [eventually_and, eventually_all]
  refine ⟨fun a h => ?_, fun σ τ i j k l => (H (entry σ (unit i) (unit j)) (entry τ (unit k) (unit l)) η ηpos).mono fun n h => ?_⟩
  · filter_upwards [H (test a) (test a) _ (half_pos ηpos), le (R a) (by simp) _ (half_pos ηpos)] with n A B
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', Real.dist_eq, ← sq, e a h] at A B
    simp only [View.instabilityAt, DegreeData.instability]; linarith [(abs_lt.1 A).1]
  · exact (congrArg abs (sub_sub_sub_cancel_right ..)).trans_le ((abs_sub_comm ..).trans_le h.le)

theorem Good.exists_bounded (h : Good W D) {Q : ∀ ω, Matrix (I ω) (Fin 2) ℝ → Mixture _} (pos : ∀ ω L, (Q ω L).Positive (dirs e (I ω)).forms) :
    ∃ W' : ℕ → Mixture (View M), Good W' D ∧ ∀ n, ∀ p ∈ (W' n).support, (∃ q ∈ (W n).support, q.ω = p.ω) ∧
      ∀ j, SlopeInstability.Bounded (M p.ω).V.Fin ((M p.ω).V.along ((dirs e _).mix (Q p.ω p.L))) (p.chain j) := by
  obtain ⟨δ, -, δpos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose η ηpos small using fun n => exists_eval_const_le (W n) (δpos n)
  choose c f bdd inst sec using fun n (p : View M) => exists_bounded_view p (pos p.ω p.L) (ηpos n)
  refine ⟨fun n => .map (fun p => ⟨p.ω, c n p, f n p, p.L⟩) (W n), ⟨fun n => (eval_map ..).trans (h.rank n),
    fun n _ mem => by obtain ⟨p, m, rfl⟩ := mem_map mem; exact h.rational n p m, fun a => ?_, fun a => ?_, fun a k => ?_, fun σ τ i j k l => ?_⟩,
    fun n _ mem => by obtain ⟨p, m, rfl⟩ := mem_map mem; exact ⟨⟨p, m, rfl⟩, bdd n p⟩⟩ <;> simp only [Means, eval_map]
  · refine squeeze_zero (fun n => (eval_fun_zero _).ge.trans (eval_le_eval fun p m => ?_)) (fun n => ?_) (add_zero (0 : ℝ) ▸ (h.instability a).add lim)
    · obtain ⟨R, k⟩ := (h.rational n p m).exists_test a; exact DegreeData.instability_nonneg (k ▸ (f n p).mix R)
    · grw [eval_le_eval fun p m => inst n p a (h.rational n p m), eval_fun_add, small n]
  · exact h.error a
  · exact h.moments a k
  · refine (h.second σ τ i j k l).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    rw [Real.dist_eq, ← eval_fun_sub]; exact (abs_eval_le fun p => sec n p σ τ i j k l).trans (small n)

end GaussianFoundations.Points.Construction.Plane.Limit
