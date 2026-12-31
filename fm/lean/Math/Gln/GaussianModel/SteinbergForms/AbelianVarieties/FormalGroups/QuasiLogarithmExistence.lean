import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.EndomorphismAction
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Twists

noncomputable section
namespace SteinbergForms.Abelian.Torus.Power
open MvPowerSeries NumberField
open scoped NNReal Classical

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} [A.Algebraic] (α : A.Power κ M) {φ : Qbar →+* Qbar} {P : QPlace}

variable {α} in
theorem Twisted.act {θ Ω b} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {X : Model A Λ P} (t : α.Twisted φ P θ Ω) (f : P.Frobenius 1 φ) (n : α.Normal φ X b (α.twisted φ P θ Ω))
    (s : Function.Surjective (α.combine b)) (u : A.Hom A) (g : Matrix κ κ M) (ψ) (c : ∀ x, Commute (α.act x) u.map)
    (e : ∀ l, u.map (b l) = ∑ k, α.act (g k l) (b k)) (l : X.Lifts X u.mat ψ) (τ k) :
    (ψ.map P.ring.subtype).pull (α.quasi φ P.p θ τ k) - ∑ l, τ (g k l) • α.quasi φ P.p θ τ l ∈ P.bounded ι := by
  have : u = α.hom s fun l => ∑ k, α.act (g k l) (b k) := Hom.ext <| LinearMap.ext <| s.forall.2 fun x => by
    rw [hom_combine]; simp only [← e, combine_apply, map_sum]; exact Finset.sum_congr rfl fun k _ => congr($(c (x k)) (b k)).symm
  rw [this, hom_mat] at l
  refine t.induction f (fun τ z => by simp [z]) (fun i => by simp [t.pull_eq n g l]) (fun τ x e h => ?_) τ
  convert Submodule.smul_mem _ x (sub_mem (QPlace.twist_mem f h) ((t.lacunary τ k).pull_twist f ψ)) using 1
  simp [e, QPlace.twist_smul, smul_sub, Finset.smul_sum, smul_comm x]

theorem exists_quasi (s : P.Separates M) (f : P.Frobenius 1 φ) {ε : ℝ≥0} (h : 0 < ε) : ∃ θ Ω, (∀ σ j, P.v (θ σ j - 1) ≤ ε) ∧
    ∀ (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (b : κ → V), α.Frame Λ P.p b → Nonempty (Model A Λ P) → ∃ X : Model A Λ P, α.Quasi φ X b θ Ω := by
  obtain e | ⟨⟨H⟩⟩ := isEmpty_or_nonempty (α.Host P)
  · exact ⟨1, 1, by simp, fun _ _ _ fr ⟨X⟩ => e.elim ⟨_, _, fr, X⟩⟩
  obtain ⟨δ, p, l⟩ := exists_between (lt_min h one_pos)
  obtain ⟨θ, Ω, t, near⟩ := H.exists_twisted s f p (lt_min_iff.1 l).2
  obtain ⟨π, r, m, pos, int, cj, o, sh⟩ := t.exists_sharp H s f
  replace t := t.shift H s f fun σ => turn_mul (o σ) m
  refine ⟨fun σ j => θ σ (j + r * m), Ω, fun _ _ => (near ..).trans (lt_min_iff.1 l).1.le, fun Λ _ b fr ⟨X⟩ => ?_⟩
  generalize (fun σ j => θ σ (j + r * m)) = θ at t sh
  obtain ⟨X, n⟩ : ∃ X : Model A Λ P, α.Normal φ X b _ := t.exists_normal ⟨Λ, b, fr, X⟩ s f
  obtain ⟨ψ, l⟩ := fr.exists_lifts X fun _ => ⟨π, int⟩
  replace l : X.Lifts X (α.base (fun k => α.act π (b k)) * (α.base b)⁻¹) ψ := l
  rw [α.base_act π, Matrix.mul_nonsing_inv_cancel_right _ _ (n.isUnit.1.map Matrix.detMonoidHom)] at l
  have c := t.congr_of_quasi n (ψ := ψ) (χ := .pow (P.p ^ r)) (by simpa only [t.pull_scalar n l, Germ.map_pow])
  exact ⟨X, t.unit, t.field, t.ne_zero, fun i => by simp only [n i, series_twisted, Finset.smul_sum, smul_comm (Ω _)],
    fun τ k => Model.cobound_mem (t.mem f n τ k), fun ψ χ e τ k => Exists.imp (fun _ q => Model.IsQuasi.congr q ⟨ψ⟩ ⟨χ⟩ e) (t.mem f n τ k),
    t.act f n fr.exists_eq, fun e ψ he => t.stable he f s (H := ⟨Λ, b, fr, X⟩) n, π, r, ψ,
    ⟨pos, int, cj, ψ, l, .trans (b := (Germ.pow (P.p ^ r)).map P.res)
      (Germ.ext fun i => MvPowerSeries.ext fun d => P.res_eq_res.2 ((c i d).trans_lt P.v_lt)) (Germ.map_pow P.res _)⟩, o, l, c⟩

end SteinbergForms.Abelian.Torus.Power
