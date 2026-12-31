import Gln.GaussianModel.RationalPoints.Construction.Transport.FlatSheafStages
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.PackedFibreBounds
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.UniformBound

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.Scene
open Filter Topology Finset SlopeInstability Plane
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}
  {D : ℝ} (S : Scene k e D) {q : Form (Fin 2 → e.ideal)}

theorem eval_eq (n) (f : View k e → ℝ) :
    Mixture.eval (∑ m, S.weight n m • Mixture.dirac (S.seat n m).toView) f = ∑ m, S.weight n m * f (S.seat n m).toView := by
  simp only [Mixture.eval_sum, Mixture.eval_smul, Mixture.eval_dirac]

theorem cancel (n m) (a : ℝ) : S.weight n m * Nat.card (S.seat n m).ω.ι * ((Nat.card (S.seat n m).ω.ι : ℝ)⁻¹ * a) = S.weight n m * a := by
  rw [mul_assoc, mul_inv_cancel_left₀ (mod_cast Nat.card_pos.ne')]

theorem sum_size (n) (f : S.J n → ℝ) : (S.stages n).sum (fun j => (S.stages n j).size * f j) = ∑ j : S.J n, S.weight n j.1 * (S.seat n j.1).chain.rank j.2 * f j :=
  sum_congr rfl fun j _ => by rw [← S.cancel, ← PackedEnsembleMember.size_step]; exact (mul_assoc ..).symm

theorem size_eq (n) : (S.stages n).size = 1 := by simpa only [mul_one, S.total, Flat.Stage.size] using S.sum_size n fun _ => 1

theorem tendsto_near (ℓ : Module.Dual ℝ (Forms e (Fin 2))) :
    Tendsto (fun n => ∑ j : S.J n, S.weight n j.1 * (S.seat n j.1).chain.rank j.2 * ℓ ((S.seat n j.1).chern j.2 - S.near n j) ^ 2) atTop (𝓝 0) := by
  simpa only [eval_eq, Fintype.sum_sigma, sum_range, mul_sum, mul_assoc, near] using (S.flat.near.choose_spec.2 ℓ).1

theorem moments_near (ℓ : Module.Dual ℝ (Forms e (Fin 2))) (r : ℕ) :
    ∃ K, ∀ n, ∑ j : S.J n, S.weight n j.1 * (S.seat n j.1).chain.rank j.2 * |ℓ (S.near n j)| ^ r ≤ K := by
  simpa only [eval_eq, Fintype.sum_sigma, sum_range, mul_sum, mul_assoc, near] using (S.flat.near.choose_spec.2 ℓ).2 r

theorem real_near (n j) : IsReal (S.near n j) := S.flat.near.choose_spec.1 ..

abbrev cover (n) : (S.stages n).Cover where
  M := S.M n
  member m := (S.seat n m).member
  weight m := S.weight n m * Nat.card (S.seat n m).ω.ι
  nonneg _ := by positivity
  index := .refl _
  piece_eq _ := rfl
  weight_eq _ := .inr rfl

theorem form_apply (n j x) : (S.stages n j).form x = (S.near n j).1 x + (S.seat n j.1).centre.1 x := rfl

theorem moments_of {n} {g : Form (Fin 2 → e.ideal)}
    (h : ∀ x, ∑ j : S.J n, S.weight n j.1 * (S.seat n j.1).chain.rank j.2 * (S.near n j).1 x ^ 4 ≤ g x ^ 4) : (S.cover n).Moments g := by
  have key {W : Flat.Stage c (Fin 2 → e.ideal)} (E : W.Cover) (centre : E.M → Form (Fin 2 → e.ideal)) (f : W.J → Form (Fin 2 → e.ideal))
      (eq : ∀ j, (W j).form = f j + centre (E.index j).1) (l : ∀ x, W.sum (fun j => (W j).size * f j x ^ 4) ≤ g x ^ 4) : E.Moments g :=
    ⟨centre, by simpa [eq] using l⟩
  exact key (S.cover n) (fun m => (S.seat n m).centre.1) (fun j => (S.near n j).1) (fun j => Prod.fst_add (S.near n j) (S.seat n j.1).centre)
    fun x => (S.sum_size n _).trans_le (h x)

theorem centre_of {n x} (h : ∑ j : S.J n, S.weight n j.1 * (S.seat n j.1).chain.rank j.2 * ((S.seat n j.1).chern j.2 - S.near n j).1 x ^ 2 ≤ q x ^ 2) :
    (S.stages n).sum (fun j => (S.stages n j).size * ((S.stages n j).form x - (S.cover n).chern j x) ^ 2) ≤ q x ^ 2 := by
  have key (a b z : Forms e (Fin 2)) {f g : Form (Fin 2 → e.ideal)} (p : f = (b + z).1) (q : g = (a + z).1) : (f x - g x) ^ 2 = (a - b).1 x ^ 2 := by
    simp [p, q, sub_sq_comm]
  exact ((S.sum_size n _).trans (sum_congr rfl fun j _ => congrArg _ (key ((S.seat n j.1).chern j.2) (S.near n j) (S.seat n j.1).centre rfl rfl))).trans_le h

theorem size_cover (n) : (S.cover n).size = 1 := by
  rw [← S.total n, Fintype.sum_sigma]
  refine sum_congr rfl fun m _ => (mul_sum ..).trans (sum_congr rfl fun j _ => ?_)
  exact (congrArg _ ((S.seat n m).size_step j)).trans (S.cancel n m _)

theorem on_member (n m) : (S.seat n m).member.IsChainOnSites S.sites :=
  have on j : On S.sites ((S.seat n m).step j) := Class.pack _ (S.on n m) (On.mono ((S.seat n m).on_sum j) S.subset)
  ⟨(S.seat n m).subset.trans S.subset, on _, on _, fun _ => on _, fun _ => on _⟩

end GaussianFoundations.Points.Construction.Transport.Scene
