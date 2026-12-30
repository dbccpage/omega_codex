import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.ForestDimension
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.ForestSupport
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.SurfaceForm
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.Main

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Curves Filter Finset

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A I κ : Type} [Fintype A] [Fintype I]
  [DecidableEq I] {D : ThickGraphForest σ A κ} {w : A → ℝ} {E : Finset κ}

theorem ThickGraphForest.T_mono_eq (D : ThickGraphForest σ A κ) (L : Label K (A → Hs) (A → Γ) (A → G)) (j ρ F) :
    L.T j (ρ * D.mono F) = L.T j (ρ * ∏ e ∈ F, graphWeight (D.parent e) (D.child e) (D.ψ e)) := by
  induction F using cons_induction generalizing ρ with
  | empty =>
    have k {C θ θ'} (c : Close C θ θ') : L.T j (ρ * θ) ≤ L.T j (ρ * θ') := inf_le_inf_left _ (Submodule.span_le.2 fun s (l : L.Le s _) =>
      Cuts.mem_span_le.2 ⟨C, l.mono fun _ => Eventually.mono c fun i c g _ z _ => (mul_le_mul_right (c g z).1 _).trans_eq (mul_left_comm ..)⟩)
    obtain ⟨C, c⟩ := D.close
    simpa only [ThickGraphForest.mono, prod_empty, mul_one] using (k c).antisymm (k c.symm)
  | cons e F n h =>
    rw [prod_cons, ← mul_assoc, ← h, mul_right_comm, ← gapWeight_hsMap, ← (D.isEdge e).T_eq, mul_assoc, ThickGraphForest.mono, prod_cons, mul_left_comm D.top,
      mul_comm (D.edge e)]; rfl

variable [TatePeriod] [DecidableEq A] [DecidableEq κ] {τ : Twist K} [τ.Sound] {Z : τ.Stage I}

namespace Twist.Stage.Row

variable (R : Z.Row A) (h : D.Wide w)

variable (E) in
abbrev tree : NefGradedModule (weights I) (UnitBallSubring₆ K) := (R.sum h {∅}).modulo (R.sum h (E.image ({·})))

theorem hasDim_tree {F : Rooted A} {ψ p} (r : F.Bears ψ p) (l : ∀ b, graphCostWidth * F.load p b < w b)
    (s : ∀ b ≠ F.root, ∃ e ∈ E, D.parent e = F.up b ∧ D.child e = b ∧ D.ψ e = ψ b) : (R.tree E h).HasDim (2 + 2 * Fintype.card I) := by
  let L := Label.pi _ R.apart
  obtain ⟨a, c, -, e⟩ := (Rooted.exists_polynomial K).choose_spec L (h := fun b => F.depth b * ∑ b, |p b|) r (fun _ => by dsimp; positivity) (fun b n => by
    grw [← Nat.succ_le_of_lt (F.depth_lt n), le_abs_self (p b), single_le_sum (fun b _ => abs_nonneg (p b)) (mem_univ b)]; simp [add_mul])
    fun b n => let ⟨e, _, _, _, k⟩ := s b n; k ▸ D.isEdge e
  obtain ⟨x, y, z, e⟩ : ∃ x y z : ℝ, ∀ k : ℕ, F.rank L ψ (R.widen w k) = x + y * k + z * k ^ 2 := by
    let v b : ℝ := (2 * #{i | R.active i = b} : ℕ)
    refine ⟨F.lead L ψ * ((∑ b, w b) ^ 2 + ∑ b, a b * w b + c), F.lead L ψ * (2 * (∑ b, w b) * ∑ b, v b + ∑ b, a b * v b),
      F.lead L ψ * (∑ b, v b) ^ 2, fun k => ?_⟩
    rw [show R.widen w k = fun b => w b + v b * k from funext fun _ => congrArg _ (Nat.cast_mul ..), e _ fun b => lt_add_of_lt_of_nonneg (l b) (by positivity)]
    simp only [mul_add (a _), sum_add_distrib, ← mul_assoc (a _), ← sum_mul]; ring
  intro _ _ _
  refine R.hasDim_of_le h (𝔉 := E.image ({·})) (n := 2) (C := |x| + |y| + z)
    ((eventually_ge_atTop 1).mono fun k o => le_trans (sub_le_sub ?_ ?_) ((e k).trans_le ?_))
  · exact ENNReal.toReal_mono (L.dim_sections_ne_top _) (dim_mono (Finset.sup_le fun _ _ => inf_le_left))
  · refine ENNReal.toReal_mono (ne_top_of_le_ne_top (L.dim_sections_ne_top _) (dim_mono (Finset.sup_le fun _ _ => inf_le_left))) (dim_mono (iSup₂_le fun b m => ?_))
    obtain ⟨e, m, u⟩ := s b (F.mem_edges.1 m)
    exact le_sup_of_le (mem_image_of_mem _ m) (by simp [Rooted.ideal, D.T_mono_eq, u, L])
  · replace o : (1 : ℝ) ≤ k := mod_cast o
    have : (k : ℝ) ≤ k ^ 2 := by nlinarith
    nlinarith [le_abs_self x, le_abs_self y, abs_nonneg x, abs_nonneg y]

variable (D E) in
def shadow : Set (Tr I (I × Fin 2) × Pt I (I × Fin 2)) := (Map.pull R.active id).pt '' D.tube (I × Fin 2) E

variable {R h} {n : ℕ}

theorem top_eq_zero {Φ} (t : (R.tree E h).IsTop (n := n) Φ) (δ : (weights I).Vert) (o : 0 ≤ δ) (z : ∀ x ∈ R.shadow D E, δ.1 x.1 x.2 = 0) : Φ δ = 0 :=
  (R.misses h o fun p m => z _ ⟨p, m, rfl⟩).eq_zero o t

theorem isTopForm {Φ} (t : (R.tree E h).IsTop (n := n + 2) Φ) {ω : Fin n → _} (o : ∀ i, ω i ∈ (weights I).nef) :
    IsTopForm (polar I (I × Fin 2)) (R.shadow D E) ((power I).surfaceForm Φ ω) := Fibred.isTopForm t o (top_eq_zero t)

end SteinbergRankThree.Bundles.Twist.Stage.Row
