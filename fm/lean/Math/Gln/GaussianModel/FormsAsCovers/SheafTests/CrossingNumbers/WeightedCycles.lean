import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SignedRestrictions
import Gln.GaussianModel.FormsAsCovers.SheafTests.Main

noncomputable section
namespace FormsAsCovers.Tests.Patch
open Filter Space Sheaves
open MvPolynomial (X)
variable {P Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} (π : Patch Y k Λ) {w : Weight Λ} {B Z u : P → ℝ} {c : ℝ}
  {G : Fin k × Fin k → P → ℝ}

structure IsSplit (u : P → ℝ) (G : Fin k × Fin k → P → ℝ) : Prop where
  div (x) : G x ∈ Y.Div
  nonneg (x) : 0 ≤ G x
  below (x) : Below (G x) (π.piece x.1 x.2)
  sum : ∑ x, G x = u

theorem exists_split (d : u ∈ Y.Div) (n : 0 ≤ u) (b : Below u π.e) : ∃ G, π.IsSplit u G := by
  obtain ⟨c, hc, l⟩ := b
  have q (x : Fin k × Fin k) := smul_nonneg hc (π.piece_nonneg x.1 x.2)
  obtain ⟨G, g, s⟩ := exists_parts .univ (fun x => Y.Div.smul_mem c (π.piece_div _ _)) q d n fun p => by
    obtain ⟨i, j, e⟩ := π.exists_piece p
    exact le_trans (by simpa [e] using le_of_abs_le (l p)) (Finset.single_le_sum (fun x _ => q x) (Finset.mem_univ (i, j)) p)
  exact ⟨G, fun x => (g x).1, fun x => (g x).2.1, fun x => ⟨c, hc, fun p => (abs_of_nonneg ((g x).2.1 p)).trans_le (((g x).2.2 p).trans inf_le_right)⟩, s⟩

def cycle (w : Weight Λ) (G : Fin k × Fin k → P → ℝ) : Poly P := ∑ x, X (G x) * π.form w x.1 x.2

structure IsPart (w : Weight Λ) (B u : P → ℝ) : Prop where
  div : B ∈ Y.Div
  le : u ≤ B
  main : ∃ c, 0 ≤ c ∧ ∀ p, 0 < π.e p → w (π.label p) ≠ 0 → B p - u p ≤ c * π.main p

namespace IsSplit
variable {π} (g : π.IsSplit u G) (h : π.IsPart w B u)
include g h

theorem res_far (dZ : Z ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ a χ t, T.IsTest (T.LiesOn (Z ⊓ π.e)) a χ → π.IsFar T w Z χ t →
    ∀ F : T.Formal B, F.In (T.LiesOn Z) → F.res B t = ∑ x, F.res (G x) (T.op (π.form w x.1 x.2) χ) := by
  obtain ⟨c, hc, l⟩ := h.main
  have d : B - u ∈ Y.Div := sub_mem h.div (g.sum ▸ sum_mem fun x _ => g.div x)
  have b (x) : Below (G x) B := .of_le (g.nonneg x) ((Finset.single_le_sum (fun x _ => g.nonneg x) (Finset.mem_univ x)).trans (g.sum ▸ h.le))
  have b' : Below (B - u) B := .of_le (sub_nonneg.2 h.le) (sub_le_self _ (g.sum ▸ Finset.sum_nonneg fun x _ => g.nonneg x))
  filter_upwards [π.vanishes dZ d hc fun p _ => l p, eventually_div d, eventually_all.2 fun x => eventually_div (g.div x)] with T v d e a χ t m far F f
  have := f.res_sum (thick_liesOn Z) far.additive (G := fun x => Option.elim x (B - u) G)
    (Option.forall.2 ⟨⟨⟨d, sub_nonneg.2 h.le⟩, b'⟩, fun x => ⟨⟨e x, g.nonneg x⟩, b x⟩⟩) .univ
  simp only [Fintype.sum_option, Option.elim, g.sum, sub_add_cancel] at this
  rw [this, f.res_congr (s := 0) (thick_liesOn Z) ⟨d, sub_nonneg.2 h.le⟩ b' (v a χ t m far), map_zero, zero_add]
  refine Finset.sum_congr rfl fun x _ => f.res_congr (thick_liesOn Z) ⟨e x, g.nonneg x⟩ (b x) fun N z n => far.cycle z ?_
  obtain ⟨c, hc, l⟩ := g.below x
  exact n.of_le c (fun p _ => le_of_abs_le (l p)) hc

theorem res_eq_cycle (dZ : Z ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ Q a χ t, T.IsThick Q → (∀ M, Q M → T.LiesOn B M → T.LiesOn Z M) → T.Additive Q χ →
    T.IsTest (T.LiesOn (Z ⊓ π.e)) a χ → π.IsFar T w Z χ t → ∀ M, Q M → T.res B t M = T.op (π.cycle w G) χ M := by
  filter_upwards [g.res_far h dZ, eventually_all.2 fun x => eventually_div (g.div x)] with T r e Q a χ t q l add test far M m
  refine (r a χ t test far (T.formal B M) fun D e b => l _ (q.cone e m) ((T.formal B M).in_self e b)).trans ?_
  simp only [cycle, map_sum, LinearMap.sum_apply, Finset.sum_apply, op_mul]
  exact Finset.sum_congr rfl fun x _ => q.res_eq_op ⟨e x, g.nonneg x⟩ (q.additive_op add _) m

theorem cycle_null (flat : X B ∈ Y.null B) : π.cycle w G ∈ Y.null B := by
  obtain ⟨c, hc, l⟩ := h.main
  have du : u ∈ Y.Div := g.sum ▸ sum_mem fun x _ => g.div x
  have d := sub_mem h.div du
  have z (i j) := π.form_null (i := i) (j := j) (D := B - u) hc fun p _ => l p
  have mul {D ζ} (x) (n : ζ ∈ Y.null (π.piece x.1 x.2 ⊓ D)) : X (G x) * ζ ∈ Y.null D := by
    obtain ⟨c, hc, l⟩ := g.below x
    refine X_mul_mem (null_of_le n (c + 1) fun p s => ?_) (g.div x)
    simp only [Pi.inf_apply, Pi.abs_apply, lt_min_iff] at s ⊢
    rw [mul_min_of_nonneg _ _ (by positivity), min_comm]
    exact min_le_min (by linarith [l p, show 0 ≤ π.piece x.1 x.2 p from π.piece_nonneg x.1 x.2 p]) (by nlinarith)
  refine null_two u (B - u) (by simp) ?_ (null_mono (D := B - u) (sum_mem fun x _ => mul x (z _ _)) fun _ _ => inf_le_right) du d
  obtain ⟨c, hc, b⟩ : Below u π.e := g.sum ▸ Finset.sum_induction _ (Below · π.e) (fun _ _ => .add) .zero fun x _ =>
    (g.below x).trans (.of_le (π.piece_nonneg _ _) (π.piece_le _ _))
  refine null_cover (fun y : Fin k × Fin k => π.piece y.1 y.2) (fun _ => π.piece_div _ _) c
    (fun p _ => let ⟨i, j, e⟩ := π.exists_piece p; ⟨(i, j), inf_le_right.trans (le_of_abs_le (e ▸ b p))⟩) (fun y => ?_) hc
  refine null_mono (D := π.piece y.1 y.2 ⊓ B) ?_ fun p _ => by simp
  have e₁ := mem_null.1 (null_inf (F := B) (sum_mem (t := .univ) fun x _ => mul x (π.form_congr (w := w) (i' := y.1) (j' := y.2))))
  have e₂ := mem_null.1 (null_inf (F := B) (X_mul_mem ((abs_of_nonneg (sub_nonneg.2 h.le)).symm ▸ z y.1 y.2) d))
  have e₃ (s : Finset _) (D) : Y.cls D (∑ x ∈ s, G x) = ∑ x ∈ s, Y.cls D (G x) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s _ ih => rw [Finset.sum_cons, Finset.sum_cons, cls_add (g.div x) (sum_mem fun x _ => g.div x), ih]
  have e₄ : Y.cls (π.piece y.1 y.2 ⊓ B) B = 0 := cls_eq_zero.2 (null_mono flat fun _ _ => inf_le_right)
  simp only [mem_null, cycle, map_sum, map_mul, map_sub, mk_X, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← e₃, g.sum, cls_sub h.div du, e₄] at e₁ e₂ ⊢
  linear_combination e₁ - e₂

end IsSplit
end FormsAsCovers.Tests.Patch
