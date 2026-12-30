import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Multiaffine
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.TopIntersection.Main

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open Filter Topology NefGradedModule Function Isogeny.Leading fwdDiff

variable {M : Weights} {R N N' : Type} [Ring R] [Length R] [AddCommMonoid N] [AddCommMonoid N'] {T : NefGradedModule M R} {a b : M.nef} {δ : M.Vert} {n : ℕ}

theorem mixed_ofFn (μ : Fin n → N) (d : N → ℝ) : mixed (.ofFn μ) d = ∑ I : Finset (Fin n), (-1) ^ (n - I.card) * d (∑ i ∈ I, μ i) := by
  suffices ∀ l : List (Fin n), l.Nodup → mixed (l.map μ) d = ∑ I ∈ l.toFinset.powerset, (-1) ^ (l.length - I.card) * d (∑ i ∈ I, μ i) by
    simpa [List.ofFn_eq_map] using this _ (List.nodup_finRange n)
  intro l h
  induction l generalizing d with
  | nil => simp
  | cons x l i =>
    have o : x ∉ l.toFinset := by simpa using h.notMem
    rw [List.toFinset_cons, Finset.sum_powerset_insert o, ← Finset.sum_add_distrib]
    refine (i _ h.of_cons).trans (Finset.sum_congr rfl fun I m => ?_)
    rw [Finset.mem_powerset] at m
    simp [mt (@m x) o, fwdDiff, Nat.succ_sub ((Finset.card_le_card m).trans l.toFinset_card_le), add_comm (μ x), pow_succ]; ring

def slot {Λ : Type} [AddCommGroup Λ] (B : MultilinearMap ℤ (fun _ : Fin n => Λ) ℝ) (v : Λ → Fin n → Λ) (k : Fin n)
    (h : ∀ x i, update (v 0) k x i = v x i := by intro _ i; fin_cases i <;> rfl) : Λ →+ ℝ :=
  .mk' (B <| v ·) fun x y => by rw [← funext (h x), ← funext (h y), ← funext (h (x + y)), B.map_update_add]

theorem NefGradedModule.IsTop.product {B} (t : T.IsTop (n := 6) B) (p : 0 ≤ δ) (k : b - a = M.wt δ) {f : N' →+ M.nef} {e : N →+ M.nef} {l : N' → ℝ} {d : N → ℝ}
    (h : ∀ c ν, ((T.quot a b).length (f c + e ν)).toReal = l c * d ν) (u v w x y z) :
    B δ ![f u, f v, e w, e x, e y, e z] = mixed [u, v] l * mixed [w, x, y, z] d := by
  have t := (t.eq p k (f.coprod e ∘ ![(u, 0), (v, 0), (0, w), (0, x), (0, y), (0, z)])).trans (mixed_ofFn _ fun c => ((T.quot a b).length c).toReal).symm
  rw [← List.map_ofFn, mixed_map] at t
  refine (congrArg (B _) (funext fun i => by fin_cases i <;> simp)).trans (t.trans ?_)
  simp only [AddMonoidHom.coprod_apply, h]
  simp [fwdDiff]; ring

end SteinbergRankThree.Bundles.Curves
