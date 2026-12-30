import Gln.GaussianModel.Foundations.Zeros.Crossings.TriangleRule
import Gln.GaussianModel.Foundations.CurveSquare.Main

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Filter Topology Rules Square GaussianFoundations.Cross
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G H : Rules.Factor C} {X Y : L.Sub Unit} {φ φ' ψ : Z → ℝ} {v w v' w' : ℝ}

theorem continuous_K (F : Rules.Factor C) (p : IsProfile φ) (q : IsProfile ψ) : Continuous fun ξ => F.K (φ + Z.shift ξ ψ) :=
  continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun ξ => (le_div_iff₀' F.width_pos).2 (F.dist_K_le (p.add (q.shift ξ)) (p.add (q.shift z))))
    (by simpa [Flow.dist₁] using (Convex.tendsto_shift q z).div_const F.width)

theorem h1_inf_le (i : Indep X Y) (x : Bdl X) (y : Bdl Y) (w) : h1 ⊥ (X ⊓ Y) w ≤ rk Y * h1 ⊥ X (w / 2) + rk X * h1 ⊥ Y (w / 2) := by
  have := (adds_sub_sub x y i).h0_le_add (-(w / 2)) w
  rw [neg_neg, show -(w / 2) + w = w / 2 by ring, Cross.h0_eq, Cross.h0_eq, Cross.h0_eq, i.rk_inf, i.ht_inf x y, rk_bot] at this
  linarith

variable [C.Wide]

theorem rk_two (d : Disjoint F.sites G.sites) (f : C.Fin ψ) (p : IsProfile φ) (q : IsProfile φ') :
    F.width * G.width * rk (G.Γ (F.K ψ) ⊓ F.K φ ⊓ G.K φ') = C.V ψ (F.width - mass φ) (G.width - mass φ') := by
  have := rk_inf_K {0, 1} ![F, G] (by simp [Pairwise, Fin.forall_fin_two, d, d.symm]) (φ := ![φ, φ']) (w := ![F.width, G.width])
    (by simp [Fin.forall_fin_two, p, q]) (by simp [Fin.forall_fin_two]) (G.const_Γ (F.K ψ))
    (Fin.forall_fin_two.2 ⟨fun _ => ⟨_, show F.Off _ by member, (Factor.symm d f.1).symm⟩, fun _ => ⟨F.K ψ, show G.Off _ by member, rfl⟩⟩)
  rw [← F.rk_D d f.1 (sub_le_self _ (mass_nonneg p)) (sub_le_self _ (mass_nonneg q))]
  congr 1; simpa [F.T_width, G.T_width, inf_assoc] using this

theorem tendsto_gap₂ (f : C.Fin ψ) {I : Type} {l : Filter I} {v w : I → ℝ} (s : Tendsto v l atTop) (t : Tendsto w l atTop) (a b : ℝ) :
    Tendsto (fun n => gap C ψ (v n - a) (w n - b)) l (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ ((tendsto_gap f (lt_add_one _)).comp (tendsto_atTop_add_const_right _ (-b) t)) <;>
    filter_upwards [s.eventually_ge_atTop (a + mass ψ + 1), t.eventually_ge_atTop (b + comass ψ)] with n p q
  · have := f.defect_le (a := v n - a - mass ψ) (a' := w n - b - comass ψ) (by linarith) (by linarith)
    simp only [defect, gap, add_sub_cancel] at *; linarith
  · have := C.defect_mono f.1 (b := v n - a - mass ψ) (a' := w n - b - comass ψ) zero_le_one (by linarith) (by linarith) le_rfl
    simp only [defect, gap, add_sub_cancel, Function.comp, ← sub_eq_add_neg] at *; linarith

theorem turn (d₁ : Disjoint F.sites G.sites) (d₂ : Disjoint H.sites G.sites) (d₃ : Disjoint H.sites F.sites)
    {A B P P' : Z → ℝ} (a : C.Fin A) (b : C.Fin B) (p : C.Fin P) (p' : C.Fin P') (fits : Fits C.box P P' (Z.adj B))
    (n : mass P' < v) (k : v ≤ H.width) (m : mass (Z.adj (A + B)) < w) (l : w ≤ G.width) :
    H.width * F.width * G.width * exc (G.Γ (H.K P) ⊓ G.Γ (F.K A) ⊓ H.T v ⊓ G.T w) (F.Γ (H.K P') ⊔ G.Γ (F.K (A + B))) ≤
      (w - mass (Z.adj (A + B))) * gap C P' v (F.width / 2) + (v - mass P') * gap C (Z.adj (A + B)) w (F.width / 2) := by
  have := F.width_pos; have := G.width_pos; have := H.width_pos
  have a' := (fin_add a b).adj
  have t := Factor.triangle d₂ p.1 p'.profile b.profile.adj fits .zero a.adj.profile
  rw [H.K_zero, inf_top_eq, zero_add, ← adj_add] at t
  have i := G.indep' (A := H.K P' ⊓ H.T v) (B := G.K (Z.adj (A + B)) ⊓ G.T w)
  have x := (H.bundle_kernel_inf_truncation p' k).1; have y := (G.bundle_kernel_inf_truncation a' l).1
  rw [← h1_K_T H p' n k, ← h1_K_T G a' m l, ← max_eq_left (sub_pos.2 m).le, ← max_eq_left (sub_pos.2 n).le, ← G.rk_K_T a'.profile l, ← H.rk_K_T p'.profile k]
  suffices e : exc (G.Γ (H.K P) ⊓ G.Γ (F.K A) ⊓ H.T v ⊓ G.T w) (F.Γ (H.K P') ⊔ G.Γ (F.K (A + B))) ≤
      exc (F.Γ (H.K P' ⊓ H.T v ⊔ G.K (Z.adj (A + B)) ⊓ G.T w)) (F.Γ (H.K P' ⊓ H.T v) ⊔ F.Γ (G.K (Z.adj (A + B)) ⊓ G.T w)) by
    linear_combination H.width * G.width * (F.width * e + excess_sections_sup F i x y + h1_inf_le i x y F.width)
  rw [Factor.symm d₁ a.1, Factor.symm d₁ (fin_add a b).1]
  refine excess_mono₃ ?_ (sup_le_sup (F.Γ_mono inf_le_left) (F.Γ_mono inf_le_left))
  conv_lhs => rw [← F.Γ_eq (G.Γ (H.K P)), ← F.Γ_eq (G.T w), ← F.Γ_eq (H.T v), ← F.Γ_inf, ← F.Γ_inf, ← F.Γ_inf]
  apply F.Γ_mono
  rw [inf_sup_indep G.indep' G.indep', sup_comm (H.K P'), sup_comm (H.T v), inf_sup_indep G.indep G.indep, inf_sup_indep G.indep G.indep]
  order

end GaussianFoundations.Moduli.Germ
