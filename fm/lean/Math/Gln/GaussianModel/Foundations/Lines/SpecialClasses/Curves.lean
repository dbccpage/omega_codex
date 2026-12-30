import Gln.GaussianModel.Foundations.Lines.Points.Main
import Gln.GaussianModel.Foundations.Lines.SpecialClasses.Layers

namespace GaussianFoundations.Lines.Special
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r : N} {A : Line L r} {k l : Fin 8} {φ : A.Point → A.Point}
  {u : ℝ → L} {Y V : L} {s : ℝ}

variable (A k l) in
abbrev below (t : ℝ) : L := total (A.tripod k).deg (A.tripod l).deg t

variable (k l φ u) in
structure IsCurve : Prop where
  ne : (r, k) ≠ (r, l)
  flag : IsFlag u
  lies (c) : Lies {(r, k), (r, l)} (u c)
  isCompl (c) : IsCompl ((A.tripod k).deg c) (u c)
  box (z) : Box u ((φ z).step k) (z.step l)
  hom (z c) : ((φ z).graded k).Hom (z.graded l) (u c)

theorem isCurve_const (h : k ≠ l) (β : A.Point) : IsCurve k l (fun _ => β) (β.step k) := by
  have n : (r, k) ≠ (r, l) := by simpa
  refine ⟨n, β.flag k, by legs, (β.graded k).isCompl, fun z s t => ?_, fun z c => ?_⟩
  · simpa using le_weighted.1 (step_le_weighted (c := s + t) (β.flag k) (z.flag l) one_pos) t
  · have := (β.graded k).hom_plane (z.graded l) n {p | c ≤ p.1}
    rwa [Graded.plane_x] at this

theorem exists_isCurve [Infinite A.Point] (h : k ≠ l) (α β : A.Point) : ∃ u, IsCurve k l (α * · + β) u := by
  obtain rfl | n := eq_or_ne α 0
  · exact ⟨_, by simpa using isCurve_const h β⟩
  obtain ⟨D, box, g⟩ := Line.exists_affine n β h
  have g z := @g (α * z + β) (α * (z + 1) + β) z (z + 1) (by simpa) (by simp) rfl rfl
  exact ⟨D, (g 0).ne, (g 0).flag, (g 0).lies, (g 0).isCompl, box, fun z => (g z).hom⟩

theorem below_le_sup (n : (r, k) ≠ (r, l)) (d s) : below A k l d ≤ (A.tripod k).deg s ⊔ (A.tripod l).deg (d - s) :=
  ((A.tripod k).total_deg_eq_iInf _ n d).trans_le (iInf_le _ s)

namespace IsCurve
variable (h : IsCurve k l φ u)
include h

theorem isCompl_coeff (s) : IsCompl ((A.tripod k).deg (s + 1) ⊓ (A.tripod k).x s) ((A.tripod k).deg s ⊔ u (s + 1)) := by
  refine Disjoint.isCompl_sup_right_of_isCompl_sup_left (((A.tripod k).isCompl s).symm.disjoint.inf_left' _) ?_
  rw [sup_comm, Graded.deg_sup_piece _ (by simp)]
  exact h.isCompl _

omit h in
theorem coeff_le (m : proj ((A.tripod k).deg (s + 1)) (u (s + 1)) Y ≤ V ⊔ (A.tripod k).deg s) (hV : Lies {(r, k)}ᶜ V) :
    proj ((A.tripod k).deg (s + 1) ⊓ (A.tripod k).x s) ((A.tripod k).deg s ⊔ u (s + 1)) Y ≤ V := by
  refine le_trans ?_ (Exact.proj_le {(r, k)} ((A.tripod k).isCompl s).symm.disjoint (le_refl V))
  rw [proj, ← inf_assoc, sup_left_comm, sup_inf_assoc_of_le _ ((A.tripod k).mono (by simp))]
  exact inf_le_inf_right _ (sup_le le_sup_right m)

theorem coeff_below (s d) :
    proj ((A.tripod k).deg (s + 1) ⊓ (A.tripod k).x s) ((A.tripod k).deg s ⊔ u (s + 1)) (below A k l d) ≤ (A.tripod l).deg (d - s) := by
  have n := h.ne
  have g := ((φ 0).graded k).hom_plane ((0 : A.Point).graded l) n {p | p.1 < s + 1}
  rw [Graded.plane_deg] at g
  refine coeff_le (le_trans ?_ ((below_le_sup n d s).trans_eq (sup_comm ..))) (by legs)
  exact proj_le_summand (((φ 0).graded k).isCompl_total ((0 : A.Point).graded l) n d) (h.isCompl _).disjoint (g d) (h.hom 0 _ d)

theorem coeff_total (s t z) : proj ((A.tripod k).deg (s + 1) ⊓ (A.tripod k).x s) ((A.tripod k).deg s ⊔ u (s + 1))
    (total ((φ z).step k) (z.step l) t) ≤ z.step l (t - (s + 1)) := by
  have n := h.ne
  have g := ((φ z).graded k).hom_plane (z.graded l) n {p | p.1 < s + 1}
  rw [Graded.plane_deg] at g
  have m := proj_le_summand (((φ z).graded k).isCompl_total (z.graded l) n t).symm (h.isCompl (s + 1)).disjoint
    ((g t).trans_eq (sup_comm ..)) ((h.hom z _ t).trans_eq (sup_comm ..))
  refine coeff_le (le_sup_of_le_left ?_) (by legs)
  refine le_trans ?_ (Exact.proj_le {(r, k)} (((φ z).graded k).isCompl (s + 1)).disjoint le_rfl)
  exact le_inf (m.trans ((total_le_sup ((φ z).flag k).anti (z.flag l).anti (add_sub_cancel (s + 1) t).le).trans_eq (sup_comm ..))) proj_le

end IsCurve
end GaussianFoundations.Lines.Special
