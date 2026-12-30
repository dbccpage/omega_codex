import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.Defs
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.ThinKernels
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.HeightsAgree

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Slopes Filter Topology

variable {L : Lin} [World L] {Z : Flow} {x η Λ : ℝ} {X Y : L.Sub Unit}

theorem cost_functional_le_add_dist (P : Pad L) (k) (i : Indep X P.A) (j : Indep Y P.A) (l : 0 ≤ Λ) : P.cost k Λ X ≤ P.cost k Λ Y + Λ * dist Y X := by
  have κ := P.κ_pos; have r := P.r_pos
  grw [Pad.cost, Pad.cost, unnormalisedHull_le_add_kernel (by positivity) ⊤ (X ⊔ _) (Y ⊔ P.A.pow _), excess_sup_pow₂ j i, ← Pad.r, excess_le_dist₂]
  exact le_of_eq (by field_simp)

theorem pads_even (C : Rules.Square L Z) [C.Wide] (x0 : 0 < x) (e : 0 < η) : ∀ᶠ P in pads C x, IsEven ⊤ P.A x η η := by
  obtain ⟨ε, p, a, b, c⟩ := exists_small <| (small (ε := η / 2) id).and <| (small (ε := η * η / 2) id).and (small (ε := η) (· * (7 + 4 * x / η)))
  exact (pads_steady C x0 p).mono fun _ s => s.isEven x0 e a b c

theorem flat_of_steady {k : SubField L} {V P : Pad L} {D : ℝ} (n : ∀ S : L.Sub Unit, k S → Neutral S) (x0 : 0 < x) (D0 : 0 < D) (b : Bdl X) (l : rk Y < 1)
    (near : dist Y X ≤ η * (1 - rk Y) / 6) (big : ht X + 2 * x + 3 ≤ D * (η * (1 - rk Y) / 2)) (s : Steady D x V) (i : Indep X V.A) (j : Indep Y V.A)
    (t : Steady x V.r P) (i' : Indep (X ⊔ V.A) P.A) (j' : Indep (Y ⊔ V.A) P.A) (up : P.cost k (2 * D) (X ⊔ V.A) ≤ x - h0 ⊥ (X ⊔ V.A) x + V.r) :
    Flat k (sys ⊤ Y * sys ⊤ P.A * sys ⊤ V.A) (P.κ * D) η := by
  have ρ := sub_pos.2 l
  have r := V.r_pos
  have tail : h0 (X ⊔ V.A) ⊤ (x - D) ≤ V.r * (ht X + 2 * x) := by
    have z := (h1_sup_le s.subquotient_top b (x - D)).trans_eq (s.ge.h1_eq s.subquotient_top (by simp))
    have f := h0_sub_h1 (X ⊔ V.A) ⊤ (x - D)
    rw [top_sup_eq, sup_comm] at z
    simp only [i.ht_sup b s.bdl, i.rk_sup, Degrees.ht_top, rk_top, Nat.card_unique, Nat.cast_one] at f
    rw [← Pad.r] at f
    have := sub_nonneg.2 (rk_le_one X)
    linear_combination z + f + (1 - rk X) * s.ht_le + 2 * x * V.r * rk_nonneg X
  have d : dist (Y ⊔ V.A) (X ⊔ V.A) = dist Y X * V.r := by simpa [Pad.r] using dist_sup_pow j i
  have lo := t.sub_h0_le_auxTerm_for_cost n (Bdl.sup b s.bdl) i' D0.le
  have main : P.cost k (2 * D) (Y ⊔ V.A) ≤ P.cost k D (Y ⊔ V.A) + (1 - rk Y) * V.r * (η * D) := by
    linear_combination cost_functional_le_add_dist P k j' i' (mul_pos two_pos D0).le + cost_functional_le_add_dist P k i' j' D0.le + up + lo + tail + V.r * big +
      3 * D * (d + V.r * near) + 2 * D * dist_comm (X ⊔ V.A) (Y ⊔ V.A)
  have κ := P.κ_pos
  rw [P.cost_auxiliarySystem_value_eq_corank_mul_hull j' (by positivity), P.cost_auxiliarySystem_value_eq_corank_mul_hull j' D0.le, j.rk_sup, sub_sub_cancel, ← Pad.r, ← mul_add, mul_le_mul_iff_right₀ (by positivity),
    div_add' _ _ _ κ.ne', div_le_div_iff_of_pos_right κ] at main
  obtain ⟨R, o, o'⟩ := j
  rwa [Flat, mul_right_comm, sys_mul (Class.top _) o (Class.top _) o', inf_idem, mul_comm P.κ, ← mul_assoc, ← mul_assoc]

variable [Sheaves L] [Places L] (c : GaussianFoundations.Curve L Z)

theorem pads_flat (x0 : 0 < x) (e : 0 < η) (a : c.Alg Y) (l : rk Y < 1) : ∃ (V : Pad L) (D : ℝ), c.Alg V.A ∧ 0 < D ∧ IsEven ⊤ V.A D η η ∧
    ∀ᶠ P in pads c.square x, Flat (constOf c) (sys ⊤ Y * sys ⊤ P.A * sys ⊤ V.A) (P.κ * D) η := by
  have ρ := sub_pos.2 l
  obtain ⟨X, expr, near⟩ := Metric.mem_closure_iff.1 a (η * (1 - rk Y) / 6) (by positivity)
  obtain ⟨D, D0, big⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_id.atTop_mul_const (half_pos (mul_pos e ρ))).eventually_ge_atTop (ht X + 2 * x + 3))).exists
  have := pads_neBot c.square D0
  obtain ⟨V, v, even, s, i, j⟩ := ((pads_alg _ D).and <| (pads_even _ D0 e).and <| (pads_steady c.square D0 x0).and <|
    (pads_indep _ D X).and (pads_indep _ D Y)).exists
  refine ⟨V, D, v, D0, even, ?_⟩
  filter_upwards [pads_steady _ x0 V.r_pos, pads_indep _ x (X ⊔ V.A), pads_indep _ x (Y ⊔ V.A),
    cost_eventually_penalisedCorank_le_sub_h0 c.square (k := constOf c) le_rfl x0 (Class.sup c.Alg (c.alg_of_expr expr) v) (mul_pos two_pos D0) V.r_pos] with P
    using flat_of_steady (fun _ => c.C.neutral) x0 D0 (c.isBundle_of_expr expr) l near.le big s i j

noncomputable def padded (s : (constOf c).Swaps (algOf c)) : Padded L :=
  have le : constOf c ≤ algOf c := fun _ _ _ => c.alg_of_const
  have rich : (constOf c).Rich := ⟨c.C.ample.packing, s.mono le_rfl le⟩
  let h : Height (constOf c) (algOf c) := ⟨L, .refl _, le, c.C.neutral⟩
  ⟨_, _, le, rich, s, h, fun {x} x0 => frequently_true_iff_neBot _ |>.1 fun e => by
    obtain ⟨t, R, η, count, e, fine⟩ := exists_fine rich e
    have := pads_neBot c.square x0
    refine eventually_const (f := pads c.square x) |>.1 ?_
    have flat Y : ∀ᶠ P in pads c.square x, c.Alg Y → rk Y < 1 →
        ∃ V D, V.Over (constOf c) (algOf c) ∧ 0 < D ∧ h.Even V D η η ∧ Flat (constOf c) (sys ⊤ Y * sys ⊤ P.A * V) (P.κ * D) η := by
      simp only [eventually_imp_distrib_left]
      intro a l
      obtain ⟨V, D, v, D0, even, flat⟩ := pads_flat c x0 e a l
      exact flat.mono fun _ f => ⟨_, D, by simp [v, V.rk_lt], D0, (even_top h v).2 even, f⟩
    filter_upwards [pads_alg _ x, pads_off _ x count, pads_even _ x0 e, pads_steady _ x0 (half_pos e), pads_indep _ x ⊥,
      t.eventually_all.2 fun Y _ => flat Y] with P a o even s i flat
    refine fine P ⟨a, o, even, le_trans ?_ (s.sub_h0_le_auxTerm_for_cost (fun _ => c.C.neutral) (Class.bot _) i x0.le), flat⟩ trivial
    simp; linarith⟩

end SteinbergRankThree.Constants
