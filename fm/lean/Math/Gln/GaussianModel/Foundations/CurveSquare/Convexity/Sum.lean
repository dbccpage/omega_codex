import Gln.GaussianModel.Foundations.CurveSquare.Convexity.Staircase
import Gln.GaussianModel.Foundations.CurveSquare.Regular

namespace GaussianFoundations.Rules
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G H : Factor C} {B D : L.Sub Unit} {φ ψ : Z → ℝ} {a c c' h w w' η : ℝ}

structure Square.Below (C : Square L Z) (ψ : Z → ℝ) (a c : ℝ) : Prop where
  isOpen : IsOpenProfile ψ
  le : ∀ a' ≥ 0, C.defect ψ a a' ≤ c

namespace Convex

theorem count_le {M : ℕ} (H : Factor C) (p : 0 ≤ h) (e : M * h = H.width) (b : Bdl B) (o : H.Off B) (c : C.Const D) (o' : On H.sitesᶜ D) :
    h * count M (steps h B) D B ≤ H.width * exc (H.Γ B) D := by
  rw [count, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i m => ?_).trans ((Finset.sum_range_sub (fun i : ℕ => H.width * exc (H.Γ B ⊓ H.T (i * h)) D) M).trans_le ?_)
  · have s := isSubbundlePair_bot b
    have l : i * h ≤ (i + 1 : ℕ) * h := by gcongr; simp
    have k := H.lead (C.reg_step (Class.bot _) o.1 s (-(i * h))) (bundle_step s _) (on_step s (by simp) o.2 _) c o' (by positivity) l
      (by rw [← e]; gcongr; simpa using m)
    rw [(slopesGe_step s _).h1_eq (subquotient_left_step s _) (by simp)] at k
    have t := H.T_mono l; have g := H.Γ_mono (step_le s (-(i * h)))
    rw [steps, inf_eq_right.2 (step_le s _), exc_eq_exc_inf_add_exc (Q := H.Γ B ⊓ H.T ((i + 1 : ℕ) * h)) (X := D ⊔ H.T (i * h)) (by order), le_sub_iff_add_le', mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (excess_mono₃ (by order) le_rfl) H.width_pos.le) (le_trans (le_of_eq (by push_cast; ring))
      (k.trans (mul_le_mul_of_nonneg_left (excess_mono₃ (by order) le_rfl) H.width_pos.le)))
  · simp [e, H.width_pos]

variable [C.Wide]

theorem products (d : Disjoint F.sites G.sites) (d₁ : Disjoint F.sites H.sites) (d₂ : Disjoint G.sites H.sites) (o : IsOpenProfile φ) (o' : IsOpenProfile ψ)
    (l : w ≤ F.width) (p : 0 < w') (l' : w' ≤ G.width) (hη : 0 < η) : ∀ᶠ α in C.thin,
      F.width * G.width * (H.width * exc (H.Γ (F.K φ ⊓ F.T w ⊓ (G.K ψ ⊓ G.T w'))) (G.Γ (F.K α))) ≤ mass α * (C.V (φ + ψ) (w + w') H.width + η) := by
  have g := G.width_pos; have h := H.width_pos
  obtain ⟨δ, q, usc⟩ := C.exists_V_le (o.add o') (w + w') H.width (half_pos hη)
  obtain ⟨χ, i, m, -⟩ := o'.exists_within q
  have s := o.add i.isOpen
  replace usc := usc _ (w + w') H.width s (by
    rw [sup_eq_right.2 (add_le_add le_rfl (i.le o')), mass_add o.profile o'.profile, mass_add o.profile i.1]; linarith) (by linarith) (by linarith)
  rw [← C.V_adj s, ← H.h0_K s.adj] at usc
  obtain ⟨δ, q, lead⟩ := Factor.leading C i o'
  filter_upwards [C.eventually_diagonal q, G.jets p l' (div_pos (half_pos hη) h)] with α t ⟨mw, _, jets⟩
  replace lead := lead d₂ t.thin .zero o.adj.profile
  rw [G.K_zero, inf_top_eq, zero_add, shift_one, ← adj_add] at lead
  obtain ⟨A, e⟩ : ∃ A, A = H.K (Z.adj φ) ⊓ H.Γ (G.K ψ) ⊓ G.T w' := ⟨_, rfl⟩
  have off : F.Off A := by rw [e]; member
  have swap : H.Γ (F.K φ ⊓ F.T w ⊓ (G.K ψ ⊓ G.T w')) = F.Γ A ⊓ F.T w := by
    simp only [e, Factor.Γ_inf, Factor.symm d₁ o, H.Γ_eq (F.T w), H.Γ_eq (G.T w'), F.Γ_eq (G.T w'), F.Γ_eq (H.Γ (G.K ψ))]; ac_rfl
  have j := G.subq_K_inf_T (G.bundle_kernel_of_finite t.fin) w'
  have k := SmoothingHypothesisPrice.h0_le (A := H.K (Z.adj (φ + χ))) (X := A ⊔ G.K α ⊓ G.T w') C.prices j G.indep G.indep le_sup_right (by order)
    (sup_le (by rw [inf_sup_indep G.indep G.indep]; order) le_sup_left) (-w') (w + w')
  rw [neg_add_cancel_comm_assoc, G.rk_jets t.thin.1 mw l'] at k
  have r : F.width * exc (F.Γ A ⊓ F.T w) (F.Γ (G.K α)) ≤ h0 (G.K α ⊓ G.T w') (A ⊔ G.K α ⊓ G.T w') w := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, ← F.Γ_inf, mul_sub, F.rk_Γ_T A l, F.rk_Γ_T (A ⊓ G.K α) l]
    linarith [h0_subadd' (A := A) (isSubbundlePair_bot j.1) bot_le w, h0_bot_mono (inf_le_inf_left A (inf_le_left : G.K α ⊓ G.T w' ≤ _)) (le_refl w)]
  rw [swap, Factor.symm d t.fin.1, t.adj]
  grw [k, jets] at r
  generalize h0 ⊥ (H.K _) _ = v at *
  field_simp at r
  linarith [mul_le_mul_of_nonneg_left usc t.mass_pos.le]

end Convex

open GaussianFoundations.Rules.Convex in
theorem Square.Below.add [C.Wide] (h : C.Below φ a c) (h' : C.Below ψ a c') (p : 0 < a) : C.Below (φ + ψ) (2 * a) (2 * c + 2 * c') := by
  have o := h.1.add h'.1; have q := h.1.profile; have q' := h'.1.profile
  refine ⟨o, fun a' p' => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨F, l⟩ := C.exists_wide (mass φ + a)
  obtain ⟨G, l', d⟩ := C.exists_factor F.countable (mass ψ + a)
  obtain ⟨H, wide, d₁⟩ := C.exists_factor (F.countable.union G.countable) (comass (φ + ψ) + a')
  obtain ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 d₁
  have f := F.width_pos; have g := G.width_pos; have w := H.width_pos
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (1 + 2 * F.width + 2 * G.width + 3 * H.width)
  obtain ⟨M, mesh, hM⟩ := (((tendsto_const_div_atTop_nhds_zero_nat H.width).eventually_le_const hη).and (eventually_gt_atTop 0)).exists
  obtain ⟨t, pt, mesh, total⟩ : ∃ t, 0 ≤ t ∧ t ≤ η ∧ M * t = H.width := ⟨_, by positivity, mesh, by field_simp⟩
  obtain ⟨α, ⟨n, e⟩, diag, m, upper⟩ := ((C.frequently_thin p).and_eventually ((C.eventually_diagonal one_pos).and ((C.eventually_mass_le hη).and
    (products d d₁ d₂ h.1 h'.1 l (by linarith [mass_nonneg q']) l' hη)))).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by rintro rfl; simp [← e] at p)
  obtain ⟨δ, hδ, near⟩ := exists_pos_mul_lt hη (2 * n)
  obtain ⟨χ, i, mχ, -⟩ := diag.fin.1.exists_within hδ
  have pα := diag.mass_pos
  rw [Nat.cast_succ] at e
  replace mχ : 2 * a - 3 * η ≤ 2 * n * mass χ := by linarith [mul_le_mul_of_nonneg_left mχ.le n.cast_nonneg]
  obtain ⟨b, hb⟩ := F.subbundle_of_defect_le h.1 p.le l h.2
  obtain ⟨b', hb'⟩ := G.subbundle_of_defect_le h'.1 p.le l' h'.2
  have x : Room F (F.K φ ⊓ F.T (mass φ + a)) a := ⟨0, φ, _, q, l, by simp, by simp⟩
  have y : Room G (G.K ψ ⊓ G.T (mass ψ + a)) a := ⟨0, ψ, _, q', l', by simp, by simp⟩
  generalize F.K φ ⊓ F.T _ = X at *
  generalize G.K ψ ⊓ G.T _ = Y at *
  have k {F : Factor C} {X} (x : Room F X a) (b : Bdl X) i : C.Alg (steps t X i) ∧ On F.sites (steps t X i) :=
    ⟨reg_alg (C.reg_step (Class.bot _) (C.alg_reg x.alg) (isSubbundlePair_bot b) _), on_step (isSubbundlePair_bot b) (by simp) x.on _⟩
  obtain ⟨z, lower⟩ := (stairs M (2 * n) ⟨d, k x b, k y b', steps_inf b b' (On.indep x.on y.on d)⟩ diag.fin.1 diag.adj i
    (x.mono (by push_cast; linarith)) (y.mono (by push_cast; linarith))).exists
  grw [cost_defect_mono₂ M _ (inf_le_left : X ⊓ F.van (C.graph z α) ≤ X)] at lower
  grw [← count_le H pt total (Bdl.inf b b') ⟨C.alg_reg (Class.inf _ x.alg y.alg), Class.inf _ (On.compl x.on d₁.symm) (On.compl y.on d₂.symm)⟩
    (G.const_Γ (F.K α)) (by member)] at upper
  have main : H.width * (2 * n * mass χ) - 2 * F.width * (t * cost M (steps t X) X) - 2 * G.width * (t * cost M (steps t Y) Y) ≤
      C.V (φ + ψ) (mass φ + a + (mass ψ + a)) H.width + η :=
    le_of_mul_le_mul_left (by push_cast at lower; linear_combination t * lower + upper - mass α * 2 * n * mass χ * total) pα
  grw [cost_riemannSum_le_height_add M b pt, cost_riemannSum_le_height_add M b' pt, mesh, mesh, ← mχ] at main
  refine (C.defect_mono o (by positivity) p' le_rfl (le_sub_iff_add_le'.2 wide)).trans ?_
  rw [defect, add_sub_cancel, mass_add q q', comass_add q q', two_mul a, add_add_add_comm]; linarith

end GaussianFoundations.Rules
