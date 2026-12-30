import Gln.GaussianModel.SteinbergForms.Legs.Congruences.Product

noncomputable section
namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Topology
open Filter hiding Germ
open scoped NNReal
attribute [local irreducible] Germ.pull Germ.inv
variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [DecidableEq ι] {P : QPlace} {S : Finset ι} [Finite α] {x y : Problem V ι α} {δ Δ w : ℝ}

abbrev withWeights (y : Problem V ι α) (w : ι → ℝ) (p : ∀ i, 0 < w i) (o : α → ℝ) : Problem V ι α := { y with weight := w, weight_pos := p, order := o }

variable (P S y x) in
structure Whole : Prop where
  two (i j) : (i ∈ S ↔ j ∈ S) → x.weight i = x.weight j
  vol : y.A.vol y.Λ y.H = P.p ^ Fintype.card ι * x.A.vol x.Λ x.H
  tame (a) : y.Λ.mkQ (y.site a) ∈ tame y.Λ P.p
  A : y.A = x.A
  H : y.H = x.H
  le : y.Λ ≤ x.Λ
  site (a) : y.site a - x.site a ∈ x.Λ
  frame : y.frame = x.frame
  proj : IsLimit P x.A x.Λ x.Λ (x.diag S 1 0)
  up : IsLimit P x.A x.Λ y.Λ (x.diag S P.p P.p)
  down : IsLimit P x.A y.Λ x.Λ (x.diag S (P.p : Qbar)⁻¹ (P.p : Qbar)⁻¹)

set_option maxHeartbeats 800000 in
theorem whole (h : Whole P S x y) (weight : ∀ i, y.weight i = x.weight i / P.p) (order : y.order = x.order) (X₀ : Abelian.Model x.A x.Λ P)
    (Y₀ : Abelian.Model y.A y.Λ P) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hw : 0 < w) (hS : ∀ i, x.weight i < w) (hΔ : ∀ a, 0 < x.order a → Δ < δ * x.order a / w) :
    y.Specialises P (.id _) x Δ δ := by
  have fr (a b) (L : Germ ι ι Qbar) : (Germ.ofMatrix x.frame⁻¹).comp ((Germ.ofMatrix (x.diag S a b)).comp L) = (scale S a b).comp ((Germ.ofMatrix x.frame⁻¹).comp L) := by
    simp only [← Germ.comp_assoc, scale, Germ.ofMatrix_comp, Problem.diag, mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_frame x), block]
  obtain ⟨X, c, c'⟩ : ∃ X : Chart P x, X.log.comp (scale S 1 0) = (scale S 1 0).comp X.log ∧ X.log.comp (scale S 0 1) = (scale S 0 1).comp X.log := by
    let X : Chart P x := ⟨X₀, _, .id⟩
    have H {a b} (h : ∃ e, Maps P.v 1 1 e ∧ X₀.log.comp e = (Germ.ofMatrix (x.diag S a b)).comp X₀.log) : ∃ e, Maps P.v 1 1 e ∧ X.log.comp e = (scale S a b).comp X.log :=
      h.imp fun e h => ⟨h.1, by simp only [X, Chart.log, Germ.comp_id, Germ.comp_assoc, h.2, fr]⟩
    obtain ⟨γ, l, t⟩ := exists_sequence h.proj
    have s : x.diag S 0 1 = 1 + -x.diag S 1 0 := by
      rw [eq_add_neg_iff_add_eq, Problem.diag, Problem.diag, ← add_mul, ← mul_add, Matrix.diagonal_add]; simp [ite_add_ite, Matrix.mul_nonsing_inv _ (isUnit_frame x)]
    obtain ⟨η, a, k⟩ := exists_product X.isUnit (H (maps_of_tends X₀ X₀ γ l t)) (H (maps_of_tends X₀ X₀ (fun n => .add (.id _) ((Torus.Hom.scalar _ (-1)).comp (γ n)))
      (fun n a m => by simpa using add_mem m (neg_mem (l n a m))) fun i j => .of_le (t i j) (.of_forall fun n =>
        ((P.v.map_sub_swap ..).trans (congrArg P.v (by by_cases e : i = j <;> simp [s, e] <;> ring))).le)))
    exact ⟨X.comp a, by simpa only [Chart.comp_log] using k⟩
  obtain ⟨Y, eY⟩ : ∃ Y : Chart P y, Y.log = (scale S P.p P.p).comp X.log := by
    obtain ⟨ψ, a, e⟩ : ∃ ψ, IsAut P.v ψ ∧ Y₀.log.comp ψ = (Germ.ofMatrix (x.diag S P.p P.p)).comp X.X.log := by
      revert Y₀; rw [h.A]
      refine fun Y₀ => exists_aut _ _ h.up h.down ?_
      simp only [Problem.diag, mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_frame x)]
      rw [← mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      simp only [inv_mul_cancel₀ P.p_ne_zero, ite_self, Matrix.diagonal_one, one_mul, Matrix.mul_nonsing_inv _ (isUnit_frame x)]
    exact ⟨⟨Y₀, _, a.comp X.aut⟩, by rw [Chart.log, ← Germ.comp_assoc Y₀.log, e, h.frame, Germ.comp_assoc, fr]; rfl⟩
  have p0 := P.prime.pos
  have flat : Problem.Neighbour P .univ (withWeights y (fun _ => 1 / P.p) (fun _ => by positivity) x.order) (withWeights x (fun _ => 1) (fun _ => one_pos) x.order) :=
    ⟨⟨fun _ _ _ => rfl, by simp, rfl, h.vol, h.tame⟩, h.A, h.H, h.le, h.site⟩
  obtain ⟨ψ, t, (e : (X.X.log.comp X.η).comp ψ = Y.X.log.comp Y.η)⟩ := neighbour_thin flat ⟨Y.X, _, Y.aut⟩ ⟨X.X, _, X.aut⟩
  have e1 : X.log.comp ψ = Y.log := by rw [Chart.log, Germ.comp_assoc, e, ← h.frame]; rfl
  have e2 := e1.trans eY
  have J : jacobian ψ = (P.p : Qbar) • 1 := X.isUnit.mul_left_cancel (by
    have d := congr(jacobian $e2)
    simp only [Germ.jacobian_comp, scale, Germ.jacobian_ofMatrix, block, ite_self, ← Matrix.smul_one_eq_diagonal] at d
    rw [d, mul_smul_comm, smul_mul_assoc, one_mul, mul_one])
  have cross {a b} (z : a * b = 0) (c : X.log.comp (scale S a b) = (scale S a b).comp X.log) (c' : X.log.comp (scale S b a) = (scale S b a).comp X.log) :
      (scale S a b).comp (ψ.comp (scale S b a)) = 0 := Germ.comp_cancel X.isUnit (by
    rw [← Germ.comp_assoc, c, Germ.comp_assoc, ← Germ.comp_assoc X.log, e2, Germ.comp_assoc, c']
    simp [scale_comp, scale_zero, mul_left_comm a, mul_left_comm b, z, (mul_comm b a).trans z])
  obtain ⟨G, aG, co, -, sh⟩ := exists_normal (S := .univ) X.isLog (e1 ▸ Y.isLog) X.isUnit t.maps (by simp)
    (fun i j k => by obtain rfl | n := eq_or_ne i j <;> simp [*]) t
  have var {a b f d} (z : (scale S a b).pull f = 0) (n : coeff d f ≠ 0) : ∃ j, (if j ∈ S then a else b) = 0 ∧ d j ≠ 0 := by
    simpa only [scale, block, Heights.coeff_diagonal, map_zero, mul_eq_zero, n, or_false, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff']
      using show (∏ i, (if i ∈ S then a else b) ^ d i) * coeff d f = 0 from
        (Heights.coeff_diagonal ..).symm.trans (by convert congr(coeff d $z).trans (map_zero _); unfold scale block; congr!)
  have ad {L : Germ ι ι Qbar} (a : ∀ i ∈ S, (scale S 0 1).pull (L i) = 0) (b : ∀ i ∉ S, (scale S 1 0).pull (L i) = 0) (i d) (n : coeff d (L i) ≠ 0) :
      ∃ j, d j ≠ 0 ∧ (i ∈ S ↔ j ∈ S) := by
    by_cases k : i ∈ S
    · exact (var (a i k) n).imp fun j l => ⟨l.2, by simpa [k] using l.1⟩
    · exact (var (b i k) n).imp fun j l => ⟨l.2, by simpa [k] using l.1⟩
  have aX := ad (L := X.log) (fun i k => by simpa [k] using congr($c' i)) fun i k => by simpa [k] using congr($c i)
  have aψ := ad (L := ψ) (fun i k => by simpa [k] using congr($(cross (by simp) c c') i)) fun i k => by simpa [k] using congr($(cross (by simp) c' c) i)
  have κ0 := inv_pos.2 hw
  obtain ⟨N, τ, sl⟩ := exists_slack x δ0 δ1 κ0 hw (hS · |>.le)
  have lifts : Lifts Y (X.comp aG) (.id _) (powers P .univ) (fun i => if i ∈ Finset.univ then P.v P.p else 0) (1 * 1) 0 :=
    neighbour_lifts flat (Y := ⟨Y.X, _, Y.aut⟩) (X := ⟨X.X, _, X.aut.comp aG⟩) sh (fun i => by simp [P.v_lt]) (by simpa only [Germ.comp_assoc, aG.comp_inv] using e)
  refine lifts.up (u₀ := 1) (fun _ => rfl) ⟨one_pos, order, fun i => by simp [weight, coe_powers, p0.ne'], by rw [card_powers, h.vol]; simp, (neighbour_tame flat :), h.tame⟩ sl
    (fun i => by simpa [disc] using rpow_gt ((inv_mul_lt_one₀ hw).2 (hS i))) (Adapted.schwarz (adapted_of y.weight_pos fun i d n => ?_) y.weight_pos P.v_p_pos P.v_lt.le (by positivity))
    ?_ κ0.le le_rfl (fun i p => by push_cast; linear_combination hΔ i p) le_rfl (by simpa using sl.share)
  · rw [eY, Germ.comp_apply, scale_apply, map_smul, Germ.pull_X, coeff_smul] at n
    exact (aX i d (right_ne_zero_of_mul n)).imp fun j l => ⟨l.1, by simp only [weight, h.two i j l.2, le_rfl]⟩
  · rw [Chart.comp_log]
    exact (adapted_of x.weight_pos fun i d n => (aX i d n).imp fun j l => ⟨l.1, (h.two i j l.2).le⟩).comp
      (adapted_of x.weight_pos fun i d n => (aψ i _ (co i d ▸ n)).imp fun j l => ⟨right_ne_zero_of_mul l.1, (h.two i j l.2).le⟩)

theorem Whole.specialises (h : Whole P S x y) (weight : y.weight = x.weight) (order : ∀ a, y.order a = P.p * x.order a) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hw : 0 < w)
    (hS : ∀ i, x.weight i < w) (hΔ : ∀ a, 0 < x.order a → Δ < δ * x.order a / w) : y.Specialises P (.id _) x Δ δ := by
  have p0 : (0 : ℝ) < P.p := mod_cast P.prime.pos
  obtain ⟨K, a, b⟩ := ((eventually_model x).and (eventually_model y)).exists
  let z := withWeights y (x.weight · / P.p) (fun i => div_pos (x.weight_pos i) p0) x.order
  have : z.Specialises P (.id _) x Δ δ := whole (P := { P with K }) (S := S) ⟨h.two, h.vol, h.tame, h.A, h.H, h.le, h.site, h.frame, h.proj, h.up, h.down⟩
    (fun _ => rfl) rfl (a P).some (b P).some δ0 δ1 hw hS hΔ
  have e (a) (n : ℕ) (f) : y.Vanishes (y.order a * n) f ↔ z.Vanishes (z.order a * n) f := forall_congr' fun d => imp_congr_left (by
    simp only [Finsupp.weight_apply, Finsupp.sum, z, weight, order, ← smul_div_assoc, ← Finset.sum_div, div_lt_iff₀' p0, mul_assoc])
  simp only [Problem.Specialises, e]; exact this

end SteinbergForms.Legs.Congr
