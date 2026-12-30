import Gln.GaussianModel.SteinbergForms.Legs.Congruences.IsogenyLimits
import Gln.GaussianModel.SteinbergForms.Legs.Heights.IntegralFormalGroup

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Topology
open Filter hiding Germ
open scoped NNReal

attribute [local irreducible] Germ.pull Germ.inv

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [DecidableEq ι] {P : QPlace} {S : Finset ι} {a b c d : Qbar} {L η e e' : Germ ι ι Qbar}

theorem IsAut.comp_inv (h : IsAut P.v η) (e : Germ ι ι Qbar) : η.comp (η.inv.comp e) = e := by rw [← Germ.comp_assoc, Germ.comp_inv h.isUnit, Germ.id_comp]
theorem IsAut.inv_comp (h : IsAut P.v η) (e : Germ ι ι Qbar) : η.inv.comp (η.comp e) = e := by rw [← Germ.comp_assoc, Germ.inv_comp h.isUnit, Germ.id_comp]

omit [Fintype ι] [DecidableEq ι] in
theorem adapted_of {w : ι → ℝ} (p : ∀ i, 0 < w i) (h : ∀ i d, coeff d (L i) ≠ 0 → ∃ j, d j ≠ 0 ∧ w i ≤ w j) : Adapted w L := fun i d l =>
  by_contra fun n => let ⟨_, a, b⟩ := h i d n; l.not_ge (b.trans (le_weight p a))

def block (S : Finset ι) (a b : Qbar) : Matrix ι ι Qbar := .diagonal fun i => if i ∈ S then a else b

def scale (S : Finset ι) (a b : Qbar) : Germ ι ι Qbar := .ofMatrix (block S a b)

@[simp] theorem scale_apply (i) : scale S a b i = (if i ∈ S then a else b) • X i := by simp [scale, block, Germ.ofMatrix_apply, Matrix.diagonal_apply]

theorem scale_comp : (scale S a b).comp ((scale S c d).comp L) = (scale S (a * c) (b * d)).comp L := by ext1 i; by_cases h : i ∈ S <;> simp [h, mul_smul]

theorem scale_zero : scale S 0 0 = 0 := by ext1; simp

theorem exists_block {J A B : Matrix ι ι Qbar} (u : IsUnit J) (a : ∀ i j, P.v (A i j) ≤ 1) (b : ∀ i j, P.v (B i j) ≤ 1) (ea : J * A = block S 1 0 * J)
    (eb : J * B = block S 0 1 * J) : ∃ U, IsIntegralGeneralLinear P.v U ∧ ∀ a b, J * U * block S a b = block S a b * (J * U) := by
  have s : A + B = 1 := u.mul_left_cancel (by rw [mul_add, ea, eb]; ext i j; by_cases h : i ∈ S <;> simp [block, h])
  obtain ⟨T, h⟩ : ∃ T : Finset ι, 1 ≤ P.v (Matrix.of (T.piecewise A.transpose B.transpose)).det := by
    by_contra! h
    have : (A + B).transpose.det = _ := Matrix.detRowAlternating.toMultilinearMap.map_add_univ A.transpose B.transpose
    simpa [s] using (congrArg P.v this).trans_lt (P.v.map_sum_lt one_ne_zero fun T _ => h T)
  rw [← Matrix.det_transpose] at h
  obtain ⟨U, e, h⟩ : ∃ U : Matrix ι ι Qbar, (∀ i j, U i j = if j ∈ T then A i j else B i j) ∧ 1 ≤ P.v U.det := ⟨_, fun i j => by by_cases k : j ∈ T <;> simp [k, Finset.piecewise], h⟩
  have l (i j) : P.v (U i j) ≤ 1 := by rw [e]; split_ifs; exacts [a i j, b i j]
  have g : IsIntegralGeneralLinear P.v U := ⟨l, (det_le l).antisymm h⟩
  have k {i j} (n : (J * U) i j ≠ 0) : i ∈ S ↔ j ∈ T := by
    rw [show (J * U) i j = if j ∈ T then (J * A) i j else (J * B) i j by simp [Matrix.mul_apply, e], ea, eb] at n
    by_cases a : i ∈ S <;> by_cases b : j ∈ T <;> simp [block, a, b] at n ⊢
  obtain ⟨π, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.det_apply' _).symm.trans_ne ((Matrix.det_transpose _).trans_ne ((u.mul g.isUnit).map Matrix.detMonoidHom).ne_zero))
  refine ⟨U.submatrix id π, ⟨fun _ _ => l .., ?_⟩, fun a b => ?_⟩
  · obtain e | e := Int.units_eq_one_or π.sign <;> simp [Matrix.det_permute', g.det, e]
  · ext i j
    rw [block, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    exact mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => if_congr ((k (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul n) j (by simp))).trans (k z).symm) rfl rfl)

theorem exists_product (u : IsUnit (jacobian L)) (h : ∃ e, Maps P.v 1 1 e ∧ L.comp e = (scale S 1 0).comp L) (h' : ∃ e, Maps P.v 1 1 e ∧ L.comp e = (scale S 0 1).comp L) :
    ∃ η, IsAut P.v η ∧ (L.comp η).comp (scale S 1 0) = (scale S 1 0).comp (L.comp η) ∧ (L.comp η).comp (scale S 0 1) = (scale S 0 1).comp (L.comp η) := by
  obtain ⟨e, m, h⟩ := h
  obtain ⟨e', m', h'⟩ := h'
  wlog c : ∀ a b, jacobian L * block S a b = block S a b * jacobian L generalizing L e e'
  · obtain ⟨U, g, c⟩ := exists_block (S := S) u m.jacobian_le m'.jacobian_le (by simpa [scale] using congr(jacobian $h)) (by simpa [scale] using congr(jacobian $h'))
    have a := g.isAut
    have H {e s : Germ ι ι Qbar} (h : L.comp e = s.comp L) : (L.comp (.ofMatrix U)).comp ((Germ.ofMatrix U).inv.comp (e.comp (.ofMatrix U))) = s.comp (L.comp (.ofMatrix U)) := by
      rw [Germ.comp_assoc, a.comp_inv, ← Germ.comp_assoc, h, Germ.comp_assoc]
    obtain ⟨η, b, k⟩ := this (by simpa using u.mul g.isUnit) _ (a.inv.maps.comp (m.comp a.maps)) (H h) _ (a.inv.maps.comp (m'.comp a.maps)) (H h') (by simpa using c)
    exact ⟨_, a.comp b, by simpa only [Germ.comp_assoc] using k⟩
  have J {e a b} (h : L.comp e = (scale S a b).comp L) : jacobian e = block S a b := u.mul_left_cancel (by simpa [scale, c] using congr(jacobian $h))
  have M {e f g : Germ ι ι Qbar} {a b c d} (h : L.comp e = (scale S a b).comp L) (k : L.comp f = (scale S c d).comp L) (l : L.comp g = (scale S (a * c) (b * d)).comp L) (i) :
      f.pull (e i) = g i := congr($(Germ.comp_cancel (x := e.comp f) (y := g) u (by rw [← Germ.comp_assoc, h, Germ.comp_assoc, k, l, scale_comp])) i)
  obtain ⟨τ, t⟩ : ∃ τ : Germ ι ι Qbar, ∀ i, τ i = if i ∈ S then e i else e' i := ⟨⟨fun i => if i ∈ S then e i else e' i, fun i => by split_ifs <;> simp⟩, fun _ => rfl⟩
  have j : jacobian τ = 1 := by
    ext i j; rw [Germ.jacobian_apply, t]; split_ifs with k <;> simp [← Germ.jacobian_apply, J h, J h', block, Matrix.diagonal_apply, Matrix.one_apply, k]
  have a : IsAut P.v τ := ⟨fun i => by rw [t]; split_ifs; exacts [m i, m' i], by simp [j]⟩
  have H {e s : Germ ι ι Qbar} (h : L.comp e = s.comp L) (k : s.comp τ = τ.comp e) : (L.comp τ.inv).comp s = s.comp (L.comp τ.inv) := by
    rw [← Germ.comp_assoc, ← h]
    simpa only [Germ.comp_assoc, a.inv_comp, Germ.comp_inv a.isUnit, Germ.comp_id] using congr((L.comp τ.inv).comp (Germ.comp $k τ.inv))
  refine ⟨_, a.inv, H h ?_, H h' ?_⟩ <;> ext1 i <;> by_cases k : i ∈ S <;>
    simp [t, k, M (g := e) h h (by simpa), M (g := e') h' h' (by simpa), M (g := 0) h h' (by simp [scale_zero]), M (g := 0) h' h (by simp [scale_zero])]

variable [Finite α] {x y : Problem V ι α} {δ Δ w : ℝ}

set_option maxHeartbeats 400000 in
theorem splits (h : y.Splits P S x) (X₀ : Abelian.Model x.A x.Λ P) (Y₀ : Abelian.Model y.A y.Λ P) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hw : 0 < w)
    (hS : ∀ i ∈ S, x.weight i ≤ w) (hΔ : ∀ a, 0 < x.order a → Δ < δ * x.order a / w) : y.Specialises P (.id _) x Δ δ := by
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
      (fun n a m => by simpa using add_mem m (neg_mem (l n a m))) fun i j => .of_le (t i j) (.of_forall fun n => ((P.v.map_sub_swap ..).trans (congrArg P.v (by by_cases e : i = j <;> simp [s, e] <;> ring))).le)))
    exact ⟨X.comp a, by simpa only [Chart.comp_log] using k⟩
  obtain ⟨Y, eY⟩ : ∃ Y : Chart P y, Y.log = (scale S P.p 1).comp X.log := by
    obtain ⟨ψ, a, e⟩ : ∃ ψ, IsAut P.v ψ ∧ Y₀.log.comp ψ = (Germ.ofMatrix (x.diag S P.p 1)).comp X.X.log := by
      revert Y₀; rw [h.A]
      refine fun Y₀ => exists_aut _ _ h.up h.down ?_
      simp only [Problem.diag, mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_frame x)]
      rw [← mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      simp only [ite_mul_ite, inv_mul_cancel₀ P.p_ne_zero, ite_self, Matrix.diagonal_one, one_mul, Matrix.mul_nonsing_inv _ (isUnit_frame x)]
    exact ⟨⟨Y₀, _, a.comp X.aut⟩, by rw [Chart.log, ← Germ.comp_assoc Y₀.log, e, h.frame, Germ.comp_assoc, fr]; rfl⟩
  obtain ⟨ψ, t, e⟩ := neighbour_thin h.toNeighbour Y X
  have e1 : X.log.comp ψ = Y.log := by rw [Chart.log, Germ.comp_assoc, e, ← h.frame]; rfl
  have e2 := e1.trans eY
  have J : jacobian ψ = (P.p : Qbar) • block S 1 0 + block S 0 1 := X.isUnit.mul_left_cancel (by
    have s : block S P.p 1 = (P.p : Qbar) • block S 1 0 + block S 0 1 := by ext i j; by_cases k : i ∈ S <;> simp [block, Matrix.diagonal_apply, k]
    have a := congr(jacobian $c); have b := congr(jacobian $c'); have d := congr(jacobian $e2)
    simp only [Germ.jacobian_comp, scale, Germ.jacobian_ofMatrix] at a b d
    rw [d, s, mul_add, mul_smul_comm, a, b, add_mul, smul_mul_assoc])
  have short : (scale S 0 1).comp ψ = scale S 0 1 := Germ.comp_cancel X.isUnit (by rw [← Germ.comp_assoc, c', Germ.comp_assoc, e2, scale_comp]; simp)
  have long : (scale S 1 0).comp (ψ.comp (scale S 0 1)) = 0 := Germ.comp_cancel X.isUnit (by
    rw [← Germ.comp_assoc, c, Germ.comp_assoc, ← Germ.comp_assoc X.log, e2, Germ.comp_assoc, c']; simp [scale_comp, scale_zero])
  obtain ⟨G, aG, co, fix, sh⟩ := exists_normal (S := S) X.isLog (e1 ▸ Y.isLog) X.isUnit t.maps (fun i k => by simpa [k] using congr($short i))
    (fun i j k => by obtain rfl | n := eq_or_ne i j <;> simp [J, block, *]) t
  have var {a b f d} (z : (scale S a b).pull f = 0) (n : coeff d f ≠ 0) : ∃ j, (if j ∈ S then a else b) = 0 ∧ d j ≠ 0 := by
    simpa only [scale, block, Heights.coeff_diagonal, map_zero, mul_eq_zero, n, or_false, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff']
      using show (∏ i, (if i ∈ S then a else b) ^ d i) * coeff d f = 0 from (Heights.coeff_diagonal ..).symm.trans (by convert congr(coeff d $z).trans (map_zero _); unfold scale block; congr!)
  have ad {L : Germ ι ι Qbar} (a : ∀ i ∈ S, (scale S 0 1).pull (L i) = 0) (b : ∀ i ∉ S, (scale S 1 0).pull (L i) = 0) (i d) (n : coeff d (L i) ≠ 0) :
      ∃ j, d j ≠ 0 ∧ (i ∈ S ↔ j ∈ S) := by
    by_cases k : i ∈ S
    · exact (var (a i k) n).imp fun j l => ⟨l.2, by simpa [k] using l.1⟩
    · exact (var (b i k) n).imp fun j l => ⟨l.2, by simpa [k] using l.1⟩
  have aX := ad (L := X.log) (fun i k => by simpa [k] using congr($c' i)) fun i k => by simpa [k] using congr($c i)
  have aψ := ad (L := ψ) (fun i k => by simpa [k] using congr($long i)) fun i k => by simp [show ψ i = .X i by simpa [k] using congr($short i), k]
  obtain ⟨w', a, (b : w < w')⟩ := ((eventually_all.2 fun a => eventually_all.2 fun p => near_lt (f := fun w => Δ - δ * x.order a / w) (a := w) (sub_neg.2 (hΔ a p))
    (by fun_prop (disch := positivity))).and self_mem_nhdsWithin).exists
  have κ0 := inv_pos.2 (hw.trans b)
  obtain ⟨W, W0, l⟩ := exists_bound x.weight
  obtain ⟨N, τ, sl⟩ := exists_slack x δ0 δ1 κ0 W0 l
  refine (neighbour_lifts h.toNeighbour (Y := Y) (X := X.comp aG) sh (fun i => by split_ifs <;> simp [P.v_lt])
    (by simpa only [Chart.comp, Germ.comp_assoc, aG.comp_inv] using e)).up (fun _ => rfl) (related h.toLonger (neighbour_tame h.toNeighbour)) sl (fun i => ?_)
    (Adapted.schwarz (adapted_of y.weight_pos fun i d n => ?_) y.weight_pos P.v_p_pos P.v_lt.le (by positivity)) ?_ κ0.le le_rfl (fun i p => by push_cast; linear_combination a i p) le_rfl (by simpa using sl.share)
  · split_ifs with k
    exacts [rpow_gt ((inv_mul_lt_one₀ (hw.trans b)).2 ((hS i k).trans_lt b)), NNReal.rpow_pos P.v_p_pos]
  · rw [eY, Germ.comp_apply, scale_apply, map_smul, Germ.pull_X, coeff_smul] at n
    exact (aX i d (right_ne_zero_of_mul n)).imp fun j l => ⟨l.1, by simp only [h.weight, l.2, h.two i j l.2, le_rfl]⟩
  · rw [Chart.comp_log]
    exact (adapted_of x.weight_pos fun i d n => (aX i d n).imp fun j l => ⟨l.1, (h.two i j l.2).le⟩).comp
      (adapted_of x.weight_pos fun i d n => (aψ i _ (co i d ▸ n)).imp fun j l => ⟨right_ne_zero_of_mul l.1, (h.two i j l.2).le⟩)

end SteinbergForms.Legs.Congr
