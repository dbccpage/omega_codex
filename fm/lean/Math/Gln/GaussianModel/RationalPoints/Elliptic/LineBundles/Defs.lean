import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.Units
import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.DeterminantalPolynomials

noncomputable section
namespace GaussianFoundations.Points.Vect
open Herm
variable {k : Type} [Field k] [Ground k] {ι α σ τ X G : Type} [Finite ι] [Fintype α] [Fintype σ] [Fintype τ] [Variety k X] [AddCommGroup G]

variable (k σ) in
theorem exists_L : ∃ f : Herm σ →+ Additive (Vect (σ → M k))ˣ, ∀ a, (f (square a)).toMul.val = ofMap fun p => M.row a p := by
  obtain ⟨f, e⟩ := exists_lift (fun a : σ → GaussianInt => Additive.ofMul (isUnit_ofMap (Morphism.row (k := k) a)).unit)
    (fun a b c => by ext; simpa using ofMap_cube (Morphism.row (k := k) a) (.row b) (.row c)) (fun a => by ext; simpa [M.i_smul] using ofMap_turn (Morphism.row (k := k) a))
    fun a => by ext; simpa [M.i_smul, pow_two] using ofMap_add_turn (Morphism.row (k := k) a)
  exact ⟨f, by simp [e]⟩

variable (k) in
protected def L (N : Herm σ) : Vect (σ → M k) := ((exists_L k σ).choose (-N)).toMul.val

@[simp] theorem L_zero : Vect.L k (0 : Herm σ) = 1 := by simp [Vect.L]
theorem L_add (N N' : Herm σ) : Vect.L k (N + N') = Vect.L k N * Vect.L k N' := by simp [Vect.L, mul_comm]
theorem L_sum {β : Type} (s : Finset β) (N : β → Herm σ) : Vect.L k (∑ b ∈ s, N b) = ∏ b ∈ s, Vect.L k (N b) := by
  induction s using Finset.cons_induction <;> simp [L_add, *]
theorem L_nsmul (n : ℕ) (N : Herm σ) : Vect.L k (n • N) = Vect.L k N ^ n := by simpa using L_sum (k := k) (.range n) fun _ => N
theorem ofMap_row (a : σ → GaussianInt) : ofMap (fun p : σ → M k => M.row a p) = Vect.L k (-square a) := by
  rw [Vect.L, neg_neg, (exists_L k σ).choose_spec]

@[simp] theorem rank_L (N : Herm σ) : rank (Vect.L k N) = 1 :=
  Nat.eq_one_of_mul_eq_one_right (n := rank (Vect.L k (-N))) (by simp [← map_mul, ← L_add])

theorem eq_L {N : Herm σ} {y} (h : Vect.L k (-N) * y = 1) : y = Vect.L k N := (left_inv_eq_right_inv (by simp [← L_add]) h).symm

theorem of_pencil (a : σ → GaussianInt) : of (fun p : σ → M k => pencil (M.row a p)) = Vect.L k (-square a) := ofMap_row a
theorem of_line (a : σ → GaussianInt) : of (fun p : σ → M k => line (M.row a p)) = Vect.L k (-(2 • square a)) := by
  rw [← smul_neg, L_nsmul, ← ofMap_row]; exact of_forms_pow (IsForm.coord (X := M k) ()) coord_ne_zero (.row a)

theorem of_forms {d : σ →₀ ℕ} {u : (σ → M k) → ι → k} (h : ∀ i, IsForm (X := σ → M k) d (u · i)) (n : ∀ p, u p ≠ 0) :
    of (fun p => k ∙ u p) = Vect.L k (-diag fun j => d j) := by
  classical
  rw [of_forms_prod h n, Finsupp.prod_pow, diag_eq, ← Finset.sum_neg_distrib, L_sum]; congr! 1
  rw [natCast_zsmul, ← smul_neg, L_nsmul, ← ofMap_row]; simp

theorem pull_L {φ : (σ → M k) → τ → M k} (m : Morphism φ) (A : τ → σ → GaussianInt) (e : ∀ p b, φ p b = M.row (A b) p) (N) :
    pull φ m (Vect.L k N) = Vect.L k (Herm.pull A N) := by
  have s (a) : pull φ m (Vect.L k (-square a)) = Vect.L k (-Herm.pull A (square a)) := by
    rw [pull_sq, ← ofMap_row, ← ofMap_row, pull_ofMap m (.row a)]; simp only [M.sum_row, M.smul_row, ← e]; rfl
  induction N using Herm.induction with
  | zero => simp
  | add N a ih => rw [map_add, L_add, L_add, map_mul, ih]; congr 1; exact eq_L (by simp [← s, ← map_mul, ← L_add])
  | sub N a ih => simp [sub_eq_add_neg, L_add, ih, s]

theorem L_push (e : τ → σ) (N) : Vect.L k (push e N) = pull (fun (p : σ → M k) b => p (e b)) (by fun_prop) (Vect.L k N) := by
  classical
  rw [push_eq]; exact (pull_L _ _ (by simp) N).symm

theorem exact_pencil (N : Herm σ) (a) (m : ℕ) : Exact (Vect.L k (N - m • square a)) (2 * Vect.L k N) (Vect.L k (N + m • square a)) := by
  obtain ⟨y, e, h⟩ := exact_ofMap (Morphism.row (k := k) a) m
  rw [ofMap_row, ← L_nsmul, smul_neg] at e h
  simpa only [eq_L e, ← L_add, add_comm _ N, ← sub_eq_add_neg] using h.mul (Vect.L k N)

variable (k) in
theorem exists_span {N : Herm σ} (h : Effective N) :
    ∃ (ι : Type) (_ : Finite ι) (u : (σ → M k) → ι → k), (∀ p, u p ≠ 0) ∧ Subbundle (fun p => k ∙ u p) ∧ of (fun p => k ∙ u p) = Vect.L k (-N) := by
  obtain ⟨n, a, rfl⟩ := h.exists_sum
  obtain ⟨b, e⟩ := of_chart (φ := fun (p : σ → M k) l => M.row (a l) p) fun _ => .row _
  refine ⟨_, inferInstance, _, fun p => Function.ne_iff.2 ((exists_chart _).imp fun _ => ne_zero_of_eq_one), b, ?_⟩
  simp only [e, ofMap_row, ← L_sum, Finset.sum_neg_distrib]

variable (k) in
theorem exists_sub {N : Herm σ} (h : Effective N) :
    ∃ (ι : Type) (_ : Finite ι) (E : (σ → M k) → Submodule k (ι → k)), Subbundle E ∧ of E = Vect.L k (-N) :=
  let ⟨ι, f, _, _, e⟩ := exists_span k h; ⟨ι, f, _, e⟩

variable (k) in
theorem exists_quot {N : Herm σ} (h : Effective N) :
    ∃ (ι : Type) (_ : Finite ι) (E : (σ → M k) → Submodule k (ι → k)) (b : Subbundle E), (QuotientVectorBundle.quot b).cls = Vect.L k N :=
  let ⟨ι, f, _, n, b, e⟩ := exists_span k h; ⟨ι, f, _, b.perp, eq_L (e ▸ mul_dual b n)⟩

theorem of_uniform {m} {u : (σ → M k) → ι → k} (h : ∀ i, IsForm (uniform (σ → M k) m) (u · i)) (n : ∀ p, u p ≠ 0) :
    of (fun p => k ∙ u p) = Vect.L k (-(m • 1)) := by
  classical
  refine (of_forms h n).trans ?_; congr 2; exact ext' (by simp)

theorem exists_diag_onto (x : Vect (σ → M k)) : ∃ (n m : ℕ) (y : _), Exact y ((n : Vect (σ → M k)) * Vect.L k (-(m • 1))) x := by
  induction x with | cls A => ?_
  obtain ⟨n, m, κ, _, c, s, f, z, e⟩ := exists_cover A.top_bundle
  have b := Subbundle.span ⟨_, f⟩ z
  have := exact_comap ((Subbundle.const (ι := Fin n) ⊤).tensor b) A (f := scalarMatrixOf k fun x i => ∑ b, x (b, s b i)) fun p => by
    rw [e]
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (tensor_le.2 fun v _ w m => ?_)) fun v m => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 m
      exact (Submodule.mem_span_range_iff_exists_fun k).2 ⟨(v · * t), by ext; simp [mul_assoc]⟩
    · obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 m
      exact ⟨_, mul_mem_tensor (v := t) trivial (Submodule.mem_span_singleton_self _), by ext; simp⟩
  rw [of_tensor (.const _) b, of_top, Nat.card_fin, of_uniform f z] at this
  exact ⟨n, m, _, this⟩

theorem exists_into_diag (x : Vect (σ → M k)) : ∃ (n m : ℕ) (y : _), Exact x ((n : Vect (σ → M k)) * Vect.L k (m • 1)) y := by
  classical
  induction x with | cls A => ?_
  obtain ⟨n, m, κ, _, c, s, f, z, e⟩ := exists_cover A.bot_bundle.perp
  have b := Subbundle.span ⟨_, f⟩ z
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite A.ι
  have q : (QuotientVectorBundle.quot ((Subbundle.const (ι := Fin n) ⊤).tensor b.perp)).cls = of (ι := Fin n) (fun _ => ⊤) * (QuotientVectorBundle.quot b.perp).cls := by
    rw [of_eq (.const _), cls_mul]; exact QuotientVectorBundle.cls_eq_of_rename (.refl _) fun p => by constructor <;> ext <;> simp [QuotientVectorBundle.bot_tensor]
  rw [of_top, Nat.card_fin, eq_L (y := (QuotientVectorBundle.quot b.perp).cls) (N := m • 1) (of_uniform f z ▸ mul_dual b z)] at q
  refine ⟨n, m, q ▸ exists_exact_quot A _ (.of fun a i => if s a.1 i = a.2 then 1 else 0) fun p => Submodule.ext fun v => ?_⟩
  rw [← perp_perp (A.bot p), e]
  simp only [Submodule.mem_comap, mem_tensor, mem_perp_span]
  simp [dotProduct, act_apply, Finset.mul_sum, Finset.sum_comm (γ := κ)]

theorem Adds.determinantal {χ : Vect (σ → M k) → G} (h : Adds χ) : Determinantal fun N => χ (Vect.L k N) := fun N a => by
  simpa [two_mul, two_nsmul, h.map_add, add_comm] using (h (exact_pencil N a 1)).symm

theorem Adds.map_L {χ : Vect (σ → M k) → ℝ} (h : Adds χ) (low : ∀ x, 0 ≤ χ x) (N) : χ (Vect.L k N) = χ 1 := by
  simpa using h.determinantal.eq_const_of_le (fun _ => low _) N

end GaussianFoundations.Points.Vect
