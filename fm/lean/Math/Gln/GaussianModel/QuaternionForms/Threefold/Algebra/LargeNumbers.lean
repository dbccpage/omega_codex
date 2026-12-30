import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Frobenius

noncomputable section
namespace QuaternionForms.Walls.Circles

variable {D : Type*} [Ring D] [Algebra ℝ D] [StarRing D] [Traced D] {κ κ' : Type} [Fintype κ] [Fintype κ'] {M : κ → κ → D} {M' : κ' → κ' → D}

def form (M : κ → κ → D) : (κ → D) →ₗ[ℝ] (κ → D) →ₗ[ℝ] D := .mk₂ ℝ (fun x y => ∑ a, ∑ b, star (x a) * M a b * y b)
  (by simp [add_mul, Finset.sum_add_distrib]) (by simp [Finset.smul_sum]) (by simp [mul_add, Finset.sum_add_distrib]) (by simp [Finset.smul_sum])

theorem form_apply (x y) : form M x y = ∑ a, ∑ b, star (x a) * M a b * y b := rfl

def real (r : κ → ℝ) (a : κ) : D := r a • 1

theorem form_single [DecidableEq κ] (a b r s) : form M (real (Pi.single a r)) (real (Pi.single b s)) = (s * r) • M a b := by
  simp only [form_apply, real, star_smul, star_one, star_trivial, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  simp [Pi.single_apply, mul_smul]

def fibre (M : κ → κ → D) (M' : κ' → κ' → D) (r : κ → ℝ) (r' : κ' → ℝ) : κ ⊕ κ' → κ ⊕ κ' → D
  | .inl a, .inl b => τ (form M' (real r') (real r')) • M a b
  | .inl a, .inr b => (∑ i, r i • M a i) * ∑ i, r' i • M' i b
  | .inr a, .inl b => (∑ i, r' i • M' a i) * ∑ i, r i • M i b
  | .inr a, .inr b => τ (form M (real r) (real r)) • M' a b

theorem form_fibre (r r' x x' y y') : form (fibre M M' r r') (Sum.elim x x') (Sum.elim y y') = τ (form M' (real r') (real r')) • form M x y +
    form M x (real r) * form M' (real r') y' + (form M' x' (real r') * form M (real r) y + τ (form M (real r) (real r)) • form M' x' y') := by
  have key {κ κ' : Type} [Fintype κ] [Fintype κ'] (M : κ → κ → D) (M' : κ' → κ' → D) (r r' x y) : form M x (real r) * form M' (real r') y =
      ∑ a, ∑ b, star (x a) * ((∑ i, r i • M a i) * ∑ i, r' i • M' i b) * y b := by
    have p : form M x (real r) = ∑ a, star (x a) * ∑ i, r i • M a i := by simp [form_apply, real, Finset.mul_sum]
    have q : form M' (real r') y = ∑ b, (∑ i, r' i • M' i b) * y b := by rw [form_apply, Finset.sum_comm]; simp [real, Finset.sum_mul]
    rw [p, q, Finset.sum_mul_sum]
    simp only [mul_assoc]
  rw [key, key, form_apply, form_apply x y, form_apply x' y']
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, fibre, Sum.elim_inl, Sum.elim_inr, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
  abel

structure AreCuts (P : ∀ κ : Type, (κ → κ → D) → Prop) : Prop where
  star_eq {κ : Type} {M : κ → κ → D} : P κ M → ∀ a b, star (M a b) = M b a
  nonneg {κ : Type} [Fintype κ] {M : κ → κ → D} : P κ M → ∀ r, 0 ≤ τ (form M (real r) (real r))
  fibre {κ κ' : Type} [Fintype κ] [Fintype κ'] {M : κ → κ → D} {M' : κ' → κ' → D} : P κ M → P κ' M' → ∀ r r', P _ (fibre M M' r r')
  separates (x : D) : (∀ M, P Bool M → τ (x * M false true) = 0) → x = 0

variable {P : ∀ κ : Type, (κ → κ → D) → Prop} {C : Submodule ℝ D}

def Good (P : ∀ κ : Type, (κ → κ → D) → Prop) (C : Submodule ℝ D) : Prop :=
  ∀ (κ) [Fintype κ] (M x), P κ M → (∀ a, x a ∈ C) → 0 ≤ τ (form M x x)

namespace AreCuts
variable (h : AreCuts P)
include h

theorem star_form (p : P κ M) (x y) : star (form M x y) = form M y x := by
  rw [form_apply, Finset.sum_comm]
  simp [form_apply, h.star_eq p, mul_assoc]

theorem step (g : Good P C) (one : 1 ∈ C) (p' : P κ' M') {r' s'} (n : τ (form M' (real r') (real r')) = 1) :
    Good P (C ⊔ ℝ ∙ form M' (real r') (real s')) := by
  generalize hc : form M' (real r') (real s') = c
  have hc' : form M' (real s') (real r') = star c := by rw [← hc, h.star_form p']
  obtain ⟨K, hK⟩ : ∃ K, τ (form M' (real s') (real s')) = K + τ (star c * c) := ⟨_, (sub_add_cancel _ _).symm⟩
  have key (ε : ℝ) (m : ℕ) : ∀ (κ) [Fintype κ] (M θ r), P κ M → (∀ a, θ a ∈ C) → 0 ≤ τ (form M θ θ) + 2 * (m * ε) * τ (form M θ (real r) * c) +
      τ (form M (real r) (real r)) * ((m * ε) ^ 2 * τ (star c * c) + m * ε * ε * K) := by
    induction m with
    | zero => intro κ _ M θ r p k; simpa using g κ M θ p k
    | succ m e =>
      intro κ _ M θ r p k
      have := e _ _ (Sum.elim θ (ε • real s')) (Sum.elim r 0) (h.fibre p p' r r') (Sum.rec k fun a => C.smul_mem _ (C.smul_mem _ one))
      rw [show real (Sum.elim r (0 : κ' → ℝ)) = Sum.elim (real r) (0 : κ' → D) by ext (a | a) <;> simp [real]] at this
      have s : τ (star c * form M (real r) θ) = τ (form M θ (real r) * c) := by rw [← τ_star]; simp [h.star_form p]
      have u := eq_real (h.star_form p (real r) (real r))
      generalize τ (form M (real r) (real r)) = E at u ⊢
      simp [form_fibre, n, hc, hc', add_mul, s, u, hK] at this
      push_cast
      linarith
  intro κ _ M x p k
  simp only [Submodule.mem_sup, Submodule.mem_span_singleton, exists_exists_eq_and] at k
  choose θ k r e using k
  have left (y) : form M y x = form M y θ + form M y (real r) * c := by
    simp [form_apply, ← e, real, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  have right (y) : form M x y = form M θ y + star c * form M (real r) y := by rw [← h.star_form p, left]; simp [h.star_form p]
  have s : τ (star c * form M (real r) θ) = τ (form M θ (real r) * c) := by rw [← τ_star]; simp [h.star_form p]
  have l := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (τ (form M (real r) (real r)) * K)).const_add (τ (form M x x))
  rw [mul_zero, add_zero] at l
  refine ge_of_tendsto' l fun m => (key (1 / (m + 1)) (m + 1) κ M θ r p k).trans_eq ?_
  rw [left, right, right, eq_real (h.star_form p (real r) (real r))]
  simp [add_mul _ _ c, s]
  field_simp
  ring

theorem eq_zero {M} (p : P Bool M) (z : τ (M false false) = 0) : M false true = 0 := by
  refine h.separates _ fun M' p' => linear_eq_zero (y := τ (M true true) * τ (M' true true) / 2) fun t => ?_
  have := h.nonneg (h.fibre p p' (Pi.single true 1) (Pi.single false 1)) (Sum.elim (Pi.single false t) (Pi.single true 1))
  have e (r r' : Bool → ℝ) : (real (Sum.elim r r') : _ → D) = Sum.elim (real r) (real r') := by ext (a | a) <;> rfl
  have s : τ (M' true false * M true false) = τ (M false true * M' false true) := by rw [← τ_star]; simp [h.star_eq p, h.star_eq p']
  simp [e, form_fibre, form_single, z, s] at this
  linarith

theorem good : ∃ A, Definite A ∧ Good P A := by
  let S : Set D := {c | ∃ M, P Bool M ∧ M false true = c}
  have key (s : Finset D) (m : ↑s ⊆ insert 1 S) : ∃ C : Submodule ℝ D, Good P C ∧ 1 ∈ C ∧ (s : Set D) ⊆ C := by
    classical
    induction s using Finset.induction with
    | empty =>
      refine ⟨ℝ ∙ 1, fun κ _ M x p k => ?_, Submodule.mem_span_singleton_self _, by simp⟩
      choose r e using fun a => Submodule.mem_span_singleton.1 (k a)
      exact (funext e : real r = x) ▸ h.nonneg p r
    | insert c s _ e =>
      simp only [Finset.coe_insert, Set.insert_subset_iff] at m ⊢
      obtain ⟨C, g, one, k⟩ := e m.2
      obtain rfl | ⟨M, p, rfl⟩ := m.1
      · exact ⟨C, g, one, one, k⟩
      obtain z | z := (show 0 ≤ τ (M false false) by simpa [form_single] using h.nonneg p (Pi.single false 1)).eq_or_lt'
      · exact ⟨C, g, one, by simp [h.eq_zero p z], k⟩
      refine ⟨_, h.step (r' := Pi.single false √(τ (M false false))⁻¹) (s' := Pi.single true (√(τ (M false false))⁻¹)⁻¹) g one p ?_,
        Submodule.mem_sup_left one, Submodule.mem_sup_right ?_, fun x m => Submodule.mem_sup_left (k m)⟩
      · rw [form_single, Real.mul_self_sqrt (by positivity)]; simp [z.ne']
      · rw [form_single, inv_mul_cancel₀ (by positivity), one_smul]; exact Submodule.mem_span_singleton_self _
  have g : Good P (.span ℝ (insert 1 S)) := fun κ _ M x p k => by
    classical
    obtain ⟨s, m, k⟩ := Submodule.subset_span_finite_of_subset_span (R := ℝ) (s := insert 1 S) (t := Finset.univ.image x)
      (by simpa [Set.range_subset_iff] using k)
    obtain ⟨C, g, -, l⟩ := key s m
    exact g κ M x p fun a => Submodule.span_le.2 l (k (by simp))
  refine ⟨_, ⟨Submodule.subset_span (.inl rfl), fun c m => ?_, fun x z => h.separates x fun M p => z _ (Submodule.subset_span (.inr ⟨M, p, rfl⟩))⟩, g⟩
  by_contra! n
  suffices c = 0 by simp [this] at n
  refine h.separates c fun M p => ?_
  rw [h.eq_zero p, mul_zero, map_zero]
  have a : 0 ≤ τ (M false false) := by simpa [form_single] using h.nonneg p (Pi.single false 1)
  have b := g Bool M (cond · 0 c) p (Bool.rec m (zero_mem _))
  simp [form_apply] at b
  rw [eq_real (h.star_eq p false false)] at b
  simp at b
  nlinarith

end AreCuts

open scoped Quaternion RealInnerProductSpace in
theorem extend_nonneg (e : D →ₐ[ℝ] ℍ) (r : ∀ x, (e x).re = τ x) (h : ∀ x, 0 ≤ τ (form M x x)) (x : κ → ℍ) :
    0 ≤ (∑ a, ∑ b, star (x a) * e (M a b) * x b).re := by
  let S := LinearMap.range e.toLinearMap
  let o := stdOrthonormalBasis ℝ S
  let b := stdOrthonormalBasis ℝ ℍ
  have re (x z : ℍ) : ⟪x, z⟫ = (star x * z).re := by simp [Quaternion.inner_def]
  have adj (x m z : ℍ) : ⟪x, m * z⟫ = ⟪star m * x, z⟫ := by simp only [re, star_mul, star_star, mul_assoc]
  have (q : ℍ) : ∃ p, ∀ z ∈ S, ⟪z, e p⟫ = ⟪z, q⟫ := by
    obtain ⟨_, ⟨p, rfl⟩, w, k, rfl⟩ := S.exists_add_mem_mem_orthogonal q
    exact ⟨p, fun z m => by rw [inner_add_right, k z m, add_zero]; rfl⟩
  choose p k using this
  have one (x z : ℍ) (m : D) : τ (star (p x) * m * p z) = ∑ j, ⟪(o j).1, x⟫ * ⟪(o j).1, e m * z⟫ := by
    rw [← r, mul_assoc, map_mul, map_star_of_re r, ← re]
    refine (o.sum_inner_mul_inner ⟨_, p x, rfl⟩ ⟨_, m * p z, rfl⟩).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    obtain ⟨u, w⟩ := (o j).2
    change ⟪e _, (o j).1⟫ * ⟪(o j).1, e _⟫ = _
    rw [real_inner_comm, k _ _ (o j).2, map_mul, adj, adj, k z _ ⟨star m * u, by simp [← w, map_star_of_re r]⟩]
  have all (x z : ℍ) (m : D) : ∑ i, τ (star (p (x * b i)) * m * p (z * b i)) = Module.finrank ℝ S * (star x * e m * z).re := by
    have (j) (z : ℍ) : ∑ i, ⟪(o j).1, x * b i⟫ * ⟪(o j).1, z * b i⟫ = ⟪x, z⟫ := by
      have n : ⟪(o j).1, (o j).1⟫ = 1 := o.inner_eq_one j
      simp only [adj (o j).1, real_inner_comm (b _) (star z * _), b.sum_inner_mul_inner]
      refine .trans ?_ ((congrArg (⟪x, z⟫ * ·) n).trans (mul_one _))
      simp only [re]
      simp
      ring
    simp only [one, ← mul_assoc (e m)]
    rw [Finset.sum_comm, mul_assoc, ← re]
    simp [this]
  have n : 0 < Module.finrank ℝ S := Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, 1, rfl⟩, by simp⟩
  have s (f : κ → ℍ) : (∑ a, f a).re = ∑ a, (f a).re := map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) f _
  refine nonneg_of_mul_nonneg_right ((Finset.univ.sum_nonneg fun i _ => h fun a => p (x a * b i)).trans_eq ?_) (Nat.cast_pos.2 n)
  simp only [form_apply, map_sum, s, Finset.mul_sum, ← all]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

end QuaternionForms.Walls.Circles
