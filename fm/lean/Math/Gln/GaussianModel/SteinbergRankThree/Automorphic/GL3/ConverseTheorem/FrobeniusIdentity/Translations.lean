import Mathlib

noncomputable section
namespace AutomorphicGLn.Converse.Frobenius
open Polynomial Filter

abbrev TranslationCombination := AddMonoidAlgebra ℂ ℝ

def δ (y : ℝ) : TranslationCombination := .of ℂ ℝ (.ofAdd y)

@[simp] theorem δ_zero : δ 0 = 1 := map_one _

theorem δ_add (x y : ℝ) : δ (x + y) = δ x * δ y := map_mul (AddMonoidAlgebra.of ℂ ℝ) _ _

def act : TranslationCombination →ₐ[ℂ] Module.End ℂ (ℝ → ℂ) :=
  AddMonoidAlgebra.lift ℂ _ ℝ
    { toFun y := LinearMap.funLeft ℂ ℂ (· + y.toAdd)
      map_one' := LinearMap.ext fun f => funext fun x => by simp
      map_mul' a b := LinearMap.ext fun f => funext fun x => by simp [add_assoc] }

variable {ρ c c' κ κ' : ℝ} {f h : ℝ → ℂ} {P Q : ℂ[X]} {α : ℂ}

@[simp] theorem act_δ (y : ℝ) (f : ℝ → ℂ) : act (δ y) f = fun x => f (x + y) := by
  rw [act, δ, AddMonoidAlgebra.lift_of]; rfl

theorem act_mul (a b : TranslationCombination) (f : ℝ → ℂ) : act (a * b) f = act a (act b f) := by rw [map_mul]; rfl

theorem TranslationCombination.induction {p : TranslationCombination → Prop} (a : TranslationCombination) (of : ∀ y, p (δ y)) (add : ∀ a b, p a → p b → p (a + b))
    (smul : ∀ (c : ℂ) a, p a → p (c • a)) : p a := AddMonoidAlgebra.induction_on a of add smul

theorem act_mem_of {W : Submodule ℂ (ℝ → ℂ)} (H : ∀ y, (fun x => f (x + y)) ∈ W) (a : TranslationCombination) : act a f ∈ W := by
  induction a using TranslationCombination.induction with
  | of y => simpa using H y
  | add a b ha hb => simpa using W.add_mem ha hb
  | smul c a ha => simpa using W.smul_mem c ha

theorem measurable_act (H : Measurable f) (a : TranslationCombination) : Measurable (act a f) := by
  induction a using TranslationCombination.induction with
  | of y => rw [act_δ]; fun_prop
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | smul c a ha => rw [map_smul]; exact ha.const_smul c

def Bd (ρ c : ℝ) (f : ℝ → ℂ) : Prop := ∀ x, ‖f x‖ ≤ c * ρ ^ x

theorem Bd.nonneg (H : Bd ρ c f) : 0 ≤ c := by simpa using (norm_nonneg _).trans (H 0)

theorem Bd.add (H : Bd ρ c f) (H' : Bd ρ c' h) : Bd ρ (c + c') (f + h) := fun x => by
  rw [add_mul]; exact norm_add_le_of_le (H x) (H' x)

theorem Bd.sub (H : Bd ρ c f) (H' : Bd ρ c' h) : Bd ρ (c + c') (f - h) := fun x => by
  rw [add_mul]; exact norm_sub_le_of_le (H x) (H' x)

theorem Bd.mono (H : Bd ρ c f) (hρ : 0 < ρ) (le : c ≤ c') : Bd ρ c' f := fun x => by grw [H x, le]

def slow (ρ : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ∃ c, Bd ρ c f}
  zero_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  smul_mem' z _ := fun ⟨c, a⟩ => ⟨‖z‖ * c, fun x => by grw [Pi.smul_apply, norm_smul, a x, mul_assoc]⟩

theorem act_mem (hρ : 0 < ρ) (H : f ∈ slow ρ) (a : TranslationCombination) : act a f ∈ slow ρ :=
  let ⟨c, H⟩ := H
  act_mem_of (W := slow ρ) (fun y => ⟨c * ρ ^ y, fun x => (H _).trans_eq (by rw [Real.rpow_add hρ]; ring)⟩) a

theorem exists_least (hρ : 0 < ρ) (H : f ∈ slow ρ) : ∃ c, IsLeast {c | Bd ρ c f} c := by
  refine ⟨sInf {c | Bd ρ c f}, fun x => ?_, fun c hc => csInf_le ⟨0, fun _ => Bd.nonneg⟩ hc⟩
  rw [← div_le_iff₀ (by positivity)]
  exact le_csInf H fun c hc => (div_le_iff₀ (by positivity)).2 (hc x)

theorem exists_solution (hρ : 0 < ρ) {y : ℝ} (lt : ‖α‖ * ρ ^ y < 1) (H : f ∈ slow ρ) :
    ∃ h ∈ slow ρ, ∀ x, h x = f x + α * h (x + y) := by
  obtain ⟨c, H⟩ := H
  have le (x : ℝ) (n : ℕ) : ‖α ^ n * f (x + y * n)‖ ≤ (‖α‖ * ρ ^ y) ^ n * c * ρ ^ x := by
    grw [norm_mul, H _, Real.rpow_add hρ, Real.rpow_mul_natCast hρ.le, norm_pow]; exact le_of_eq (by ring)
  have S (x : ℝ) := ((hasSum_geometric_of_lt_one (by positivity) lt).mul_right c).mul_right (ρ ^ x)
  refine ⟨fun x => ∑' n : ℕ, α ^ n * f (x + y * n), ⟨_, fun x => tsum_of_norm_bounded (S x) (le x)⟩, fun x => ?_⟩
  beta_reduce
  rw [((S x).summable.of_norm_bounded (le x)).tsum_eq_zero_add, ← tsum_mul_left]
  exact congrArg₂ _ (by simp) (tsum_congr fun n => by push_cast; ring_nf)

def op : ℂ[X] →ₐ[ℂ] Module.End ℂ (ℝ → ℂ) := act.comp (aeval (δ 1))

theorem op_mul (P Q : ℂ[X]) (f : ℝ → ℂ) : op (P * Q) f = op P (op Q f) := by rw [map_mul]; rfl

@[simp] theorem op_X (f : ℝ → ℂ) : op X f = fun x => f (x + 1) := by simp [op]

@[simp] theorem op_C (α : ℂ) (f : ℝ → ℂ) : op (C α) f = α • f := LinearMap.congr_fun (op.commutes α) f

theorem op_linear (α : ℂ) (f : ℝ → ℂ) (x : ℝ) : op (X - C α) f x = f (x + 1) - α * f x := by simp

theorem op_monomial (j : ℕ) (α : ℂ) (f : ℝ → ℂ) (x : ℝ) : op (monomial j α) f x = α * f (x + j) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih => rw [← monomial_mul_X, op_mul, ih]; simp [add_assoc]

structure Inverts (ρ κ : ℝ) (P : ℂ[X]) : Prop where
  onto : ∀ f ∈ slow ρ, ∃ h ∈ slow ρ, op P h = f
  bound {h : ℝ → ℂ} {c : ℝ} : h ∈ slow ρ → Bd ρ c (op P h) → Bd ρ (κ * c) h

theorem Inverts.mono (H : Inverts ρ κ P) (hρ : 0 < ρ) (le : κ ≤ κ') : Inverts ρ κ' P :=
  ⟨H.1, fun a b => (H.2 a b).mono hρ (mul_le_mul_of_nonneg_right le b.nonneg)⟩

theorem Inverts.mul (H : Inverts ρ κ P) (H' : Inverts ρ κ' Q) (hρ : 0 < ρ) : Inverts ρ (κ' * κ) (P * Q) where
  onto f hf := by
    obtain ⟨u, hu, rfl⟩ := H.onto f hf
    obtain ⟨v, hv, rfl⟩ := H'.onto u hu
    exact ⟨v, hv, op_mul ..⟩
  bound a b := by rw [op_mul] at b; rw [mul_assoc]; exact H'.bound a (H.bound (act_mem hρ a _) b)

theorem inverts_C (ne : α ≠ 0) : Inverts ρ ‖α‖⁻¹ (C α) where
  onto f hf := ⟨α⁻¹ • f, Submodule.smul_mem _ _ hf, by rw [op_C, smul_inv_smul₀ ne]⟩
  bound _ b x := by rw [mul_assoc, le_inv_mul_iff₀ (norm_pos_iff.2 ne)]; simpa using b x

theorem inverts_linear (hρ : 0 < ρ) (ne : ‖α‖ ≠ ρ) : Inverts ρ |ρ - ‖α‖|⁻¹ (X - C α) where
  onto f hf := by
    obtain lt | lt := ne.lt_or_gt
    · obtain ⟨h, m, e⟩ := exists_solution hρ (α := α) (y := -1)
        (by rwa [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_one hρ]) (act_mem hρ hf (δ (-1)))
      exact ⟨h, m, funext fun x => by rw [op_linear, e (x + 1)]; simp⟩
    · have : α ≠ 0 := norm_pos_iff.1 (hρ.trans lt)
      obtain ⟨h, m, e⟩ := exists_solution hρ (α := α⁻¹) (y := 1)
        (by rwa [Real.rpow_one, norm_inv, inv_mul_lt_one₀ (hρ.trans lt)]) (Submodule.smul_mem _ (-α⁻¹) hf)
      exact ⟨h, m, funext fun x => by rw [op_linear, e x]; simp [mul_add, this]⟩
  bound {h c} a b := by
    obtain ⟨S, hS, least⟩ := exists_least hρ a
    simp only [Bd, op_linear] at b
    refine Bd.mono hS hρ ((le_inv_mul_iff₀ (abs_sub_pos.2 ne.symm)).2 ?_)
    obtain lt | lt := ne.lt_or_gt
    · have : S ≤ (c + ‖α‖ * S) / ρ := least fun x => by
        obtain ⟨x, rfl⟩ := add_right_surjective (1 : ℝ) x
        beta_reduce
        grw [norm_le_norm_sub_add _ (α * h x), b x, norm_mul, hS x, Real.rpow_add_one hρ.ne']
        exact le_of_eq (by field_simp)
      rw [le_div_iff₀ hρ] at this; rw [abs_of_pos (sub_pos.2 lt)]; linarith
    · have : S ≤ (c + ρ * S) / ‖α‖ := least fun x => by
        rw [div_mul_eq_mul_div, le_div_iff₀' (hρ.trans lt), ← norm_mul]
        grw [norm_le_norm_add_norm_sub (h (x + 1)), b x, hS (x + 1), Real.rpow_add_one hρ.ne']
        exact le_of_eq (by ring)
      rw [le_div_iff₀ (hρ.trans lt)] at this; rw [abs_of_neg (sub_neg.2 lt)]; linarith

theorem inverts_of_roots (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) {j K : ℕ} (hj : 1 ≤ ‖P.coeff j‖) (hK : P.natDegree ≤ K)
    (far : ∀ α ∈ P.roots, η ≤ |ρ - ‖α‖|) : Inverts ρ ((1 + (1 + ρ) / η) ^ K) P := by
  have ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun e => by norm_num [e] at hj
  have key (l : Multiset ℂ) (far : ∀ α ∈ l, η ≤ |ρ - ‖α‖|) : ∃ κ ≥ 0, Inverts ρ κ (C P.leadingCoeff * (l.map (X - C ·)).prod) ∧
      ∀ j, κ * ‖(C P.leadingCoeff * (l.map (X - C ·)).prod).coeff j‖ ≤ (1 + (1 + ρ) / η) ^ l.card := by
    induction l using Multiset.induction with
    | empty =>
      refine ⟨‖P.leadingCoeff‖⁻¹, by positivity, by simpa using inverts_C ne, fun j => ?_⟩
      cases j <;> simp [inv_mul_le_one]
    | cons α l ih =>
      rw [Multiset.forall_mem_cons] at far
      obtain ⟨κ, pos, I, le⟩ := ih far.2
      have d := hη.trans_le far.1
      rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, Multiset.card_cons]
      generalize C P.leadingCoeff * _ = Q at I le ⊢
      refine ⟨κ * |ρ - ‖α‖|⁻¹, by positivity, (inverts_linear hρ (abs_sub_pos.1 d).symm).mul I hρ, fun j => ?_⟩
      have le' : κ * ‖(X * Q).coeff j‖ ≤ (1 + (1 + ρ) / η) ^ l.card := by
        cases j
        · rw [coeff_X_mul_zero, norm_zero, mul_zero]; positivity
        · rw [coeff_X_mul]; exact le _
      have : (1 + ‖α‖) / |ρ - ‖α‖| ≤ 1 + (1 + ρ) / η := by
        grw [far.1]
        rw [one_add_div d.ne']; gcongr ?_ / _; linarith [neg_abs_le (ρ - ‖α‖)]
      calc _ ≤ (κ * ‖(X * Q).coeff j‖ + ‖α‖ * (κ * ‖Q.coeff j‖)) / |ρ - ‖α‖| := by
            grw [sub_mul, coeff_sub, coeff_C_mul, norm_sub_le, norm_mul]; exact le_of_eq (by ring)
        _ ≤ (1 + (1 + ρ) / η) ^ l.card * ((1 + ‖α‖) / |ρ - ‖α‖|) := by grw [le', le j]; exact le_of_eq (by ring)
        _ ≤ _ := by grw [this, pow_succ]
  obtain ⟨κ, pos, I, le⟩ := key _ far
  rw [← (IsAlgClosed.splits P).eq_prod_roots] at I le
  exact I.mono hρ (((le_mul_of_one_le_right pos hj).trans (le j)).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (P.card_roots'.trans hK)))

end AutomorphicGLn.Converse.Frobenius
