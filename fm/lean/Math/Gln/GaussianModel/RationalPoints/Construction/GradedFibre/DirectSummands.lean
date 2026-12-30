import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open MeasureTheory Finset GaussianFoundations.Flag
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P Γ Γ' : Type*} [Fintype P] [AddCommGroup Γ] [AddCommGroup Γ']

section
variable {β : P → Type*} [∀ a, Lattice (β a)] [∀ a, BoundedOrder (β a)] [∀ a, RankLattice (β a)]
  {y z : Flag α} {y' z' : ∀ a, Flag (β a)} {w : P → ℝ} (pos : ∀ a, 0 ≤ w a) (h : ∀ s t, rk (y s ⊓ z t) = ∑ a, w a * rk (y' a s ⊓ z' a t))
include pos h

theorem integral_of_ranks {f : ℝ × ℝ → ℝ} (i : ∀ a, Integrable f (joint (y' a) (z' a))) :
    ∫ p, f p ∂joint y z = ∑ a, w a * ∫ p, f p ∂joint (y' a) (z' a) := by
  have : joint y z = ∑ a, (w a).toNNReal • joint (y' a) (z' a) := joint_eq _ _ fun s t => by
    rw [h, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
    exact sum_congr rfl fun a _ => by rw [← measureReal_def, measureReal_nnreal_smul_apply, joint_quadrant, Real.coe_toNNReal _ (pos a)]
  rw [this, integral_finsetSum_measure fun a _ => (i a).smul_measure_nnreal]
  simp [NNReal.smul_def, pos]

theorem pair_of_ranks : pair y z = ∑ a, w a * pair (y' a) (z' a) := integral_of_ranks pos h fun _ => integrable_mul ..

theorem d2_of_ranks : d2 y z ^ 2 = ∑ a, w a * d2 (y' a) (z' a) ^ 2 := by
  simp only [d2_sq_eq_integral]; exact integral_of_ranks pos h fun _ => (memLp_sub ..).integrable_sq
end

variable (α P) in
structure Summands where
  part : P → α
  sup_eq : univ.sup part = ⊤
  sum_rk : ∑ a, rk (part a) = rk (⊤ : α)

theorem rk_sup_le_sum {ι : Type*} (s : Finset ι) (X : ι → α) : rk (s.sup X) ≤ ∑ a ∈ s, rk (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h => rw [sup_cons, sum_cons]; linarith [rk_sup_le (X a) (s.sup X)]

namespace Summands
instance : CoeFun (Summands α P) fun _ => P → α := ⟨part⟩
variable (H : Summands α P) (f : P → ℝ)

theorem rk_sup (s : Finset P) : rk (s.sup H) = ∑ a ∈ s, rk (H a) := by
  classical
  have := rk_sup_le (s.sup H) (sᶜ.sup H)
  rw [← sup_union, union_compl, H.sup_eq, ← H.sum_rk, ← sum_add_sum_compl s] at this
  linarith [rk_sup_le_sum s H, rk_sup_le_sum sᶜ H]

theorem sup_inter [DecidableEq P] (s t : Finset P) : s.sup H ⊓ t.sup H = (s ∩ t).sup H := by
  refine (eq_of_le_of_rk_le (le_inf (sup_mono inter_subset_left) (sup_mono inter_subset_right)) ?_).symm
  have := rk_sup_add_inf (s.sup H) (t.sup H)
  simp only [← sup_union, rk_sup] at this ⊢
  linarith [sum_union_inter (s₁ := s) (s₂ := t) (f := fun a => rk (H a))]

theorem exists_label : ∃ y : Flag α, (∀ u, y u = Finset.sup {a | u ≤ f a} H) ∧
    ∀ g : ℝ → ℝ, Measurable g → ∫ x, g x ∂y.law = ∑ a, rk (H a) * g (f a) := by
  let _ : MeasurableSpace P := ⊤
  let μ : Measure P := ∑ a, (rk (H a)).toNNReal • .dirac a
  have e (a) : μ.real {a} = rk (H a) := by classical simp [μ, measureReal_def, Pi.single_apply]
  have m (s : Finset P) : μ.real s = rk (s.sup H) := by simp [← sum_measureReal_singleton, e, rk_sup]
  refine ⟨ofVar (P := μ) (X := f) (fun u => Finset.sup {a | u ≤ f a} H) (fun s t l => sup_mono (by intro; simpa using l.trans)) .of_discrete
    (by simpa [H.sup_eq] using m univ) fun t => by simp [← m], fun _ => rfl, fun g h => ?_⟩
  erw [law_ofVar]
  rw [integral_map .of_discrete h.aestronglyMeasurable, integral_fintype .of_finite]
  simp [e]

def label : Flag α := (H.exists_label f).choose

theorem label_apply (u) : H.label f u = Finset.sup {a | u ≤ f a} H := (H.exists_label f).choose_spec.1 u

theorem integral_label {g : ℝ → ℝ} (m : Measurable g) : ∫ x, g x ∂(H.label f).law = ∑ a, rk (H a) * g (f a) :=
  (H.exists_label f).choose_spec.2 g m

theorem mean_label : (H.label f).mean = ∑ a, rk (H a) * f a := H.integral_label f measurable_id

theorem norm_label : ‖H.label f‖ ^ 2 = ∑ a, rk (H a) * f a ^ 2 := by rw [norm_sq, H.integral_label f (by fun_prop)]

def gap (F : Flag α) (f : P → ℝ) : ℝ := -pair F (H.label f) - pair F (H.label (-f))

def Splits {T : Type*} [DecidableEq T] (g : P → T) (X : α) : Prop := X ≤ univ.sup fun a => X ⊓ Finset.sup {b | g b = g a} H

end Summands

variable (α Γ) in
structure Action where
  map : Γ → Flag.Map α α
  zero (X) : map 0 X = X
  add (a b X) : map (a + b) X = map a (map b X)
  rk_eq (a X) : rk (map a X) = rk X

namespace Action
instance : CoeFun (Action α Γ) fun _ => Γ → Flag.Map α α := ⟨map⟩
attribute [simp] zero rk_eq
variable (τ : Action α Γ) (a b : Γ) (F G : Flag α)

theorem isEmb : (τ a).IsEmb := ⟨⟨τ.rk_eq a⟩, fun X Y => eq_of_le_of_rk_le (Map.inf_le ..) <| by
  simpa [← add] using rk_mono ((τ (-a)).inf_le (τ a X) (τ a Y))⟩

@[simps] def comp (φ : Γ' →+ Γ) : Action α Γ' := ⟨fun a => τ (φ a), by simp, by simp [add], by simp⟩

def between {A B : α} (hA : ∀ a, τ a A = A) (hB : ∀ a, τ a B = B) : Action (Between A B) Γ where
  map a := .ofRk (fun X => ⟨τ a X.1, by simpa [(τ.isEmb a).inf, hA, hB] using (τ a).mono X.ge, ((τ a).mono X.le).trans (hB a).le⟩)
    (fun _ _ h => (τ a).mono h) (Between.ext (hB a)) (by simp [Between.rk_def])
  zero _ := Between.ext (τ.zero _)
  add _ _ _ := Between.ext (τ.add ..)
  rk_eq a X := congrArg (· - _) (τ.rk_eq a X.1)

@[simp] theorem val_between {A B : α} (hA hB) (X : Between A B) : (τ.between hA hB a X).1 = τ a X.1 := rfl

@[simp] theorem map_zero : F.map (τ 0) = F := by ext; simp
theorem map_add : F.map (τ (a + b)) = (F.map (τ b)).map (τ a) := by ext; simp [add]
@[simp] theorem d2_map : d2 (F.map (τ a)) (G.map (τ a)) = d2 F G := (τ.isEmb a).d2 F G

def moves : ℝ := d2 (F.map (τ a)) F

end Action

def bits {R : ℕ} : (Fin R → ZMod 2) →+ (Fin R → ZMod 2) →+ Equiv.Perm (Fin R) → ZMod 2 :=
  .mk' (fun a => .mk' (fun b π => ∑ i, a i * b (π i)) fun _ _ => by ext; simp [mul_add, sum_add_distrib])
    fun _ _ => AddMonoidHom.ext fun _ => by ext; simp [add_mul, sum_add_distrib]

theorem bits_apply {R : ℕ} (a b : Fin R → ZMod 2) (π) : bits a b π = ∑ i, a i * b (π i) := rfl

end GaussianFoundations.Points.Construction.Recording
