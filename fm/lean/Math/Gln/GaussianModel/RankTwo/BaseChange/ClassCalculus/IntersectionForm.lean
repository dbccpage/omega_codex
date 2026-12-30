import Gln.GaussianModel.RankTwo.BaseChange.Classes

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
open scoped RealInnerProductSpace

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {J : Type*} (α β γ : S.SystemClass₂) (t : ℝ)

theorem dot_comm : dot α β = dot β α := by simp only [dot, real_inner_comm α.2]; ring

theorem dot_self : dot α α = 2 * (α.1 0 * α.1 1 - ‖α.2‖ ^ 2) := by simp only [dot, real_inner_self_eq_norm_sq]; ring

@[simp] theorem dot_add_right : dot γ (α + β) = dot γ α + dot γ β := by simp [dot, inner_add_right]; ring
@[simp] theorem dot_smul_right : dot γ (t • α) = t * dot γ α := by simp [dot, inner_smul_right]; ring

@[fun_prop] theorem _root_.Continuous.dot [TopologicalSpace J] {f g : J → S.SystemClass₂} (a : Continuous f) (b : Continuous g) : Continuous fun j => dot (f j) (g j) := by
  unfold Surf.dot; fun_prop

theorem _root_.Filter.Tendsto.dot {l : Filter J} {f g : J → S.SystemClass₂} {α β} (a : Tendsto f l (𝓝 α)) (b : Tendsto g l (𝓝 β)) :
    Tendsto (fun j => dot (f j) (g j)) l (𝓝 (dot α β)) := ((continuous_fst.dot continuous_snd).tendsto (α, β)).comp (a.prodMk_nhds b)

def dotL : S.SystemClass₂ →L[ℝ] ℝ := ⟨⟨⟨dot γ, by simp⟩, by simp⟩, continuous_const.dot continuous_id⟩

@[simp] theorem dotL_apply : dotL γ α = dot γ α := rfl
@[simp] theorem dot_zero_right : dot γ 0 = 0 := map_zero (dotL γ)
@[simp] theorem dot_neg_right : dot γ (-α) = -dot γ α := map_neg (dotL γ) _
@[simp] theorem dot_sub_right : dot γ (α - β) = dot γ α - dot γ β := map_sub (dotL γ) ..
@[simp] theorem dot_sum_right (s : Finset J) (f : J → S.SystemClass₂) : dot γ (∑ j ∈ s, f j) = ∑ j ∈ s, dot γ (f j) := map_sum (dotL γ) ..
@[simp] theorem dot_add_left : dot (α + β) γ = dot α γ + dot β γ := by simp only [dot_comm _ γ, dot_add_right]
@[simp] theorem dot_smul_left : dot (t • α) γ = t * dot α γ := by simp only [dot_comm _ γ, dot_smul_right]
@[simp] theorem dot_zero_left : dot 0 γ = 0 := by rw [dot_comm, dot_zero_right]
@[simp] theorem dot_neg_left : dot (-α) γ = -dot α γ := by simp only [dot_comm _ γ, dot_neg_right]
@[simp] theorem dot_sub_left : dot (α - β) γ = dot α γ - dot β γ := by simp only [dot_comm _ γ, dot_sub_right]
@[simp] theorem dot_sum_left (s : Finset J) (f : J → S.SystemClass₂) : dot (∑ j ∈ s, f j) γ = ∑ j ∈ s, dot (f j) γ := by simp only [dot_comm _ γ, dot_sum_right]

@[simp] theorem dot_rulings_left (a : Fin 2 → ℝ) : dot (a, 0) α = a 0 * α.1 1 + a 1 * α.1 0 := by simp [dot]
@[simp] theorem dot_rulings_right (a : Fin 2 → ℝ) : dot α (a, 0) = a 0 * α.1 1 + a 1 * α.1 0 := by rw [dot_comm, dot_rulings_left]
theorem dot_prim_left (D : S.Prim) : dot (0, D) α = -2 * ⟪D, α.2⟫ := by simp [dot]
theorem dot_prim_right (D : S.Prim) : dot α (0, D) = -2 * ⟪α.2, D⟫ := by simp [dot]

theorem abs_dot_le : |dot α β| ≤ 4 * (‖α‖ * ‖β‖) := by
  have h i j : |α.1 i * β.1 j| ≤ ‖α‖ * ‖β‖ := by
    rw [abs_mul]; gcongr <;> exact (norm_le_pi_norm (G := fun _ => ℝ) _ _).trans (norm_fst_le _)
  have p : |⟪α.2, β.2⟫| ≤ ‖α‖ * ‖β‖ := (abs_real_inner_le_norm ..).trans (by gcongr <;> exact norm_snd_le _)
  have a := h 0 1
  have b := h 1 0
  rw [abs_le] at a b p ⊢
  unfold dot; constructor <;> linarith

variable (S) in
def proj : S.V.family.Cl →ₗ[ℝ] S.SystemClass₂ := .prod (.pi S.V.family.degree) S.primitive.proj

@[simp] theorem proj_fst (ξ i) : (S.proj ξ).1 i = S.V.family.degree i ξ := rfl

@[simp] theorem proj_cls (X) : S.proj (S.V.family.cls fun _ => X) = S.cls X := Prod.ext rfl (S.primitive.proj_cls X)

theorem dot_cls_proj (X ξ) : dot (S.cls X) (S.proj ξ) = S.V.family.inter ((S.V.family.cls fun _ => X) * ξ) := (S.primitive.inter_proj X ξ).symm

theorem inter_le_dot_proj (ξ : S.V.family.Cl) : S.V.family.inter (ξ * ξ) ≤ dot (S.proj ξ) (S.proj ξ) := (S.primitive.sq_le ξ).trans (dot_self (S.proj ξ)).ge

@[elab_as_elim] theorem Prim.induction {P : S.Prim → Prop} (closed : IsClosed {D | P D}) (of : ∀ X, P (S.cls X).2) (add : ∀ D D', P D → P D' → P (D + D'))
    (smul : ∀ (t : ℝ) D, P D → P (t • D)) (D) : P D := by
  have m : D ∈ (Submodule.span ℝ (.range fun X => (S.cls X).2)).topologicalClosure := S.primitive.dense.ge trivial
  refine closure_minimal (fun D m => ?_) closed m
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨X, rfl⟩ := m; exact of X
  | zero => simpa using smul 0 _ (of 1)
  | add _ _ _ _ a b => exact add _ _ a b
  | smul t _ _ a => exact smul t _ a

theorem Prim.ext {D D' : S.Prim} (h : ∀ X, ⟪(S.cls X).2, D⟫ = ⟪(S.cls X).2, D'⟫) : D = D' := ext_inner_left ℝ fun v =>
  Prim.induction (isClosed_eq (by fun_prop) (by fun_prop)) h (by simp +contextual [inner_add_left]) (by simp +contextual [inner_smul_left]) v

variable {α β} in
theorem ext_dot (d : α.1 = β.1) (h : ∀ X, dot (S.cls X) α = dot (S.cls X) β) : α = β := Prod.ext d (Prim.ext fun X => by simpa [dot, d] using h X)

@[simp] theorem proj_ruling (i) : S.proj (S.V.family.ruling i) = (Pi.single i 1, 0) := by
  refine ext_dot (funext fun j => by simp [Varieties.degree_ruling, Pi.single_apply]) fun X => ?_
  rw [dot_cls_proj, mul_comm, ← Varieties.dot_apply, Varieties.dot_ruling]
  fin_cases i <;> simp [cls, degrees]

end RankTwoForms.Surf
