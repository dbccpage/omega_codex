import Gln.GaussianModel.Varieties.CycleClasses.Ring

noncomputable section

namespace GaussianVarieties.Λ
open Filter Topology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Germs
open GaussianCohomology
open scoped GaussianCohomology.ClassSpace GaussianCohomology.CorrespondenceSpace

variable {F F' R : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R]
  {X Y Z W : Variety Qbar} {S T U V : Blocks} [Embedded X S] [Embedded Y T] [Embedded Z U] [Embedded W V] {γ : Germs F R}
  (a a' : Λ X γ) (b b' : Λ Y γ) (c : Λ Z γ) (φ φ' : Λ (X.prod Y) γ) (ψ : Λ (Y.prod Z) γ) (f : Map Y X) [f.Linear] [f.Moderate] (g : Map Z Y) [g.Linear] [g.Moderate]

private theorem real {f g : ℕ → ℝ} {s t : ℝ} (a : Tendsto f γ.filter (𝓝 s)) (b : Tendsto g γ.filter (𝓝 t)) (h : ∀ i, f i = g i) : s = t :=
  tendsto_nhds_unique (a.congr h) b

@[simp] theorem pull_id : pull (.id X) a = a := (a.lim.pull _).unique a.lim (by simp)

@[simp] theorem pull_pull : pull g (pull f a) = pull (f.comp g) a := ((a.lim.pull f).pull g).unique (a.lim.pull _) (by simp)

@[simp] theorem push_id : push (.id X) a = a := (a.lim.push _).unique a.lim (by simp)

@[simp] theorem push_push : push f (push g c) = push (f.comp g) c := ((c.lim.push g).push f).unique (c.lim.push _) (by simp [smul_smul, div_mul_div_cancel₀])

@[simp] theorem chi_push : chi (push f b) = chi b := real (b.lim.push f).chi b.lim.chi fun i => by simp [div_mul_eq_mul_div, div_right_comm _ (T.volAt _)]

theorem push_pull_mul : push f (pull f a * b) = a * push f b := (((a.lim.pull f).mul b.lim).push f).unique (a.lim.mul (b.lim.push f)) (by simp [ClassSpace.push_pull_mul])

theorem dot_comm : dot a a' = dot a' a := by rw [dot_def, dot_def, mul_comm]

theorem dot_push : dot a (push f b) = dot (pull f a) b := by rw [dot_def, dot_def, ← push_pull_mul, chi_push]

@[simp] theorem box_mul_box : box a b * box a' b' = box (a * a') (b * b') := by simp only [box_def, map_mul, mul_mul_mul_comm]

@[simp] theorem chi_box : chi (box a b) = chi a * chi b := real (a.lim.box b.lim).chi (a.lim.chi.mul b.lim.chi) (by simp [mul_div_mul_comm])

@[simp] theorem box_dot_box : dot (box a b) (box a' b') = dot a a' * dot b b' := by simp [dot_def]

theorem comp_assoc (θ : Λ (Z.prod W) γ) : comp (comp θ ψ) φ = comp θ (comp ψ φ) :=
  ((θ.lim.comp ψ.lim).comp φ.lim).unique (θ.lim.comp (ψ.lim.comp φ.lim)) (by simp [smul_smul, mul_comm])

@[simp] theorem transpose_transpose : transpose (transpose φ) = φ := φ.lim.transpose.transpose.unique φ.lim (by simp)

@[simp] theorem transpose_comp : transpose (comp ψ φ) = comp (transpose φ) (transpose ψ) := (ψ.lim.comp φ.lim).transpose.unique (φ.lim.transpose.comp ψ.lim.transpose) (by simp)

@[simp] theorem transpose_box : transpose (box a b) = box b a := (a.lim.box b.lim).transpose.unique (b.lim.box a.lim) (by simp)

@[simp] theorem transpose_Δ : transpose (Δ X γ) = Δ X γ := LimCl.Δ.transpose.unique .Δ (by simp)

@[simp] theorem app_comp : app (comp ψ φ) a = app ψ (app φ a) := ((ψ.lim.comp φ.lim).app a.lim).unique (ψ.lim.app (φ.lim.app a.lim)) (by simp [smul_smul, mul_comm])

@[simp] theorem app_mult : app (mult a) a' = a * a' := (a.lim.mult.app a'.lim).unique (a.lim.mul a'.lim) (by simp)

@[simp] theorem app_Δ : app (Δ X γ) a = a := by simp [Δ]

@[simp] theorem comp_Δ : comp φ (Δ X γ) = φ := (φ.lim.comp .Δ).unique φ.lim (by simp)

@[simp] theorem Δ_comp : comp (Δ Y γ) φ = φ := (LimCl.Δ.comp φ.lim).unique φ.lim (by simp)

@[simp] theorem app_box : app (box a b) a' = dot a a' • b := ((a.lim.box b.lim).app a'.lim).unique (b.lim.smul (a.lim.dot a'.lim)) (by simp [smul_smul, inv_mul_eq_div])

@[simp] theorem comp_box : comp ψ (box a b) = box a (app ψ b) := (ψ.lim.comp (a.lim.box b.lim)).unique (a.lim.box (ψ.lim.app b.lim)) (by simp)

theorem dot_box : dot φ (box a b) = dot (app φ a) b := by rw [app_def, dot_comm _ b, dot_push, dot_def, dot_def, box_def]; congr 1; ring

@[simp] theorem Δ_dot (φ : Λ (X.prod X) γ) : dot (Δ X γ) φ = trace φ := by rw [Δ, mult, dot_comm, dot_push, dot_def, mul_one, trace_def]

theorem comp_dot (θ : Λ (X.prod Z) γ) : dot (comp ψ φ) θ = dot φ (comp (transpose ψ) θ) :=
  real ((ψ.lim.comp φ.lim).dot θ.lim) (φ.lim.dot (ψ.lim.transpose.comp θ.lim)) fun i => by simp [CorrespondenceSpace.comp_dot]; ring

theorem comp_dot' (θ : Λ (X.prod Z) γ) : dot (comp ψ φ) θ = dot ψ (comp θ (transpose φ)) :=
  real ((ψ.lim.comp φ.lim).dot θ.lim) (ψ.lim.dot (θ.lim.comp φ.lim.transpose)) fun i => by simp [CorrespondenceSpace.comp_dot']; ring

theorem dot_eq_trace : dot φ φ' = trace (comp (transpose φ) φ') := by rw [← Δ_dot, ← comp_dot, comp_Δ]

theorem trace_comm (ψ : Λ (Y.prod X) γ) : trace (comp ψ φ) = trace (comp φ ψ) :=
  real (ψ.lim.comp φ.lim).trace (φ.lim.comp ψ.lim).trace fun i => by simp [CorrespondenceSpace.trace_comm (φ.lift i)]; ring

def tensor (α : Λ (Z.prod W) γ) : Λ ((X.prod Z).prod (Y.prod W)) γ := pull ((X.fst Z).prodMap (Y.fst W)) φ * pull ((X.snd Z).prodMap (Y.snd W)) α

theorem app_tensor (α : Λ (Z.prod W) γ) (θ : Λ (X.prod Z) γ) : app (tensor φ α) θ = comp α (comp θ (transpose φ)) :=
  (((φ.lim.pull _).mul (α.lim.pull _)).app θ.lim).unique (α.lim.comp (θ.lim.comp φ.lim.transpose)) fun i => by
    rw [← CorrespondenceSpace.tensor_def, CorrespondenceSpace.app_tensor]; simp [smul_smul]

theorem tendsto_trace {f : ℕ → Module.End ℝ (ClassSpace X R)} {g : Module.End ℝ (Λ X γ)} (h : ∀ a : Λ X γ, γ.LimCl (fun i => f i (a.lift i)) (g a)) :
    Tendsto (fun i => LinearMap.trace ℝ _ (f i)) γ.filter (𝓝 (LinearMap.trace ℝ _ g)) := by
  let b := Module.finBasis ℝ (Λ X γ)
  have k (g) : LinearMap.trace ℝ _ g = ∑ j, b.coord j (g (b j)) := by simp [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, LinearMap.toMatrix_apply]
  rw [k]
  exact (tendsto_finsetSum _ fun j _ => ((b.coord j).continuous_of_finiteDimensional.tendsto _).comp (h (b j))).congr fun i =>
    (k ((frame X γ (γ.n i)).conj (f i))).symm.trans (LinearMap.trace_conj' ..)

end GaussianVarieties.Λ
