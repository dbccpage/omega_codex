import Gln.GaussianModel.SteinbergRankThree.Frames.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Defs

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E α : Profile G} {N A : Ω.Sub Unit} {X Y : Sys Ω} {ε δ w w' : ℝ} {t : Finset Φ}

theorem Has.narrow (h : v.Has ε w' α X) (c : v.Corrects) (p : 0 < w) (f : S.bound * α.peak ≤ w) (l : w ≤ w') : v.Has ε w α X := by
  obtain rfl | l := l.eq_or_lt
  · exact h
  refine ⟨h.over, h.ne_zero, fun δ d => ?_⟩
  obtain ⟨T', m', rfl, f', i⟩ := h.into ((ε + δ) / 2) (by linarith)
  obtain ⟨T, m, rfl⟩ := v.exists_frame p
  have f : S.Fits T α := ⟨v.subset m, f'.small, f⟩
  exact ⟨T, m, rfl, f, ((c.widen m m' f h.ne_zero l ((δ - ε) / 2) (by linarith)).trans i).mono (by linarith)⟩

namespace Symmetries
variable (R : v.Symmetries Φ) (φ χ : Φ)

theorem scale_pos : 0 < (R.scaling φ).scale := (R.scaling φ).scale_pos

theorem app_mul (α : Profile G) : (R.scaling (φ * χ)).app α = (R.scaling χ).app ((R.scaling φ).app α) := by
  ext u
  have : (R.scaling (φ * χ)).aut.symm u = (R.scaling φ).aut.symm ((R.scaling χ).aut.symm u) := by
    rw [ContinuousMulEquiv.symm_apply_eq, R.aut_mul]; simp
  simp [R.scale_mul, this]; ring

theorem app_Fr (s) (α : Profile G) : (R.scaling (R.Fr s)).app α = exp s • α := by
  ext u
  have : (R.scaling (R.Fr s)).aut.symm u = u := by rw [ContinuousMulEquiv.symm_apply_eq, R.aut_Fr]
  simp [R.scale_Fr, this, (exp_pos s).le]

@[simp] theorem Fr_zero : R.Fr 0 = 1 := by simpa using R.Fr_add 0 0

@[simp] theorem app_one (α : Profile G) : (R.scaling 1).app α = α := by simpa using R.app_Fr 0 α

@[simp] theorem scale_one : (R.scaling 1).scale = 1 := by simpa using R.scale_Fr 0

theorem scale_Fr_mul (s) : (R.scaling (R.Fr s * φ)).scale = exp s * (R.scaling φ).scale := by rw [R.scale_mul, R.scale_Fr]

theorem app_Fr_mul (s) (α : Profile G) : (R.scaling (R.Fr s * φ)).app α = exp s • (R.scaling φ).app α := by
  rw [R.app_mul, R.app_Fr, Scaling.app_smul]

theorem app_ne_zero (n : α ≠ 0) : (R.scaling φ).app α ≠ 0 := fun e => n ((R.scaling φ).app_bijective.1 (by simpa using e))

theorem thin_all {p : Φ → Profile G → Prop} (h : ∀ φ ∈ t, ∀ᶠ α in thin G, p φ α) : ∀ᶠ α in thin G, ∀ φ ∈ t, p φ ((R.scaling φ).app α) :=
  (eventually_all_finset t).2 fun φ m => (R.scaling φ).tendsto_app_thin.eventually (h φ m)

theorem conj_sys (n : R.const N) (a : R.field A) : R.conj φ (sys N A) = sys (R.act φ N) (R.act φ A) := Sys.map_sys _ (R.le n) a

theorem «over» (x : X.Over R.const R.field) : X.Over v.const v.field := x.mono R.const_le R.field_le

theorem conj_over (x : X.Over R.const R.field) : (R.conj φ X).Over R.const R.field :=
  x.map (σ := R.act φ) R.le (fun _ => R.act_const φ) fun _ => R.act.mem φ

theorem over_conj (x : X.Over R.const R.field) : (R.conj φ X).Over v.const v.field := R.over (R.conj_over φ x)

@[simp] theorem conj_one : R.conj φ 1 = 1 := Sys.map_one _

theorem conj_mul (x : X.Over R.const R.field) (y : Y.Over R.const R.field) : R.conj φ (X * Y) = R.conj φ X * R.conj φ Y :=
  Sys.map_mul _ R.le x y

theorem conj_pow (x : X.Over R.const R.field) (m : ℕ) : R.conj φ (X ^ m) = R.conj φ X ^ m := Sys.map_pow _ R.le x m

theorem mul_conj (x : X.Over R.const R.field) : R.conj (φ * χ) X = R.conj χ (R.conj φ X) :=
  (congrArg₂ sys (R.act.mul_apply φ χ (R.le x.source)) (R.act.mul_apply φ χ x.kernel)).trans
    (R.conj_sys χ (R.act_const φ x.source) (R.act.mem φ x.kernel)).symm

theorem one_conj (x : X.Over R.const R.field) : R.conj 1 X = X :=
  (congrArg₂ sys (R.act.one_apply (R.le x.source)) (R.act.one_apply x.kernel)).trans (by simp)

theorem into_conj (h : Into R.const ε X Y) (x : X.Over R.const R.field) (y : Y.Over R.const R.field) :
    Into v.const ε (R.conj φ X) (R.conj φ Y) := h.map (R.act φ) R.le (fun c => R.const_le (R.act_const φ c)) x y

variable {R}

theorem Has.mono (h : R.Has t ε w α X) (l : ε ≤ δ) : R.Has t δ w α X := ⟨h.over, fun m => (h.has m).mono l⟩

theorem Has.mul_right (h : R.Has t ε w α X) (y : Y.Over R.const R.field) : R.Has t ε w α (X * Y) :=
  ⟨h.over.mul y, fun {φ} m => R.conj_mul φ h.over y ▸ (h.has m).mul_right (R.over_conj φ y)⟩

end Symmetries
end SteinbergRankThree.Surface.Var
