import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.RescaledMeans

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Mean

open Infinity MeasureTheory Finset
open Newton (wirtingerDeriv tw invertibles)
open Capelli (Mat Weights leftDer leftFunDerivation)
open Matrix (of)
open scoped ContDiff

variable {k : ℕ} {φ : (Fin (k + 1) → ℂ) → ℂ} {σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ}

def second (i : Fin (k + 2)) : ℝ := first i + ((if i = 1 then 1 else 0) - (k + 2 : ℝ)⁻¹)

def point (t l : ℝ) : Mat (k + 2) := of.symm (diag fun i => -(t * first i + l * second i : ℂ)).1

def orbit (s : ℂ) (t l : ℝ) (w : Fin (k + 1) → ℂ) : Mat (k + 2) := fun i j => (s * first i - (t * first j + l * second j)).exp * unip w i j

theorem orbit_eq (s t l) (w : Fin (k + 1) → ℂ) : orbit s t l w = fun i j => (s * first i).exp * shear w (point t l) i j := by
  ext i j
  rw [show shear w _ i j = _ from congrFun₂ (of_shear w _) i j, orbit, sub_eq_add_neg, Complex.exp_add]; simp [point, diag]; ring

theorem det_point (t l) : (of (point (k := k) t l)).det = 1 := by
  simp only [point, diag, Equiv.apply_symm_apply, Matrix.det_diagonal, ← Complex.exp_sum]; norm_cast
  simp [second, first, sum_add_distrib, ← mul_sum, mul_inv_cancel₀ (show (k + 2 : ℝ) ≠ 0 by positivity)]

theorem orbit_mem (s t l) (w : Fin (k + 1) → ℂ) : orbit s t l w ∈ boundedDeterminantSet _ 1 := by
  simp only [boundedDeterminantSet, invertibles, Set.mem_ofPred_eq, orbit_eq, det_stretch, of_shear]; simp [det_point]

variable (φ) in
def avg (s : ℂ) (t l : ℝ) : Weights (k + 2) →ₗ[ℂ] ℂ := ⟨⟨fun u => lift φ (stretch s u) (point t l), by simp⟩, by simp⟩

theorem avg_apply (h : IsBump φ) (s t l u) : avg φ s t l u = ∫ w, φ w * u (orbit s t l w) :=
  (lift_apply h ((det_point t l).trans_ne one_ne_zero) _).trans (by simp only [stretch_apply, orbit_eq])

theorem avg_stretch (h : IsBump φ) (s v t l u) : avg φ s t l (stretch v u) = avg φ (s + v) t l u := by
  simp only [avg_apply h, stretch_apply, orbit_eq, ← mul_assoc, ← Complex.exp_add, ← add_mul, add_comm v]

def speed (v : ℂ) (c : ℝ) : Module.End ℂ (Weights (k + 2)) := ∑ e, (tw e v • leftFunDerivation e 0 0 - (c : ℂ) • (rightF e 0 0 + rightF e 1 1))

theorem speed_apply {g : Mat (k + 2)} (m : g ∈ invertibles _) (v c) (u : Weights (k + 2)) :
    speed v c u g = fderiv ℝ u g fun i j => (v * first i - c * second j) * g i j := by
  have split x : fderiv ℝ u g x = ∑ e, wirtingerDeriv e u g x := by simp [wirtingerDeriv]; ring
  rw [split, speed, LinearMap.sum_apply, Weights.sum_apply, show (fun i j => (v * first i - c * second j) * g i j) =
    v • (fun i j => first i * g i j) - (c : ℂ) • fun i j => g i j * second j by ext; simp; ring]
  congr! 1 with e
  rw [Newton.wirtinger_sub_right, Newton.wirtinger_smul_right, Newton.wirtinger_smul_right, wirtinger_left_eq_sum m e u (.diagonal (first ·)) (by ext; simp),
    wirtinger_right_eq_sum m e u (.diagonal (second ·)) (by ext; simp)]
  simp only [Matrix.diagonal_apply, apply_ite (tw e), Newton.tw_ofReal, map_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp [second, first, apply_ite Complex.ofReal, sub_mul, add_mul, sum_add_distrib, ← mul_sum, leftFunDerivation, rightF, Capelli.traceless, Capelli.less_apply, -smul_add, -Complex.coe_smul]

theorem hasDerivAt_avg (h : IsBump φ) (s v : ℂ) (t l c : ℝ) (u) (x : ℝ) :
    HasDerivAt (fun x : ℝ => avg φ (s + x * v) t (l + x * c) u) (avg φ (s + x * v) t (l + x * c) (speed v c u)) x := by
  simp only [avg_apply h]
  have real : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have smooth (a b) : ContDiff ℝ ∞ fun w : Fin (k + 1) → ℂ => unip w a b := by
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [unip_apply] <;> fun_prop
  refine h.hasDerivAt (F := fun x w => u (orbit (s + x * v) t (l + x * c) w)) (contDiff_iff_contDiffAt.2 fun z => ContDiffAt.comp (g := u) z (u.smooth (orbit_mem ..).1)
    (contDiff_pi.2 fun a => contDiff_pi.2 fun b => .mul (by fun_prop) ((smooth a b).comp contDiff_snd)).contDiffAt) fun w => ?_
  rw [speed_apply (orbit_mem ..).1]
  refine (u.diff (orbit_mem ..).1).hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => orbit (s + x * v) t (l + x * c) w) x (hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_)
  exact (((((((hasDerivAt_id x).ofReal_comp.mul_const v).const_add s).mul_const (first a : ℂ)).fun_sub
    (((((hasDerivAt_id x).mul_const c).const_add l).ofReal_comp.mul_const (second b : ℂ)).const_add (t * first b : ℂ))).cexp).mul_const (unip w a b)).congr_deriv
      (by simp [orbit]; ring)

variable (σ μ) in
def Small (S : ℂ → ℝ → ℝ → Prop) (B : ℂ → ℝ → ℝ → ℝ) (D : Module.End ℂ (Weights (k + 2))) : Prop :=
  ∃ N, ∀ ⦃κ : Type⦄ ⦃u : κ → _⦄ ⦃φ⦄, IsCoef σ μ N u → Kernels φ → ∃ C ≥ 0, ∀ i s t l, S s t l → ‖avg (φ i) s t l (D (u i))‖ ≤ C * (B s t l).exp

namespace Small

variable {S S' : ℂ → ℝ → ℝ → Prop} {B B' : ℂ → ℝ → ℝ → ℝ} {D E : Module.End ℂ (Weights (k + 2))}

theorem zero : Small σ μ S B 0 := ⟨0, fun _ _ _ _ _ => ⟨0, by simp⟩⟩

variable (h : Small σ μ S B D)
include h

theorem add (x : Small σ μ S B E) : Small σ μ S B (D + E) := by
  obtain ⟨⟨N, h⟩, M, x⟩ := And.intro h x
  refine ⟨N + M, fun _ _ _ a b => ?_⟩
  obtain ⟨⟨C, _, h⟩, C', _, x⟩ := And.intro (h (a.mono (by simp)) b) (x (a.mono (by simp)) b)
  exact ⟨C + C', by positivity, fun i s t l m => by simpa [add_mul] using norm_add_le_of_le (h i s t l m) (x i s t l m)⟩

theorem mul (m : E ∈ finiteOrder σ μ) : Small σ μ S B (D * E) := let ⟨N, h⟩ := h; (m N).imp fun _ m _ _ _ a => h (m a)

theorem congr (e : ∀ u, Capelli.HasCharacter μ u → E u = D u) : Small σ μ S B E := h.imp fun _ h _ _ _ a b => by simpa only [e _ (a.character _)] using h a b

theorem min (x : Small σ μ S' B' D) {T A} (le : ∀ s t l, T s t l → S s t l ∧ B s t l ≤ A s t l ∨ S' s t l ∧ B' s t l ≤ A s t l) : Small σ μ T A D := by
  obtain ⟨⟨N, h⟩, M, x⟩ := And.intro h x
  refine ⟨N + M, fun _ _ _ a b => ?_⟩
  obtain ⟨⟨C, _, h⟩, C', _, x⟩ := And.intro (h (a.mono (by simp)) b) (x (a.mono (by simp)) b)
  refine ⟨C + C', by positivity, fun i s t l m => ?_⟩
  obtain ⟨m, le⟩ | ⟨m, le⟩ := le s t l m
  exacts [(h i s t l m).trans (by gcongr; linarith), (x i s t l m).trans (by gcongr; linarith)]

theorem mono (le : ∀ s t l, S' s t l → S s t l ∧ B s t l ≤ B' s t l) : Small σ μ S' B' D := h.min h fun s t l m => .inl (le s t l m)

end Small

variable {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))}

def small (fin : ∀ a, ρ a ∈ finiteOrder σ μ) (S : ℂ → ℝ → ℝ → Prop) (B : ℂ → ℝ → ℝ → ℝ) : Ideal A where
  carrier := {a | Small σ μ S B (ρ a)}
  zero_mem' := by simpa using .zero
  add_mem' x y := by simpa using Small.add x y
  smul_mem' a _ x := by simpa [mul_comm a] using Small.mul x (fin a)

end FormsAsCovers.Summit.Tempered.Mean
