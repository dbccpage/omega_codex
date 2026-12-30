import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.FirstBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.TestFunctionIntegrals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Basic

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Mean

open Infinity MeasureTheory Finset
open Newton (wirtingerDeriv tw invertibles)
open Capelli (Mat Weights leftDer leftFunDerivation envelope)
open Matrix (of)
open scoped ContDiff Classical

variable {n k N : ℕ} {κ : Type} {φ : (Fin (k + 1) → ℂ) → ℂ} {g : Mat (k + 2)} {σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ}

def shear (w : Fin (k + 1) → ℂ) (g : Mat (k + 2)) : Mat (k + 2) := fun i j => g i j + (if i = 0 then 1 else 0) * ∑ a, w a * g a.succ j

theorem of_shear (w) (g : Mat (k + 2)) : of (shear w g) = unip w * of g := by
  rw [unip, add_mul, one_mul]; ext i j; simp [shear, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, Fin.sum_univ_succ (n := k + 1)]

theorem shear_mem (w) (m : g ∈ invertibles _) : shear w g ∈ invertibles _ := by simpa [invertibles, of_shear] using m

theorem smooth_shear (u : Weights (k + 2)) (z : Mat (k + 2) × _) (m : z.1 ∈ invertibles _) : ContDiffAt ℝ ∞ (fun z => u (shear z.2 z.1)) z :=
  ContDiffAt.comp (g := u) z (u.smooth (shear_mem _ m)) (by unfold shear; fun_prop)

theorem smooth_row (u : Weights (k + 2)) (m : g ∈ invertibles _) : ContDiff ℝ ∞ fun w => u (shear w g) :=
  contDiff_iff_contDiffAt.2 fun w => ContDiffAt.comp (g := u) w (u.smooth (shear_mem _ m)) (by unfold shear; fun_prop)

variable (φ) in
def lift : Module.End ℂ (Weights (k + 2)) := if h : IsBump φ then
  { toFun u := .of (fun g => ∫ w, φ w * u (shear w g)) fun _ m => (h.param (F := fun g w => u (shear w g)) Capelli.isOpen_det (smooth_shear u) m).1
    map_add' u v := Weights.ext fun g m => by
      rw [Weights.add_apply, Weights.of_apply m, Weights.of_apply m, Weights.of_apply m, ← integral_add (h.integrable (smooth_row u m).continuous)
        (h.integrable (smooth_row v m).continuous)]; simp [mul_add]
    map_smul' c u := Weights.ext fun g m => by
      rw [Weights.smul_apply, Weights.of_apply m, Weights.of_apply m, ← integral_const_mul]; simp [mul_left_comm] } else 0

theorem lift_apply (h : IsBump φ) (m : g ∈ invertibles _) (u) : lift φ u g = ∫ w, φ w * u (shear w g) := by
  rw [lift, dite_eq_left h, LinearMap.coe_mk, AddHom.coe_mk, Weights.of_apply m]

theorem wirtinger_lift_eq_integral (h : IsBump φ) (m : g ∈ invertibles _) (e u v) : wirtingerDeriv e (lift φ u) g v = ∫ w, φ w * wirtingerDeriv e u (shear w g) (shear w v) := by
  rw [Newton.wirtingerDeriv_congr (Filter.eventually_of_mem (Capelli.isOpen_det.mem_nhds m) fun _ m => lift_apply h m u),
    h.wirtinger_integral_param (F := fun g w => u (shear w g)) Capelli.isOpen_det (smooth_shear u) m]
  congr! 3 with w
  exact Newton.wirtinger_eq_of_eq_on_line (DifferentiableAt.comp (g := u) g (u.diff (shear_mem w m)) (by unfold shear; fun_prop)) (u.diff (shear_mem w m))
    (fun t => congrArg u (by ext; simp [shear, mul_add, sum_add_distrib, mul_left_comm _ t, ← mul_sum]; ring)) e

theorem lift_rightF (h : IsBump φ) (e a b) : Commute (lift φ) (rightF e a b) := commute_traceless (fun a b => LinearMap.ext fun u => Weights.ext fun g m => by
  simp only [Module.End.mul_apply, rightEnd_apply m, wirtinger_lift_eq_integral h m, lift_apply h m, rightEnd_apply (shear_mem _ m)]
  congr! 4; ext i j; by_cases x : a = j <;> simp [shear, x]) a b

variable {φ : κ → (Fin (k + 1) → ℂ) → ℂ}

theorem lift_row (h : Kernels φ) (i e) (b : Fin (k + 1)) (u) : lift (φ i) (leftDer e 0 b.succ u) = -lift (wirtingerDeriv e (φ i) · (Pi.single b 1)) u := Weights.ext fun g m => by
  refine .trans ?_ (((h.bump i).parts (smooth_row u m) e _).trans (congrArg _ (lift_apply ((h.der e _).bump i) m u).symm))
  simp only [lift_apply (h.bump i) m, Capelli.leftDer_apply (shear_mem _ m)]
  congr! 3 with w
  exact Newton.wirtinger_eq_of_eq_on_line (u.diff (shear_mem w m)) ((smooth_row u m).differentiable (by simp) w)
    (fun t => congrArg u (by ext i j; by_cases x : i = 0 <;> simp [shear, Capelli.leftField, x, add_mul, sum_add_distrib, Pi.single_apply, add_assoc])) e

theorem exists_leftDer_lift (h : Kernels φ) (e p q) : ∃ ψ : _ → _ → κ → _ → ℂ, (∀ a b, Kernels (ψ a b)) ∧
    ∀ i u, leftDer e p q (lift (φ i) u) = ∑ a, ∑ b, lift (ψ a b i) (leftDer e a b u) := by
  have s (a b) : ContDiff ℝ ∞ fun w : Fin (k + 1) → ℂ => unip w a b := by
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [unip_apply] <;> fun_prop
  have t : ContDiff ℝ ∞ (tw e) := by cases e; exacts [contDiff_id, Complex.conjCLE.contDiff]
  have x a b := h.mul (t.comp ((s a p).mul ((s q b).comp contDiff_neg)))
  refine ⟨_, x, fun i u => Weights.ext fun g m => ?_⟩
  have int a b := ((x a b).bump i).integrable (smooth_row (leftDer e a b u) m).continuous
  simp only [Weights.sum_apply, lift_apply ((x _ _).bump i) m, Capelli.leftDer_apply m, wirtinger_lift_eq_integral (h.bump i) m, ← integral_finsetSum _ fun b _ => int _ b,
    ← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => int a b]
  congr! 2 with w
  rw [wirtinger_left_eq_sum (shear_mem w m) e u (unip w * .single p q 1 * unip (-w))]
  · simp [mul_sum, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_left_comm (φ i w), mul_assoc]
  · rw [of_shear, of_shear, mul_assoc, ← mul_assoc (unip (-w)), ← unip_add, mul_assoc]; congr 1; ext a b
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Capelli.leftField, eq_comm]

def diag (x : Fin n → ℂ) : GL (Fin n) ℂ := ⟨.diagonal fun i => (x i).exp, .diagonal fun i => (x i).exp⁻¹, by simp, by simp⟩

theorem leftDer_diag (x : Fin n → ℂ) (e a b u) :
    leftDer e a b (Capelli.translate (diag x) 1 u) = Capelli.translate (diag x) 1 (tw e (x a - x b).exp • leftDer e a b u) := by
  rw [← Module.End.mul_apply, Capelli.leftDer_translate, Module.End.mul_apply]; congr 1
  simp [Capelli.between, diag, Matrix.diagonal_apply, Complex.exp_sub, div_eq_mul_inv]

def first (i : Fin (k + 2)) : ℝ := (if i = 0 then 1 else 0) - (k + 2 : ℝ)⁻¹

def stretch (s : ℂ) : Module.End ℂ (Weights (k + 2)) := Capelli.translate (diag (s * first ·)) 1

theorem stretch_apply (s) (u : Weights (k + 2)) (g) : stretch s u g = u fun i j => (s * first i).exp * g i j :=
  (translate_apply ..).trans (congrArg u (by ext; simp [diag]))

theorem det_stretch (s : ℂ) (g : Mat (k + 2)) : (of fun i j => (s * first i).exp * g i j).det = (of g).det := by
  have : ∑ i, first (k := k) i = 0 := by simp [first]; field_simp; simp
  exact (Matrix.det_mul_column _ (of g)).trans (by rw [← Complex.exp_sum, ← mul_sum, ← Complex.ofReal_sum, this]; simp)

variable (k) in
theorem exists_isCoef (o : 0 ≤ σ) : ∃ C : ℕ, ∀ {κ : Type} {μ N φ} {u : κ → Weights (k + 2)} {s : κ → ℝ}, IsCoef σ μ N u → Kernels φ → (∀ i, 0 ≤ s i) →
    IsCoef σ μ N fun i => Complex.ofReal ((s i).exp ^ C)⁻¹ • lift (φ i) (stretch (s i) (u i)) := by
  obtain ⟨C, -, A, moderate⟩ := harish_moderate (n := k + 2) o
  refine ⟨C, fun {κ μ N φ u s} h ker pos => ?_⟩
  have comm {φ : κ → _} (h : Kernels φ) i e a b : Commute (lift (φ i) * stretch (s i)) (rightF (n := k + 2) e a b) := (lift_rightF (h.bump i) ..).mul_left (translate_rightF ..)
  let S := AddSubmonoid.closure {F : κ → Weights (k + 2) | ∃ φ u, Kernels φ ∧ IsCoef σ μ 0 u ∧ ∀ i, F i = lift (φ i) (stretch (s i) (u i))}
  have keep {D} (m : D ∈ envelope _) : ∀ F ∈ S, (fun i => D (F i)) ∈ S := by
    have gen {D : Module.End ℂ (Weights (k + 2))} (h : ∀ φ u, Kernels φ → IsCoef σ μ 0 u → (fun i => D (lift (φ i) (stretch (s i) (u i)))) ∈ S) : ∀ F ∈ S, (fun i => D (F i)) ∈ S :=
      (AddSubmonoid.closure_le (S := S.comap (D.compLeft κ))).2 fun F ⟨φ, u, a, b, e⟩ => funext e ▸ h φ u a b
    induction m using Algebra.adjoin_induction with
    | algebraMap c => exact gen fun φ u a b => AddSubmonoid.subset_closure ⟨φ, _, a, b.const_smul c, by simp⟩
    | add _ _ _ _ a b => exact fun F m => add_mem (a F m) (b F m)
    | mul _ _ _ _ a b => exact fun F m => a _ (b F m)
    | mem D m =>
      obtain ⟨e, p, q, rfl⟩ := m
      refine gen fun φ u a h => ?_
      obtain ⟨ψ, ker, eq⟩ := exists_leftDer_lift a e p q
      have sum {f : Fin (k + 2) → _} (h : ∀ a, f a ∈ S) : (fun i => ∑ a, f a i) ∈ S := sum_fn univ f ▸ sum_mem fun a _ => h a
      simp only [eq]
      refine sum fun a => sum fun b => AddSubmonoid.subset_closure ?_
      by_cases x : a = 0 ∧ b ≠ 0
      · obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero x.2
        exact ⟨_, _, (ker a b.succ).der e (Pi.single b 1), h.const_smul (-1), fun i => by simp [x.1, lift_row (ker _ _)]⟩
      refine ⟨_, _, ker a b, (h.left (leftDer_mem e a b)).smul (B := 1) fun i => ?_, fun i => congrArg _ (leftDer_diag ..)⟩
      simpa [Complex.norm_exp] using mul_le_mul_of_nonneg_left (show first a ≤ first b by clear * - x; grind [first]) (pos i)
  have bound (F) (m : F ∈ S) : Below (harish σ) fun i => Complex.ofReal ((s i).exp ^ C)⁻¹ • F i := fun M => by
    induction m using AddSubmonoid.closure_induction with
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ x y =>
      obtain ⟨⟨a, _, x⟩, b, _, y⟩ := And.intro x y
      exact ⟨a + b, by positivity, fun i g m => by simpa only [Pi.add_apply, smul_add, add_mul, Weights.add_apply] using norm_add_le_of_le (x i g m) (y i g m)⟩
    | mem F m =>
      obtain ⟨φ, u, ker, h, e⟩ := m
      obtain ⟨⟨r, one, I, _, int⟩, B, _, below⟩ := And.intro ker.exists_integral_le (h.below o M)
      refine ⟨I * B * |A| * (r + 3) ^ C, by positivity, fun i g m => ?_⟩
      have big := Real.one_le_exp (pos i); have : 0 ≤ harish σ g := harish_nonneg
      grw [Weights.smul_apply, norm_mul, e, lift_apply (ker.bump i) m.1, int i (A := B * (|A| * ((r + 3) * (s i).exp) ^ C * harish σ g)), Complex.norm_of_nonneg (by positivity)]
      · rw [mul_pow]; apply le_of_eq; field_simp
      intro w l
      have det : (of fun a b => (s i * first a : ℂ).exp * unip w a b).det = 1 := (det_stretch _ (of.symm (unip w))).trans (det_unip w)
      have size : ‖fun a b => (s i * first a : ℂ).exp * unip w a b‖ ≤ (s i).exp * (1 + r) := (pi_norm_le_iff_of_nonempty _).2 fun a => (pi_norm_le_iff_of_nonempty _).2 fun b =>
        norm_mul_le_of_le (by simpa [Complex.norm_exp] using mul_le_of_le_one_right (b := first a) (pos i) ((sub_le_self _ (by positivity)).trans (by split_ifs <;> simp)))
          (unip_apply w a b ▸ norm_add_le_of_le (by split_ifs <;> simp) (l.trans' (by split_ifs <;> cases b using Fin.cases <;> simp [norm_le_pi_norm])))
      have le := moderate _ (det.trans_ne one_ne_zero) g m.1
      rw [show Newton.times _ g = fun a b => (s i * first a : ℂ).exp * shear w g a b by
        ext a b; rw [show shear w g a b = _ from congrFun₂ (of_shear w g) a b]; simp [Newton.times, Matrix.mul_apply, mul_sum, mul_assoc], det] at le
      grw [stretch_apply, below i _ (by simpa only [boundedDeterminantSet, invertibles, Set.mem_ofPred_eq, det_stretch, of_shear, Matrix.det_mul, det_unip, one_mul] using m), le]
      gcongr; exacts [le_abs_self A, by rw [norm_one]; linarith]
  refine (isCoef_iff o).2 ⟨fun i => hasCharacter_left (D := (_ : ℂ) • (lift (φ i) * stretch (s i))) (h.character i) fun e a b => (comm ker i e a b).smul_left _, fun L l D m => ?_⟩
  simpa only [map_smul] using bound _ (keep m (fun i => rights L (lift (φ i) (stretch (s i) (u i))))
    (AddSubmonoid.subset_closure ⟨φ, _, ker, h.words L (by simpa), fun i => LinearMap.congr_fun (commute_rights (comm ker i) L).symm (u i)⟩))

end FormsAsCovers.Summit.Tempered.Mean
