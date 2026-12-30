import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

namespace FormsAsCovers.Summit.Tempered

open Infinity Newton MeasureTheory Filter Topology
open Tail (Soft)
open scoped ContDiff

variable {n : ℕ} {B : FormOperator n} {T T' U U' : ℝ → FormOperator n} {R : ℝ} {c : ℤ}

theorem hasDerivAt_op {V : ℝ → Forms n} {W : Forms n} {t} (s : SmoothFam V) (h : ∀ x, HasDerivAt (V · x) (W x) t) (b : B ∈ diffOps n) (x) :
    HasDerivAt (fun t => B (V t) x) (B W x) t := by
  induction b using Algebra.adjoin_induction generalizing V W x with
  | algebraMap c => exact (h x).const_smul c
  | add _ _ _ _ f g => exact (f s h x).add (g s h x)
  | mul _ _ _ b f g => exact f (s.op b) (g s h) x
  | mem B b =>
  by_cases m : x ∈ dom n; swap
  · simp only [Forms.apply_of_notMem _ m]; exact hasDerivAt_const ..
  obtain ⟨k, rfl⟩ | ⟨A, rfl⟩ | ⟨e, X, rfl⟩ := b
  · simpa using (h x).fun_const_smul (k x)
  · simpa [Function.comp_def] using (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h x)
  suffices k : ∀ u, HasDerivAt (fun t => fderiv ℝ (V t) x u) (fderiv ℝ W x u) t by
    simp only [wd_apply m, wirtingerDeriv]; exact ((k _).fun_sub ((k _).fun_const_smul _)).fun_const_smul _
  intro u
  have d := (((s (x, t) m).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have line (y : Point n) := (hasDerivAt_const t y).prodMk (hasDerivAt_id' t)
  have e : W =ᶠ[𝓝 x] fun y => fderiv ℝ (fun z : Point n × ℝ => V z.2 z.1) (y, t) (0, 1) := (isOpen_dom.eventually_mem m).mono fun y m =>
    (h y).unique (((s (y, t) m).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (line y) :)
  simp only [s.fderiv_eq m]
  refine ((d.comp_hasDerivAt t (line x)).clm_apply (hasDerivAt_const t (u, 0))).congr_deriv ?_
  rw [(((d.comp x (hasFDerivAt_prodMk_left x t)).clm_apply (hasFDerivAt_const (0, 1) x)).congr_of_eventuallyEq e).fderiv]
  simpa using (s (x, t) m).isSymmSndFDerivAt (by simp) (0, 1) (u, 0)

namespace IsEuler

theorem const (B : FormOperator n) : IsEuler (fun _ => B) 0 := fun _ _ _ _ => by simpa using hasDerivAt_const ..

variable (h : IsEuler T T')
include h

theorem unique (k : IsEuler T U') (p : 0 < R) : T' R = U' R :=
  FormOperator.ext fun W x _ => smul_right_injective _ (inv_ne_zero p.ne') ((h W x R p).unique (k W x R p))

theorem eq (p : 0 < R) : euler T R = T' R := (dite_eq_left ⟨p, _, h⟩).trans ((Exists.choose_spec ⟨_, h⟩).unique h p)

theorem congr (a : ∀ R > 0, U R = T R) (b : ∀ R > 0, U' R = T' R) : IsEuler U U' := fun W x R p =>
  b R p ▸ (h W x R p).congr_of_eventuallyEq ((lt_mem_nhds p).mono fun R p => congr($(a R p) W x))

theorem add (k : IsEuler U U') : IsEuler (T + U) (T' + U') := fun W x R p => ((h W x R p).add (k W x R p)).congr_deriv (smul_add ..).symm

theorem smul (c : ℂ) : IsEuler (c • T) (c • T') := fun W x R p => ((h W x R p).const_smul c).congr_deriv (smul_comm ..)

theorem right (B : FormOperator n) : IsEuler (T · * B) (T' · * B) := fun W => h (B W)

theorem left (s : ∀ W, SmoothFam (T · W)) (b : B ∈ diffOps n) : IsEuler (B * T ·) (B * T' ·) := fun W x R p => by
  have := hasDerivAt_op (W := ((R⁻¹ : ℝ) : ℂ) • T' R W) (s W) (h W · R p) b x
  rwa [map_smul] at this

theorem pow (j : ℕ) : IsEuler (fun R => (R : ℂ) ^ j • T R) fun R => (R : ℂ) ^ j • ((j : ℂ) • T R + T' R) := fun W x R p => by
  refine ((hasDerivAt_pow j (R : ℂ)).comp_ofReal.fun_smul (h W x R p)).congr_deriv ?_
  have := Complex.ofReal_ne_zero.2 p.ne'
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Forms.smul_apply, Forms.add_apply, ← Complex.coe_smul]
  cases j <;> push_cast <;> match_scalars <;> field_simp <;> ring

theorem dilate {r : ℝ} (q : 0 < r) : IsEuler (fun R => T (r * R)) fun R => T' (r * R) := fun W x R p =>
  ((h W x _ (mul_pos q p)).scomp R ((hasDerivAt_id' R).const_mul r)).congr_deriv (by rw [smul_smul]; congr 1; field_simp)

end IsEuler

theorem euler_iterate {T : ℕ → ℝ → FormOperator n} (h : ∀ j, IsEuler (T j) (T (j + 1))) (j) : ∀ R > 0, euler^[j] (T 0) R = T j R := by
  induction j with
  | zero => simp
  | succ j i => rw [Function.iterate_succ_apply']; exact fun _ => ((h j).congr i fun _ _ => rfl).eq

def _root_.FormsAsCovers.Infinity.Newton.Bump.euler (φ : Bump n) : Bump n :=
  ⟨fun v => -(Module.finrank ℝ (Flat n) * φ v + fderiv ℝ φ v v), ((contDiff_const.mul φ.smooth).add ((φ.smooth.fderiv_right (by simp)).clm_apply contDiff_id)).neg,
    (φ.compact.mul_left.add ((φ.compact.fderiv ℝ).mono (f' := fun v => fderiv ℝ φ v v) fun v => mt fun h => by simp [h])).neg⟩

theorem smoothFam_mollify (φ : Bump n) (W) : SmoothFam (mollify φ · W) := fun z m =>
  (φ.kernel.contDiffAt_integral (F := fun y : (Point n × ℝ) × Flat n => W (shift (y.1.2 • y.2) y.1.1)) (isOpen_dom.preimage continuous_fst) (fun y m => by
    simpa [Function.comp_def] using (smoothFam_move W 1 (y.1.1, y.1.2 • y.2) m).comp y (f := fun y : (Point n × ℝ) × Flat n => (y.1.1, y.1.2 • y.2)) (by fun_prop))
      (x := z) m).congr_of_eventuallyEq (((isOpen_dom.preimage continuous_fst).eventually_mem (x := z) m).mono fun _ m => mollify_apply _ _ _ m)

theorem parts_euler (φ : Bump n) {G : Flat n → ExteriorFockSpace (Idx n)} (s : ContDiff ℝ ∞ G) : ∫ v, φ v • fderiv ℝ G v v = ∫ v, φ.euler v • G v := by
  have dG := s.differentiable (by simp)
  obtain ⟨b, c, one, sum⟩ : ∃ (b : Fin (Module.finrank ℝ (Flat n)) → Flat n) (c : _ → Flat n →L[ℝ] ℝ), (∀ i, c i (b i) = 1) ∧ ∀ v, ∑ i, c i v • b i = v :=
    have b := Module.finBasis ℝ (Flat n); ⟨b, fun i => (b.coord i).toContinuousLinearMap, by simp, b.sum_repr⟩
  obtain ⟨ψ, e⟩ : ∃ ψ : _ → Bump n, ∀ i, (ψ i).1 = fun v => c i v • φ v := ⟨fun i => ⟨_, (c i).contDiff.smul φ.smooth, φ.compact.smul_left⟩, fun _ => rfl⟩
  have int i : Integrable fun v => ψ i v • fderiv ℝ G v (b i) := (ψ i).integrable ((s.continuous_fderiv (by simp)).clm_apply continuous_const)
  have int' i : Integrable fun v => fderiv ℝ (ψ i) v (b i) • G v := ((ψ i).fderivBump (b i)).integrable s.continuous
  have left (v) : φ v • fderiv ℝ G v v = ∑ i, ψ i v • fderiv ℝ G v (b i) := by
    rw [← congrArg (fderiv ℝ G v) (sum v)]; simp only [map_sum, map_smul, Finset.smul_sum, e, smul_assoc, smul_comm (φ v)]
  have der (v i) : fderiv ℝ (ψ i) v (b i) = φ v + fderiv ℝ φ v (c i v • b i) := by
    rw [e, ((c i).hasFDerivAt.fun_smul (φ.smooth.differentiable (by simp) v).hasFDerivAt).fderiv]; simp [one, add_comm]
  have right (v) : φ.euler v • G v = -∑ i, fderiv ℝ (ψ i) v (b i) • G v := by
    rw [← Finset.sum_smul, funext (der v), Finset.sum_add_distrib, ← map_sum, sum, ← neg_smul]; simp [Bump.euler]
  rw [funext left, funext right, integral_neg, integral_finsetSum _ fun i _ => int i, integral_finsetSum _ fun i _ => int' i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (int' i) (int i) ((ψ i).integrable s.continuous)
    (fun v _ => (ψ i).smooth.differentiable (by simp) v) fun v _ => dG v

theorem isEuler_mollify (φ : Bump n) : IsEuler (mollify φ) (mollify φ.euler) := fun W x R p => by
  by_cases m : x ∈ dom n; swap
  · simp only [Forms.apply_of_notMem _ m, smul_zero]; exact hasDerivAt_const ..
  obtain ⟨G, s, e⟩ : ∃ G, ContDiff ℝ ∞ G ∧ ∀ (t : ℝ) v, W (shift (t • v) x) = G ((t / R) • v) :=
    ⟨_, contDiff_along W R m, fun t v => by rw [smul_smul, mul_div_cancel₀ _ p.ne']⟩
  simp only [mollify_apply _ _ _ m, e, div_self p.ne', one_smul]
  have dG := s.differentiable (by simp)
  have F : ContDiff ℝ ∞ fun z : ℝ × Flat n => G ((z.1 / R) • z.2) := s.comp (by fun_prop)
  obtain ⟨d, eq⟩ := φ.kernel.deriv_integral isOpen_univ (fun _ _ => F.contDiffAt) (x := R) trivial
  have slope (v) : fderiv ℝ (fun z : ℝ × Flat n => G ((z.1 / R) • z.2)) (R, v) (1, 0) = R⁻¹ • fderiv ℝ G v v := by
    have := ((F.differentiable (by simp) (R, v)).hasFDerivAt.comp_hasDerivAt R ((hasDerivAt_id' R).prodMk (hasDerivAt_const R v))).unique
      ((dG _).hasFDerivAt.comp_hasDerivAt R (((hasDerivAt_id' R).div_const R).smul_const v))
    simpa [p.ne'] using this
  refine d.hasFDerivAt.hasDerivAt.congr_deriv ((eq 1).trans ?_)
  simp only [slope, smul_comm _ R⁻¹, integral_smul]
  exact congrArg _ (parts_euler φ s)

theorem _root_.FormsAsCovers.Infinity.Tail.Soft.smoothFam (s : Soft c T) (W) : SmoothFam (T · W) := by
  induction s with
  | mono j φ b => exact fun z m => ((Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_snd).pow j).smul (smoothFam_mollify φ _ z m)
  | zero => exact fun _ _ => contDiffAt_const (c := 0)
  | add _ _ a b => exact fun z m => (a z m).add (b z m)

theorem _root_.FormsAsCovers.Infinity.Tail.Soft.exists_euler (s : Soft c T) : ∃ T', Soft c T' ∧ IsEuler T T' := by
  induction s with
  | mono j φ b => exact ⟨_, (Soft.mono j φ (b.smul j)).add (.mono j φ.euler b), (((isEuler_mollify φ).right _).pow j).congr (fun _ _ => rfl) fun R _ => by simp⟩
  | zero => exact ⟨0, .zero, .const 0⟩
  | add _ _ a b => obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro a b; exact ⟨_, a.add b, x.add y⟩

end FormsAsCovers.Summit.Tempered
