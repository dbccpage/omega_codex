import Gln.GaussianModel.RankTwo.Automorphic.Shimura.ThetaSquare
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.RightDerivatives

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F] {Φ Ψ : Adele F → ℂ} {v : Place F} {X Y : Tensor F}
open Vectors

def lower (u : mixedSpace F) : GA F := archGL (lowerGL u)

theorem lower_eq (u : mixedSpace F) : lower u = lowerGL (withArch u 0) := by apply GA.ext <;> simp [lower]
@[simp] theorem det_lower (u : mixedSpace F) : (lower u).det = 1 := by rw [lower_eq, det_lowerGL]
@[simp] theorem lower_zero : lower (0 : mixedSpace F) = 1 := by simp [lower]
theorem lower_add (a b : mixedSpace F) : lower (a + b) = lower a * lower b := by simp [lower, lowerGL_add]
@[fun_prop] theorem continuous_lower : Continuous (lower (F := F)) := continuous_archGL.comp continuous_lowerGL

theorem vecMul_lower (y : Fin 2 → Adele F) (u) : y ᵥ* (lower u).1 = ![y 0 + withArch (u * arch (y 1)) 0, y 1] := by
  funext i; fin_cases i <;> apply Adele.ext <;> simp [lower_eq, Matrix.vecMul, dotProduct, mul_comm]

theorem exists_squares (e : mixedSpace F) : ∃ (n : ℕ) (ε : Fin n → ℝ) (b : Fin n → mixedSpace F), ∀ q, e * q = ∑ i, (ε i * tr (q * b i)) • b i := by
  set M := Submodule.span ℝ (Set.range fun b q : mixedSpace F => tr (q * b) • b)
  have m (b) : (fun q => tr (q * b) • b) ∈ M := Submodule.subset_span ⟨b, rfl⟩
  have s (c : mixedSpace F) : (fun q => c * (q * c)) ∈ M := by
    have (q : mixedSpace F) : q = ∑ w, tr (q * (Pi.single w 1, 0)) • (Pi.single w 1, 0) + (2⁻¹ : ℝ) •
        ∑ w, (tr (q * (0, Pi.single w 1)) • (0, Pi.single w 1) - tr (q * (0, Pi.single w .I)) • (0, Pi.single w .I)) := by
      ext w <;> simp [tr_apply, Prod.fst_sum, Prod.snd_sum, Pi.single_apply, apply_ite Complex.re]
      rw [Finset.sum_add_distrib]; apply Complex.ext <;> simp
    convert M.add_mem (M.sum_mem (t := .univ) fun w _ => m (c * (Pi.single w 1, 0))) (M.smul_mem 2⁻¹ (M.sum_mem (t := .univ) fun w _ =>
      M.sub_mem (m (c * (0, Pi.single w 1))) (m (c * (0, Pi.single w .I))))) using 1
    funext q; rw [this (q * c)]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, mul_add, mul_sub, Finset.mul_sum, mul_smul_comm, mul_assoc]
  obtain ⟨n, ε, f, h⟩ := Submodule.mem_span_set'.1 (M.smul_mem 4⁻¹ (M.sub_mem (s (e + 1)) (s (e - 1))))
  choose b p using fun i => (f i).2
  refine ⟨n, ε, b, fun q => Eq.trans ?_ ((congrFun h q).symm.trans (by simp [← p, mul_smul]))⟩
  rw [Pi.smul_apply, eq_inv_smul_iff₀ four_ne_zero, Algebra.smul_def, map_ofNat, Pi.sub_apply]; ring

namespace Test
variable (h : Test Φ) (k : Test Ψ) {n : ℕ} {ε : Fin n → ℝ} {b : Fin n → mixedSpace F} {e : mixedSpace F}
include h k

theorem wigner_slope_sum (y) : wigner (slope (∑ i, ε i • b i) Φ) Ψ y = ∑ i, ε i * wigner (slope (b i) Φ) Ψ y := by
  simp only [wigner, ← integral_const_mul]
  rw [← integral_finsetSum]
  · simp [slope, Finset.sum_mul, mul_assoc]
  · exact fun i _ => .const_mul (bruhat <| .mul (.mul (.translate (h.slope _) _) (k.regular.comp (· - arch (y 0))).conjugate)
      (regular_psi.comp fun u => -(arch (4 * y 1) * u))).integrable _

variable (s : ∀ q, e * q = ∑ i, (ε i * tr (q * b i)) • b i)
include s

theorem hasDerivAt_wigner (y : Fin 2 → Adele F) (t : ℝ) : HasDerivAt (fun t : ℝ => wigner Φ Ψ (y ᵥ* (lower (t • e)).1))
    (∑ i, ε i / (8 * Real.pi * Complex.I) *
      (wigner (slope (b i) (slope (b i) Φ)) Ψ (y ᵥ* (lower (t • e)).1) - wigner Φ (slope (b i) (slope (b i) Ψ)) (y ᵥ* (lower (t • e)).1))) t := by
  generalize p : y ᵥ* (lower (t • e)).1 = z
  convert! (h.hasDerivAt_left k (z 0) (z 1) (e * arch (z 1))).scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm using 1
  · funext r
    rw [Function.comp, ← smul_mul_assoc, ← vecMul_lower, ← p, Matrix.vecMul_vecMul, ← Units.val_mul, ← lower_add, ← add_smul, add_sub_cancel]
  · rw [one_smul, s, h.wigner_slope_sum k]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have A := h.parts k (z 0) (z 1) (b i)
    have B := (h.slope (b i)).parts k (z 0) (z 1) (b i)
    have C := h.parts (k.slope (b i)) (z 0) (z 1) (b i)
    rw [show ![z 0, z 1] = z from FinVec.etaExpand_eq z] at *
    rw [div_mul_eq_mul_div, div_eq_iff (by simp)]
    linear_combination (ε i : ℂ) * (C - B + 8 * Real.pi * Complex.I * tr (arch (z 1) * b i) * A)

theorem hasDerivAt_theta (g : GA F) (t : ℝ) : HasDerivAt (fun t : ℝ => theta Φ Ψ (g * lower (t • e))) (∑ i, ε i / (8 * Real.pi * Complex.I) *
    (theta (slope (b i) (slope (b i) Φ)) Ψ (g * lower (t • e)) - theta Φ (slope (b i) (slope (b i) Ψ)) (g * lower (t • e)))) t := by
  have p (i) := ((h.slope (b i)).slope (b i)).rapid k
  have q (i) := h.rapid ((k.slope (b i)).slope (b i))
  have r := Finset.sum_induction (s := .univ) _ Rapid (fun _ _ => Rapid.add) .zero fun i _ =>
    ((p i).add ((q i).const_mul (-1))).const_mul (ε i / (8 * Real.pi * Complex.I))
  obtain ⟨N, n, l⟩ := r.le_envelope ((isCompact_closedBall t 1).image (f := fun t : ℝ => g * lower (t • e)) (by fun_prop))
  obtain ⟨C, -, l⟩ := l (Module.finrank ℚ F + 1)
  have := hasDerivAt_tsum_of_isPreconnected ((summable_envelope n (Nat.lt_succ_self _)).mul_left C) Metric.isOpen_ball (convex_ball t 1).isPreconnected
    (fun v t _ => h.hasDerivAt_wigner k s (vec v g) t) (fun v t m => by
      simpa only [Finset.sum_apply, neg_one_mul, ← sub_eq_add_neg, ← vec_mul] using! l _ ⟨t, Metric.ball_subset_closedBall m, rfl⟩ (algebraMap F _ ∘ v))
    (Metric.mem_ball_self one_pos) (by simpa only [← vec_mul] using (h.rapid k).summable_vec _) (Metric.mem_ball_self one_pos)
  simp only [← vec_mul] at this
  exact this.congr_deriv (hasSum_sum fun i _ => (((p i).summable_vec _).hasSum.sub ((q i).summable_vec _).hasSum).mul_left _).tsum_eq

end Test

theorem ad_finite {k : GA F} (a : Matrix.GeneralLinearGroup.map arch k = 1) (A) : ad k A = A := by rw [ad, map_inv, a]; simp

structure Archimedean (v : Place F) (D : Tensor F → Tensor F) : Prop where
  derivativePreserves {X : Tensor F} : Fit v X → Fit v (D X)
  act {X : Tensor F} {x t} : Fit v X → arch x = 0 → arch t.1 = 1 → D (X.act x t) = (D X).act x t

def Tensor.second (b : mixedSpace F) (X : Tensor F) : Tensor F := { X with Φ := slope b (slope b X.Φ), test := (X.test.slope b).slope b }

def Tensor.der (A : Mat F) (X : Tensor F) : Tensor F := if s : Smooth X.φ then { X with
  φ := Vectors.der A X.φ
  modular γ d g := by
    have : Vectors.der A (leftBy (rationalToAdelicGL2 γ) X.φ) = leftBy (rationalToAdelicGL2 γ) _ := s.der_comp ((leftBy (rationalToAdelicGL2 γ)).restrictScalars ℝ) (fun _ _ => by ext; simp [mul_assoc]) A
    rw [← leftBy_apply, ← this, show leftBy (rationalToAdelicGL2 γ) X.φ = X.φ from BoundedContinuousFunction.ext (X.modular γ d)] } else X

theorem archimedean_second (b : mixedSpace F) : Archimedean v (Tensor.second b) where
  derivativePreserves h := { h with
    periodic x u l := by simp only [Tensor.second, slope, add_right_comm _ (adeleAt v u), h.periodic _ u l]
    support x l := by
      have (u w : mixedSpace F) := h.support (x + withArch u 0 + withArch w 0) (by simpa using l)
      simp [Tensor.second, slope, this] }
  act {X x t} _ a c := by
    have (Φ : Adele F → ℂ) : slope b (chirp x t Φ) = chirp x t (slope b Φ) := by
      funext ξ
      have p (u) : x * (ξ + withArch u 0) ^ 2 = x * ξ ^ 2 := by apply Adele.ext <;> simp [a]
      have q (u) : t.1 * (ξ + withArch u 0) = t.1 * ξ + withArch u 0 := by apply Adele.ext <;> simp [c]
      simp only [slope, chirp, p, q]
      exact congr($(fderiv_const_smul_field (𝕜 := ℝ) (f := fun u => Φ (t.1 * ξ + withArch u 0)) (psi (-(x * ξ ^ 2)) : ℂ)) 0 b)
    simp only [Tensor.second, Tensor.act, this]

theorem archimedean_der (A : Mat F) : Archimedean v (Tensor.der A) where
  derivativePreserves h := by
    rw [Tensor.der, dite_eq_left h.smooth]
    exact { h with
      smooth := smooth_der _ _
      level := h.level.imp fun _ => .imp_right fun i k m => by dsimp only; rw [h.smooth.rightBy_der, i k m, ad_finite (mem_congruence.1 m).1] }
  act {X x t} h a c := by
    rw [Tensor.der, Tensor.der, dite_eq_left h.smooth, dite_eq_left (by exact h.smooth.right _)]
    refine Tensor.ext (Eq.symm ((h.smooth.rightBy_der ..).trans ?_)) rfl
    rw [ad_finite]; rfl
    have := congrArg arch t.inv_mul
    rw [map_mul, c, mul_one] at this
    ext i j : 2; fin_cases i <;> fin_cases j <;> simp [a, c, this]

theorem exists_derivative (v : Place F) (e : mixedSpace F) : ∃ (n : ℕ) (c : Fin n → ℂ) (D : Fin n → Tensor F → Tensor F), (∀ i, Archimedean v (D i)) ∧
    ∀ X Y : Tensor F, Smooth X.φ → Smooth Y.φ → ∀ g (t : ℝ), HasDerivAt (fun t : ℝ => X.density Y (g * lower (t • e)))
      (∑ i, (c i * (D i X).density Y (g * lower (t • e)) + conj (c i) * X.density (D i Y) (g * lower (t • e)))) t := by
  obtain ⟨n, ε, b, s⟩ := exists_squares e
  refine ⟨n + 1, Fin.cons 1 fun i => ε i / (8 * Real.pi * Complex.I), Fin.cons (Tensor.der !![0, 0; e, 0]) fun i => Tensor.second (b i),
    Fin.cases (archimedean_der _) fun _ => archimedean_second _, fun X Y p q g t => ?_⟩
  have d {φ : Fn F} (s : Smooth φ) := s.hasDerivAt (c := fun t => lowerGL (t • e)) (t := t) (X := !![0, 0; e, 0])
    (by simpa [hasDerivAt_const] using (hasDerivAt_id t).smul_const e) g
  refine (((d p).mul (d q).star).mul (X.test.hasDerivAt_theta Y.test s g t)).congr_deriv ?_
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_) <;> simp [Tensor.density, Tensor.der, Tensor.second, p, q, lower, map_ofNat] <;> ring

end Automorphic.Shimura
