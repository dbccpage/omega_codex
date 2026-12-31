import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Expansion
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {pr : F.Form → Module.End ℂ (G k n → ℂ)}
  {φ : G k n → ℂ} {σ : F.Form} {H : ℕ} {M : Module.End ℂ (G k n → ℂ)} {S : Submodule ℂ (G k n → ℂ)}

namespace Expansion

def casimirValue (A : Multiset (ℤ × ℂ)) : ℂ := (A.map fun x => (x.1 : ℂ) ^ 2 + x.2 ^ 2).sum

def boxValue (n H : ℕ) (A : Multiset (ℤ × ℂ)) : ℂ := (2 * H : ℂ)⁻¹ * (topSq n H - casimirValue A)

def topArch (n H : ℕ) : Multiset (ℤ × ℂ) := Finset.univ.val.map fun i : Fin n => ((H * (i.1 + 1) : ℤ), 0)

section
omit [IsImaginaryQuadratic k]

theorem casimir_mem (h : ∀ L, derivs L φ ∈ S) : casimir φ ∈ S :=
  S.add_mem (S.sum_mem fun _ _ => S.sum_mem fun _ _ => S.sub_mem (h _) (h _)) (S.smul_mem _ (h []))

theorem map_casimir (h : ∀ L, M (derivs L φ) = derivs L (M φ)) : M (casimir φ) = casimir (M φ) := by
  simp only [casimir, map_add, map_sum, map_sub, map_smul, h]

theorem box_iterate_mem (hS : ∀ φ ∈ S, ∀ L, derivs L φ ∈ S) (h : φ ∈ S) (J : ℕ) : (box H)^[J] φ ∈ S := by
  induction J with
  | zero => exact h
  | succ J ih =>
    rw [Function.iterate_succ_apply']
    exact S.smul_mem _ (S.sub_mem (S.smul_mem _ ih) (casimir_mem (hS _ ih)))

theorem map_box_iterate (hS : ∀ φ ∈ S, ∀ L, derivs L φ ∈ S) (hM : ∀ L, ∀ φ ∈ S, M (derivs L φ) = derivs L (M φ)) (h : φ ∈ S)
    (J : ℕ) : M ((box H)^[J] φ) = (box H)^[J] (M φ) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    simp only [Function.iterate_succ_apply']
    rw [box, map_smul, map_sub, map_smul, map_casimir fun L => hM L _ (box_iterate_mem hS h J), ih, box]

theorem omits_map {l : Fin n → ℤ} (h : Omits l φ) (M : Module.End ℂ (G k n → ℂ))
    (hM : ∀ a, M (right (atInfinity a) φ) = right (atInfinity a) (M φ)) : Omits l (M φ) := by
  obtain ⟨s, c, one, zero⟩ := h
  refine ⟨s, c, one, fun κ hκ => ?_⟩
  simpa only [map_sum, map_smul, hM, map_zero] using congrArg M (zero κ hκ)

theorem casimir_eq (hV : Adelic.AdelicCuspFormHypotheses F V) (h : φ ∈ V n σ) : casimir φ = casimirValue (F.arch σ) • φ := by
  by_contra ne
  obtain ⟨χ, I, e, ne, hI⟩ := (hV.meaning n σ).induced _
    (Submodule.sub_mem _ (casimir_mem ((hV.meaning n σ).stable φ h).2) (Submodule.smul_mem _ _ h)) (sub_ne_zero.2 ne)
  obtain ⟨ind, -, hL⟩ := hI φ h
  rw [map_sub, map_smul, map_casimir hL, casimir_induced ind, ← e, casimirValue, Multiset.map_map] at ne
  exact ne (sub_self _)

theorem box_iterate_eq (hV : Adelic.AdelicCuspFormHypotheses F V) (h : φ ∈ V n σ) (J : ℕ) :
    (box H)^[J] φ = boxValue n H (F.arch σ) ^ J • φ := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Function.iterate_succ_apply', ih, box, casimir_eq hV (Submodule.smul_mem _ _ h), ← sub_smul, smul_smul, smul_smul,
      pow_succ', boxValue]

theorem dichotomy (hV : Adelic.AdelicCuspFormHypotheses F V) (odd : Odd n) (hH : 3 * n ≤ H) (h : φ ∈ cusp k n ∩ V n σ) (ne : period φ ≠ 0)
    (om : ∀ l, ¬IsWeight H l → Omits l φ) : F.arch σ = topArch n H ∨ 3⁻¹ ≤ ‖boxValue n H (F.arch σ)‖ := by
  obtain ⟨χ, I, e, ne', hI⟩ := (hV.meaning n σ).induced φ h.2 (by rintro rfl; simp [period] at ne)
  obtain ⟨ind, hr, -⟩ := hI φ h.2
  have mem (i) : χ i ∈ F.arch σ := e ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  obtain ⟨π, hπ⟩ | le : IsWeight H fun i => (χ i).1 := by
    by_contra no
    exact ne' (eq_zero_of_omits ind (omits_map (om _ no) I hr))
  · left
    have eq (i) : χ i = ((H * ((π i).1 + 1) : ℤ), 0) := by
      have : ((χ i).1, -(χ i).2) ∈ F.arch σ := by
        rw [← (hV.selfDual n σ odd ⟨φ, h, ne⟩).2]; exact Multiset.mem_map_of_mem _ (mem i)
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 (e ▸ this)
      have same : (H * ((π j).1 + 1) : ℤ) = H * ((π i).1 + 1) := by rw [← hπ, ← hπ]; exact congrArg (·.1) hj
      obtain rfl : j = i := π.injective (Fin.ext (by
        have := mul_left_cancel₀ (by have := odd.pos; omega) same; omega))
      exact Prod.ext (hπ j) (self_eq_neg.1 (congrArg (·.2) hj))
    rw [← e, funext eq, topArch]
    conv_rhs => rw [← Multiset.map_univ_val_equiv π, Multiset.map_map]
    rfl
  · right
    have pos : (0 : ℝ) < H := by have := odd.pos; exact_mod_cast (by omega : 0 < H)
    have re : (casimirValue (F.arch σ)).re ≤ ∑ i, (((χ i).1 : ℝ) ^ 2 + 1) := by
      rw [← e, casimirValue, Multiset.map_map, Finset.sum_map_val, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := abs_le.1 ((hV.meaning n σ).arch_le _ (mem i))
      simp only [Function.comp, sq, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im]
      nlinarith [mul_self_nonneg (χ i).2.im]
    have le' : ∑ i, ((χ i).1 : ℝ) ^ 2 + H ≤ topSq n H := mod_cast le
    have hH' : (3 * n : ℝ) ≤ H := mod_cast hH
    have := Complex.re_le_norm (topSq n H - casimirValue (F.arch σ))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.sub_re,
      Complex.natCast_re] at re this
    rw [boxValue, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, le_inv_mul_iff₀ (by positivity)]
    linarith

end
end Expansion

end AutomorphicGLn.Family.Spectral
