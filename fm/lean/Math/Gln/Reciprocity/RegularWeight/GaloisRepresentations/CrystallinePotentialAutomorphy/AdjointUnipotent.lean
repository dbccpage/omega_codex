import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
section

noncomputable section
namespace DeRhamReciprocity.N
namespace AdjointUnipotentComputation
variable {K : Type*} [Field K] [CharZero K]

def eE : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]
def eH : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, -1]
def eF : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 0]

theorem tt_eq (X : Matrix (Fin 2) (Fin 2) K) :
    (1 + eE) * ((1 + eE) * X * (1 - eE) - X) * (1 - eE) - ((1 + eE) * X * (1 - eE) - X) =
      (-2 : K) • (eE * X * eE) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    simp [eE] <;> ring

theorem t_eq (X : Matrix (Fin 2) (Fin 2) K) :
    eE * X - X * eE = ((1 + eE) * X * (1 - eE) - X) + eE * X * eE := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    simp [eE] <;> ring

theorem step (W : Submodule K (Matrix (Fin 2) (Fin 2) K))
    (hu : ∀ X ∈ W, (1 + eE) * X * (1 - eE) ∈ W) (X : Matrix (Fin 2) (Fin 2) K) (hX : X ∈ W) :
    eE * X * eE ∈ W ∧ eE * X - X * eE ∈ W := by
  have h1 : (1 + eE) * X * (1 - eE) - X ∈ W := W.sub_mem (hu X hX) hX
  have h2 := W.sub_mem (hu _ h1) h1
  rw [tt_eq] at h2
  have h3 : eE * X * eE ∈ W := by
    have := W.smul_mem (-(1 / 2 : K)) h2
    rwa [smul_smul, show -(1 / 2 : K) * -2 = 1 by ring, one_smul] at this
  exact ⟨h3, by rw [t_eq]; exact W.add_mem h1 h3⟩

theorem elementary_mul_mul_elementary (X : Matrix (Fin 2) (Fin 2) K) : eE * X * eE = X 1 0 • eE := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_two] <;> simp [eE]

theorem commutator_elementary_eq (X : Matrix (Fin 2) (Fin 2) K) : eE * X - X * eE = !![X 1 0, X 1 1 - X 0 0; 0, -X 1 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Fin.sum_univ_two] <;> simp [eE]

omit [CharZero K] in
theorem tr2 (X : Matrix (Fin 2) (Fin 2) K) : X.trace = X 0 0 + X 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

theorem e_mem (W : Submodule K (Matrix (Fin 2) (Fin 2) K)) (htr : ∀ X ∈ W, X.trace = 0)
    (hu : ∀ X ∈ W, (1 + eE) * X * (1 - eE) ∈ W) (X : Matrix (Fin 2) (Fin 2) K) (hX : X ∈ W)
    (h0 : X ≠ 0) : (eE : Matrix (Fin 2) (Fin 2) K) ∈ W := by
  obtain ⟨h1, h2⟩ := step W hu X hX
  by_cases a : X 1 0 = 0
  · by_cases b : X 1 1 - X 0 0 = 0
    · have t := htr X hX
      rw [tr2] at t
      have c0 : X 0 0 = 0 := by
        have : (2 : K) * X 0 0 = 0 := by linear_combination t - b
        simpa using this
      have c1 : X 1 1 = 0 := by linear_combination b + c0
      have hx : X = X 0 1 • eE := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [eE, a, c0, c1]
      have hn : X 0 1 ≠ 0 := fun h => h0 (by rw [hx, h, zero_smul])
      generalize X 0 1 = c at hx hn
      rw [hx] at hX
      have hm := W.smul_mem c⁻¹ hX
      rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at hm
    · have hx : eE * X - X * eE = (X 1 1 - X 0 0) • eE := by
        rw [commutator_elementary_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [eE, a]
      have := W.smul_mem (X 1 1 - X 0 0)⁻¹ h2
      rwa [hx, smul_smul, inv_mul_cancel₀ b, one_smul] at this
  · have := W.smul_mem (X 1 0)⁻¹ h1
    rwa [elementary_mul_mul_elementary, smul_smul, inv_mul_cancel₀ a, one_smul] at this

theorem m10 (A B : Matrix (Fin 2) (Fin 2) K) (hBA : B * A = 1) (h : A 1 0 ≠ 0) :
    (A * eE * B : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
  have e : A * eE * B * A = A * eE := by rw [Matrix.mul_assoc, hBA, Matrix.mul_one]
  have e0 := congrFun (congrFun e 1) 0
  have e1 := congrFun (congrFun e 1) 1
  set M := A * eE * B
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
  simp [eE] at e0 e1
  intro hm
  rw [hm, zero_mul, zero_add] at e0 e1
  rcases mul_eq_zero.1 e0 with h' | h'
  · rw [h', zero_mul] at e1; exact h e1.symm
  · exact h h'

theorem h_eq (M : Matrix (Fin 2) (Fin 2) K) (h : M 1 0 ≠ 0) :
    eH = (M 1 0)⁻¹ • (eE * M - M * eE - (M 1 1 - M 0 0) • eE) := by
  rw [commutator_elementary_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [eH, eE, h]

theorem f_eq (M : Matrix (Fin 2) (Fin 2) K) (h : M 1 0 ≠ 0) (ht : M 0 0 + M 1 1 = 0) :
    eF = (M 1 0)⁻¹ • (M - M 0 0 • eH - M 0 1 • eE) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eH, eE, eF, h]
  rw [add_comm] at ht; simp [ht]

theorem x_eq (X : Matrix (Fin 2) (Fin 2) K) (ht : X 0 0 + X 1 1 = 0) :
    X = X 0 1 • eE + X 1 0 • eF + X 0 0 • eH := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eH, eE, eF]
  linear_combination ht

theorem core (W : Submodule K (Matrix (Fin 2) (Fin 2) K)) (htr : ∀ X ∈ W, X.trace = 0)
    (hu : ∀ X ∈ W, (1 + eE) * X * (1 - eE) ∈ W) (A B : Matrix (Fin 2) (Fin 2) K) (hBA : B * A = 1)
    (hA : ∀ X ∈ W, A * X * B ∈ W) (h : A 1 0 ≠ 0) : W = ⊥ ∨ ∀ X, X.trace = 0 → X ∈ W := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff W).1 hW
  have hE := e_mem W htr hu Y hY hY0
  have hM := hA _ hE
  have h1 := m10 A B hBA h
  set M := A * eE * B
  have hC := (step W hu M hM).2
  have hH : (eH : Matrix (Fin 2) (Fin 2) K) ∈ W := by
    rw [h_eq M h1]; exact W.smul_mem _ (W.sub_mem hC (W.smul_mem _ hE))
  have hF : (eF : Matrix (Fin 2) (Fin 2) K) ∈ W := by
    have ht := htr M hM; rw [tr2] at ht
    rw [f_eq M h1 ht]; exact W.smul_mem _ (W.sub_mem (W.sub_mem hM (W.smul_mem _ hH)) (W.smul_mem _ hE))
  intro X hX
  rw [tr2] at hX
  rw [x_eq X hX]
  exact W.add_mem (W.add_mem (W.smul_mem _ hE) (W.smul_mem _ hF)) (W.smul_mem _ hH)

end AdjointUnipotentComputation
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N
namespace AdjointUnipotentConjugation
open AdjointUnipotentComputation
variable {K : Type*} [Field K]

def cj (P Q : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K where
  toFun X := P * X * Q
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem exP (N : Matrix (Fin 2) (Fin 2) K) (h0 : N ≠ 0) (h2 : N * N = 0) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) K, Q * P = 1 ∧ P * Q = 1 ∧ N * P = P * eE := by
  have e00 := congrFun (congrFun h2 0) 0
  have e10 := congrFun (congrFun h2 1) 0
  have e11 := congrFun (congrFun h2 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at e00 e10 e11
  by_cases h : N 1 0 = 0
  · rw [h] at e00 e11
    simp at e00 e11
    have h1 : N 0 1 ≠ 0 := by
      intro h1; apply h0; ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e11, h, h1]
    refine ⟨!![N 0 1, 0; 0, 1], !![(N 0 1)⁻¹, 0; 0, 1], ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, eE, e00, e11, h, h1]
  · refine ⟨!![N 0 0, 1; N 1 0, 0], !![0, (N 1 0)⁻¹; 1, -N 0 0 / N 1 0], ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, eE, h]
    all_goals first | ring1 | linear_combination e00 | linear_combination e10 | (field_simp; ring1) | skip

theorem mul_conj_mul_cancel (P Q X : Matrix (Fin 2) (Fin 2) K) (hPQ : P * Q = 1) : P * (Q * X * P) * Q = X := by
  simp only [← Matrix.mul_assoc, hPQ, Matrix.one_mul]; rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]

theorem trc (P Q X : Matrix (Fin 2) (Fin 2) K) (hQP : Q * P = 1) : (P * X * Q).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, hQP, Matrix.one_mul]

theorem mulVec_single_zero_of_upperTriangular (A : Matrix (Fin 2) (Fin 2) K) (h : A 1 0 = 0) :
    A *ᵥ (Pi.single 0 1 : Fin 2 → K) = A 0 0 • (Pi.single 0 1 : Fin 2 → K) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]

theorem irr_mv {p : ℕ} [Fact p.Prime] (Hs : Subgroup G) (r : Rep 2 (Ql p)) (hI : Irr Hs r)
    (P Q : Matrix (Fin 2) (Fin 2) (Ql p)) (hQP : Q * P = 1) (hPQ : P * Q = 1) :
    ∃ g ∈ Hs, (Q * (r g).val * P) 1 0 ≠ 0 := by
  by_contra hc
  push Not at hc
  set v : Fin 2 → Ql p := P *ᵥ Pi.single 0 1 with hv
  have hQv : Q *ᵥ v = Pi.single 0 1 := by rw [hv, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
  rcases hI (Submodule.span (Ql p) {v}) (by
    intro h hh w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [Matrix.mulVec_smul]
    refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.2 ⟨(Q * (r h).val * P) 0 0, ?_⟩)
    have e : (r h).val *ᵥ v = P *ᵥ ((Q * (r h).val * P) *ᵥ Pi.single 0 1) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ,
        Matrix.one_mul]
    rw [e, mulVec_single_zero_of_upperTriangular _ (hc h hh), Matrix.mulVec_smul]) with h | h
  · have : v = 0 := by simpa using (h ▸ Submodule.mem_span_singleton_self v : v ∈ (⊥ : Submodule (Ql p) _))
    rw [this, Matrix.mulVec_zero] at hQv
    have := congrFun hQv 0
    simp at this
  · have hm : P *ᵥ Pi.single 1 1 ∈ Submodule.span (Ql p) {v} := h ▸ Submodule.mem_top
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 hm
    have e := congrArg (Q *ᵥ ·) hc'
    simp only [Matrix.mulVec_smul, hQv, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec] at e
    have := congrFun e 1
    simp at this

theorem adjointUnipotentIrreducible_aux : AdjointUnipotentIrreducibility.AdU := by
  intro p _ Hs r _ hI ⟨u, _, hne, hsq⟩
  set N := (r u).val - 1 with hN
  clear_value N
  have h2 : N * N = 0 := by rw [← sq]; exact hsq
  obtain ⟨P, Q, hQP, hPQ, hNP⟩ := exP N (hN ▸ sub_ne_zero.2 hne) h2
  have hru : (r u).val = 1 + N := by rw [hN]; abel
  have hinv : (r u)⁻¹.val = 1 - N :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hru, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, h2]; simp)
  have hQN : Q * N = eE * Q := by
    calc Q * N = Q * N * (P * Q) := by rw [hPQ, Matrix.mul_one]
      _ = Q * (N * P) * Q := by simp only [Matrix.mul_assoc]
      _ = eE * Q := by rw [hNP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  intro W htr hst
  obtain ⟨g, hg, hg0⟩ := irr_mv Hs r hI P Q hQP hPQ
  have hmem : ∀ X, X ∈ W.comap (cj P Q) ↔ P * X * Q ∈ W := fun X => Iff.rfl
  have c := core (W.comap (cj P Q)) (fun X hX => by rw [← trc P Q X hQP]; exact htr _ ((hmem X).1 hX))
    (fun X hX => by
      rw [hmem]
      have a1 : (1 + N) * P = P * (1 + eE) := by rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hNP]
      have a2 : Q * (1 - N) = (1 - eE) * Q := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hQN]
      have e : P * ((1 + eE) * X * (1 - eE)) * Q = (r u).val * (P * X * Q) * (r u)⁻¹.val := by
        rw [hru, hinv, show (1 + N) * (P * X * Q) * (1 - N) = ((1 + N) * P) * X * (Q * (1 - N)) by
          simp only [Matrix.mul_assoc], a1, a2]
        simp only [Matrix.mul_assoc]
      rw [e]; exact hst u ‹_› _ ((hmem X).1 hX))
    (Q * (r g).val * P) (Q * (r g)⁻¹.val * P)
    (by
      calc Q * (r g)⁻¹.val * P * (Q * (r g).val * P) = Q * (r g)⁻¹.val * (P * Q) * (r g).val * P := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPQ, Matrix.mul_one, Matrix.mul_assoc Q, (r g).inv_mul, Matrix.mul_one, hQP])
    (fun X hX => by
      rw [hmem]
      have e : P * (Q * (r g).val * P * X * (Q * (r g)⁻¹.val * P)) * Q =
          (P * Q) * (r g).val * (P * X * Q) * (r g)⁻¹.val * (P * Q) := by simp only [Matrix.mul_assoc]
      rw [e, hPQ, Matrix.one_mul, Matrix.mul_one]
      exact hst g hg _ ((hmem X).1 hX)) hg0
  rcases c with h | h
  · left
    rw [eq_bot_iff]
    intro X hX
    have hm : Q * X * P ∈ W.comap (cj P Q) := by rw [hmem, mul_conj_mul_cancel P Q X hPQ]; exact hX
    rw [h, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot, ← mul_conj_mul_cancel P Q X hPQ, hm]; simp
  · right
    intro X hX
    have hm := h (Q * X * P) (by rw [trc Q P X hPQ]; exact hX)
    rw [hmem, mul_conj_mul_cancel P Q X hPQ] at hm
    exact hm

end AdjointUnipotentConjugation
end DeRhamReciprocity.N
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.N
namespace EigenvectorDecomposition
open AdjointUnipotentComputation AdjointUnipotentConjugation
variable {K : Type*} [Field K]

theorem ev (w : Fin 2 → K) : eE *ᵥ w = w 1 • ![1, 0] := by
  ext i; fin_cases i <;> simp [eE, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem dec (w : Fin 2 → K) : w = w 0 • ![1, 0] + w 1 • ![0, 1] := by
  ext i; fin_cases i <;> simp

theorem uniq (N : Matrix (Fin 2) (Fin 2) K) (h0 : N ≠ 0) (h2 : N * N = 0) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) K, P * Q = 1 ∧ Q * P = 1 ∧ ∀ V : Submodule K (Fin 2 → K), V ≠ ⊥ → V ≠ ⊤ →
      (∀ v ∈ V, N *ᵥ v ∈ V) → ∀ v, v ∈ V ↔ (Q *ᵥ v) 1 = 0 := by
  obtain ⟨P, Q, hQP, hPQ, hNP⟩ := exP N h0 h2
  refine ⟨P, Q, hPQ, hQP, fun V hb ht hN => ?_⟩
  have hPQv : ∀ y, P *ᵥ (Q *ᵥ y) = y := fun y => by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
  have hE : ∀ w, P *ᵥ w ∈ V → P *ᵥ (eE *ᵥ w) ∈ V := fun w hw => by
    rw [Matrix.mulVec_mulVec, ← hNP, ← Matrix.mulVec_mulVec]; exact hN _ hw
  have hA : ∀ w, P *ᵥ w ∈ V → w 1 = 0 := by
    intro w hw
    by_contra h1
    have he0 : P *ᵥ ![1, 0] ∈ V := by
      have := V.smul_mem (w 1)⁻¹ (hE w hw)
      rwa [ev, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ h1, one_smul] at this
    have he1 : P *ᵥ ![0, 1] ∈ V := by
      have e : (![0, 1] : Fin 2 → K) = (w 1)⁻¹ • (w - w 0 • ![1, 0]) := by
        ext i; fin_cases i <;> simp [h1, Matrix.vecHead, Matrix.vecTail]
      rw [e, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul]
      exact V.smul_mem _ (V.sub_mem hw (V.smul_mem _ he0))
    apply ht
    rw [eq_top_iff]
    intro y _
    rw [← hPQv y, dec (Q *ᵥ y), Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact V.add_mem (V.smul_mem _ he0) (V.smul_mem _ he1)
  have hB : P *ᵥ ![1, 0] ∈ V := by
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff V).1 hb
    have hw : P *ᵥ (Q *ᵥ y) ∈ V := by rw [hPQv]; exact hy
    have h1 := hA _ hw
    have h00 : (Q *ᵥ y) 0 ≠ 0 := by
      intro h; apply hy0; rw [← hPQv y, dec (Q *ᵥ y), h, h1]; simp
    generalize Q *ᵥ y = z at hw h1 h00
    have e : (![1, 0] : Fin 2 → K) = (z 0)⁻¹ • z := by
      ext i; fin_cases i <;> simp [h1, h00]
    rw [e, Matrix.mulVec_smul]
    exact V.smul_mem _ hw
  intro v
  constructor
  · intro hv; exact hA _ (by rw [hPQv]; exact hv)
  · intro h1
    rw [← hPQv v, dec (Q *ᵥ v), h1, zero_smul, add_zero, Matrix.mulVec_smul]
    exact V.smul_mem _ hB

end EigenvectorDecomposition
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterDeRham
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

structure Line (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb)
    (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ) : Prop where
  fd : Fd M
  plc : IsInvariantPlaceSetAwayFromP p M U
  ne : U.Nonempty
  curveCondition : CurveWithPrescribedPoles.IsCurveWithJPolesAt p M U W
  tate : EllipticTateModule.Tate M W e ρ
  nz : v ≠ 0
  eig : ∀ g ∈ Gal M, (gen (EllipticTateModule.du ρ) g).val *ᵥ v = (χ g : Ql p) • v

def LineCharacterIsDeRham : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  Line p M U W e ρ v χ → ∃ μ : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ)

def PsiEps : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  Line p M U W e ρ v χ → (∃ μ : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ)) →
  ∃ (a : ℤ) (N : Fld), FiniteDimensional ℚ N ∧ M ≤ N ∧
    ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal N, (χ g : Ql p) * χ (c * g * c) = eps p g ^ a

def NoCyclotomicPowerLocal : Prop := CurveWithPrescribedPoles.EllipticPurityWeightOne → ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  Line p M U W e ρ v χ → ∀ (a : ℤ) (N : Fld), FiniteDimensional ℚ N → M ≤ N →
    (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal N, (χ g : Ql p) * χ (c * g * c) = eps p g ^ a) → False

def ExistsElementWeightHalf : Prop := CurveWithPrescribedPoles.EllipticPurityWeightOne → ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  Line p M U W e ρ v χ → ∀ (ι : Ql p ≃+* ℂ) (N : Fld), FiniteDimensional ℚ N → M ≤ N →
    ∃ c, RegularReciprocity.St.IsComplexConjugationElement c ∧ ∃ g ∈ Gal N, ∃ Q : ℝ, 1 < Q ∧ ‖ι (eps p g)‖ = Q ∧
      ‖ι (χ g : Ql p)‖ ^ 2 = Q⁻¹ ∧ ‖ι (χ (c * g * c) : Ql p)‖ ^ 2 = Q⁻¹

def UEl : Prop := CurveWithPrescribedPoles.EllipticPurityWeightOne → ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  Line p M U W e ρ v χ → ∀ (ι : Ql p ≃+* ℂ) (N : Fld), FiniteDimensional ℚ N → M ≤ N →
    ∃ c, RegularReciprocity.St.IsComplexConjugationElement c ∧ ∃ g ∈ Gal N, ∃ Q : ℝ, 1 < Q ∧ ‖ι (eps p g)‖ = Q ∧
      ‖ι (χ g : Ql p)‖ ^ 2 = 1 ∧ (‖ι (χ (c * g * c) : Ql p)‖ ^ 2 = 1 ∨ ‖ι (χ (c * g * c) : Ql p)‖ ^ 2 = Q⁻¹)

end LineCharacterDeRham
end DeRhamReciprocity.N
end
end
