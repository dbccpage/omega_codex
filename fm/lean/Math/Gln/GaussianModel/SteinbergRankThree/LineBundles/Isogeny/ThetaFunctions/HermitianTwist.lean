import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.ProductOfCurves
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.DirectImage
import Mathlib.LinearAlgebra.Matrix.PosDef
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix Module Function
open scoped UpperHalfPlane Real ComplexConjugate ComplexOrder
variable {ι : Type*} {τ : ι → ℍ} {M P : Matrix ι ι ℂ} {i j : ι}

structure IsPolarisation (τ : ι → ℍ) (M : Matrix ι ι ℂ) : Prop where
  posDef : M.PosDef
  mem (i j : ι) : M i j ∈ homs (τ i) (τ j)

namespace IsPolarisation
variable (h : IsPolarisation τ M)
include h

theorem conj_eq (i j) : conj (M i j) = M j i := h.posDef.1.apply j i

theorem exists_nat (i) : ∃ d : ℕ, NeZero d ∧ M i i = d := by
  obtain ⟨d, e⟩ := exists_int_of_homs (h.mem i i) (h.conj_eq i i)
  have p : 0 < d := by simpa [e] using h.posDef.diag_pos (i := i)
  lift d to ℕ using p.le
  exact ⟨d, ⟨by omega⟩, e⟩

variable [Fintype ι] [DecidableEq ι]

theorem finrank_twist (c) : finrank ℂ (Axial τ M c) = finrank ℂ (Axial τ M 0) := by
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 h.posDef.isUnit c
  exact Axial.finrank_shift a

theorem comp (n : P.det ≠ 0) (k : ∀ i j, P i j ∈ homs (τ i) (τ j) ∧ conj (P i j) ∈ homs (τ j) (τ i)) : IsPolarisation τ (Pᴴ * M * P) :=
  ⟨h.posDef.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 (P.isUnit_iff_isUnit_det.2 n.isUnit)),
    fun i j => sum_mem fun b _ => mul_mem_homs (sum_mem fun a _ => mul_mem_homs (k a i).2 (h.mem a b)) (k b j).1⟩

theorem finrank_stretch (i : ι) {n : ℕ} (hn : 0 < n) (hP : P = diagonal (update 1 i (n : ℂ))) :
    finrank ℂ (Axial τ (Pᴴ * M * P) 0) = n ^ 2 * finrank ℂ (Axial τ M 0) := by
  have int i := exists_int_of_homs (h.mem i i) (h.conj_eq i i)
  have (c : ι → ℂ) : FiniteDimensional ℂ (Axial τ M c) := Axial.finiteDimensional int
  obtain ⟨d, e⟩ := int i
  have e' : (Pᴴ * M * P) i i = (n ^ 2 * d : ℤ) := by simp [hP, e]; ring
  have dg {j} (k : j ≠ i) : (Pᴴ * M * P) j j = M j j := by simp [hP, k]
  have mv (x j) : ((Pᴴ * M * P) *ᵥ x) j = conj (update (1 : ι → ℂ) i n j) * (M *ᵥ update x i (n * x i)) j := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP, diagonal_conjTranspose, mulVec_diagonal]
    congr 2; ext k; by_cases e : k = i <;> simp [mulVec_diagonal, e]
  have up {j} (k : j ≠ i) (x : ι → ℂ) (y w) : update (x + Pi.single j w) i y = update x i y + Pi.single j w := by
    ext l; by_cases e : l = i <;> simp [e, k]
  generalize Pᴴ * M * P = N at *
  let B (q : Fin n × Fin n) := Axial τ M (Pi.single i (-(smallPeriod (τ i) q / n)))
  let J (g : ∀ q, B q) (x : ι → ℂ) := joinPieces (τ i) (fun q y => (g q).1 (update x i y)) (x i)
  have line (g : ∀ q, B q) (x q) : Automorphic (τ i) d ((M *ᵥ update x i 0) i - smallPeriod (τ i) q / n) fun y => (g q).1 (update x i y) :=
    (Axial.line (g q).2 e x).2.cast rfl (by simp [sub_eq_add_neg])
  have hJ (g) : J g ∈ Axial τ N 0 := by
    refine ⟨.fun_sum fun q _ => .mul (by fun_prop) ((g q).2.1.comp (differentiable_update i differentiable_id (by fun_prop))), fun j => ?_⟩
    rcases eq_or_ne j i with rfl | k
    · exact (axis_iff e').2 fun x => by simpa [J, mv] using Automorphic.joinPieces (line g x)
    · intro x p; simp [J, joinPieces, up k, (g _).2.2, dg k, mv, k, Finset.mul_sum, mul_left_comm]
  let S (f : Axial τ N 0) (q : Fin n × Fin n) (x : ι → ℂ) := splitPiece (τ i) d ((M *ᵥ update x i 0) i) (fun y => f.1 (update x i y)) q (x i)
  have hS (f q) : S f q ∈ B q := by
    have nz : (n : ℂ) ≠ 0 := mod_cast hn.ne'
    refine ⟨.fun_sum fun p _ => .mul (.inv ?_ (by simp [nz])) (.mul (by fun_prop)
      (f.2.1.comp (differentiable_update i differentiable_id (by fun_prop)))), fun j => ?_⟩
    · simp only [mulVec_update]; unfold mulVec dotProduct; fun_prop
    rcases eq_or_ne j i with rfl | k
    · exact (axis_iff e).2 fun x => by
        simpa [S, sub_eq_add_neg] using Automorphic.splitPiece (c := (M *ᵥ update x j 0) j) ((Axial.line f.2 e' x).2.cast rfl (by simp [mv])) q
    intro x p
    simp only [S, splitPiece, fibreMean, Finset.mul_sum, up k, f.2.2, dg k, mv, mulVec_add_single, Pi.add_apply, Pi.single_eq_of_ne k,
      Pi.single_eq_of_ne' k, update_of_ne k, update_self, update_idem, Pi.one_apply, Pi.zero_apply, map_one, one_mul, add_zero,
      mul_div_cancel₀ _ nz, mulVec_update x i j, add_sub_cancel_left, add_sub_right_comm _ (M i j * _), multiplier_eq_axisFactor, axisFactor_shift,
      expUnit_homs (h.mem i j), h.conj_eq, smul_eq_mul, smallPeriod]
    congr! 1; field_simp [expUnit_ne_zero]
  let E : (∀ q, B q) ≃ₗ[ℂ] Axial τ N 0 :=
  { toFun g := ⟨J g, hJ g⟩
    invFun f q := ⟨S f q, hS f q⟩
    map_add' _ _ := by ext; simp [J, joinPieces, mul_add, Finset.sum_add_distrib]
    map_smul' _ _ := by ext; simp [J, joinPieces, Finset.mul_sum, mul_left_comm]
    left_inv g := by ext q x; simp [S, J, split_join (line g x)]
    right_inv f := by ext x; simp [S, J, join_split hn] }
  rw [← E.finrank_eq, finrank_pi_fintype, Fintype.sum_congr _ _ fun q => h.finrank_twist _]; simp [sq]

theorem shear_mem {r : ℂ} (hr : r ∈ homs (τ i) (τ j)) (hr' : conj r ∈ homs (τ j) (τ i)) (hP : P = transvection i j (2 * r))
    {f} (hf : f ∈ Axial τ M 0) : (fun x => f (P *ᵥ x)) ∈ Axial τ (Pᴴ * M * P) 0 := by
  have hP' : Pᴴ = transvection j i (2 * conj r) := by simp [hP, transvection]
  have mv (i j : ι) (s : ℂ) (x) : transvection i j s *ᵥ x = x + Pi.single i (s * x j) := by
    simp [transvection, add_mulVec, single_mulVec, Pi.single]
  refine ⟨hf.1.comp (by unfold mulVec dotProduct; fun_prop), fun k x p => ?_⟩
  simp only [mulVec_add, ← mulVec_mulVec]
  generalize P *ᵥ x = x
  rw [hP', hP]
  rcases ne_or_eq k j with n | rfl
  · simp [mv, n, hf.2]
  obtain ⟨q, e⟩ := hr.2 _ (period_mem p)
  have e : period (τ i) (q + q) = 2 * r * period (τ k) p := by rw [map_add, e]; ring
  obtain ⟨d, hd⟩ := exists_int_of_homs (h.mem i i) (h.conj_eq i i)
  have t := mul_mem_homs hr' (h.mem i k)
  obtain ⟨a, ha⟩ := exists_int_of_homs (add_mem t (mul_mem_homs (h.mem k i) hr)) (by simp [h.conj_eq]; ring)
  obtain ⟨b, hb⟩ := exists_int_of_homs (mul_mem_homs hr' hr) (by simp [mul_comm])
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (expUnit_homs t p p)
  simp only [mv, Pi.single_eq_same, ← e, ← add_assoc, hf.2, mulVec_add_single]
  rw [← mul_assoc]; congr 1
  simp only [axisFactor, expUnit, ← Complex.exp_add, e]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m + d * (q.1 + q.2 + 2 * q.1 * q.2) - (a + 2 * b * d) * (p.1 + p.2 + p.1 * p.2), ?_⟩
  simp [h.conj_eq, hd, ← ha, ← hb, map_ofNat] at hm ⊢
  linear_combination hm + 2 * π * conj (period (τ k) p) * (d * r * period (τ k) p + (M *ᵥ x) i + M i k * period (τ k) p) * hr'.1.symm

theorem shear {r : ℂ} (n : i ≠ j) (hr : r ∈ homs (τ i) (τ j)) (hr' : conj r ∈ homs (τ j) (τ i)) (hP : P = transvection i j (2 * r)) :
    IsPolarisation τ (Pᴴ * M * P) ∧ finrank ℂ (Axial τ M 0) = finrank ℂ (Axial τ (Pᴴ * M * P) 0) := by
  have k : IsPolarisation τ (Pᴴ * M * P) := h.comp (by simp [hP, n]) fun a b => by
    by_cases e : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := e; simp [hP, transvection, n, two_mul, add_mem, hr, hr']
    · by_cases l : a = b
      · subst l; simpa [hP, transvection, e] using int_mem_homs 1
      · simp [hP, transvection, e, l]
  let Q := transvection i j (2 * -r)
  have a : P * Q = 1 := by simp [hP, Q, transvection_mul_transvection_same _ _ n]
  have e : Qᴴ * (Pᴴ * M * P) * Q = (P * Q)ᴴ * M * (P * Q) := by simp [mul_assoc]
  exact ⟨k, LinearEquiv.finrank_eq
  { toFun f := ⟨_, h.shear_mem hr hr' hP f.2⟩
    invFun f := ⟨fun x => f.1 (Q *ᵥ x), by simpa [e, a] using k.shear_mem (P := Q) (neg_mem hr) (by simpa) rfl f.2⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := by simp [a]
    right_inv _ := by simp [mul_eq_one_comm.1 a] }⟩

theorem exists_clear (n : i ≠ j) : ∃ N, IsPolarisation τ N ∧ (finrank ℂ (Axial τ N 0) = N.det → finrank ℂ (Axial τ M 0) = M.det) ∧
    ∀ a ≠ j, N a j = 2 * (M i i * M a j - M a i * M i j) ∧ ∀ b ≠ j, N a b = M a b := by
  obtain ⟨d, _, e⟩ := h.exists_nat i
  obtain ⟨D, hD⟩ : ∃ D : Matrix ι ι ℂ, D = diagonal (update 1 j ((2 * d : ℕ) : ℂ)) := ⟨_, rfl⟩
  have dD : D.det = 2 * d := by simp [hD, Finset.prod_update_of_mem]
  have k : IsPolarisation τ (Dᴴ * M * D) := h.comp (by simp [dD, NeZero.ne]) fun a b => by
    rcases ne_or_eq a b with l | rfl
    · simp [hD, l]
    by_cases l : a = j
    · simpa [hD, l, map_ofNat] using int_mem_homs (2 * d)
    · simpa [hD, l] using int_mem_homs 1
  obtain ⟨k, r⟩ := k.shear n (neg_mem (h.mem i j)) (by simpa [h.conj_eq] using h.mem j i) rfl
  refine ⟨_, k, fun z => ?_, fun a l => ?_⟩
  · rw [← r, h.finrank_stretch j (by simp [NeZero.pos]) hD] at z
    simp [dD, n] at z
    exact mul_left_cancel₀ (a := (2 * d : ℂ) ^ 2) (by simp [NeZero.ne]) (by linear_combination z)
  · rw [show (transvection i j (2 * -M i j))ᴴ = transvection j i (star (2 * -M i j)) by simp [transvection]]
    exact ⟨by simp [l, hD, n, e]; ring, fun b m => by simp [l, m, hD]⟩

theorem finrank_eq (c) : finrank ℂ (Axial τ M c) = M.det := by
  suffices ∀ (s : Finset ι) (M), IsPolarisation τ M → (∀ a ∉ s, ∀ b ∉ s, a ≠ b → M a b = 0) → finrank ℂ (Axial τ M 0) = M.det from
    h.finrank_twist c ▸ this .univ M h (by simp)
  clear h
  intro s
  induction s using Finset.induction with
  | empty =>
    intro M h z
    choose d _ e using h.exists_nat
    obtain rfl : M = diagonal fun i => (d i : ℂ) := by ext a b; by_cases k : a = b <;> simp [k, e, z]
    simp [Axial.finrank_diagonal]
  | insert j s _ ih =>
    suffices ∀ (t : Finset ι) (M), IsPolarisation τ M → (∀ a ∉ insert j s, ∀ b ∉ insert j s, a ≠ b → M a b = 0) →
      (∀ a ∉ insert j s, a ∉ t → M a j = 0) → finrank ℂ (Axial τ M 0) = M.det from fun M h z => this .univ M h z (by simp)
    intro t
    induction t using Finset.induction with
    | empty =>
      refine fun M h z k => ih M h fun a ha b hb n => ?_
      have : M b j = 0 → M j b = 0 := fun z => by simp [← h.conj_eq b, z]
      grind
    | insert i t _ ih =>
      intro M h z k
      by_cases m : i ∈ insert j s
      · exact ih M h z (by grind)
      obtain ⟨N, hN, r, e⟩ := h.exists_clear (i := i) (j := j) (by grind)
      refine r (ih N hN (fun a ha b hb n => ((e a (by grind)).2 b (by grind)).trans (z a ha b hb n)) fun a ha ht => ?_)
      rw [(e a (by grind)).1]
      by_cases n : a = i
      · simp [n]
      · simp [z a ha i m n, k a ha (by grind)]

end IsPolarisation
