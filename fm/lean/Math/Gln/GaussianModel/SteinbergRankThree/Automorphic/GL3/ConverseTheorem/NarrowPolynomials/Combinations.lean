import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.Products

noncomputable section
namespace AutomorphicGLn.Converse.Narrow
open AutomorphicGLn.Statement MvPolynomial Finset Real

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {J K N : ℕ} {ex : Finset ℕ} {T A R θ D y y' r r' : ℝ}
  {b b' : Poly k} {G : Poly k → Prop} {p : Power k → Prop}

def Within (p : Power k → Prop) (y r : ℝ) (b : Poly k) : Prop := ∀ m ∈ b.support, |monomialDegree m - y| ≤ r ∧ ∀ n ∈ m.support, p n

theorem within_C (a : ℂ) : Within p 0 0 (C a) := fun m hm => by simp [mem_singleton.1 (support_monomial_subset hm)]

theorem Within.mono (h : Within p y r b) (le : r ≤ r') : Within p y r' b := fun m hm => (h m hm).imp_left le.trans'

theorem Within.mul (h : Within p y r b) (h' : Within p y' r' b') : Within p (y + y') (r + r') (b * b') := fun m mem => by
  classical
  obtain ⟨m, hm, m', hm', rfl⟩ := mem_add.1 (support_mul _ _ mem)
  exact ⟨by grw [map_add, add_sub_add_comm, abs_add_le, (h m hm).1, (h' m' hm').1],
    fun n hn => (mem_union.1 (Finsupp.support_add hn)).elim ((h m hm).2 n) ((h' m' hm').2 n)⟩

theorem Within.C_mul (h : Within p y r b) (a : ℂ) : Within p y r (C a * b) := by simpa using (within_C a).mul h

theorem Within.sum {ι : Type} {s : Finset ι} {b : ι → Poly k} (h : ∀ i ∈ s, Within p y r (b i)) :
    Within p y r (∑ i ∈ s, b i) := fun m hm => by
  classical
  obtain ⟨i, hi, hm⟩ := mem_biUnion.1 (MvPolynomial.support_sum hm)
  exact h i hi m hm

theorem within_lin {I : Finset (Power k)} (h : ∀ n ∈ I, |deg n - y| ≤ r ∧ p n) (u) : Within p y r (lin I u) :=
  .sum fun n hn => .C_mul (fun m hm => by simpa [mem_singleton.1 (support_monomial_subset hm)] using h n hn) _

def IsCombination (G : Poly k → Prop) (K : ℕ) (A : ℝ) (b : Poly k) : Prop :=
  ∃ (κ : Type) (Q : Finset κ) (c : κ → ℂ) (L : κ → List (Poly k)), ∑ q ∈ Q, ‖c q‖ ≤ A ∧
    (∀ q ∈ Q, (L q).length ≤ K ∧ ∀ f ∈ L q, G f) ∧ b = ∑ q ∈ Q, C (c q) * (L q).prod

omit [NumberField k] in
theorem IsCombination.norm_le (h : IsCombination G K A b) (φ : Poly k → ℂ) (add : ∀ B B', φ (B + B') = φ B + φ B')
    (mul : ∀ a B, ‖φ (C a * B)‖ = ‖a‖ * ‖φ B‖) (hR : 0 ≤ R)
    (H : ∀ (ι : Type) (s : Finset ι) (g : ι → Poly k), #s ≤ K → (∀ i ∈ s, G (g i)) → ‖φ (∏ i ∈ s, g i)‖ ≤ R) :
    ‖φ b‖ ≤ A * R := by
  obtain ⟨κ, Q, c, L, hA, hL, rfl⟩ := h
  grw [← hA, sum_mul, show φ _ = ∑ q ∈ Q, φ _ from map_sum (AddMonoidHom.mk' φ add) _ Q]
  refine norm_sum_le_of_le _ fun q hq => ?_
  rw [mul, ← Fin.prod_univ_getElem]
  gcongr
  exact H _ _ _ (by simpa using (hL q hq).1) fun i _ => (hL q hq).2 _ (List.getElem_mem _)

def IsPrimeSum (K : ℕ) (ex : Finset ℕ) (D T : ℝ) (f : Poly k) : Prop :=
  ∃ x u, x ≤ K * D ∧ len (bin k K ex x) u ≤ T ∧ f = lin (bin k K ex x) u

theorem IsPrimeSum.isLin : IsPrimeSum K ex D T b → IsLin (j₀ K) T b
  | ⟨_, u, _, h⟩ => ⟨_, u, fun _ hn => (mem_bin.1 hn).2.2, h⟩

theorem one_le_j₀ (K : ℕ) : (1 : ℝ) ≤ j₀ K := by norm_cast; unfold j₀; omega

theorem one_le_base (hK : 1 ≤ K) : (1 : ℝ) ≤ K * j₀ K := one_le_mul_of_one_le_of_one_le (mod_cast hK) (one_le_j₀ K)

variable (h : IsCombination (IsPrimeSum K ex D T) K A b) (hK : 1 ≤ K) (hT : 1 ≤ T)
include h hK hT

theorem IsCombination.coeff_le (m) : ‖b.coeff m‖ ≤ A * (K * j₀ K * T) ^ K :=
  h.norm_le (·.coeff m) (by simp) (by simp) (by positivity) fun ι s g hs hg =>
    (coeff_prod_le (by positivity) (by grw [← one_le_j₀, mul_one]) hs (fun i hi => (hg i hi).isLin) m).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_base hK) hT) hs)

variable [IsImaginaryQuadratic k]

theorem IsCombination.gauss_le : ‖gauss (normal b * normal (conjPoly b))‖ ≤ (A * (K * j₀ K * T) ^ K) ^ 2 := by
  have one := one_le_base hK
  have A0 : 0 ≤ A := by obtain ⟨_, _, _, _, h, -⟩ := h; exact le_trans (by positivity) h
  refine (h.norm_le (R := A * ((K * j₀ K * T) ^ 2) ^ K) (fun B => gauss (normal B * normal (conjPoly b))) (by simp [add_mul])
    (by simp [normal_C_mul, mul_assoc, gauss_C_mul]) (by positivity) fun ι s g hs hg => ?_).trans_eq
    (by rw [pow_right_comm]; ring)
  refine h.norm_le (fun B => gauss (normal (∏ i ∈ s, g i) * normal (conjPoly B))) (by simp [mul_add])
    (by simp [normal_C_mul, mul_left_comm _ (C _), gauss_C_mul]) (by positivity) fun ι' t g' ht hg' => ?_
  rw [map_prod conjPoly]
  refine (gauss_prod_le ?_ (fun i hi => (hg i hi).isLin) ht fun i hi => (hg' i hi).isLin.isLin_conjPoly).trans
    (pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le one hT)) hs)
  rw [← mul_assoc, mul_pow _ T]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ one two_ne_zero) (sq_nonneg T)

theorem IsCombination.normal_le (hD : 1 ≤ D) (hT' : T ≤ exp (K * D)) (m) :
    ‖(normal b).coeff m‖ ≤ A * (K * j₀ K * T) ^ K * exp (4 * K ^ 2 * D) := by
  classical
  have one := one_le_base hK
  have K1 : (1 : ℝ) ≤ K := mod_cast hK
  have KD : 1 ≤ K * D := one_le_mul_of_one_le_of_one_le K1 hD
  have two : 2.7 ≤ exp (K * D) := by grw [← KD]; linarith [exp_one_gt_d9]
  have card {x} (hx : x ≤ K * D) : #(bin k K ex x) ≤ 4 * exp (K * D) := by
    have : 1 / (4 * K : ℝ) ≤ log 2 := by grw [← K1]; linarith [log_two_gt_d9]
    grw [show bin k K ex x ⊆ upTo k (K * D + log 2) from fun n hn => mem_upTo.2 (by linarith [(mem_bin.1 hn).1.2]),
      card_upTo, exp_add, exp_log two_pos]
    linarith
  rw [mul_assoc A, show exp (4 * K ^ 2 * D) = (exp (K * D) ^ 4) ^ K by simp only [← exp_nat_mul]; push_cast; ring_nf, ← mul_pow]
  generalize exp (K * D) = E at *
  have V1 := one_le_mul_of_one_le_of_one_le one hT
  have W1 : 1 ≤ K * j₀ K * T * (E ^ 4 / 2) := one_le_mul_of_one_le_of_one_le V1 (by grw [← two]; norm_num)
  have big : 8 * E ≤ E ^ 4 / 2 := by
    have : 16 ≤ E ^ 3 := by grw [← two]; norm_num
    nlinarith
  refine h.norm_le (fun B => (normal B).coeff m) (by simp) (by simp [normal_C_mul]) (by positivity) fun ι s g hs hg => ?_
  refine (normal_prod_le W1 ?_ hs (fun i hi => (hg i hi).isLin) (lcoeff ℂ) (fun m => ?_) (fun i hi B R hB m => ?_) m).trans
    ((pow_le_pow_right₀ (by linarith) hs).trans_eq (by congr 1; ring))
  · grw [← show T ≤ E ^ 4 / 2 by linarith]; exact le_of_eq (by ring)
  · rw [lcoeff_apply, coeff_one]; split_ifs <;> simp
  · obtain ⟨x, u, hx, hu, e⟩ := hg i hi
    have R0 := (norm_nonneg _).trans (hB 0)
    grw [e, lcoeff_apply, coeff_normal_lin_mul_le hu hB, card hx, ← big, ← one]
    exact le_of_eq (by ring)

theorem IsCombination.isNarrowOfSize (hA : 1 ≤ A) (hD : 1 ≤ D) (hT' : T ≤ exp (K * D)) (hy : y ≤ K * D / 3)
    (W : Within (fun n => exp (θ * D) < below n.1 ∧ below n.1 ∉ ex) y (1 / 4) b)
    (small : ∀ (l : Multiset (F.Form × ℝ)) (r : ℕ), r = (l.map fun x => F.rank x.1).sum → r ≤ K →
      (∀ x ∈ l, F.conductor x.1 ≤ exp (θ * D) ∧ |x.2| ≤ N) → ∀ m, monomialDegree m < y - r * D / 3 → 1 ≤ r →
      ‖(translate (l.map fun x => shift (F.seq x.1) (x.2 + 1 / 2)).sum b).coeff m‖ ≤ exp (-D ^ 2)) :
    IsNarrowOfSize F K N ex θ D y (A * (K * j₀ K * T) ^ K) b := by
  have R1 := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (n := K) (one_le_mul_of_one_le_of_one_le (one_le_base hK) hT))
  have h₁ := h.coeff_le hK hT
  have h₂ := h.gauss_le hK hT
  have h₃ := h.normal_le hK hT hD hT'
  generalize A * (K * j₀ K * T) ^ K = R at *
  have R0 : 0 < R := by linarith
  have le {z : ℂ} {t : ℝ} (h : ‖z‖ ≤ R * t) : ‖(R : ℂ)⁻¹ * z‖ ≤ t := by
    rwa [norm_mul, norm_inv, Complex.norm_of_nonneg R0.le, inv_mul_le_iff₀ R0]
  have W := W.C_mul (R : ℂ)⁻¹
  have V (n : Power k) (hn : n ∈ (C (R : ℂ)⁻¹ * b).vars) : exp (θ * D) < below n.1 ∧ below n.1 ∉ ex :=
    have ⟨m, hm, hn⟩ := (mem_vars_iff_mem_support n).1 hn; (W m hm).2 n hn
  refine ⟨R0.le, C (R : ℂ)⁻¹ * b, ⟨⟨fun n hn => (V n hn).1, fun m hm => (W m hm).1, hy, fun l r e hr hl m hm one => ?_⟩,
    ⟨fun n hn => (V n hn).2, fun m hm => by linarith [le_of_abs_le (W m hm).1], fun m => ?_⟩, fun m => ?_, ?_⟩, ?_⟩
  · rw [map_mul, translate_C, coeff_C_mul]
    exact le ((small l r e hr hl m hm one).trans (le_mul_of_one_le_left (exp_pos _).le R1))
  · rw [coeff_C_mul]; exact le (by simpa using h₁ m)
  · rw [normal_C_mul, coeff_C_mul]; exact le (h₃ m)
  · rw [map_mul conjPoly, conjPoly_C, normal_C_mul, normal_C_mul, mul_assoc, mul_left_comm (normal b), gauss_C_mul, gauss_C_mul,
      map_inv₀, Complex.conj_ofReal]
    exact le (le (by linarith))
  · rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (mod_cast R0.ne'), C_1, one_mul]

end AutomorphicGLn.Converse.Narrow
