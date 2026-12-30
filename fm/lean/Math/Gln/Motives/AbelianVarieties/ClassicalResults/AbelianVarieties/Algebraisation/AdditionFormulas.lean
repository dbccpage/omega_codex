import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Rigidity

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open Complex MvPolynomial
open scoped Real

namespace LevelThreeAdditionFormulas

lemma eval_smul {σ : Type} [Fintype σ] {Q : MvPolynomial σ ℂ} {e : ℕ} (h : Q.IsHomogeneous e) (s : ℂ) (x : σ → ℂ) :
    eval (s • x) Q = s ^ e * eval x Q := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : ∑ i, k i = e := by
    by_contra hne
    exact mem_support_iff.1 hk (h.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum]))
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk']
  ring

lemma coeff_form {ι σ Z W : Type} [Fintype ι] {b : ι → Z → ℂ} (hb : LinearIndependent ℂ b) {k : W → ι → ℂ}
    {P : W → σ → ℂ} {e : ℕ}
    (h : ∀ z, ∃ Q : MvPolynomial σ ℂ, Q.IsHomogeneous e ∧ ∀ w, ∑ c, k w c * b c z = eval (P w) Q) (c : ι) :
    ∃ Q : MvPolynomial σ ℂ, Q.IsHomogeneous e ∧ ∀ w, k w c = eval (P w) Q := by
  classical
  have key : ∀ x ∈ Submodule.span ℂ (Set.range (flip b)),
      ∃ Q : MvPolynomial σ ℂ, Q.IsHomogeneous e ∧ ∀ w, ∑ c, k w c * x c = eval (P w) Q := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨z, rfl⟩ := hx; exact h z
    | zero => exact ⟨0, isHomogeneous_zero _ _ _, fun w => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨Q, hQ, hx⟩ := hx
      obtain ⟨R, hR, hy⟩ := hy
      exact ⟨Q + R, hQ.add hR, fun w => by simp [mul_add, Finset.sum_add_distrib, hx, hy]⟩
    | smul a x _ hx =>
      obtain ⟨Q, hQ, hx⟩ := hx
      refine ⟨C a * Q, hQ.C_mul a, fun w => ?_⟩
      rw [map_mul, eval_C, ← hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨Q, hQ, hx⟩ := key (Pi.single c 1) (by rw [span_flip_eq_top_iff_linearIndependent.2 hb]; trivial)
  exact ⟨Q, hQ, fun w => by simpa [Pi.single_apply] using hx w⟩

variable {g : ℕ} {τ : sym g} {u : Fin g → ℂ} {f f' k : (Fin g → ℂ) → ℂ}

lemma cl_left (hf : IsClassicalThetaFunction 3 τ u f) (hf' : IsClassicalThetaFunction 3 τ u f') (w : Fin g → ℂ) (a : ℂ) :
    IsClassicalThetaFunction (3 * 2) τ u fun z => f (z + w) * a * f' (z - w) where
  diff := by have := hf.diff; have := hf'.diff; fun_prop
  one j z := by rw [add_right_comm, add_sub_right_comm, hf.one, hf'.one]
  tau j z := by
    rw [add_right_comm, add_sub_right_comm, hf.tau, hf'.tau]
    have : exp (-(π * I * (3 * 2 : ℕ) * τ.1 j j) - 2 * π * I * (3 * 2 : ℕ) * (z j + u j)) =
        exp (-(π * I * (3 : ℕ) * τ.1 j j) - 2 * π * I * (3 : ℕ) * ((z + w) j + u j)) *
        exp (-(π * I * (3 : ℕ) * τ.1 j j) - 2 * π * I * (3 : ℕ) * ((z - w) j + u j)) := by
      rw [← exp_add]
      congr 1
      simp only [Pi.add_apply, Pi.sub_apply]
      push_cast
      ring
    rw [this]
    ring

lemma cl_right (hf : IsClassicalThetaFunction 3 τ u f) (hf' : IsClassicalThetaFunction 3 τ u f') (hk : IsClassicalThetaFunction 3 τ ((3 : ℂ) • u) k) (z : Fin g → ℂ) :
    IsClassicalThetaFunction (3 * 3) τ u fun w => f (z + w) * k w * f' (z - w) where
  diff := by have := hf.diff; have := hf'.diff; have := hk.diff; fun_prop
  one j w := by
    have := hf'.one j (z - (w + Pi.single j 1))
    rw [← add_assoc, hf.one, hk.one, ← this]
    congr 2
    abel
  tau j w := by
    have h := hf'.tau j (z - (w + τ.1 j))
    rw [show z - (w + τ.1 j) + τ.1 j = z - w by abel] at h
    rw [← add_assoc, hf.tau, hk.tau, h]
    have : exp (-(π * I * (3 * 3 : ℕ) * τ.1 j j) - 2 * π * I * (3 * 3 : ℕ) * (w j + u j)) *
        exp (-(π * I * (3 : ℕ) * τ.1 j j) - 2 * π * I * (3 : ℕ) * ((z - (w + τ.1 j)) j + u j)) =
        exp (-(π * I * (3 : ℕ) * τ.1 j j) - 2 * π * I * (3 : ℕ) * ((z + w) j + u j)) *
        exp (-(π * I * (3 : ℕ) * τ.1 j j) - 2 * π * I * (3 : ℕ) * (w j + ((3 : ℂ) • u) j)) := by
      rw [← exp_add, ← exp_add]
      congr 1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    linear_combination (-(f (z + w) * k w * f' (z - (w + τ.1 j)))) * this

end LevelThreeAdditionFormulas
open LevelThreeAdditionFormulas

theorem aSub : StSeries → StBasis → StNoBase → ANormal → AdditionFormulasLevelThree := by
  intro hS hB hN hA g n m hn hm z₀ w₀
  have hv := fun d c hd => (((hS g).2.2 d c hd).2 _ hm.1).2
  have hP := TangentVectorRigidity.isClassicalThetaFunction_Pz_coord m fun c => hv 3 c (by norm_num) _
  have hK := TangentVectorRigidity.isClassicalThetaFunction_Pz_coord (m.1, (3 : ℂ) • m.2.1, m.2.2) fun c => hv 3 c (by norm_num) _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hN g n 3 m (by norm_num) hn hm (z₀ + w₀))
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (hN g n 3 (m.1, (3 : ℂ) • m.2.1, m.2.2) (by norm_num) hn ⟨hm.1, hm.2⟩ w₀)
  obtain ⟨hb, hsp⟩ := hB g (3 * 2) m.1 m.2.1 (by norm_num) hm.1
  choose k hk using fun j w => hsp _ (cl_left (hP i) (hP j) w (ProjectiveMapComplex (m.1, (3 : ℂ) • m.2.1, m.2.2) w l))
  choose A hAh hAe using fun c => hA g n m hn hm 2 _ two_pos (hv (3 * 2) c (by norm_num) m.2.1)
  choose B hBh hBe using fun j c => coeff_form hb (k := k j) (P := ProjectiveMapComplex m) (e := 3) (fun z => by
    obtain ⟨Q, hQ, h⟩ := hA g n m hn hm 3 _ three_pos (cl_right (hP i) (hP j) (hK l) z)
    exact ⟨Q, hQ, fun w => (hk j w z).symm.trans (h w)⟩) c
  refine ⟨fun j => ∑ c, rename Sum.inl (A c) * rename Sum.inr (B j c),
    fun z w => ProjectiveMapComplex m (z + w) i * ProjectiveMapComplex (m.1, (3 : ℂ) • m.2.1, m.2.2) w l, 2, 3, mul_ne_zero hi hl, fun z w s t j => ?_⟩
  rw [mul_assoc (s ^ 2 * t ^ 3), hk j w z, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, eval_rename, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, eval_smul (hAh c), eval_smul (hBh j c),
    ← hAe, ← hBe]
  ring

end AbelianMotives.ClassicalResults₂.SiegelFamily
