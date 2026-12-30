import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.RankOneFactors

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function
variable {Z : Flow} {L : Lin} [World L]

def Adm (s : Finset ℕ) (n : ℕ → ℝ) (f : ℕ → Test Z) : Prop := ∀ i ∈ s, 0 ≤ f i ∧ μ (f i) ≤ n i

theorem Adm.update {s n y} {f : ℕ → Test Z} {g} (h : Adm s n f) (p : 0 ≤ g) (l : μ g ≤ n y) : Adm s n (update f y g) := fun i hi => by
  by_cases e : i = y
  exacts [by simp [*], by simpa [e] using h i hi]

theorem excess_step_le₅ {A B : L.Sub Unit} {a : ℝ} (h : IsSubbundlePair A B) (k : SlopesLe 0 ⊥ A (-a)) {v : ℝ} (l : a ≤ v) :
    (v - a) * exc A (step ⊥ B (-v)) ≤ ht A - rk A * a := by
  have q := isSubbundlePair_bot h.1
  have x := slopesLe_zero.1 k _ (bundle_step q (-v)) bot_le (step_le q _)
  have y := ht_step_le_right q (-v)
  have z := excess_mono₃ (le_refl A) (step_mono q (isSubbundlePair_bot h.2) le_rfl h.3 (-v))
  rw [excess_of_ge₂ (step_le q _)] at z; rw [ht_bot, rk_bot] at x
  nlinarith

namespace PointEnsembleRules
variable {T : Tr Z} (P : PointEnsembleRules L T) {s : Finset ℕ} {w n n' : ℕ → ℝ} {f : ℕ → Test Z} {y : ℕ} {v C : ℝ} {M : L.Sub Unit}

theorem Ks_eq_erase_inf (h : y ∈ s) (w φ) : P.KernelInfimum s w φ = P.KernelInfimum (s.erase y) w φ ⊓ P.K y (w y) (φ y) := by
  conv_lhs => rw [← insert_erase h, KernelInfimum, inf_insert, inf_comm]
  rfl

theorem Ks_congr_of_eqOn (w) {φ φ' : ℕ → Z → ℝ} (h : ∀ i ∈ s, φ i = φ' i) : P.KernelInfimum s w φ = P.KernelInfimum s w φ' := inf_congr rfl fun i hi => by rw [h i hi]

theorem inf_K_inf {a b m : ℝ} (h : ∀ φ, IsBoundedProfile φ → mass φ ≤ m → rk (M ⊓ P.K y v φ) = a + b * mass φ) {A B : Z → ℝ} (p : IsBoundedProfile A) (q : IsBoundedProfile B)
    (l : mass (A ⊔ B) ≤ m) : M ⊓ P.K y v A ⊔ M ⊓ P.K y v B = M ⊓ P.K y v (A ⊓ B) := by
  refine eq_of_le_of_rk_le (sup_le (inf_le_inf_left _ (P.K_anti _ _ (p.inf q) p inf_le_left))
    (inf_le_inf_left _ (P.K_anti _ _ (p.inf q) q inf_le_right))) ?_
  have e := rk_sup_add_inf (M ⊓ P.K y v A) (M ⊓ P.K y v B)
  have h {φ} (k : IsBoundedProfile φ) (x : φ ≤ A ⊔ B) := h φ k ((mass_mono k.1 (p.sup q).1 x).trans l)
  rw [← inf_inf_distrib_left, ← P.K_sup _ _ p q, h (p.sup q) le_rfl, h p le_sup_left, h q le_sup_right] at e
  rw [h (p.inf q) inf_le_sup]
  linear_combination -e + b * p.mass_sup q

theorem rk_K_eq (y) (p : 0 < v) (φ) (k : IsBoundedProfile φ) (l : mass φ ≤ v) : rk (P.K y v φ) = 1 + -v⁻¹ * mass φ := by
  have := P.rk_K y p k
  rw [max_eq_left (by linarith)] at this; field_simp; linarith

theorem K_inf (y) (h : 0 < v) {A B : Z → ℝ} (p : IsBoundedProfile A) (q : IsBoundedProfile B) (l : mass (A ⊔ B) ≤ v) : P.K y v (A ⊓ B) = P.K y v A ⊔ P.K y v B := by
  simpa using (P.inf_K_inf (M := ⊤) (by simpa only [top_inf_eq] using P.rk_K_eq y h) p q l).symm

theorem slopesGe_of_affine (hM : Bdl M) (pw : ∀ i ∈ s, 0 < w i) (hf : ∀ i ∈ s, 0 ≤ f i ∧ T.Fits (f i) (n i) (n' i)) (hv : ∑ i ∈ s, n' i < v)
    (affine : ∀ g, Adm s n g → ∀ y ∈ s, ∃ a b, ∀ φ, IsBoundedProfile φ → mass φ ≤ n y → rk (M ⊓ P.KernelInfimum (s.erase y) w (g ·) ⊓ P.K y (w y) φ) = a + b * mass φ)
    (hC : 0 ≤ C) (height : ∀ g, Adm s n g → ht (M ⊓ P.KernelInfimum s w (g ·)) - rk (M ⊓ P.KernelInfimum s w (g ·)) * ∑ i ∈ s, ν (g i) ≤ C * ∑ i ∈ s, T.E (g i)) :
    SlopesGe 0 ⊥ (M ⊓ P.KernelInfimum s w (f ·)) (-v) := by
  have b := Bdl.inf hM (P.bdl_Ks_of_nonneg w fun i hi => (hf i hi).1)
  suffices ∀ t ⊆ s, ∀ η > 0, ∃ ε > 0, ∀ g, Adm s n g → (∀ i ∈ s, f i ≤ g i ∧ ν (g i) ≤ n' i ∧ if i ∈ t then g i = f i else T.E (g i) ≤ ε) →
      exc (M ⊓ P.KernelInfimum s w (g ·)) (step ⊥ (M ⊓ P.KernelInfimum s w (f ·)) (-v)) ≤ η by
    refine (step_eq_right (isSubbundlePair_bot b)).1 ((step_le (isSubbundlePair_bot b) _).antisymm (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' ?_)))
    refine le_of_forall_gt_imp_ge_of_dense fun η p => (this s subset_rfl η p).elim fun ε h => ?_
    exact h.2 f (fun i hi => ⟨(hf i hi).1, (hf i hi).2.le.1⟩) fun i hi => ⟨le_rfl, (hf i hi).2.le.2, by simp [hi]⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ η p
    obtain ⟨ε, q, l⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 hv) p) (C * s.card)
    refine ⟨ε, q, fun g a h => ?_⟩
    have N := sum_le_sum fun i hi => (h i hi).2.1
    have E := sum_le_card_nsmul s (fun i => T.E (g i)) ε fun i hi => by simpa using (h i hi).2.2
    have k := P.bdl_Ks_of_nonneg w fun i hi => (a i hi).1
    have := (excess_step_le₅ ⟨Bdl.inf hM k, b, inf_le_inf_left _ (inf_mono_fun fun i hi => P.K_anti _ _ (isBoundedProfile_of_nonneg (hf i hi).1) (isBoundedProfile_of_nonneg (a i hi).1) (h i hi).1)⟩
      ((P.slopesLe_kernelInfimum w fun i hi => (a i hi).1).sub inf_le_right) (N.trans hv.le)).trans (height g a)
    rw [nsmul_eq_mul] at E
    by_contra! x
    nlinarith [mul_le_mul_of_nonneg_left E hC]
  | insert y t hy ih =>
    intro l η p
    obtain ⟨m, l⟩ := insert_subset_iff.1 l
    obtain ⟨η', p, H⟩ := (hf y m).2.span (hf y m).1 (pw y m) p
    obtain ⟨ε, q, ih⟩ := ih l η' p
    refine ⟨ε, q, fun g a h => ?_⟩
    obtain ⟨_, _, e⟩ := affine g a y m
    rw [P.Ks_eq_erase_inf m w (g ·), ← inf_assoc, show g y = f y by simpa using (h y m).2.2]
    refine H ε q (fun φ => exc (M ⊓ P.KernelInfimum (s.erase y) w (g ·) ⊓ P.K y (w y) φ) _) (fun A B p q l => ?_) (fun A p l => ?_) fun A l x x' E => ?_
    · rw [← P.inf_K_inf e p q l]; exact excess_sup_le₂ ..
    · refine le_trans (mul_le_mul_of_nonneg_left ((sub_le_iff_le_add.2 (excess_triangle₄ ..)).trans ((excess_inf_inf ..).trans ?_)) (pw y m).le)
        (P.width_mul_excess_le_mass_sub y (pw y m) (isBoundedProfile_of_nonneg (hf y m).1) p l)
      simp
    · have := ih (update g y A) (a.update ((hf y m).1.trans l) x) fun i hi => by
        by_cases e : i = y
        exacts [by simp [e, hy, l, x', E], by simpa [e] using h i hi]
      rwa [P.Ks_eq_erase_inf m w (update g y A ·), P.Ks_congr_of_eqOn (s := s.erase y) (φ' := (g ·)) w (by simp +contextual), update_self, ← inf_assoc] at this

theorem slopesGe_K (y) {A : Test Z} {a b w : ℝ} (p : 0 ≤ A) (h : T.Fits A a b) (l : a < w) (l' : b < v) : SlopesGe 0 ⊥ (P.K y w A) (-v) := by
  have pw : 0 < w := by linarith [μ_nonneg p, h.le.1]
  simpa [KernelInfimum] using P.slopesGe_of_affine (s := {y}) (f := fun _ => A) (w := fun _ => w) (v := v) Bdl.top (fun _ _ => pw) (fun _ _ => ⟨p, h⟩) (by simpa)
    (fun g _ i hi => ⟨1, -w⁻¹, fun φ k x => by simpa [KernelInfimum, mem_singleton.1 hi] using P.rk_K_eq y pw φ k (x.trans l.le)⟩) (inv_pos.2 pw).le
    fun g k => by
      obtain ⟨k, x⟩ := k y (by simp)
      have := P.ht_K y k (x.trans_lt l)
      simp only [KernelInfimum, inf_singleton, top_inf_eq, sum_singleton, P.rk_K_eq y pw _ (isBoundedProfile_of_nonneg k) (x.trans l.le), Tr.hgt, mass_coe] at this ⊢
      field_simp; linarith

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
