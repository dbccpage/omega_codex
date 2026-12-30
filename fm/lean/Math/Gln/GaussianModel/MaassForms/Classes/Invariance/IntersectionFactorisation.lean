import Gln.GaussianModel.MaassForms.Classes.Invariance.NumericalRing
import Gln.GaussianModel.MaassForms.Classes.Invariance.LinearFunctionals

noncomputable section
namespace Maass.Varieties
open GaussianFoundations Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {ξ η ρ : 𝓕.Cl}
  {c : 𝓕.Chow} {i j : ι} {X : ∀ n, Sys (Ω n)}

variable (𝓕) in
def off (i : ι) : Submodule ℝ 𝓕.Cl := .span ℝ {ξ | Nef ξ ∧ 𝓕.degree i ξ = 0}

variable (𝓕) in
def chowOff (i : ι) : Subalgebra ℝ 𝓕.Chow := Algebra.adjoin ℝ (Cl.toChow '' 𝓕.off i)

theorem coe_mem_chowOff (h : ξ ∈ 𝓕.off i) : ↑ξ ∈ 𝓕.chowOff i := Algebra.subset_adjoin ⟨ξ, h, rfl⟩

theorem Nef.mem_off (h : Nef ξ) (z : 𝓕.degree i ξ = 0) : ξ ∈ 𝓕.off i := Submodule.subset_span ⟨h, z⟩

variable [Nonempty ι]

theorem ruling_mem_off (h : j ≠ i) : 𝓕.ruling j ∈ 𝓕.off i := by classical exact (nef_ruling ..).mem_off (by simp [degree_ruling, h.symm])

theorem cls_mem_off (z : 𝓕.deg X i = 0) : 𝓕.cls X ∈ 𝓕.off i := by
  by_cases x : 𝓕.Rational X
  exacts [(Nef.cls X).mem_off ((degree_cls x i).trans z), cls_of_not x ▸ zero_mem _]

theorem degree_of_off (h : ξ ∈ 𝓕.off i) : 𝓕.degree i ξ = 0 := Submodule.span_le (p := (𝓕.degree i).ker).2 (fun _ h => h.2) h

theorem num_ruling_sq (i) : 𝓕.num (𝓕.ruling i) ^ 2 = 0 := by
  simpa using (num_eq_iff (c := (𝓕.ruling i : 𝓕.Chow) ^ (2 : ℕ)) (c' := 0)).2 (by simp [inter_ruling_sq])

theorem inter_sum_ruling_pow (s : Finset ι) (a : ι → ℝ) (c : 𝓕.Chow) :
    𝓕.inter (c * (∑ j ∈ s, a j • (𝓕.ruling j : 𝓕.Chow)) ^ s.card) = s.card.factorial * (∏ j ∈ s, a j) * 𝓕.inter (c * ∏ j ∈ s, (𝓕.ruling j : 𝓕.Chow)) := by
  simp [← number_num, Invariance.sum_pow_card, smul_pow, num_ruling_sq, Finset.prod_smul, mul_assoc]

theorem vol_sum_rulings (a : ι → ℝ) : 𝓕.vol (∑ j, a j • 𝓕.ruling j) = ∏ j, a j := by
  have := 𝓕.inter_sum_ruling_pow .univ a 1
  simp [inter_prod_ruling] at this
  simp [vol, this, Nat.factorial_ne_zero]

private theorem inter_mul_pow {m : ℕ} (h : m + 1 ≠ Fintype.card ι) : 𝓕.inter (η * (ξ : 𝓕.Chow) ^ m) = 0 := by
  simpa [Fin.prod_univ_succ] using 𝓕.isInter.other .univ (Fin.cons η fun _ : Fin m => ξ) (by simpa)

private theorem polarise (h : c ∈ 𝓕.chowOff i) (L : 𝓕.Chow →ₗ[ℝ] ℝ) (ρ : 𝓕.Cl)
    (z : ∀ ξ, Nef ξ → 𝓕.degree i ξ = 0 → ∀ m : ℕ, L (((ρ + ξ : 𝓕.Cl) : 𝓕.Chow) ^ m) = 0) : L c = 0 := by
  let K := {ξ | Nef ξ ∧ 𝓕.degree i ξ = 0}
  refine Invariance.polarise (B := (fun ξ => ((ρ + ξ : 𝓕.Cl) : 𝓕.Chow)) '' K) (D := SymmetricAlgebra.ι ℝ _ '' K) ⟨_, 0, by simp [K], rfl⟩ ?_ ?_ L
    (Set.forall_mem_image.2 fun ξ k => z ξ k.1 k.2)
  · rintro _ ⟨ξ, a, rfl⟩ _ ⟨η, b, rfl⟩ t p
    exact ⟨ξ + t • η, ⟨a.1.add (b.1.smul p), by simp [a.2, b.2]⟩, by simp [Cl.toChow, add_assoc]⟩
  · rwa [← Algebra.adjoin_span, Submodule.span_image]

theorem inter_of_off (h : c ∈ 𝓕.chowOff i) : 𝓕.inter c = 0 := polarise h _ 0 fun ξ n z m => by
  rw [zero_add]
  obtain rfl | ne := eq_or_ne m (Fintype.card ι)
  · have := n.vol_le.trans_eq (Finset.prod_eq_zero (Finset.mem_univ i) z)
    rw [vol, div_le_iff₀ (by positivity), zero_mul] at this
    exact this.antisymm ((Moving.of n).pow _).inter_nonneg
  · simpa using 𝓕.isInter.other (.range m) (fun _ => ξ) (by simpa)

private theorem inter_swap (r : Nef ρ) (z : 𝓕.degree i ρ = 0) (x : ξ ∈ 𝓕.off i) (m : ℕ) (p : 0 < 𝓕.inter (𝓕.ruling i * (ρ * (ρ : 𝓕.Chow) ^ m))) :
    𝓕.inter (η * (ξ * (ρ : 𝓕.Chow) ^ m)) * 𝓕.inter (𝓕.ruling i * (ρ * (ρ : 𝓕.Chow) ^ m)) =
      𝓕.inter (η * (ρ * (ρ : 𝓕.Chow) ^ m)) * 𝓕.inter (𝓕.ruling i * (ξ * (ρ : 𝓕.Chow) ^ m)) := by
  obtain ⟨B, e⟩ : ∃ B : 𝓕.Cl →ₗ[ℝ] 𝓕.Cl →ₗ[ℝ] ℝ, ∀ a b : 𝓕.Cl, 𝓕.inter (a * (b * (ρ : 𝓕.Chow) ^ m)) = B a b :=
    ⟨.mk₂ ℝ (fun a b => 𝓕.inter (a * (b * (ρ : 𝓕.Chow) ^ m))) (by simp [add_mul]) (by simp) (by simp [add_mul, mul_add]) (by simp), fun _ _ => rfl⟩
  have H := hodge r m ∅ rfl
  have ww := inter_ruling_sq i ((ρ : 𝓕.Chow) ^ m)
  simp only [Finset.prod_empty, mul_one, mul_assoc, sq, e] at p H ww ⊢
  have symm a b : B a b = B b a := by simp only [← e, mul_left_comm]
  have o := r.mem_off z
  have zero {a b} (h : a ∈ 𝓕.off i) (k : b ∈ 𝓕.off i) : B a b = 0 :=
    e a b ▸ inter_of_off (mul_mem (coe_mem_chowOff h) (mul_mem (coe_mem_chowOff k) (pow_mem (coe_mem_chowOff o) m)))
  generalize 𝓕.ruling i = ω at *
  have key (t : ℝ) : 2 * B ω ρ * (B η η + 2 * (t * (B η ξ * B ω ρ - B η ρ * B ω ξ))) ≤ (B η ρ + B η ω) ^ 2 := by
    have := H (ρ + ω) (η + t • (B ω ρ • ξ - B ω ξ • ρ)) (by simp [zero o o, ww, symm ρ ω, p.le])
    simp [zero o o, zero o x, zero x o, zero x x, ww, symm ρ ω, symm ρ η, symm ξ η, symm ω η] at this
    linarith
  by_contra ne
  have := key (((B η ρ + B η ω) ^ 2 / (4 * B ω ρ) - B η η / 2 + 1) / (B η ξ * B ω ρ - B η ρ * B ω ξ))
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 ne)] at this
  field_simp at this; linarith

theorem inter_mul_of_off (h : c ∈ 𝓕.chowOff i) (η : 𝓕.Cl) : 𝓕.inter (η * c) = 𝓕.degree i η * 𝓕.inter (𝓕.ruling i * c) := by
  classical
  wlog z : 𝓕.degree i η = 0 generalizing η
  · simpa [degree_ruling, sub_mul, sub_eq_zero] using this (η - 𝓕.degree i η • 𝓕.ruling i)
  rw [z, zero_mul]
  let ρ := ∑ j ∈ {i}ᶜ, 𝓕.ruling j
  have r : Nef ρ := .sum (by simp)
  refine polarise h (𝓕.inter ∘ₗ LinearMap.mulLeft ℝ (η : 𝓕.Chow)) ρ fun ξ n d m => ?_
  obtain ne | e := ne_or_eq (m + 1) (Fintype.card ι)
  · exact inter_mul_pow ne
  let f (η : 𝓕.Cl) (t : ℝ) := (𝓕.inter ∘ₗ LinearMap.mulLeft ℝ (η : 𝓕.Chow)) ((ρ + t • (ξ : 𝓕.Chow)) ^ m)
  have f0 η : f η 0 = m.factorial * 𝓕.degree i η := by
    simpa [f, ρ, degree_apply, Finset.card_compl, ← e] using 𝓕.inter_sum_ruling_pow {i}ᶜ 1 η
  have pos t (p : 0 ≤ t) : 0 < f (𝓕.ruling i) t := by
    refine lt_of_lt_of_le (b := f (𝓕.ruling i) 0) (by simp [f0, degree_ruling, Nat.factorial_pos]) ?_
    simpa [f, mul_comm] using num_le_iff.1
      (num_pow_le (.of r) (.of (r.add (n.smul p))) (num_mono (le_add_of_nonneg_right (n.smul p).nonneg)) m) _ (.of (𝓕.nef_ruling i))
  obtain _ | m := m
  · simpa [f, z] using f0 η
  have D t (p : 0 ≤ t) : HasDerivAt (fun t => f η t / f (𝓕.ruling i) t) 0 t := by
    refine ((Invariance.hasDerivAt_pow ..).fun_div (Invariance.hasDerivAt_pow ..) (pos t p).ne').congr_deriv (div_eq_zero_iff.2 (.inl ?_))
    have := inter_swap (η := η) (r.add (n.smul p)) (by simp [ρ, d, degree_ruling]) (n.mem_off d) m (by simpa [f, pow_succ'] using pos t p)
    simp only [Cl.coe_add, Cl.coe_smul, LinearMap.comp_apply, LinearMap.mulLeft_apply, pow_succ'] at this ⊢
    linear_combination (m + 1) * this
  have := constant_of_has_deriv_right_zero (a := 0) (b := 1) (fun t p => (D t p.1).continuousAt.continuousWithinAt)
    (fun t p => (D t p.1).hasDerivWithinAt) 1 (by simp)
  simpa [f] using show f η 1 = 0 by simpa [f0, z, (pos 1 zero_le_one).ne'] using this

end Maass.Varieties
