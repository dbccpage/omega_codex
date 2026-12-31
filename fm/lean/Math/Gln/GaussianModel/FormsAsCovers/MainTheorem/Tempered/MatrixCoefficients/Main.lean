import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.LeadingTerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Integrality

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity.Capelli (Weights)
open Real
open Complex (I)
open Polynomial (aeval_algHom_apply)

variable {k K : ℕ} {σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))} {t d : Bool → A} {z : A}

theorem exists_socle {J : Ideal A} {χ : A →ₐ[ℂ] ℂ} (zero : ∀ a ∈ J, χ a = 0) {S : Set A} (fin : S.Finite) (int : ∀ a ∈ S, IsIntegral ℂ (Ideal.Quotient.mk J a)) :
    ∃ D, (∀ b, b * D ∈ J → χ b = 0) ∧ ∀ a ∈ S, (a - algebraMap ℂ A (χ a)) * D ∈ J := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨1, by simpa⟩
  | @insert a S _ _ ih =>
    simp only [Set.forall_mem_insert] at int ⊢
    obtain ⟨⟨D, zero, old⟩, p, monic, root⟩ := And.intro (ih int.2) (integral_iff.1 int.1)
    obtain ⟨q, e, no⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd monic.ne_zero (χ a)
    by_contra! none
    have key (j : ℕ) b (m : b * ((a - algebraMap ℂ A (χ a)) ^ j * D) ∈ J) : χ b = 0 := by
      induction j generalizing b with
      | zero => exact zero b (by simpa using m)
      | succ j i =>
        by_contra ne
        obtain ⟨c, mem, no⟩ := none (b * ((a - algebraMap ℂ A (χ a)) ^ j * D)) (fun c m => by simpa [ne] using i (c * b) (by rwa [mul_assoc])) (by convert m using 1; ring)
        exact no (J.mem_of_dvd (mul_dvd_mul_left _ (.mul_left (dvd_mul_left ..) _)) (old c mem))
    generalize p.rootMultiplicity (χ a) = j at e
    exact no (Polynomial.dvd_iff_isRoot.2 ((aeval_algHom_apply χ a q).trans (key j _ (by convert J.mul_mem_right D root using 1; simp [e]; ring))))

theorem socle_adjoin {J : Ideal A} {χ : A →ₐ[ℂ] ℂ} {S : Set A} {D a} (h : ∀ a ∈ S, (a - algebraMap ℂ A (χ a)) * D ∈ J) (m : a ∈ Algebra.adjoin ℂ S) :
    (a - algebraMap ℂ A (χ a)) * D ∈ J := by
  induction m using Algebra.adjoin_induction with
  | mem a m => exact h a m
  | algebraMap c => simp
  | add _ _ _ _ x y => convert J.add_mem x y using 1; simp only [map_add]; ring
  | mul a b _ _ x y => convert J.add_mem (J.mul_mem_left b x) (J.mul_mem_left (algebraMap ℂ _ (χ a)) y) using 1; simp only [map_mul]; ring

def tiny (fin : ∀ a, ρ a ∈ finiteOrder σ μ) (o : 0 ≤ σ) (K : ℕ) : Ideal A where
  carrier := {a | Tiny σ μ K (ρ a)}
  zero_mem' := by simpa using Null.zero.tiny o
  add_mem' x y := by simpa using Tiny.add x y
  smul_mem' a _ x := by simpa [mul_comm a] using Tiny.mul x (fin a)

variable (t d z) in
def named : Subalgebra ℂ A := Algebra.adjoin ℂ {a | a = z ∨ ∃ e, a = t e ∨ a = d e}

variable (h : ActsAsBlockOperators ρ t d z)
include h

theorem ActsAsBlockOperators.mem {a} (m : a ∈ named t d z) : ρ a ∈ centre k := Algebra.adjoin_le (S := (centre k).comap ρ) (fun _ m => Algebra.subset_adjoin <| by
  obtain rfl | ⟨e, rfl | rfl⟩ := m; exacts [.inl h.unit, .inr ⟨e, .inl (h.trace e)⟩, .inr ⟨e, .inr (h.det e)⟩]) m

theorem ActsAsBlockOperators.pow : ρ z ^ (k + 2) = 1 := LinearMap.ext fun u => Weights.ext fun g _ => by
  have key z (j : ℕ) (u : Weights (k + 2)) : (scalar z ^ j) u g = u (z.1 ^ j • g) := by
    induction j generalizing u with
    | zero => simp
    | succ j i => rw [pow_succ, Module.End.mul_apply, i, scalar_apply, smul_smul, pow_succ']
  have : (k + 2 : ℂ) ≠ 0 := by norm_cast
  rw [h.unit, stretch_eq, key]; simp [← Complex.exp_nat_mul, mul_div_cancel₀ _ this, Complex.exp_neg]

theorem ActsAsBlockOperators.exists_null (σ μ K) {a} (m : a = z ∨ ∃ e, a = t e ∨ a = d e) : ∃ p : Polynomial ℂ, p.Monic ∧ Null σ μ K (p.aeval (ρ a)) := by
  have := (ActsAsBlockOperators.integral (ρ := ρ.comp (named t d z).val) (t := fun e => ⟨t e, Algebra.subset_adjoin (.inr ⟨e, .inl rfl⟩)⟩) (σ := σ) (μ := μ)
    (d := fun e => ⟨d e, Algebra.subset_adjoin (.inr ⟨e, .inr rfl⟩)⟩) (z := ⟨z, Algebra.subset_adjoin (.inl rfl)⟩) ⟨h.1, h.2, h.3⟩ (fun a => centre_le (h.mem a.2)) · K)
  have key {a : named t d z} {fin} (i : IsIntegral ℂ (Ideal.Quotient.mk (null (σ := σ) (μ := μ) (ρ := ρ.comp (named t d z).val) fin K) a)) :
      ∃ p : Polynomial ℂ, p.Monic ∧ Null σ μ K (p.aeval (ρ.comp (named t d z).val a)) :=
    (integral_iff.1 i).imp fun p => .imp_right fun m => by rw [aeval_algHom_apply]; exact m
  obtain rfl | ⟨e, rfl | rfl⟩ := m
  exacts [⟨_, Polynomial.monic_X_pow_sub_C 1 (n := k + 2) (by simp), by simpa [h.pow] using .zero⟩, key (this e).1, key (this e).2]

variable (o : 0 ≤ σ) (lt : σ < 4⁻¹)
include o lt

theorem ActsAsBlockOperators.exists_monic (μ K) {a} (m : a = z ∨ ∃ e, a = t e ∨ a = d e) : ∃ p : Polynomial ℂ, p.Monic ∧ Vanishes σ μ K (ρ (p.aeval a)) :=
  (h.exists_null σ μ (K + 1) m).imp fun p => .imp_right fun n => (aeval_algHom_apply ρ a p ▸ n.tiny o).vanishes lt
    (h.mem (Algebra.adjoin_singleton_le (S := named t d z) (Algebra.subset_adjoin m) (Polynomial.aeval_mem_adjoin_singleton ℂ a)))

theorem ActsAsBlockOperators.block_exponent_le (χ : A →ₐ[ℂ] ℂ) (big : 2 * k + 2 ≤ K) (zero : ∀ a, Vanishes σ μ K (ρ a) → χ a = 0) {ν : ℂ} (root : ν ^ 2 - (χ (t false) - 1) * ν + χ (d false) = 0) :
    ∃ b ≤ 2 * σ, (2 * π * Complex.I * (2 * ν.re + b : ℝ)).exp = χ z ∧ -(χ (t false) + χ (t true)).re ≤ -2 * k + b + 2 * σ := by
  replace zero (a : named t d z) (m : Tiny σ μ (K + 1) (ρ a)) := zero a (m.vanishes lt (h.mem a.2))
  have unit : χ z ^ (k + 2) = 1 := by
    simpa [sub_eq_zero] using zero (⟨z, Algebra.subset_adjoin (.inl rfl)⟩ ^ (k + 2) - 1) (by simpa [h.pow] using Null.zero.tiny o)
  obtain ⟨θ, angle⟩ : ∃ θ : ℝ, (2 * π * I * θ).exp = χ z := let ⟨θ, e⟩ := (Complex.norm_eq_one_iff _).1 (Complex.norm_eq_one_of_pow_eq_one unit (by simp))
    ⟨θ / (2 * π), e ▸ congrArg _ (by have := pi_ne_zero; push_cast; field_simp)⟩
  suffices ∃ j : ℤ, θ + j - 2 * ν.re ≤ 2 * σ ∧ -(χ (t false) + χ (t true)).re ≤ -2 * k + (θ + j - 2 * ν.re) + 2 * σ from
    let ⟨j, a, b⟩ := this; ⟨_, a, angle ▸ Complex.exp_eq_exp_iff_exists_int.2 ⟨j, by push_cast; ring⟩, b⟩
  obtain low | high := le_or_gt (2 * k + 1 - 4 * σ) (χ (t false) + χ (t true)).re
  · exact ⟨⌊2 * σ + 2 * ν.re - θ⌋, by linarith [Int.floor_le (2 * σ + 2 * ν.re - θ)], by linarith [Int.lt_floor_add_one (2 * σ + 2 * ν.re - θ)]⟩
  obtain ⟨D, large, socle⟩ := exists_socle (J := tiny (ρ := ρ.comp (named t d z).val) (μ := μ) (fun a => centre_le (h.mem a.2)) o (K + 1)) (χ := χ.comp (named t d z).val) zero
    (S := Subtype.val ⁻¹' {a | a = z ∨ ∃ e, a = t e ∨ a = d e}) (.preimage Subtype.val_injective.injOn (by simp [Set.ofPred_or])) fun a m =>
      integral_iff.2 ((h.exists_null σ μ (K + 1) m).imp fun p => .imp_right fun n =>
        (congrArg (Tiny σ μ (K + 1)) (aeval_algHom_apply (ρ.comp (named t d z).val) a p)).mp (n.tiny o))
  have eigen (a : named t d z) : Tiny σ μ (K + 1) ((ρ a - algebraMap ℂ _ (χ a)) * ρ D) := by
    suffices (a - algebraMap ℂ _ (χ.comp (named t d z).val a)) * D ∈ tiny (ρ := ρ.comp (named t d z).val) (μ := μ) (fun a => centre_le (h.mem a.2)) o (K + 1) by
      simpa [tiny] using this
    exact socle_adjoin socle (Algebra.adjoin_adjoin_coe_preimage.ge trivial)
  have names : ActsAsBlockOperators (ρ.comp (named t d z).val) (fun e => ⟨t e, Algebra.subset_adjoin (.inr ⟨e, .inl rfl⟩)⟩) (fun e => ⟨d e, Algebra.subset_adjoin (.inr ⟨e, .inr rfl⟩)⟩)
    ⟨z, Algebra.subset_adjoin (.inl rfl)⟩ := ⟨h.1, h.2, h.3⟩
  have neg : (χ (t false) + χ (t true)).re + (4 * σ - 2 * k - (K + 1 : ℕ)) < 0 := by push_cast; linarith [show (2 * k + 2 : ℝ) ≤ K from mod_cast big, k.cast_nonneg (α := ℝ)]
  have sum := eigen (⟨t false, Algebra.subset_adjoin (by simp)⟩ + ⟨t true, Algebra.subset_adjoin (by simp)⟩)
  simp only [Subalgebra.coe_add, map_add ρ, map_add χ, h.trace] at sum
  by_contra no
  refine one_ne_zero ((map_one _).symm.trans (large 1 ((one_mul D).symm ▸ sum.of_leads neg (h.mem D.2) (cell_mem 0 0) ?_)))
  filter_upwards [names.isType (χ := χ.comp (named t d z).val) neg eigen, sum.decays neg o (h.mem D.2) 7] with u type decays c leads
  replace type := type c leads
  simp only [AlgHom.comp_apply, Subalgebra.coe_val, ← angle, ← Complex.exp_add] at type
  by_contra ne
  refine ne ((decays c leads).eq_zero_of_exponents type (by linarith) ?_ 0 0)
  rintro _ ⟨α, roots, period, rfl⟩ ⟨lo, up⟩
  have twice : scalar (-1) (scalar (-1) c) (cell 0 0) = c (cell 0 0) := by simp [scalar_apply]
  rw [type.2, map_smul, type.2, smul_smul, Weights.smul_apply, mul_eq_right₀ ne, ← Complex.exp_add] at twice
  obtain ⟨⟨i, a⟩, j, b⟩ := And.intro (Complex.exp_eq_one_iff.1 twice) (Complex.exp_eq_exp_iff_exists_int.1 period)
  replace a : 2 * θ + (χ (t true)).re - (χ (t false)).re = i := mul_left_cancel₀ pi_ne_zero (by have := congrArg Complex.im a; simp at this; linarith)
  replace b : (α false).re - (α true).re = i / 2 + j := mul_left_cancel₀ pi_ne_zero (by have := congrArg Complex.im b; simp at this; rw [← a]; linarith)
  simp only [Complex.add_re] at no lo up
  obtain e | e := mul_eq_zero.1 (show (ν - χ (t false) / 2 - α false) * (ν - χ (t false) / 2 + 1 + α false) = 0 by linear_combination root - roots false) <;>
    apply_fun Complex.re at e <;> simp at e
  · exact no ⟨j + k - 1, by push_cast; constructor <;> linarith⟩
  · exact no ⟨k - 1 - i - j, by push_cast; constructor <;> linarith⟩

end FormsAsCovers.Summit.Tempered.Coef
