import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.CharacterEulerFactors
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.InducedFunctions
import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.QuadraticEulerFactors
import Gln.GaussianModel.Foundations.Zeros.PeriodicPoints.Main

noncomputable section
namespace SteinbergRankThree.Decomposition
open GaussianFoundations Filter MeasureTheory NumberField
open GaussianFoundations.Ideles (Place pnorm primeClass pos)

variable {F : Type} [Field F] [NumberField F] {Z : Flow} {A : Artin Z F} {μ : Measure Z} {z : Z} {c : Ideles.Class F} {n p : ℕ} {H : Subgroup Z}

variable (A μ n) in
structure HasTerms : Prop where
  integrable {f : Z → ℂ} : Continuous f → Integrable f μ
  eq {χ} : Adapted A χ → ∫ z, ind A (χ ·) z ∂μ = ∑ x ∈ HeckeCharacters₂.powers F n, Real.log (pnorm x.1) * euler χ x.1 ^ (x.2 : ℕ)

namespace HasTerms
variable (h : HasTerms A μ n)
include h

theorem integral_add {P Q : Ideles.Class F → ℂ} (p : Continuous P) (q : Continuous Q) (a : ℂ) :
    ∫ z, ind A (fun c => P c + a * Q c) z ∂μ = ∫ z, ind A P z ∂μ + a * ∫ z, ind A Q z ∂μ := by
  simp only [ind_add]
  rw [MeasureTheory.integral_add (h.integrable (continuous_ind A p)) ((h.integrable (continuous_ind A q)).const_mul a), integral_const_mul]

theorem exists_eq (m : z ∈ μ.support) (r : (z, c) ∈ A.rel) {ι : Type} (S : Finset ι) (χ : ι → Ideles.Class F →ₜ* Circle) (a : ι → Circle)
    (ad : ∀ x ∈ S, Adapted A (χ x)) {Q : Ideles.Class F → ℝ} (q : Continuous Q) (nonneg : ∀ c, 0 ≤ Q c) (p : 0 < Q c) (b : ι → _ → ℂ)
    (mul : ∀ x ∈ S, ∀ η, b x (η * χ x) = b x η * a x) (e : ∀ η, Adapted A η → ∫ z, ind A (fun c => Q c * η c) z ∂μ = ∑ x ∈ S, b x η) :
    ∃ x ∈ S, χ x c = a x := by
  induction S using Finset.cons_induction generalizing Q b with
  | empty =>
    have k := continuous_ind A (P := fun c => Q c) (by fun_prop)
    have le := le_ind A (P := fun c => Q c) nonneg
    replace e : ∫ z, ind A (fun c => Q c) z ∂μ = 0 := by simpa using e 1 fun _ => rfl
    exact ((p.trans_le ((le z).2 c r)).ne' (Measure.support_subset_of_isClosed (t := {z | (ind A (fun c => Q c) z).re = 0})
      (isClosed_eq (by fun_prop) continuous_const) ((integral_eq_zero_iff_of_nonneg (fun z => (le z).1) (h.integrable k).re).1
        ((integral_re (h.integrable k)).trans (by simp [e]))) m)).elim
  | cons x S _ ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp, exists_eq_or_imp] at ad mul ⊢
    refine or_iff_not_imp_left.2 fun ne => ih ad.2 (Q := fun c => Q c * Complex.normSq (χ x c - a x)) (by fun_prop)
      (fun c => mul_nonneg (nonneg c) (Complex.normSq_nonneg _)) (mul_pos p (Complex.normSq_pos.2 (sub_ne_zero.2 (mt Circle.ext ne))))
      (fun y η => b y η + 1 * b y η + -(a x : ℂ)⁻¹ * b y (η * χ x) + -a x * b y (η * (χ x)⁻¹))
      (fun y m η => by simp only [mul_right_comm η (χ y), mul.2 y m]; ring) fun η k => ?_
    have split c : (Q c * Complex.normSq (χ x c - a x) : ℝ) * (η c : ℂ) =
        Q c * η c + 1 * (Q c * η c) + -(a x : ℂ)⁻¹ * (Q c * (η * χ x) c) + -a x * (Q c * (η * (χ x)⁻¹) c) := by
      rw [Complex.ofReal_mul, ← Complex.mul_conj, map_sub, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj,
        show (η * (χ x)⁻¹) c = η c * (χ x c)⁻¹ from rfl, show (η * χ x) c = η c * χ x c from rfl]
      have := (a x).coe_ne_zero; have := (χ x c).coe_ne_zero
      simp only [Circle.coe_mul, Circle.coe_inv]; field_simp; ring
    simp only [split]
    rw [h.integral_add (by fun_prop) (by fun_prop), h.integral_add (by fun_prop) (by fun_prop), h.integral_add (by fun_prop) (by fun_prop),
      e _ k, e _ (k.mul ad.1), e _ (k.mul ad.1.inv)]
    simp only [Finset.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, mul.1]
    have := mul.1 (η * (χ x)⁻¹); rw [inv_mul_cancel_right] at this
    linear_combination this - b x η * inv_mul_cancel₀ (a x).coe_ne_zero

theorem exists_completion (m : z ∈ μ.support) (r : (z, c) ∈ A.rel) (e : pos c = Real.log n) : ∃ x ∈ HeckeCharacters₂.powers F n, c ∈ completion x.1 := by
  by_contra! no
  have (x) (m : x ∈ HeckeCharacters₂.powers F n) : ∃ χ, Adapted A χ ∧ Unramified χ x.1 ∧ χ c ≠ χ (primeClass x.1) ^ (x.2 : ℕ) := by
    have zero : pos (c / primeClass x.1 ^ (x.2 : ℕ)) = 0 := by simp [e, ← HeckeCharacters₂.mem_powers.1 m, HeckeCharacters₂.size]
    obtain ⟨η, triv, ne⟩ := exists_separating (isClosed_completion (v := x.1)) zero fun k =>
      no x m (by simpa using mul_mem k (pow_mem primeClass_mem x.2))
    obtain ⟨χ, a, same⟩ := exists_adapted A η
    exact ⟨χ, a, fun u m z => (same u z).trans (triv u m z), fun k => ne (by rw [← same _ zero, map_div, map_pow, k, div_self'])⟩
  choose! χ a u ne using this
  obtain ⟨x, m, k⟩ := h.exists_eq m r _ χ (fun x => χ x (primeClass x.1) ^ (x.2 : ℕ)) a (Q := fun _ => 1) continuous_const (by simp) one_pos
    (fun x χ => Real.log (pnorm x.1) * euler χ x.1 ^ (x.2 : ℕ)) (fun x m η => by rw [(u x m).euler_mul, Circle.coe_pow]; ring)
    fun η k => by simpa only [Complex.ofReal_one, one_mul] using h.eq k
  exact ne x m k

theorem exists_unramified (top : A.group = ⊤) (ne : μ ≠ 0) {t} (ae : ∀ᵐ z ∂μ, z ∈ Cross.classes H t) {η : Ideles.Class F →ₜ* Circle}
    (triv : ∀ z ∈ H, ∀ c, (z, c) ∈ A.rel → pos c = 0 → η c = 1) : ∃ x ∈ HeckeCharacters₂.powers F n, Unramified η x.1 := by
  obtain ⟨χ, a, same⟩ := exists_adapted A η
  have := NeZero.mk ne
  have : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (h.integrable (continuous_const (y := 1)))
  have all z := A.mem_group.1 (top ▸ Subgroup.mem_top z)
  obtain ⟨-, -, u, mu, pu, -⟩ := ae.exists
  obtain ⟨c, r⟩ := all u
  have e := h.eq a
  rw [integral_congr_ae (g := fun _ => (χ c : ℂ)) (ae.mono ?_), integral_const] at e
  · obtain ⟨x, m, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ smul_ne_zero measureReal_univ_pos.ne' (χ c).coe_ne_zero)
    have : Unramified χ x.1 := by_contra fun n => k (by simp [euler, n])
    exact ⟨x, m, fun u m z => (same u z).symm.trans (this u m z)⟩
  rintro _ ⟨g, w, mw, pw, rfl⟩
  obtain ⟨d, s⟩ := all w
  have zero : pos (d / c) = 0 := by simp [← A.pos_eq r, ← A.pos_eq s, pu, pw]
  have := (same _ zero).trans (triv (w / u) (div_mem mw mu) _ (div_mem s r) zero)
  rw [map_div, div_eq_one] at this
  rw [ind_of_top A top (rel_conj A (by simp [top]) s), this]

end HasTerms

variable (A p H) in
structure Decomposes : Prop where
  length : Z.HasLength H (Real.log p)
  mem {z : Z} {c : Ideles.Class F} : z ∈ H → (z, c) ∈ A.rel → 0 < pos c → ∃ v : Place F, (p : 𝓞 F) ∈ v.asIdeal ∧ c ∈ completion v
  inertia {χ : Ideles.Class F →ₜ* Circle} : A.group = ⊤ → (∀ z ∈ H, ∀ c, (z, c) ∈ A.rel → pos c = 0 → χ c = 1) →
    ∃ v : Place F, (p : 𝓞 F) ∈ v.asIdeal ∧ Unramified χ v

theorem decomposes (l : Z.HasLength H (Real.log p)) (μ : ℕ → Measure Z) (h : ∀ j > 0, HasTerms A (μ j) (p ^ j))
    (m : ∀ j > 0, ∀ z ∈ H, Z.pos z = (j : ℕ) * Real.log p → z ∈ (μ j).support) {t} (ae : ∀ᵐ z ∂μ 1, z ∈ Cross.classes H t) : Decomposes A p H := by
  have above {x j} (m : x ∈ HeckeCharacters₂.powers F (p ^ j)) := Maass.Legs.Frobenius.mem_of_pow_eq x.2.pos (HeckeCharacters₂.mem_powers.1 m)
  refine ⟨l, fun {z c} per r pos => ?_, fun top triv => ?_⟩
  · obtain ⟨j, e⟩ := l.dvd z per
    have q : 0 < j := Int.cast_pos.1 (pos_of_mul_pos_left (e ▸ A.pos_eq r ▸ pos) l.pos.le)
    lift j to ℕ using q.le
    obtain ⟨x, m, k⟩ := (h j (mod_cast q)).exists_completion (m j (mod_cast q) z per e) r (by simp [← A.pos_eq r, e])
    exact ⟨_, above m, k⟩
  obtain ⟨z, per, e⟩ := l.mem
  obtain ⟨x, m, k⟩ := (h 1 one_pos).exists_unramified top (fun k => by simpa [k, e] using m 1 one_pos z per) ae triv
  exact ⟨_, above m, k⟩

namespace Decomposes
variable (h : Decomposes A p H)
include h

theorem exists_gt (t) : ∃ z ∈ H, ∃ c, (z, c) ∈ A.rel ∧ t < pos c := by
  have := Automorphic.Curve.finite_cosets A.isOpen_group
  obtain ⟨z, per, e⟩ := h.length.mem
  obtain ⟨n, q, -, m⟩ := A.group.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite z
  obtain ⟨c, r⟩ := A.mem_group.1 m
  obtain ⟨k, lt⟩ := exists_lt_nsmul (mul_pos (Nat.cast_pos.2 q) h.length.pos) t
  exact ⟨_, pow_mem (pow_mem per n) k, c ^ k, pow_mem r k, by simpa [← A.pos_eq r, e] using lt⟩

theorem exists_prime : ∃ v : Place F, (p : 𝓞 F) ∈ v.asIdeal ∧ ∀ z ∈ H, ∀ c, (z, c) ∈ A.rel → c ∈ completion v := by
  obtain ⟨z, per, c, r, q⟩ := h.exists_gt 0
  obtain ⟨v, above, m⟩ := h.mem per r q
  have key {w d} (per' : w ∈ H) (s : (w, d) ∈ A.rel) (q' : 0 < pos d) : d ∈ completion v := by
    obtain ⟨v', -, m'⟩ := h.mem per' s q'
    obtain ⟨u, -, k⟩ := h.mem (c := c * d) (mul_mem per per') (mul_mem r s) (by simpa using add_pos q q')
    rwa [eq_of_mul_mem m m' k q q'.le, ← eq_of_mul_mem (u := u) m' m (by rwa [mul_comm]) q' q.le]
  refine ⟨v, above, fun w per d s => ?_⟩
  obtain ⟨z, per', c, r, q⟩ := h.exists_gt |pos d|
  exact (mul_mem_cancel_right (key per' r ((abs_nonneg _).trans_lt q))).1
    (key (mul_mem per per') (mul_mem s r) (by rw [Ideles.pos_mul]; linarith [neg_abs_le (pos d)]))

def prime : Place F := h.exists_prime.choose

theorem mem_prime : (p : 𝓞 F) ∈ h.prime.asIdeal := h.exists_prime.choose_spec.1

theorem mem_completion (m : z ∈ H) (r : (z, c) ∈ A.rel) : c ∈ completion h.prime := h.exists_prime.choose_spec.2 z m c r

theorem prime_eq {v} (m : z ∈ H) (r : (z, c) ∈ A.rel) (q : 0 < pos c) (k : c ∈ completion v) : h.prime = v :=
  eq_of_mul_mem (w := v) (h.mem_completion m r) (one_mem _) (by simpa) q (by simp)

end Decomposes
end SteinbergRankThree.Decomposition
