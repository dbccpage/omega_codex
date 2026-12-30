import Gln.Reciprocity.FontaineMazur.Registers.Model
import Gln.Reciprocity.FontaineMazur.Traces.Pairing
import Gln.Reciprocity.FontaineMazur.Primes.Frobenius

noncomputable section

open Finset Real FontaineMazurTheory.Registers FontaineMazurTheory.Traces
open scoped NNReal BigOperators

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {p : ℕ} {Ω : Type} [Finite Ω] [Nonempty Ω]

variable (bad law) in
class Registers.UniformLaw : Prop where
  eq : ∀ {p g g'}, p ∉ bad → 0 < law p g → 0 < law p g' → law p g = law p g'

instance (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] : UniformLaw (Primes.ramified F) (Primes.law F) where
  eq good h h' := by
    obtain ⟨τ, rfl⟩ := isConj_iff.1 (Primes.isConj_of_law_pos good h h')
    rw [Primes.law_conj]

variable (bad law) in
def Registers.frobenii (p : ℕ) : Finset K :=
  if p.Prime ∧ p ∉ bad then univ.filter (0 < law p ·) else {1}

theorem Registers.mem_frobenii (hp : p.Prime) (good : p ∉ bad) {g : K} : g ∈ frobenii bad law p ↔ 0 < law p g := by
  simp [frobenii, hp, good]

namespace PlaceDepths

variable (V : PlaceDepths P bad law)

section Good

variable (hp : p.Prime) (good : p ∉ bad)

include V hp good

theorem law_eq_zero_of_notMem {g : K} (h : g ∉ frobenii bad law p) : law p g = 0 := by
  have := size_nonneg (V.nonneg p g)
  rw [V.size_eq hp good, mul_nonneg_iff_of_pos_left (log_pos (mod_cast hp.one_lt))] at this
  exact (not_lt.1 ((mem_frobenii hp good).not.1 h)).antisymm this

theorem sum_frobenii (f : K → ℝ) (zero : ∀ g, V p g = 0 → f g = 0) :
    ∑ v : frobenii bad law p, f v = ∑ g, f g := by
  rw [sum_coe_sort]
  refine sum_subset (subset_univ _) fun g _ h => zero g (norm_eq_zero.1 ?_)
  rw [norm_eq_size (V.nonneg p g), V.size_eq hp good, V.law_eq_zero_of_notMem hp good h, mul_zero]

theorem sum_frobenii_law : ∑ v : frobenii bad law p, law p v = 1 := by
  have := V.sum_frobenii hp good (fun g => size (V p g)) (by simp +contextual)
  rw [← size_sum (univ : Finset K), V.sum_eq good, P.size_eq hp] at this
  simp only [V.size_eq hp good, ← mul_sum] at this
  exact (mul_eq_left₀ (log_pos (mod_cast hp.one_lt)).ne').1 this

variable [uniform : UniformLaw bad law]

theorem law_frobenii (v : frobenii bad law p) : law p v = (Fintype.card (frobenii bad law p) : ℝ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← V.sum_frobenii_law hp good, sum_congr rfl fun (u : frobenii bad law p) _ =>
    uniform.eq good ((mem_frobenii hp good).1 u.2) ((mem_frobenii hp good).1 v.2)]
  simp

theorem expect_frobenii (f : K → ℝ) : 𝔼 v : frobenii bad law p, f v = ∑ g, law p g * f g := by
  rw [← sum_subset (subset_univ (frobenii bad law p)) fun g _ h => by simp [V.law_eq_zero_of_notMem hp good h],
    ← sum_coe_sort, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
  simp only [V.law_frobenii hp good]

end Good

variable [UniformLaw bad law]

@[reducible] def equalPlaces : EqualPlaces Λ where
  Place p := frobenii bad law p
  nonemptyPlace p := by
    by_cases h : p.Prime ∧ p ∉ bad
    · exact (nonempty_of_sum_ne_zero ((V.sum_frobenii_law h.1 h.2).trans_ne one_ne_zero)).to_type
    · exact ⟨1, by rw [frobenii, if_neg h]; simp⟩
  depth {p} v := if p ∈ bad then P p else V p v
  apart s := by
    have nonneg (p g) : 0 ≤ if p ∈ bad then P p else V p g := ite_nonneg (P.nonneg p) (V.nonneg p g)
    have le (p g) : (if p ∈ bad then P p else V p g) ≤ P p := by
      split_ifs with h
      · rfl
      · exact V.sum_eq h ▸ single_le_sum (fun g _ => V.nonneg p g) (mem_univ g)
    refine ⟨fun _ _ => nonneg .., fun ⟨p, g, hg⟩ _ ⟨q, k, hk⟩ _ ne => ?_⟩
    obtain rfl | h := eq_or_ne p q
    · have ne : g ≠ k := by simpa using ne
      have good : p ∉ bad := fun h => by
        simp [frobenii, h] at hg hk
        exact ne (hg.trans hk.symm)
      simpa [good] using V.disjoint p ne
    · exact ((inf_le_inf (le ..) (le ..)).trans (P.disjoint h).le).antisymm (le_inf (nonneg ..) (nonneg ..))
  size_eq {p} hp v := by
    split_ifs with h
    · rw [Fintype.card_coe]; simp [frobenii, h, P.size_eq hp]
    · rw [V.size_eq hp h, V.law_frobenii hp h, div_eq_mul_inv]

variable (G : Ground Λ) [Registers G]

abbrev model : Traces.Model := G.model V.equalPlaces

variable {G}

theorem expect_disagreement_sq (hp : p.Prime) (good : p ∉ bad) {δ : ℝ} (hδ : 0 < δ) (x y : K → Point G Ω) :
    δ * log p * 𝔼 v : frobenii bad law p, ((V.model G).atDepth (p := p) v δ).dis (x v) (y v) ^ 2 =
      2 * ∑ g, defect (δ • V p g) (x g).filt (y g).filt := by
  rw [← V.sum_frobenii hp good _ (by simp +contextual [defect]), ← V.equalPlaces.mul_expect_div hp]
  simp only [mul_expect]
  refine expect_congr rfl fun v _ => ?_
  have pos := size_pos (V.equalPlaces.pos hp v)
  rw [Points.Pairing.dis_sq_eq_norm_sq_add_sub_pair, G.model_atDepth_pair V.equalPlaces hp v hδ]
  simp only [if_neg good, defect, size_smul, Point.norm_filt] at pos ⊢
  field_simp

theorem filt_gradient {s : Finset ℕ} (good : ∀ p ∈ s, p.Prime ∧ p ∉ bad) (z : ℕ → K → Point G Ω) :
    Point.filt ((V.model G).gradient s fun p v => z p v.1) =
      barycentre (s ×ˢ (univ : Finset K)) (fun v => V v.1 v.2) fun v => (z v.1 v.2).filt := by
  refine (Point.filt_gradient (V.equalPlaces.apart _) _).trans (barycentre_eq_barycentre fun y => ?_)
  rw [sum_sigma, sum_product]
  refine sum_congr rfl fun p hp => ?_
  rw [← V.sum_frobenii (good p hp).1 (good p hp).2 _ (by simp +contextual)]
  simp only [if_neg (good p hp).2]

end PlaceDepths

end FontaineMazurTheory
