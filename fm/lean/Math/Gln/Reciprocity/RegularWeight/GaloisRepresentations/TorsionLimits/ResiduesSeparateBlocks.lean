import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.PigeonholeProducts
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Mathlib
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Positivity.Finset
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
section

namespace Classicality
namespace ResiduesSeparateBlocks

section Ultra
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem add_lt {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem norm_eq_one_of {x : K} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (x - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  · by_contra hlt
    rw [not_le] at hlt
    have := add_lt hlt (show ‖-(x - 1)‖ < 1 by rwa [norm_neg])
    have e : x + -(x - 1) = 1 := by ring
    rw [e, norm_one] at this
    exact lt_irrefl _ this

theorem pow_sub_pow_lt {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by ring
    rw [e]
    refine add_lt ?_ ?_
    · rw [norm_mul, norm_pow]
      calc ‖x‖ ^ n * ‖x - y‖ ≤ 1 * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hx) (norm_nonneg _)
        _ < 1 := by rwa [one_mul]
    · rw [norm_mul]
      calc ‖x ^ n - y ^ n‖ * ‖y‖ ≤ ‖x ^ n - y ^ n‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
        _ < 1 := by rwa [mul_one]

theorem prod_good (N : ℕ) (s : Multiset K) (h : ∀ x ∈ s, ‖x ^ N - 1‖ < 1) : ‖s.prod ^ N - 1‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.prod_cons, mul_pow]
    have hy := h y (Multiset.mem_cons_self y s)
    have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have e : y ^ N * s.prod ^ N - 1 = y ^ N * (s.prod ^ N - 1) + (y ^ N - 1) := by ring
    rw [e]
    refine add_lt ?_ hy
    rw [norm_mul, norm_eq_one_of hy, one_mul]
    exact hs

theorem norm_one_of_pow {x : K} {N : ℕ} (hN : N ≠ 0) (h : ‖x ^ N - 1‖ < 1) : ‖x‖ = 1 := by
  have := norm_eq_one_of h
  rw [norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).mp this

theorem sum_range_lt (f : ℕ → K) (n : ℕ) (h : ∀ i < n, ‖f i‖ < 1) :
    ‖∑ i ∈ Finset.range n, f i‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact add_lt (ih fun i hi => h i (by omega)) (h n (by omega))

theorem root_far {η : K} {q : ℕ} (hq : ¬ ‖(q : K)‖ < 1) (h1 : η ^ q = 1) (hne : η ≠ 1) :
    ¬ ‖η - 1‖ < 1 := by
  intro h
  have hη : ‖η‖ = 1 := norm_eq_one_of h
  have hi : ∀ i, ‖η ^ i - 1‖ < 1 := fun i => by
    simpa using pow_sub_pow_lt hη.le (norm_one (α := K)).le h i
  have hsum : ∑ i ∈ Finset.range q, η ^ i = 0 := by
    rw [geom_sum_eq hne, h1, sub_self, zero_div]
  apply hq
  have := sum_range_lt (fun i => η ^ i - 1) q fun i _ => hi i
  rw [Finset.sum_sub_distrib, hsum] at this
  simpa [Finset.sum_const] using this

theorem res_sep_gen (m l₂ N₀ : ℕ) (a b c : Multiset K) (θ₀ θ₁ : K) (hl : l₂.Prime) (hml : m < l₂)
    (hq : ¬ ‖(l₂ : K)‖ < 1) (hN : N₀.Coprime l₂) (h0 : θ₀ ^ l₂ = 1) (h1 : θ₁ ^ l₂ = 1) (hne : θ₀ ≠ θ₁)
    (ha : Multiset.card a = m) (hc : Multiset.card c = m) (hab : ∀ x ∈ a + b, ‖x ^ N₀ - 1‖ < 1)
    (hcle : c ≤ a.map (· * θ₀) + b.map (· * θ₁)) (hcp : ‖c.prod - (a.map (· * θ₀)).prod‖ < 1) :
    c = a.map (· * θ₀) := by
  classical
  have hN0 : N₀ ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hN
    exact hl.one_lt.ne' hN
  have hθ0 : θ₀ ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at h0; exact zero_ne_one h0
  have hθ1 : θ₁ ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at h1; exact zero_ne_one h1
  have nθ0 : ‖θ₀‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hl.ne_zero).mp (by rw [← norm_pow, h0, norm_one])
  have nθ1 : ‖θ₁‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hl.ne_zero).mp (by rw [← norm_pow, h1, norm_one])
  obtain ⟨c₁, c₂, hc₁, hc₂, rfl⟩ := MultisetProductPigeonhole.split_le hcle
  obtain ⟨a₁, ha₁, rfl⟩ := MultisetProductPigeonhole.le_map_mul hθ0 hc₁
  obtain ⟨b₂, hb₂, rfl⟩ := MultisetProductPigeonhole.le_map_mul hθ1 hc₂
  obtain ⟨a₃, rfl⟩ := Multiset.le_iff_exists_add.mp ha₁
  have hcard : Multiset.card a₁ + Multiset.card b₂ = m := by simpa using hc
  have ha3 : Multiset.card a₃ = Multiset.card b₂ := by simp at ha; omega
  by_cases hk : Multiset.card b₂ = 0
  · have e2 : b₂ = 0 := Multiset.card_eq_zero.mp hk
    have e3 : a₃ = 0 := Multiset.card_eq_zero.mp (ha3.trans hk)
    subst e2 e3
    simp
  exfalso
  have hgood : ∀ s : Multiset K, (∀ x ∈ s, x ∈ a₁ + a₃ + b) → ‖s.prod ^ N₀ - 1‖ < 1 :=
    fun s hs => prod_good N₀ s fun x hx => hab x (hs x hx)
  have g1 := hgood a₁ fun x hx => Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hx)))
  have g3 := hgood a₃ fun x hx => Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hx)))
  have g2 := hgood b₂ fun x hx => Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_le hb₂ hx))
  rw [Multiset.prod_add, Multiset.map_add, Multiset.prod_add, MultisetProductPigeonhole.prod_map_mul_const,
    MultisetProductPigeonhole.prod_map_mul_const, MultisetProductPigeonhole.prod_map_mul_const, ha3, ← mul_sub, norm_mul, norm_mul,
    norm_pow, nθ0, one_pow, mul_one, norm_one_of_pow hN0 g1, one_mul] at hcp
  generalize Multiset.card b₂ = k at hk hcp hcard
  have hX : ‖b₂.prod * θ₁ ^ k‖ = 1 := by rw [norm_mul, norm_pow, nθ1, one_pow, norm_one_of_pow hN0 g2, one_mul]
  have hY : ‖a₃.prod * θ₀ ^ k‖ = 1 := by rw [norm_mul, norm_pow, nθ0, one_pow, norm_one_of_pow hN0 g3, one_mul]
  have hXY := pow_sub_pow_lt hX.le hY.le hcp N₀
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hXY
  have nφ1 : ‖θ₁ ^ (k * N₀)‖ = 1 := by rw [norm_pow, nθ1, one_pow]
  have nφ0 : ‖θ₀ ^ (k * N₀)‖ = 1 := by rw [norm_pow, nθ0, one_pow]
  have hφ : ‖θ₁ ^ (k * N₀) - θ₀ ^ (k * N₀)‖ < 1 := by
    have e : θ₁ ^ (k * N₀) - θ₀ ^ (k * N₀) = -(θ₁ ^ (k * N₀) * (b₂.prod ^ N₀ - 1)) +
        ((b₂.prod ^ N₀ * θ₁ ^ (k * N₀) - a₃.prod ^ N₀ * θ₀ ^ (k * N₀)) + θ₀ ^ (k * N₀) * (a₃.prod ^ N₀ - 1)) := by
      ring
    rw [e]
    refine add_lt ?_ (add_lt hXY ?_)
    · rw [norm_neg, norm_mul, nφ1, one_mul]; exact g2
    · rw [norm_mul, nφ0, one_mul]; exact g3
  have hφ0 : θ₀ ^ (k * N₀) ≠ 0 := pow_ne_zero _ hθ0
  have hη : ‖(θ₁ / θ₀) ^ (k * N₀) - 1‖ < 1 := by
    rw [div_pow, ← div_self hφ0, ← sub_div, norm_div, nφ0, div_one]
    exact hφ
  have hηq : ((θ₁ / θ₀) ^ (k * N₀)) ^ l₂ = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, div_pow, h0, h1, div_one, one_pow]
  refine root_far hq hηq ?_ hη
  intro hη1
  have hζ1 : θ₁ / θ₀ ≠ 1 := fun h => hne ((div_eq_one_iff_eq hθ0).mp h).symm
  have hζq : (θ₁ / θ₀) ^ l₂ = 1 := by rw [div_pow, h0, h1, div_one]
  have hord : orderOf (θ₁ / θ₀) = l₂ := by
    rcases (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hζq) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hζ1
    · exact h
  have hdvd : l₂ ∣ k * N₀ := hord ▸ orderOf_dvd_of_pow_eq_one hη1
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (hN.symm.dvd_of_dvd_mul_right hdvd)
  omega

end Ultra

theorem norm_prime_padicAlgCl (l q : ℕ) [Fact l.Prime] (hq : q.Prime) (hne : q ≠ l) :
    ¬ ‖(q : PadicAlgCl l)‖ < 1 := by
  have := PadicAlgCl.norm_extends (p := l) (q : ℚ_[l])
  rw [map_natCast] at this
  rw [this, Padic.norm_natCast_lt_one_iff]
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h).symm

end ResiduesSeparateBlocks
end Classicality
end
section

open Filter

namespace Classicality
namespace SidonWeights

theorem abs_diff_le (N : ℕ) (κ : Fin N → ℤ) (n : Fin N → ℕ) (hn : ∑ i, n i = N) :
    |∑ i, (n i : ℤ) * κ i - ∑ i, κ i| ≤ (N + 1) * ∑ i, |κ i| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 : n i ≤ N := hn ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  have h2 : |(n i : ℤ) - 1| ≤ N + 1 := by
    rw [abs_le]; constructor <;> omega
  rw [← sub_one_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

theorem sidon (N : ℕ) (κ σ : Fin N → ℤ)
    (H : ∀ n : Fin N → ℕ, ∑ i, n i = N → ∑ i, (n i : ℤ) * σ i = ∑ i, σ i → n = 1) :
    ∀ᶠ M : ℕ in atTop, ∀ C : ℤ, |C| * 4 ≤ M → ∀ n : Fin N → ℕ, ∑ i, n i = N →
      |∑ i, (n i : ℤ) * (κ i + M * σ i) - ∑ i, (κ i + M * σ i)| ≤ |C| → n = 1 := by
  filter_upwards [eventually_ge_atTop (2 * ((N + 1) * ∑ i, |κ i|).toNat + 1)] with M hM C hC n hn hD
  apply H n hn
  by_contra hs
  have ht := abs_diff_le N κ n hn
  have hK : 0 ≤ (N + 1 : ℤ) * ∑ i, |κ i| := by positivity
  have hM' : 2 * ((N + 1 : ℤ) * ∑ i, |κ i|) + 1 ≤ M := by
    have := Int.toNat_of_nonneg hK; omega
  have hs' : 1 ≤ |∑ i, (n i : ℤ) * σ i - ∑ i, σ i| := Int.one_le_abs (sub_ne_zero.mpr hs)
  have e1 : ∑ i, (n i : ℤ) * (M * σ i) = M * ∑ i, (n i : ℤ) * σ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (M : ℤ) * σ i = M * ∑ i, σ i := by rw [Finset.mul_sum]
  have heq : ∑ i, (n i : ℤ) * (κ i + M * σ i) - ∑ i, (κ i + M * σ i) =
      (∑ i, (n i : ℤ) * κ i - ∑ i, κ i) + M * (∑ i, (n i : ℤ) * σ i - ∑ i, σ i) := by
    simp only [mul_add, Finset.sum_add_distrib, e1, e2]; ring
  rw [heq] at hD
  generalize ∑ i, (n i : ℤ) * κ i - ∑ i, κ i = t at hD ht
  generalize ∑ i, (n i : ℤ) * σ i - ∑ i, σ i = s at hD hs'
  have h3 : (M : ℤ) ≤ |(M : ℤ) * s| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith
  have h4 : |(M : ℤ) * s| ≤ |t + M * s| + |t| := by
    have := abs_sub (t + M * s) t; simpa using this
  linarith

end SidonWeights
end Classicality
end
section

namespace Classicality

theorem pigeonholeProduct_holds : Classicality.T.PigeonholeProduct :=
  fun K _ m l₂ a b ζ ω hl hch hml hζ ha hb hb0 ha0 H =>
    MultisetProductPigeonhole.pigeonhole_prod_eq K m l₂ a b ζ ω hl hch hml hζ ha hb hb0 ha0 H

theorem resSep_holds : Classicality.T.ResSep :=
  fun l _ m l₂ N₀ a b c θ₀ θ₁ hl hml hll hN h0 h1 hne ha hc hab hcle hcp =>
    ResiduesSeparateBlocks.res_sep_gen m l₂ N₀ a b c θ₀ θ₁ hl hml (ResiduesSeparateBlocks.norm_prime_padicAlgCl l l₂ hl hll) hN h0 h1
      hne ha hc hab hcle hcp

theorem sidonMultisetUnique_holds : Classicality.T.SidonMultisetUnique :=
  fun N κ σ H => SidonWeights.sidon N κ σ H

end Classicality

end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace KernelQuotientExactness
section
variable {A Δ : Type} [CommRing A] [Monoid Δ]

theorem nilSub (I : Ideal A) (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : ∀ δ, ∀ v ∈ S, M.act δ v ∈ S) (hn : IsTopologicallyNilpotentOn I M) :
    IsTopologicallyNilpotentOn I (filteredSubmodule₂ M S h) := by
  intro i
  obtain ⟨k, hk⟩ := hn i
  refine ⟨k, Submodule.smul_le.mpr fun r hr v _ => ?_⟩
  exact hk (Submodule.smul_mem_smul hr Submodule.mem_top)

theorem topNilpotent_submodule (x : A) (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : ∀ δ, ∀ v ∈ S, M.act δ v ∈ S) (hn : NilpotentOnQuotients x M) :
    NilpotentOnQuotients x (filteredSubmodule₂ M S h) := fun i => let ⟨k, hk⟩ := hn i; ⟨k, fun v => hk v.1⟩

theorem nilpotent_quotient (I : Ideal A) (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : ∀ δ, ∀ v ∈ S, M.act δ v ∈ S) (hn : IsTopologicallyNilpotentOn I M) :
    IsTopologicallyNilpotentOn I (filteredQuotient₂ M S h) := by
  intro i
  obtain ⟨k, hk⟩ := hn i
  refine ⟨k, Submodule.smul_le.mpr fun r hr v _ => ?_⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact ⟨r • w, hk (Submodule.smul_mem_smul hr Submodule.mem_top), rfl⟩

def tau (c : ℕ → ℕ) (i : ℕ) : ℕ := i + ∑ l ∈ Finset.range (i + 1), c l

theorem tau_mono (c : ℕ → ℕ) : Monotone (tau c) := by
  intro a b hab
  exact add_le_add hab (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega)))

theorem le_tau (c : ℕ → ℕ) (i : ℕ) : i ≤ tau c i := Nat.le_add_right _ _

theorem c_le_tau (c : ℕ → ℕ) (i : ℕ) : c i ≤ tau c i :=
  le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ i))

theorem tau_tendsto (c : ℕ → ℕ) : Tendsto (tau c) atTop atTop := tendsto_atTop_mono (le_tau c) tendsto_id

variable (M V : ProfiniteCoefficientModule A Δ) (f : M.X →ₗ[A] V.X)

def kerQuotientMap : M.X ⧸ LinearMap.ker f →ₗ[A] V.X := (LinearMap.ker f).liftQ f le_rfl

theorem fbar_act_comm (hf : ∀ δ x, f (M.act δ x) = V.act δ (f x)) (hK : ∀ δ, ∀ v ∈ LinearMap.ker f, M.act δ v ∈ LinearMap.ker f)
    (δ : Δ) (v : (filteredQuotient₂ M (LinearMap.ker f) hK).X) :
    kerQuotientMap M V f ((filteredQuotient₂ M (LinearMap.ker f) hK).act δ v) = V.act δ (kerQuotientMap M V f v) := by
  induction v using Submodule.Quotient.induction_on with
  | H v => exact hf δ v

theorem quoP_filtration_le_comap_fbar (hK : ∀ δ, ∀ v ∈ LinearMap.ker f, M.act δ v ∈ LinearMap.ker f) (c : ℕ → ℕ)
    (hc : ∀ i, M.F (c i) ≤ (V.F i).comap f) (i : ℕ) :
    (filteredQuotient₂ M (LinearMap.ker f) hK).F (tau c i) ≤ (V.F i).comap (kerQuotientMap M V f) := by
  rintro _ ⟨v, hv, rfl⟩
  exact hc i (M.anti (c_le_tau c i) hv)

theorem exists_comap_fbar_le_filtration (hK : ∀ δ, ∀ v ∈ LinearMap.ker f, M.act δ v ∈ LinearMap.ker f)
    (h2 : ∀ i, ∃ i', (V.F i').comap f ≤ M.F i ⊔ LinearMap.ker f) (i : ℕ) :
    ∃ k, (V.F k).comap (kerQuotientMap M V f) ≤ (filteredQuotient₂ M (LinearMap.ker f) hK).F i := by
  obtain ⟨i', hi'⟩ := h2 i
  refine ⟨i', fun v hv => ?_⟩
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hi' hv)
  refine ⟨a, ha, ?_⟩
  show Submodule.Quotient.mk a = Submodule.Quotient.mk (a + b)
  rw [Submodule.Quotient.eq]
  simpa using (LinearMap.ker f).neg_mem hb

theorem exact_fbar_mkQ_range (hR : ∀ δ, ∀ v ∈ LinearMap.range f, V.act δ v ∈ LinearMap.range f) :
    Function.Exact (kerQuotientMap M V f) (Submodule.mkQ (LinearMap.range f)) := by
  intro y
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change _ ↔ y ∈ LinearMap.range _
  rw [kerQuotientMap, Submodule.range_liftQ]

theorem sub_exact (S : Submodule A M.X) : Function.Exact S.subtype S.mkQ := by
  intro y
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change _ ↔ y ∈ LinearMap.range _
  rw [Submodule.range_subtype]

end
end KernelQuotientExactness
end Classicality
end
end
section

open scoped commutatorElement

namespace Classicality.PrimeQuotient

theorem prime_quot {Δ : Type} [Group Δ] [Finite Δ] [Nontrivial Δ] (n : ℕ) (hn : derivedSeries Δ n = ⊥) :
    ∃ M : Subgroup Δ, M.Normal ∧ M.index.Prime := by
  have hc : commutator Δ ≠ ⊤ := by
    intro h
    have hall : ∀ m, derivedSeries Δ m = ⊤ := by
      intro m
      induction m with
      | zero => exact derivedSeries_zero Δ
      | succ m ih => rw [derivedSeries_succ, ih, ← commutator_def, h]
    obtain ⟨x, hx⟩ := exists_ne (1 : Δ)
    have hx' : x ∈ derivedSeries Δ n := by rw [hall n]; exact Subgroup.mem_top x
    rw [hn] at hx'
    exact hx ((Subgroup.mem_bot).1 hx')
  obtain ⟨M, -, hM⟩ := Set.Finite.exists_le_maximal
    (s := {M : Subgroup Δ | M.Normal ∧ commutator Δ ≤ M ∧ M ≠ ⊤}) (Set.toFinite _)
    (a := commutator Δ) ⟨inferInstance, le_rfl, hc⟩
  obtain ⟨⟨hMn, hMc, hMt⟩, hmax⟩ := hM
  haveI := hMn
  obtain ⟨x, hxM⟩ : ∃ x, x ∉ M := by
    by_contra hne
    push Not at hne
    exact hMt (eq_top_iff.2 fun y _ => hne y)
  haveI : Nontrivial (Δ ⧸ M) := ⟨⟨(x : Δ ⧸ M), 1, fun e => hxM ((QuotientGroup.eq_one_iff x).1 e)⟩⟩
  haveI : IsMulCommutative (Δ ⧸ M) := ⟨⟨fun a b => by
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    apply hMc
    have e : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
    rw [e, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩⟩
  have hsimp : ∀ K : Subgroup (Δ ⧸ M), K.Normal → K = ⊥ ∨ K = ⊤ := by
    intro K hK
    have hK' : (K.comap (QuotientGroup.mk' M)).Normal := hK.comap _
    have hle : M ≤ K.comap (QuotientGroup.mk' M) := fun y hy => by
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).2 hy]; exact one_mem K
    by_cases ht : K.comap (QuotientGroup.mk' M) = ⊤
    · right
      refine eq_top_iff.2 fun q _ => ?_
      induction q using QuotientGroup.induction_on with | H y => ?_
      have : y ∈ K.comap (QuotientGroup.mk' M) := ht ▸ Subgroup.mem_top y
      exact this
    · left
      have he := hmax ⟨hK', hMc.trans hle, ht⟩ hle
      refine eq_bot_iff.2 fun q hq => ?_
      induction q using QuotientGroup.induction_on with | H y => ?_
      exact (Subgroup.mem_bot).2 ((QuotientGroup.eq_one_iff y).2 (he hq))
  haveI : IsSimpleGroup (Δ ⧸ M) := { eq_bot_or_eq_top_of_normal := hsimp }
  exact ⟨M, hMn, Group.is_simple_iff_prime_card.1 inferInstance⟩

end Classicality.PrimeQuotient
end
section

noncomputable section
open scoped Classical
namespace Classicality
namespace UltrametricLinearApproximation
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_sum_le_of_forall_le₂ {ι : Type} [Fintype ι] (f : ι → K) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) :
    ‖∑ i, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun i _ => h i)

theorem norm_add_le_of_le₂ {a b : K} {C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) : ‖a + b‖ ≤ C :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem coord_bd {J ι : Type} [Fintype J] [Fintype ι] (ψ : (J → K) →ₗ[K] (ι → K)) :
    ∃ C > 0, ∀ (w : J → K) (δ : ℝ), 0 ≤ δ → (∀ j, ‖w j‖ ≤ δ) → ∀ z, ‖ψ w z‖ ≤ C * δ := by
  refine ⟨1 + ∑ z, ∑ j, ‖ψ (Pi.single j 1) z‖, by positivity, fun w δ hδ hw z => ?_⟩
  have hw' : w = ∑ j, w j • Pi.single j (1 : K) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hw', map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ j, ‖w j * ψ (Pi.single j 1) z‖ ≤ δ * ∑ j, ‖ψ (Pi.single j 1) z‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hw j) (norm_nonneg _)
  have h2 : ∑ j, ‖ψ (Pi.single j 1) z‖ ≤ 1 + ∑ z, ∑ j, ‖ψ (Pi.single j 1) z‖ := by
    have := Finset.single_le_sum (f := fun z => ∑ j, ‖ψ (Pi.single j (1 : K)) z‖)
      (fun z _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ z)
    linarith
  calc _ ≤ δ * ∑ j, ‖ψ (Pi.single j 1) z‖ := h1
    _ ≤ δ * (1 + ∑ z, ∑ j, ‖ψ (Pi.single j 1) z‖) := mul_le_mul_of_nonneg_left h2 hδ
    _ = _ := mul_comm _ _
end UltrametricLinearApproximation
end Classicality

namespace Classicality
namespace UltrametricLinearApproximation
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem lin_approx {Y J : Type} [Fintype J] (f : Y → J → K) (x : Y → K) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ (I : Type) [Fintype I] (ys : I → Y) (a : I → K), (∀ k, ‖a k‖ ≤ 1) → ∑ k, a k • f (ys k) = 0 →
      ‖∑ k, a k * x (ys k)‖ ≤ ε) :
    ∃ δ > 0, ∀ y y', (∀ j, ‖f y j - f y' j‖ ≤ δ) → ‖x y - x y'‖ ≤ ε := by
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent K (Set.range f)
  haveI : Fintype s := (hli.setFinite).fintype
  set B : (s → K) →ₗ[K] (J → K) := Fintype.linearCombination K (fun z : s => (z : J → K)) with hBdef
  have hBi : LinearMap.ker B = ⊥ :=
    LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hli)
  obtain ⟨ψ, hψ⟩ := B.exists_leftInverse_of_injective hBi
  obtain ⟨C, hC, hCb⟩ := coord_bd ψ
  have hy : ∀ z : s, ∃ y, f y = z := fun z => hs z.2
  choose yz hyz using hy
  set X : ℝ := 1 + ∑ z, ‖x (yz z)‖ with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ ∑ z, ‖x (yz z)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hXz : ∀ z, ‖x (yz z)‖ ≤ X := fun z => by
    have := Finset.single_le_sum (f := fun z => ‖x (yz z)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ z)
    linarith
  refine ⟨min (1 / C) (ε / (C * X)), lt_min (by positivity) (by positivity), fun y y' hyy => ?_⟩
  set w := f y - f y' with hw
  have hwr : w ∈ LinearMap.range B := by
    rw [hBdef, Fintype.range_linearCombination, Subtype.range_coe, hsp]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨y, rfl⟩) (Submodule.subset_span ⟨y', rfl⟩)
  obtain ⟨u, hu⟩ := hwr
  have hψw : ψ w = u := by rw [← hu]; exact congrArg (fun g => g u) hψ
  have hBw : ∑ z, u z • (z : J → K) = w := by rw [← hu, hBdef, Fintype.linearCombination_apply]
  have hδ0 : 0 ≤ min (1 / C) (ε / (C * X)) := le_of_lt (lt_min (by positivity) (by positivity))
  have hub : ∀ z, ‖u z‖ ≤ C * min (1 / C) (ε / (C * X)) := fun z => by
    rw [← hψw]; exact hCb w _ hδ0 (fun j => by simpa [hw] using hyy j) z
  have hu1 : ∀ z, ‖u z‖ ≤ 1 := fun z => (hub z).trans (by
    rw [← le_div_iff₀' hC]; exact min_le_left _ _)
  have hux : ∀ z, ‖u z * x (yz z)‖ ≤ ε := fun z => by
    rw [norm_mul]
    have h1 : ‖u z‖ ≤ ε / X := (hub z).trans (by
      rw [mul_min_of_nonneg _ _ hC.le]; refine (min_le_right _ _).trans (le_of_eq ?_)
      field_simp)
    calc ‖u z‖ * ‖x (yz z)‖ ≤ ε / X * X := mul_le_mul h1 (hXz z) (norm_nonneg _) (by positivity)
      _ = ε := by field_simp
  let ys : Option (Option s) → Y := fun o => match o with
    | none => y | some none => y' | some (some z) => yz z
  let a : Option (Option s) → K := fun o => match o with
    | none => 1 | some none => -1 | some (some z) => -u z
  have ha : ∀ k, ‖a k‖ ≤ 1 := fun k => by
    rcases k with _ | _ | z <;> simp [a, hu1]
  have hrel : ∑ k, a k • f (ys k) = 0 := by
    simp only [Fintype.sum_option, a, ys, one_smul, neg_smul, Finset.sum_neg_distrib, hyz]
    rw [hBw, hw]; abel
  have := h _ ys a ha hrel
  simp only [Fintype.sum_option, a, ys, one_mul, neg_mul, Finset.sum_neg_distrib] at this
  have hsum : ‖∑ z, u z * x (yz z)‖ ≤ ε := norm_sum_le_of_forall_le₂ _ hε.le hux
  have : x y - x y' = (x y + (-x y' + -∑ z, u z * x (yz z))) + ∑ z, u z * x (yz z) := by ring
  rw [this]; exact norm_add_le_of_le₂ (by assumption) hsum
end UltrametricLinearApproximation
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace TraceDifferenceLinearRelation
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem hom_one {H : Subgroup G} {σ : Rep N (Ol l)} (h : IsHom H σ) : σ 1 = 1 := by
  have e := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at e
  exact mul_left_cancel (a := σ 1) (by rw [mul_one]; exact e.symm)

theorem ent_le (σ : Rep N (Ol l)) (g : G) (s t : Fin N) : ‖(gen σ g).val s t‖ ≤ 1 :=
  AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 ((σ g).val s t).2

theorem gen_mul {H : Subgroup G} {σ : Rep N (Ol l)} (h : IsHom H σ) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    (gen σ (a * b)).val = (gen σ a).val * (gen σ b).val := by
  simp only [gen, h a ha b hb, map_mul, Units.val_mul]

theorem cont_small {L : Fld} {σ : Rep N (Ol l)} (hσ : IsRep (Gal L) σ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ h ∈ Gal L, h ∈ Gal M → ∀ s t,
      ‖(gen σ h).val s t - (1 : Matrix (Fin N) (Fin N) (Ql l)) s t‖ ≤ δ := by
  set F : G → Matrix (Fin N) (Fin N) (Ql l) := fun g => (gen σ g).val with hF
  have h1 : F 1 = 1 := by
    simp [F, gen, hom_one hσ.1]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hV : (⋂ s, ⋂ t, (fun A : Matrix (Fin N) (Fin N) (Ql l) => A s t) ⁻¹'
      Metric.ball ((1 : Matrix (Fin N) (Fin N) (Ql l)) s t) δ) ∈ nhds (F 1) := by
    rw [h1]
    refine Filter.iInter_mem.2 fun s => Filter.iInter_mem.2 fun t => ?_
    exact ((continuous_id.matrix_elem s t).continuousAt).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
  have hpre := hσ.2 1 (Gal L).one_mem hV
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpre
  obtain ⟨M, hMf, hM⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 hU
  refine ⟨M, hMf, fun h hL hMh s t => ?_⟩
  have hx := hUs ⟨hM (show h ∈ M.fixingSubgroup from hMh), hL⟩
  simp only [Set.mem_preimage, Set.mem_iInter, Metric.mem_ball, dist_eq_norm] at hx
  exact le_of_lt (hx s t)

theorem tr_le {A D C : Matrix (Fin N) (Fin N) (Ql l)} {δ : ℝ} (hδ : 0 ≤ δ) (hA : ∀ s t, ‖A s t‖ ≤ 1)
    (hC : ∀ s t, ‖C s t‖ ≤ 1) (hD : ∀ s t, ‖D s t‖ ≤ δ) : ‖(A * D * C).trace‖ ≤ δ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine UltrametricLinearApproximation.norm_sum_le_of_forall_le₂ _ hδ fun s => UltrametricLinearApproximation.norm_sum_le_of_forall_le₂ _ hδ fun q => ?_
  rw [Finset.sum_mul]
  refine UltrametricLinearApproximation.norm_sum_le_of_forall_le₂ _ hδ fun p => ?_
  rw [norm_mul, norm_mul]
  have := mul_le_mul (mul_le_mul (hA s p) (hD p q) (norm_nonneg _) zero_le_one) (hC q s) (norm_nonneg _)
    (by positivity)
  simpa using this

theorem tr_diff {H : Subgroup G} {σ : Rep N (Ol l)} (hσ : IsHom H σ) {g h g' : G} (hg : g ∈ H) (hh : h ∈ H)
    (hg' : g' ∈ H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ s t, ‖(gen σ h).val s t - (1 : Matrix (Fin N) (Fin N) (Ql l)) s t‖ ≤ δ) :
    ‖(gen σ (g * h * g')).val.trace - (gen σ (g * g')).val.trace‖ ≤ δ := by
  rw [gen_mul hσ (H.mul_mem hg hh) hg', gen_mul hσ hg hh, gen_mul hσ hg hg', ← Matrix.trace_sub]
  have : (gen σ g).val * (gen σ h).val * (gen σ g').val - (gen σ g).val * (gen σ g').val =
      (gen σ g).val * ((gen σ h).val - 1) * (gen σ g').val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [this]
  exact tr_le hδ (ent_le σ g) (ent_le σ g') (fun s t => by rw [Matrix.sub_apply]; exact hc s t)

theorem rel_lin {L : Fld} {J : Type} [Fintype J] (f : J → Gal L → Ql l) (bb : J → ℕ → Ql l) (x : G → Ql l)
    (a : ℕ → Ql l) {ε : ℝ}
    (hQ : ∀ Q : MvPolynomial (Gal L ⊕ ℕ) (Ol l), (∀ i, MvPolynomial.aeval (Sum.elim (f i) (bb i)) Q = 0) →
      ‖MvPolynomial.aeval (Sum.elim (fun g : Gal L => x g) a) Q‖ ≤ ε) :
    ∀ (I : Type) [Fintype I] (ys : I → Gal L) (c : I → Ql l), (∀ k, ‖c k‖ ≤ 1) →
      ∑ k, c k • (fun i => f i (ys k)) = 0 → ‖∑ k, c k * x (ys k)‖ ≤ ε := by
  intro I _ ys c hc hsum
  let c' : I → Ol l := fun k => ⟨c k, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (hc k)⟩
  let Q : MvPolynomial (Gal L ⊕ ℕ) (Ol l) := ∑ k, MvPolynomial.C (c' k) * MvPolynomial.X (Sum.inl (ys k))
  have := hQ Q (fun i => by
    have := congrFun hsum i
    simpa [Q, c', Finset.sum_apply, map_sum] using this)
  simpa [Q, c', map_sum] using this
end TraceDifferenceLinearRelation
end Classicality
end
end
section

namespace Classicality
namespace NewtonDeterminantTraceDefs
def DetTr : Prop := ∀ N : ℕ, ∃ P : MvPolynomial ℕ ℤ, ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (A : Matrix (Fin N) (Fin N) K), MvPolynomial.aeval (fun k => (A ^ k).trace) P = (N.factorial : K) * A.det
end NewtonDeterminantTraceDefs
end Classicality
end
