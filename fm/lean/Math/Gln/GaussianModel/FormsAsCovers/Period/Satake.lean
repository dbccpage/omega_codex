import Gln.GaussianModel.FormsAsCovers.Period.Hecke
import Gln.GaussianModel.FormsAsCovers.Period.Shtukas

namespace FormsAsCovers.Period

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Cusp FormsAsCovers.Tests.Hecke NumberField Filter Space Polynomial Finset
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph)
open GaussianFoundations.Ideles (Place pnorm)
open scoped ComplexConjugate

section

variable {k : ℕ} (α : Fin k → ℂ)

noncomputable def heckePoly : ℂ[X] := (∏ i, (X - C (α i))).map conj * ∏ i, (X - C (α i))

theorem natDegree_heckePoly : (heckePoly α).natDegree ≤ k + k := natDegree_mul_le.trans (by simp)

theorem norm_root {α : Fin k → ℂ} (h : ∀ i, ‖α i‖ = 1) {z} (r : (heckePoly α).IsRoot z) : ‖z‖ = 1 := by
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ : (∃ i, z = conj (α i)) ∨ ∃ i, z = α i := by simpa [heckePoly, Polynomial.map_prod, eval_prod, prod_eq_zero_iff, sub_eq_zero] using r
  all_goals simp [h]

theorem coeff_heckePoly (j) : (((heckePoly α).coeff j).re : ℂ) = (heckePoly α).coeff j := by
  rw [← Complex.conj_eq_iff_re, ← coeff_map]; simp [heckePoly, Polynomial.map_prod, mul_comm, -coeff_map]

theorem sum_heckePoly (z : ℕ → ℂ) : ∑ j ∈ range (k + k + 1), (heckePoly α).coeff j * z j =
    ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), conj ((-1) ^ i.1 * RamanujanBound.esym α i) * ((-1) ^ j.1 * RamanujanBound.esym α j) * z (k - i + (k - j)) := by
  have e : ∏ i, (X - C (α i)) = ∑ j : Fin (k + 1), monomial (k - j) ((-1) ^ j.1 * RamanujanBound.esym α j) := by
    have := Multiset.prod_X_sub_X_eq_sum_esymm (univ.1.map α)
    simp only [Multiset.map_map, Multiset.card_map, card_val, card_univ, Fintype.card_fin, sum_range, esymm_map_val] at this
    exact this.trans (sum_congr rfl fun j _ => by simp [← C_mul_X_pow_eq_monomial, RamanujanBound.esym, mul_assoc])
  simp only [heckePoly, e, Polynomial.map_sum, map_monomial, sum_mul_sum, monomial_mul_monomial]
  simp only [finsetSum_coeff, sum_mul, sum_comm (s := range _), coeff_monomial, ite_mul, zero_mul, sum_ite_eq]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => ite_eq_left (mem_range.2 (by omega))

end

variable {n N : ℕ} {P ι : Type} [Divisors P] {Ω : Set P} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N]
  {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Fin (frank n) → ℂ} (t : IsTame N φ) (G : Good n N) (satake : RamanujanBound.Statement.HasSatake G.v φ α)
include t

omit [NeZero n] in
include satake in
theorem hecke_weightAt (a s) {j : ℕ} (l : j ≤ frank n) :
    ∃ b, hecke G.v j (weightAt N φ a (s + j * Real.log (pnorm G.v))) = weightAt N φ b s ∧ G.coeff j * b = a * ((-1) ^ j * RamanujanBound.esym α j) := by
  refine ⟨a * RamanujanBound.heckeValue (pnorm G.v) α j * Real.exp (-((frank n - 1) / 2 * (j * Real.log (pnorm G.v)))), ?_, ?_⟩
  · rw [weightAt, hecke_weight G.not_mem t satake, weightAt, show snap _ = snap s + _ from exists_countable_rounding.choose_spec.2.2 ..]
    congr 1; ext σ
    rw [mul_sub, sub_eq_add_neg (_ * σ), Real.exp_add, sub_add_add_cancel]; push_cast; ring
  have q : (0 : ℝ) < pnorm G.v := mod_cast (HeightOneSpectrum.one_lt_absNorm G.v).pos
  have e : (pnorm G.v : ℝ) ^ j.choose 2 * √(pnorm G.v) ^ (j * (frank n - j)) * Real.exp (-((frank n - 1) / 2 * (j * Real.log (pnorm G.v)))) = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero (by positivity) (by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      simp [Real.log_sqrt q.le, Nat.cast_choose_two, l]; ring)
  replace e := congrArg Complex.ofReal e
  simp only [Good.coeff, RamanujanBound.heckeValue]
  push_cast at e ⊢
  linear_combination a * (-1) ^ j * RamanujanBound.esym α j * e

variable [Graph.IsGauss (Fld n)] {x : P → Pair n} (K : Charts Ω (fun p => (x p).chain) (fun p => graph (x p).det) N)

theorem test_weightAt {V} (f : IsFibre N (fun p => (x p).chain) (fun p => graph (x p).det) V) (a s) : ∀ᶠ T in (space Ω).rich, ∀ ⦃c χ M⦄,
    T.IsTest (T.LiesOn V) c χ → T.LiesOn V M →
      K.net.test T (weightAt N φ a s) V χ M = (a * ⟨K.net.test T (weightAt N φ 1 s) V χ M, -K.net.test T (weightAt N φ .I s) V χ M⟩).re := by
  obtain ⟨⟨_, _, b⟩, _, adm⟩ := And.intro K.net_bounded (f.admits K (-snap s))
  have r (a) := (isWeight_weightAt t a s).rapid K (Z := {z | |spot z - -snap s| ≤ 1 / 4}) fun _ => weightAt_near
  filter_upwards [K.net.linear b adm f.convexOn (r 1) (r .I) a.re a.im] with T e c χ M k m
  convert e c χ k M m using 2
  · ext z; simp [weightAt, weight, -Complex.ofReal_mul]; ring
  · simp

variable {Z : GaussianFoundations.Flow} {B : Boxes (Fld n) Z ι} {𝒯 : AddSubmonoid (Z → ℝ)} [Countable 𝒯] {S : Finset (Place (Fld n))} {D : Base B (total P) 𝒯}

include satake in
theorem Base.LiesOver.decomposes (h : D.LiesOver N Ω S x) : ∀ᶠ T in (space Ω).rich, T.HasAngles (D.special G.v ∘ (↑)) → ∀ ⦃a χ⦄,
    T.IsTest (T.LiesOn (D.special G.v ∘ (↑))) a χ → ∀ (L : ℂ →L[ℝ] ℝ) s, D.Decomposes Subtype.val (1 / 16) T G.v (range (frank n + frank n + 1))
      (fun j => L ((heckePoly α).coeff j) • K.net.test T (weightAt N φ 1 (s + j * Real.log (pnorm G.v))) (D.special G.v ∘ (↑)) χ)
      fun j => s + j * Real.log (pnorm G.v) := by
  have := exists_countable_rounding.choose_spec.1.to_subtype
  have add (s) (j : ℕ) : snap (s + j * Real.log (pnorm G.v)) = snap s + _ := exists_countable_rounding.choose_spec.2.2 ..
  choose rep same using fun s : Set.range snap => s.2
  let a (i : Fin (frank n + 1)) := conj ((-1) ^ i.1 * RamanujanBound.esym α i)
  let e (i j : Fin (frank n + 1)) := frank n - i + (frank n - j)
  have pos (s : ℝ) (i j) : s + e i j * Real.log (pnorm G.v) + j.1 * Real.log (pnorm G.v) = s + e i 0 * Real.log (pnorm G.v) := by simp [e, j.is_le]; ring
  choose b eq coeff using fun s i j => hecke_weightAt t G satake (a i) (rep s + e i j * Real.log (pnorm G.v)) (Fin.is_le j)
  have dec (s i) := Good.decompose (G.fibre h.places) K (isWeight_weightAt t (a i) (rep s + e i 0 * Real.log (pnorm G.v))) weightAt_near
    fun ψ : 𝒯 => total_comp _ (D.band_mem_div ψ.2)
  have lin (s i j) := test_weightAt t K (G.fibre h.places) (b s i j) (rep s + e i j * Real.log (pnorm G.v))
  have : Countable (Set.range snap) := this
  simp only [← eventually_countable_forall, pos] at dec lin eq
  simp only [Base.Decomposes, h.special, h.legs]
  filter_upwards [dec, lin] with T dec lin angles c χ test L s ε p
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (|L 1| * (frank n + 1))
  let u : Set.range snap := ⟨_, s, rfl⟩
  choose δ δ' one two leg band near using fun i => dec u i angles c χ test η p
  refine ⟨∑ i, L 1 • δ i, fun m => ∑ i : _ × _ with e i.1 i.2 = m, L 1 • δ' i.1 i.2, exists_isTest_sum _ _ one, .sum fun i _ => (leg i).smul _,
    fun m _ => ⟨exists_isTest_sum _ _ fun i => two _ _, fun ψ k w => .sum fun i o => (band i.1 ⟨ψ, k⟩ i.2 ?_).smul _⟩, fun M on => ?_⟩
  · convert h.under k w _ using 1
    simp only [add, same, u, ← (mem_filter.1 o).2, ← pos _ i.1 i.2]; ring
  have sum : ∑ j ∈ range (frank n + frank n + 1), ((heckePoly α).coeff j).re * K.net.test T (weightAt N φ 1 (s + j * Real.log (pnorm G.v))) (G.S Ω fun p => (x p).chain) χ M =
      ∑ i, G.combination K T (weightAt N φ (a i) (rep u + e i 0 * Real.log (pnorm G.v))) χ M := by
    simp only [Good.combination, eq, lin _ _ _ test on, ← Complex.re_ofReal_mul, ← mul_assoc (G.coeff _ : ℂ), coeff, ← Complex.re_sum]
    refine .trans ?_ (congrArg _ (sum_heckePoly α fun j => ⟨K.net.test T (weightAt N φ 1 (rep u + j * Real.log (pnorm G.v))) _ χ M,
      -K.net.test T (weightAt N φ .I (rep u + j * Real.log (pnorm G.v))) _ χ M⟩))
    rw [Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    nth_rw 2 [← coeff_heckePoly]
    simp only [Complex.re_ofReal_mul, weightAt, add, same, u]
  have real (j) : L ((heckePoly α).coeff j) = L 1 * ((heckePoly α).coeff j).re := by
    simpa [coeff_heckePoly, mul_comm] using L.map_smul ((heckePoly α).coeff j).re 1
  have := T.mass_nonneg M
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, real, mul_assoc (L 1)]
  rw [sum_fiberwise_of_maps_to fun i _ => mem_range.2 (by simp only [e]; omega), Fintype.sum_prod_type]
  simp only [← mul_sum, sum, ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
  grw [abs_mul, abs_sum_le_sum_abs, sum_le_sum fun i _ => near i M on, ← small]
  simp [mul_assoc]

end FormsAsCovers.Period
