import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

noncomputable section
namespace RamanujanBound.Arith
open Polynomial Filter Topology IntermediateField

theorem monic_map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {g : R[X]} {d} (m : g.IsMonicOfDegree d) (f : R →+* S) :
    (g.map f).IsMonicOfDegree d := ⟨(m.monic.natDegree_map f).trans m.natDegree_eq, m.monic.map f⟩

theorem exists_real_roots {g : ℤ[X]} {d q : ℕ} (m : g.IsMonicOfDegree d) (hd : d ≠ 0) (hq : q ≠ 0) :
    ∃ f : ℤ[X], f.IsMonicOfDegree d ∧ f.map (Int.castRingHom (ZMod q)) = g.map (Int.castRingHom _) ∧
      ∃ x : Fin d → ℝ, x.Injective ∧ ∀ i, aeval (x i) f = 0 := by
  obtain ⟨r, rfl, hr⟩ := m.exists_natDegree_lt hd
  let P (t : ℝ) := ∏ j : Fin d, (t - 2 * (j : ℕ))
  let F (L t : ℝ) := P t + aeval (L * t) r / L ^ d
  have lim (t) : Tendsto (F · t) atTop (𝓝 (P t)) := by
    have := tendsto_finsetSum (.range d) fun i h =>
      (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (Finset.mem_range.1 h)).const_mul (r.coeff i * t ^ i)
    convert this.const_add (P t) using 2
    · simp only [F, aeval_eq_sum_range' hr, Finset.sum_div, zsmul_eq_mul]
      congr 2; ext; ring
    · simp
  have neg (i : Fin d) : P (2 * (i : ℕ) - 1) * P (2 * (i : ℕ) + 1) < 0 := by
    rw [← Finset.prod_mul_distrib, Fintype.prod_eq_mul_prod_compl i]
    refine mul_neg_of_neg_of_pos (by simp) (Finset.prod_pos fun j h => ?_)
    have : ((j : ℕ) + 1 : ℝ) ≤ (i : ℕ) ∨ ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by norm_cast; simp at h; omega
    rcases this with h | h <;> nlinarith
  have T : Tendsto (fun k : ℕ => (q * k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  obtain ⟨k, pos, h⟩ := (T.eventually <| (eventually_gt_atTop 0).and <|
    eventually_all.2 fun i => ((lim _).mul (lim _)).eventually_lt_const (neg i)).exists
  have (i : Fin d) : ∃ t ∈ Set.Ioo (2 * (i : ℕ) - 1 : ℝ) (2 * (i : ℕ) + 1), F (q * k) t = 0 := by
    have c : Continuous (F (q * k)) := by fun_prop
    rcases mul_neg_iff.1 (h i) with h | h
    · exact intermediate_value_Ioo' (by linarith) c.continuousOn h.symm
    · exact intermediate_value_Ioo (by linarith) c.continuousOn h
  choose t ht z using this
  refine ⟨∏ j : Fin d, (X - C (q * k * (2 * (j : ℕ)) : ℤ)) + r,
    .add_right ⟨by rw [natDegree_finsetProd_X_sub_C_eq_card]; simp, monic_prod_X_sub_C ..⟩ hr, ?_, fun i => q * k * t i, ?_, fun i => ?_⟩
  · simp [Polynomial.map_prod]
  · refine StrictMono.injective fun i j l => mul_lt_mul_of_pos_left ?_ pos
    have : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by norm_cast
    linarith [(ht i).2, (ht j).1]
  · have := congr((q * k : ℝ) ^ d * $(z i))
    rw [mul_add, mul_div_cancel₀ _ (by positivity)] at this
    simpa [P, map_ofNat, ← mul_sub, Finset.prod_mul_distrib, mul_pow] using this

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

theorem exists_nearby (x : K) : ∃ ε > 0, ∀ f : ℚ_[p][X], f.IsMonicOfDegree (minpoly ℚ_[p] x).natDegree →
    (∀ i, ‖f.coeff i - (minpoly ℚ_[p] x).coeff i‖ < ε) → ∃ θ : K, minpoly ℚ_[p] θ = f := by
  let φ : K →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  have int (a : PadicAlgCl p) : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  simp only [← minpoly.algHom_eq φ φ.injective]
  set d := (minpoly ℚ_[p] (φ x)).natDegree
  have hd : d ≠ 0 := (minpoly.natDegree_pos (int _)).ne'
  have T : Tendsto (fun ε : ℝ => ((d + 1) * ε) ^ (d : ℝ)⁻¹ * max ‖φ x‖ 1) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop (disch := positivity)) _ _ (by simp [hd])).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h, pos⟩ := ((((minpoly ℚ_[p] (φ x)).rootSet_finite (PadicAlgCl p)).sdiff (t := {φ x})).eventually_all.2
    (fun a h => T.eventually_lt_const (norm_sub_pos_iff.2 (Ne.symm h.2))) |>.and self_mem_nhdsWithin).exists
  refine ⟨ε, pos, fun f m c => ?_⟩
  obtain ⟨b, hb, l⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt pos (minpoly.aeval _ (φ x)) (minpoly.monic (int _))
    m.monic m.natDegree_eq c (IsAlgClosed.splits _)
  have le : ℚ_[p]⟮φ x⟯ ≤ ℚ_[p]⟮b⟯ := adjoin_simple_le_iff.2 <| IsKrasner.krasner (minpoly.irreducible (int _)).separable
    (IsAlgClosed.splits _) (int b) fun a c ne => l.trans (h a ⟨(isConjRoot_iff_mem_minpoly_rootSet (int _)).1 c, ne.symm⟩)
  have dvd := minpoly.dvd ℚ_[p] b (mem_aroots.1 hb).2
  have := adjoin.finiteDimensional (int b)
  have e := eq_of_le_of_finrank_le le (by
    rw [adjoin.finrank (int _), adjoin.finrank (int _)]; exact (natDegree_le_of_dvd dvd m.ne_zero).trans m.natDegree_eq.le)
  obtain ⟨θ, rfl⟩ : ∃ θ, φ θ = b := (adjoin_simple_le_iff (K := φ.fieldRange)).1 (e ▸ adjoin_simple_le_iff.2 ⟨x, rfl⟩)
  refine ⟨θ, (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (int _)) m.monic dvd ?_).symm⟩
  rw [← adjoin.finrank (int _), ← e, adjoin.finrank (int _), m.natDegree_eq]

variable (p K) in
theorem exists_generator [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] :
    ∃ (f : ℤ[X]) (θ : K), f.IsMonicOfDegree (Module.finrank ℚ_[p] K) ∧ minpoly ℚ_[p] θ = f.map (algebraMap ℤ _) ∧
      ∃ x : Fin (Module.finrank ℚ_[p] K) → ℝ, x.Injective ∧ ∀ i, aeval (x i) f = 0 := by
  obtain ⟨x, int, deg⟩ : ∃ x : K, IsIntegral ℤ_[p] x ∧ (minpoly ℚ_[p] x).natDegree = Module.finrank ℚ_[p] K := by
    obtain ⟨x, e⟩ := Field.exists_primitive_element ℚ_[p] K
    obtain ⟨c, ne, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ_[p] ℚ_[p] K).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
    refine ⟨_, h, (Field.primitive_element_iff_minpoly_natDegree_eq ..).1 (top_unique (e ▸ adjoin_simple_le_iff.2 ?_))⟩
    convert smul_mem _ (mem_adjoin_simple_self ℚ_[p] (c • x)) (x := (algebraMap _ ℚ_[p] c)⁻¹) using 1
    rw [← algebraMap_smul ℚ_[p] c, inv_smul_smul₀ (by simpa)]
  obtain ⟨ε, pos, near⟩ := exists_nearby (p := p) x
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (lt_min pos one_pos)
  have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.1.one_lt (by rintro rfl; simp at hk)⟩
  have min := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] int
  have m := minpoly.monic int
  obtain ⟨g, e, dg, mg⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).2 (map_surjective (Int.castRingHom _) ZMod.intCast_surjective _)) (m.map (PadicInt.toZModPow k))
  rw [m.natDegree_map, ← m.natDegree_map (algebraMap _ ℚ_[p]), ← min, deg] at dg
  obtain ⟨f, mf, c, real⟩ := exists_real_roots ⟨dg, mg⟩ Module.finrank_pos.ne' (NeZero.ne (p ^ k))
  refine ⟨f, (near _ (deg ▸ monic_map mf (algebraMap ℤ _)) fun i => ?_).imp fun θ h => ⟨mf, h, real⟩⟩
  have : (f.coeff i : ℤ_[p]) - (minpoly ℤ_[p] x).coeff i ∈ RingHom.ker (PadicInt.toZModPow k) := by
    simpa [sub_eq_zero] using congr(($(c.trans e)).coeff i)
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at this
  simpa [min, PadicInt.norm_def] using this.trans_lt (lt_min_iff.1 hk).1

variable (p) in
theorem exists_imaginary : ∃ (D : ℕ) (w : ℤ_[p]), D ≠ 0 ∧ w * w = -D := by
  obtain ⟨z, e, -⟩ := hensels_lemma (F := X ^ 2 + X + C (p : ℤ_[p])) (a := (0 : ℤ_[p])) (by
    simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast (α := ℝ) |>.2 hp.1.one_lt))
  have := hp.1.pos
  refine ⟨4 * p - 1, 2 * z + 1, by omega, ?_⟩
  rw [Nat.cast_sub (by omega)]
  simp at e ⊢
  linear_combination 4 * e

end RamanujanBound.Arith
