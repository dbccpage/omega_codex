import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Polynomial
open ShtukaTheory.Abelian (Qbar)
open scoped ComplexConjugate

theorem exists_real_interpolant (S : Finset ℂ) (f : ℂ → ℂ) (hS : ∀ z ∈ S, conj z ∈ S) (hf : ∀ z ∈ S, f (conj z) = conj (f z)) :
    ∃ j : ℝ[X], ∀ z ∈ S, aeval z j = f z := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : ℂ[X], ∀ z ∈ S, L.eval z = f z :=
    ⟨Lagrange.interpolate S id f, fun z hz => Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _) hz⟩
  obtain ⟨j, hj⟩ : L + L.map (starRingEnd ℂ) ∈ lifts (algebraMap ℝ ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_add, coeff_map, Complex.add_conj]
    exact ⟨_, rfl⟩
  refine ⟨(2⁻¹ : ℝ) • j, fun z hz => ?_⟩
  have h1 : (L.map (starRingEnd ℂ)).eval z = f z := by
    have := eval₂_at_apply (p := L) (starRingEnd ℂ) (conj z)
    rw [Complex.conj_conj, hL _ (hS z hz), hf z hz, Complex.conj_conj] at this
    rw [eval_map, this]
  have h2 : aeval z j = f z + f z := by
    rw [← eval_map_algebraMap, show j.map (algebraMap ℝ ℂ) = _ from hj, eval_add, h1, hL z hz]
  rw [map_smul, h2, Complex.real_smul]
  push_cast
  ring

theorem aType : OrdinaryCMTypeExistence := by
  classical
  intro p v P e hv o
  have ae (a : Qbar) : aeval (e a) P = e (aeval a P) := aeval_algHom_apply e.toIntAlgHom a P
  have ne : P.map (algebraMap ℤ ℂ) ≠ 0 := (o.monic.map _).ne_zero
  have mem (z : ℂ) : z ∈ (P.map (algebraMap ℤ ℂ)).roots ↔ aeval z P = 0 := by
    rw [mem_roots ne, IsRoot, eval_map_algebraMap]
  have alg (z : ℂ) (h : aeval z P = 0) : ∃ a, e a = z :=
    (IsAlgClosed.splits (P.map (algebraMap ℤ Qbar))).mem_range_of_isRoot (o.monic.map _).ne_zero (i := e) (by
      rw [Polynomial.map_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ), IsRoot, eval_map_algebraMap, h])
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hv.prime.one_lt
  have p2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  have p0 : (p : ℝ)⁻¹ ≠ 0 := by positivity
  let f : ℂ → ℂ := fun z => if ∃ a, e a = z ∧ v a < 1 then Complex.I else -Complex.I
  have fe (a : Qbar) : f (e a) = if v a < 1 then Complex.I else -Complex.I := by
    simp [f, e.injective.eq_iff]
  have cj (z : ℂ) (h : aeval z P = 0) : aeval (conj z) P = 0 := by
    have := aeval_algHom_apply (starRingEnd ℂ).toIntAlgHom z P
    rw [h, map_zero] at this
    exact this
  obtain ⟨j, hj⟩ := exists_real_interpolant (P.map (algebraMap ℤ ℂ)).roots.toFinset f
    (fun z hz => by rw [Multiset.mem_toFinset, mem] at hz ⊢; exact cj z hz) (fun z hz => by
      rw [Multiset.mem_toFinset, mem] at hz
      obtain ⟨b, hb⟩ := alg _ (cj z hz)
      obtain ⟨a, rfl⟩ := alg z hz
      have ab : a * b = p := e.injective (by
        rw [map_mul, hb, Complex.mul_conj, Complex.normSq_eq_norm_sq, o.weil _ hz]
        simp)
      have vab : v a * v b = (p : ℝ)⁻¹ := by rw [← v.map_mul, ab, hv.apply_eq]
      rw [ae, map_eq_zero] at hz
      rw [← hb, fe, fe]
      rcases o.slopes a hv hz with h | h
      · rw [h, one_mul] at vab
        simp [h, vab, p2]
      · rw [h, mul_eq_left₀ p0] at vab
        simp [h, vab, p2])
  simp only [Multiset.mem_toFinset, mem] at hj
  refine ⟨j, ?_, fun a ha => ?_⟩
  · rw [← map_dvd_map' (algebraMap ℝ ℂ), Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ ℂ)]
    by_cases h0 : (j ^ 2 + 1).map (algebraMap ℝ ℂ) = 0
    · rw [h0]; exact dvd_zero _
    have sep : (P.map (algebraMap ℤ ℂ)).Separable := by
      have := o.separable.map (f := algebraMap ℚ ℂ)
      rwa [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ ℂ)] at this
    refine (IsAlgClosed.splits _).dvd_of_roots_le_roots ne ((Multiset.le_iff_subset (nodup_roots sep)).2 fun z hz => ?_)
    rw [mem] at hz
    rw [mem_roots h0, IsRoot, eval_map_algebraMap, map_add, map_pow, map_one, hj z hz]
    obtain ⟨a, rfl⟩ := alg z hz
    rw [fe]
    split_ifs <;> simp
  · rw [hj _ (by rw [ae, ha, map_zero]), fe]
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]
      intro h'
      have := congrArg Complex.im h'
      norm_num at this

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
