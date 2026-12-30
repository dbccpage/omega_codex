import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Average.Edge
open Variety MvPolynomial

variable {k σ R : Type} [Field k] [Fintype σ] [DecidableEq σ] [CommRing R] [Algebra k R]

variable (k σ) in
abbrev lines : Variety k := spaces k (Prod.fst : σ × Fin 2 → σ)

def dehom : MvPolynomial (σ × Fin 2) k →ₐ[k] MvPolynomial σ k := aeval fun p => X p.1 ^ p.2.val

@[simps] def coord (p : σ × Fin 2) : (lines k σ).Form := ⟨Pi.single p.1 1, X p, isWeightedHomogeneous_X k _ p⟩

theorem weight_lines (d : σ × Fin 2 →₀ ℕ) (j : σ) : Finsupp.weight (fun p => (Pi.single p.1 1 : σ → ℤ)) d j = (d (j, 0) + d (j, 1) : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type, Pi.single_apply, Finset.sum_add_distrib]

theorem aeval_form (q : (lines k σ).Form) (v : σ × Fin 2 → R) (τ : σ → R) (h : ∀ j, v (j, 1) = τ j * v (j, 0)) :
    aeval v q.val = (∏ j, v (j, 0) ^ (q.deg j).toNat) * aeval τ (dehom q.val) := by
  obtain ⟨g, q, hq⟩ := q
  dsimp only
  induction hq using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ a b => simp [a, b, mul_add]
  | monomial d c e =>
    simp only [← e, weight_lines, Int.toNat_natCast]
    simp only [dehom, aeval_monomial, map_mul, AlgHom.commutes, Finsupp.prod_pow, map_prod, Fintype.prod_prod_type]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr! 2 with j
    simp [h]; ring

theorem exists_dehom (p : MvPolynomial σ k) : ∃ q : (lines k σ).Form, dehom q.val = p := by
  suffices ∃ u : (lines k σ).Form, dehom u.val = 1 ∧ ∃ q ∈ (lines k σ).deg u.deg, dehom q = p from let ⟨_, _, q, m, e⟩ := this; ⟨⟨_, q, m⟩, e⟩
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨1, by simp, C c, isWeightedHomogeneous_C _ c, by simp⟩
  | add _ _ a b =>
    obtain ⟨u, hu, p, hp, rfl⟩ := a
    obtain ⟨v, hv, q, hq, rfl⟩ := b
    exact ⟨u * v, by simp [hu, hv], _, add_mem ((lines k σ).mul_mem hp v.mem) ((lines k σ).mul_mem u.mem hq), by simp [hu, hv]⟩
  | mul_X _ j a =>
    obtain ⟨u, hu, p, hp, rfl⟩ := a
    exact ⟨u * coord (j, 0), by rw [Form.val_mul, map_mul, hu]; simp [dehom], _, (lines k σ).mul_mem hp (coord (j, 1)).mem, by simp [dehom]⟩

theorem eq_zero_of_dehom {q : (lines k σ).Form} (h : dehom q.val = 0) : q.val = 0 := by
  let f := IsScalarTower.toAlgHom k (MvPolynomial (σ × Fin 2) k) (FractionRing (MvPolynomial (σ × Fin 2) k))
  have := aeval_form q (f ∘ X) (fun j => f (X (j, 1)) / f (X (j, 0))) fun j => (div_mul_cancel₀ _ (by simp [f])).symm
  rw [← aeval_unique] at this
  simpa [h, f] using this

variable {Y : Variety k}

def Over (L : σ → Y.System (Fin 2)) (z : Y.Point) : Prop :=
  ∀ q : (lines k σ).Form, aeval (fun p => (L p.1).val p.2) q.val ∈ z.ideal → q.val = 0

theorem aeval_mem (L : σ → Y.System (Fin 2)) {g : σ → ℤ} {q : MvPolynomial (σ × Fin 2) k}
    (hq : q.IsWeightedHomogeneous (fun p => (Pi.single p.1 1 : σ → ℤ)) g) : aeval (fun p => (L p.1).val p.2) q ∈ Y.deg (∑ j, g j • (L j).deg) := by
  induction hq using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | monomial d c e =>
    have := Submodule.smul_mem _ c (∏ p : σ × Fin 2, (L p.1).form p.2 ^ d p).mem
    simpa [← e, weight_lines, aeval_monomial, Fintype.prod_prod_type, add_smul, ← Algebra.smul_def] using this

def toLines (L : σ → Y.System (Fin 2)) : Map Y (lines k σ) where
  ring := (aeval (R := k) fun p : σ × Fin 2 => (L p.1).val p.2).toRingHom
  deg := (Fintype.linearCombination ℤ fun j => (L j).deg).toAddMonoidHom
  map_mem := aeval_mem L
  irr_le := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨h, p⟩ => ?_
    obtain ⟨j, -, h⟩ := (Ideal.IsPrime.prod_le (Ideal.comap_isPrime ..)).1 (Ideal.map_le_iff_le_comap.1 h)
    refine (L j).irr_le.trans (p.radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun e => ?_)))
    have : aeval (R := k) (fun p : σ × Fin 2 => (L p.1).val p.2) (X (j, e)) ∈ P := h (Ideal.subset_span ⟨(j, e), rfl, rfl⟩)
    rwa [aeval_X] at this

instance (L : σ → Y.System (Fin 2)) : (toLines L).Linear := ⟨(aeval _).commutes⟩

theorem over_iff {L : σ → Y.System (Fin 2)} {z : Y.Point} : Over L z ↔ ((toLines L).pt z).ideal = ⊥ :=
  ⟨fun h => le_bot_iff.1 (le_of_forms fun q m => h q (((toLines L).mem_pt q.mem).1 m)), fun h q m => h.le (((toLines L).mem_pt q.mem).2 m)⟩

end RamanujanBound.Average.Edge
