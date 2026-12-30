import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.UnramifiedPrime

noncomputable section

open NumberField Filter Polynomial

namespace FontaineMazurTheory.Automorphy.Completion.Equations

open Character.Euler
open AutomorphicRepresentationsGL (Cusp)

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {n p : ℕ} {v : Place E} {π : Cusp E (Fin n)} {Z : System E} {Y : Multiset ℂ} {P : ℂ[X]}

theorem HasRoots.map_roots (h : HasRoots P Y) : P.roots.map (·⁻¹) = Y.filter (· ≠ 0) := by
  obtain rfl : P = (Y.map fun y => 1 - C y * X).prod := Polynomial.funext fun x => by simp [h x, eval_multiset_prod]
  rw [roots_multiset_prod _ (by simpa using fun y _ => ne_of_apply_ne (eval 0) (by simp)), Multiset.bind_map, Multiset.map_bind,
    Multiset.filter_eq_bind]
  refine Multiset.bind_congr fun y _ => ?_
  rcases eq_or_ne y 0 with rfl | ne
  · simp
  · rw [← roots_neg, neg_sub, ← C_1, roots_C_mul_X_sub_C _ ne]; simp [ne]

theorem hasRoots_add_zeros {Y' : Multiset ℂ} (zero : ∀ y ∈ Y', y = 0) : HasRoots P (Y + Y') ↔ HasRoots P Y :=
  forall_congr' fun x => by
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_congr (g := fun _ => 1) (s := Y') rfl fun y hy => by simp [zero y hy]]
    simp

def inverseRoots (π : Cusp E (Fin n)) : System E := fun v => (factor v π (trivialForm E)).1.roots.map (·⁻¹)

theorem hasRoots_inverseRoots (hn : 0 < n) (v : Place E) : HasRoots (factor v π (trivialForm E)).1 (inverseRoots π v) := by
  obtain ⟨Y, -, h⟩ := exists_hasRoots (factor_eval_zero (π := π) (π' := trivialForm E) hn one_pos v)
  rw [inverseRoots, h.map_roots]
  rwa [← Y.filter_add_not (· ≠ 0), hasRoots_add_zeros (by simp)] at h

theorem card_inverseRoots_le (hn : 0 < n) (v : Place E) : (inverseRoots π v).card ≤ n :=
  (Multiset.card_map ..).trans_le ((card_roots' _).trans ((natDegree_factor_le hn one_pos).trans_eq (mul_one n)))

theorem HasSatake.inverseRoots_eq (h : HasSatake v π Y) (hn : 0 < n) : inverseRoots π v = Y := by
  obtain ⟨-, Z, eq, -⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_clause π v h.sph
  rw [inverseRoots, (h.standard hn).map_roots, Multiset.filter_eq_self, ← h.eq, eq, Multiset.forall_mem_map_iff]
  simp [residueCard_cpow]

theorem terms_eq_inverseRoots (hn : 0 < n) (u : π.Unitary) (almost : ∀ᶠ v in cofinite, HasSatake v π (Z v)) (rh : ObeysRiemann Z)
    (h : HasCompletion (fieldSums Z)) (hp : p.Prime) (j : ℕ) :
    terms (fieldSums Z) (point p j) = fieldSums (inverseRoots π) p (j + 1) := by
  classical
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 almost).exists_finset
  have whole : LeavesOut (fun v => (factor v π (trivialForm E)).1) (inverseRoots π) ∅ :=
    ⟨⟨n, card_inverseRoots_le hn, fun v => norm_le_one hn u almost rh (hasRoots_inverseRoots hn v)⟩, by simp,
      fun v _ => hasRoots_inverseRoots hn v⟩
  obtain ⟨a, b, gam, θ, mem, line⟩ := exists_slow_gam hn u
  obtain ⟨κ, e⟩ : ∃ κ : ℝ, EulerPhase (fieldSums (inverseRoots π)) fun t => (phase a t - phase b t) / 2 + 0 - κ :=
    ⟨_, eulerPhase_of_gam hn one_pos u BaseChangeAndInduction.Ar.one_unitary gam whole (T := S ∪ dividing E (discr E).natAbs) fun v hv => by
      rw [Finset.notMem_union, mem_dividing (Int.natAbs_ne_zero.2 (discr_ne_zero E)), hS] at hv
      exact HasSatake.exponent_eq_zero (not_not.1 hv.1) (hasSatake_trivial v) hn one_pos (unram hv.2)⟩
  have completes : Completes (fieldSums (inverseRoots π)) (terms (fieldSums Z)) (conductor (fieldSums Z)) :=
    ⟨h.1, (h.2.and (eventually_above (almost.mono fun _ k => k.inverseRoots_eq hn))).mono fun q k => fieldSums_congr k.2 ▸ k.1⟩
  rw [point_of_ae (completes.unique completes.hasCompletion).1 hp j]
  exact completes.hasCompletion.terms_eq (S := ∅) (eulerPhase_congr e (line.mono fun t ht => by simp [ht]))
    (Submodule.mem_sup_left (sub_mem mem (const_mem_slow κ))) hp (by simp) j

end FontaineMazurTheory.Automorphy.Completion.Equations
