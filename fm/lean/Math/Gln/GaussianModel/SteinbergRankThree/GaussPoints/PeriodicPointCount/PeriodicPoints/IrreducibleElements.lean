import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.UnramifiedMatrices

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Matrix Polynomial Finset
open scoped MatrixGroups

variable {R S : Type} [CommRing R] [CommRing S] {g m n : Matrix (Fin 3) (Fin 3) R}

def powers (m : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R := .of fun i k => (m ^ k.1 *ᵥ v) i

theorem mul_powers (h : SemiconjBy g m n) (v) : g * powers m v = powers n (g *ᵥ v) := by
  ext i k
  show (g *ᵥ m ^ k.1 *ᵥ v) i = (n ^ k.1 *ᵥ g *ᵥ v) i
  rw [mulVec_mulVec, mulVec_mulVec, h.pow_right]

theorem map_det_powers (f : R →+* S) (m v) : f (powers m v).det = (powers (f.mapMatrix m) (f ∘ v)).det := by
  rw [f.map_det]; congr 1; ext i k
  exact (f.map_mulVec ..).trans (congrArg (fun a => (a *ᵥ f ∘ v) i) (map_pow f.mapMatrix m k))

def Cyclic (m : Matrix (Fin 3) (Fin 3) R) : Prop := ∀ v, (powers m v).det = 0 → v = 0

theorem Cyclic.conj (h : Cyclic m) (g : GL (Fin 3) R) : Cyclic (g.1 * m * g⁻¹.1) := fun v e => by
  have := h (g⁻¹.1 *ᵥ v) (by rw [← mul_powers (Units.mk_semiconjBy g m).units_inv_symm_left, det_mul, e, mul_zero])
  simpa using congrArg (g.1 *ᵥ ·) this

theorem cyclic_leftMulMatrix {F L : Type} [Field F] [Field L] [Algebra F L] (b : Module.Basis (Fin 3) F L) {t} (h : t ∉ (algebraMap F L).range) :
    Cyclic (Algebra.leftMulMatrix b t) := fun v e => by
  have := b.finiteDimensional_of_finite
  have d := minpoly.degree_dvd (IsIntegral.of_finite F t)
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Nat.dvd_prime Nat.prime_three, minpoly.natDegree_eq_one_iff] at d
  have l := linearIndependent_pow (K := F) t
  rw [d.resolve_left h] at l
  obtain ⟨z, rfl⟩ := b.equivFun.surjective v
  obtain ⟨c, n, e⟩ := exists_mulVec_eq_zero_iff.2 e
  have : (∑ i, c i • t ^ i.1) * z = 0 := b.ext_elem fun i => by
    have := congrFun e i
    simp only [powers, ← map_pow, Module.Basis.equivFun_apply, Algebra.leftMulMatrix_mulVec_repr] at this
    simpa [Finset.sum_mul, mulVec, dotProduct, mul_comm _ (c _)] using this
  rw [(mul_eq_zero.1 this).resolve_left fun e => n (funext (Fintype.linearIndependent_iff.1 l c e)), map_zero]

variable (p : ℕ) [Fact p.Prime]

theorem card_le_cyclic (T : Finset (GaloisField p 3)ˣ) (h : ∀ t ∈ T, Algebra.norm (ZMod p) t.1 = 1 ∧ t.1 ∉ (algebraMap (ZMod p) _).range) :
    Nat.card (GL (Fin 3) (ZMod p)) * #T ≤ (p ^ 3 - 1) * 3 * {m : SL(3, ZMod p) | Cyclic m.1}.ncard := by
  classical
  let b := Module.finBasisOfFinrankEq (ZMod p) _ (GaloisField.finrank p three_ne_zero)
  let ρ := Algebra.leftMulMatrix b
  rw [Nat.card_eq_fintype_card, ← card_univ, ← card_product, ← Set.ncard_image_of_injective _ (f := fun m : SL(3, ZMod p) => m.1) Subtype.val_injective,
    Set.ncard_eq_toFinset_card']
  refine card_le_mul_card_image_of_maps_to (f := fun a : GL (Fin 3) (ZMod p) × (GaloisField p 3)ˣ => a.1.1 * ρ a.2 * a.1⁻¹.1) (fun a m => ?_) _ fun m _ => ?_
  · obtain ⟨d, n⟩ := h _ (mem_product.1 m).2
    exact Set.mem_toFinset.2 ⟨⟨_, by rwa [det_units_conj, ← Algebra.norm_eq_matrix_det]⟩, (cyclic_leftMulMatrix b n).conj a.1, rfl⟩
  refine (card_le_card_of_injOn (t := {(0 : Fin 3 → ZMod p)}ᶜ ×ˢ (m.charpoly.aroots (GaloisField p 3)).toFinset)
    (fun a => (a.1.1 *ᵥ 1, a.2.1)) (fun a k => ?_) ?_).trans ?_
  · obtain ⟨-, rfl⟩ := mem_filter.1 k
    refine mem_product.2 ⟨mem_compl.2 fun e => ?_, Multiset.mem_toFinset.2 (mem_aroots.2 ⟨(charpoly_monic _).ne_zero, ?_⟩)⟩
    · simpa using congrArg (a.1⁻¹.1 *ᵥ ·) (mem_singleton.1 e)
    · refine Algebra.leftMulMatrix_injective b ?_
      rw [charpoly_mul_comm, Units.inv_mul_cancel_left, ← aeval_algHom_apply, map_zero]; exact aeval_self_charpoly _
  · rintro ⟨g, t⟩ k ⟨g', t'⟩ k' e
    obtain ⟨e, f⟩ := Prod.mk.inj e
    obtain rfl : t = t' := Units.ext f
    have u := mt (cyclic_leftMulMatrix b (h t (mem_product.1 (mem_filter.1 k).1).2).2 1) one_ne_zero
    refine Prod.ext (Units.ext (((isUnit_iff_isUnit_det _).2 (Ne.isUnit u)).mul_right_cancel ?_)) rfl
    rw [mul_powers (Units.mk_semiconjBy g _), mul_powers (Units.mk_semiconjBy g' _)]
    exact congrArg₂ _ ((mem_filter.1 k).2.trans (mem_filter.1 k').2.symm) e
  · rw [card_product]
    exact Nat.mul_le_mul (by simp [card_compl]) ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by simp)))

theorem card_cyclic : Nat.card SL(3, ZMod p) < 4 * {m : SL(3, ZMod p) | Cyclic m.1}.ncard := by
  let N : (GaloisField p 3)ˣ →* (ZMod p)ˣ := Units.map (Algebra.norm _)
  let Z : (ZMod p)ˣ →* (GaloisField p 3)ˣ := Units.map (algebraMap (ZMod p) _).toMonoidHom
  have a := card_le_cyclic p (Set.toFinite (N.ker \ Set.range Z)).toFinset fun t m => by
    obtain ⟨d, n⟩ := (Set.Finite.mem_toFinset _).1 m
    exact ⟨congrArg Units.val d, fun ⟨c, e⟩ => n ⟨.mk0 c (by rintro rfl; exact t.ne_zero (by simpa using e.symm)), Units.ext e⟩⟩
  rw [← Set.ncard_eq_toFinset_card] at a
  have b := (Set.ncard_le_ncard_sdiff_add_ncard N.ker (Set.range Z)).trans (Nat.add_le_add_left (Finite.card_range_le Z) _)
  have c := N.ker.card_mul_index.ge.trans (Nat.mul_le_mul b ((Subgroup.index_ker N).le.trans N.range.card_le_card_group))
  have d : Nat.card SL(3, ZMod p) * Nat.card (ZMod p)ˣ ≤ Nat.card (GL (Fin 3) (ZMod p)) := by
    rw [← (GeneralLinearGroup.det (n := Fin 3) (R := ZMod p)).ker.card_mul_index, Subgroup.index_ker,
      MonoidHom.range_eq_top.2 GeneralLinearGroup.det_surjective, Subgroup.card_top]
    exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective (fun g => ⟨g.toGL, Units.ext g.2⟩) fun _ _ e => Subtype.ext (congrArg (·.1.1) e))
  rw [Nat.card_units, GaloisField.card p 3 three_ne_zero] at c
  rw [Nat.card_units, Nat.card_zmod] at c d
  have s : 0 < Nat.card SL(3, ZMod p) := Nat.card_pos
  replace a := (Nat.mul_le_mul_right _ d).trans a
  generalize Nat.card SL(3, ZMod p) = S, Set.ncard (N.ker \ Set.range Z) = T, {m : SL(3, ZMod p) | Cyclic m.1}.ncard = I at a c s
  obtain ⟨q, e⟩ := Nat.exists_eq_add_of_le' (Fact.out : p.Prime).two_le
  rw [show p ^ 3 - 1 = (q + 1) * (q ^ 2 + 5 * q + 7) from Nat.sub_eq_of_eq_add (by rw [e]; ring), show p - 1 = q + 1 by omega] at a c
  replace a : S * T ≤ (q ^ 2 + 5 * q + 7) * 3 * I := Nat.le_of_mul_le_mul_left (by linarith) q.add_one_pos
  replace c : q ^ 2 + 5 * q + 7 ≤ T + (q + 1) := Nat.le_of_mul_le_mul_left (by linarith) q.add_one_pos
  have := Nat.mul_lt_mul_of_pos_left (show 3 * (q ^ 2 + 5 * q + 7) < 4 * T by omega) s
  exact Nat.lt_of_mul_lt_mul_left (a := 3 * (q ^ 2 + 5 * q + 7)) (by linarith)

end SteinbergRankThree.Gauss.Count.Points
