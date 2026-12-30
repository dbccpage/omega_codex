import Gln.Results.AllFields.TensorInduction.Statement
import Gln.Results.AllFields.LHomomorphisms.ExamplesCriterion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex Kronecker
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.TensorInduction₂
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (Isob dualI twI)
open BaseChangeAndInduction (cjI)
open Ex MulAction Function

theorem exists_index {G T : Type} [Group G] [MulAction G T] [Finite T] (σ : G) (o : T → T) (mem : ∀ t, t ∈ orbit (Subgroup.zpowers σ) (o t)) (inv : ∀ t, o (σ⁻¹ • t) = o t) :
    ∃ κ : T → ℕ, ∀ t, (t = o t → κ t = 0 ∧ κ (σ⁻¹ • t) + 1 = minimalPeriod (σ • ·) t) ∧ (t ≠ o t → κ t = κ (σ⁻¹ • t) + 1) := by
  have pos (t : T) : 0 < minimalPeriod (σ • ·) t := NeZero.pos _
  have ex (t) : ∃ j : ℕ, σ ^ j • o t = t := by
    obtain ⟨⟨_, z, rfl⟩, e⟩ := mem t
    refine ⟨(z % minimalPeriod (σ • ·) (o t)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 (pos _).ne')), zpow_smul_mod_minimalPeriod]
    exact e
  have step (t) (j : ℕ) : σ ^ j • o (σ⁻¹ • t) = σ⁻¹ • t ↔ σ ^ (j + 1) • o t = t := by rw [inv, eq_inv_smul_iff, pow_succ', mul_smul]
  refine ⟨fun t => Nat.find (ex t), fun t => ⟨fun e => ⟨(Nat.find_eq_zero _).2 (by rw [pow_zero, one_smul]; exact e.symm), le_antisymm ?_ ?_⟩, fun ne => le_antisymm ?_ ?_⟩⟩
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (pos t).ne'
    refine hj.symm ▸ Nat.succ_le_succ (Nat.find_min' _ ((step t j).2 ?_))
    rw [← hj, ← e]
    exact pow_smul_eq_iff_minimalPeriod_dvd.2 dvd_rfl
  · have := (step t _).1 (Nat.find_spec (ex _))
    rw [← e] at this
    exact Nat.le_of_dvd (Nat.succ_pos _) (pow_smul_eq_iff_minimalPeriod_dvd.1 this)
  · exact Nat.find_min' _ ((step t _).1 (Nat.find_spec (ex _)))
  · have := Nat.find_spec (ex t)
    show _ ≤ Nat.find (ex t)
    generalize Nat.find (ex t) = j at this
    rcases j with _ | j
    · exact (ne (by rw [pow_zero, one_smul] at this; exact this.symm)).elim
    · exact Nat.succ_le_succ (Nat.find_min' _ ((step t j).2 this))

theorem character : Character := fun k _ s E _ _ n i ε m r ⟨e, he⟩ a => by
  let c (t : Emb k (E i)) : Cycles (E i) a.right := Quotient.mk'' t
  have cv (t) : c (a.right⁻¹ • t) = c t := Quotient.sound' ⟨(⟨_, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers a.right)⁻¹, rfl⟩
  have co (q : Cycles (E i) a.right) : c q.out = q := q.out_eq'
  obtain ⟨κ, hκ⟩ := exists_index a.right (fun t => (c t).out) (fun t => Quotient.exact' (co (c t)).symm) fun t => congrArg _ (cv t)
  let b : ComplexLGroup k E n := ⟨Pi.mulSingle i fun t => (a ^ κ t).left i t, 1⟩
  have hb (t) : b.left i t = (a ^ κ t).left i t := congrFun (Pi.mulSingle_eq_same (M := fun i => Emb k (E i) → GL (Fin (n i)) ℂ) i _) t
  have right : (b⁻¹ * a * b).right = a.right := (mul_one _).trans (inv_mul_eq_iff_eq_mul.2 (one_mul _).symm)
  have val (t) : (a ^ κ t).left i t * (b⁻¹ * a * b).left i t = (a ^ (κ (a.right⁻¹ • t) + 1)).left i t := by
    have := mul_left b (b⁻¹ * a * b) i t
    rw [inv_smul_eq_iff.2 (one_smul _ t).symm, hb, mul_assoc, mul_inv_cancel_left, mul_left, hb] at this
    rw [pow_succ', mul_left a, mul_assoc]
    exact this.symm
  have one (t) (ne : t ≠ (c t).out) : (b⁻¹ * a * b).left i t = 1 := by
    have := val t
    rwa [← (hκ t).2 ne, mul_eq_left] at this
  have out (q : Cycles (E i) a.right) : (b⁻¹ * a * b).left i q.out = (a ^ length q).left i q.out := by
    have := val q.out
    obtain ⟨x, y⟩ := (hκ q.out).1 (congrArg _ (co q).symm)
    rw [x, y] at this
    exact (one_mul _).symm.trans this
  let _ := Fintype.ofFinite (Cycles (E i) a.right)
  rw [← trace_units_conj' (r b), ← Units.val_mul, ← Units.val_mul, ← map_inv, ← map_mul, ← map_mul, Matrix.trace, ← e.sum_comp]
  simp only [Matrix.diag_apply, he, right, finprod_eq_prod_of_fintype, ← out, ← Finset.mul_sum, Matrix.trace]
  generalize (b⁻¹ * a * b).left i = A at one
  refine congrArg₂ (· * ·) rfl ?_
  rw [Fintype.prod_sum]
  refine (Fintype.sum_of_injective (· ∘ c) (Surjective.injective_comp_right fun q => ⟨_, co q⟩) _ _ (fun p np => by_contra fun nz => np ⟨fun q => p q.out, funext fun t => ?_⟩) fun p => ?_).symm
  · show p (c t).out = p t
    generalize ej : κ t = j
    induction j generalizing t with
    | zero => exact congrArg p (by_contra fun ne => by simpa [ej] using (hκ t).2 (Ne.symm ne))
    | succ j ih =>
      have ne : t ≠ (c t).out := fun x => by simpa [ej] using ((hκ t).1 x).1
      rw [← cv, ih _ (Nat.succ_injective (((hκ t).2 ne).symm.trans ej))]
      exact by_contra fun x => nz (Finset.prod_eq_zero (Finset.mem_univ t) (by rw [one t ne]; exact one_apply_ne' x))
  · refine Fintype.prod_of_injective (fun q : Cycles (E i) a.right => q.out) Quotient.out_injective _ _ (fun t nt => ?_) fun q => ?_
    · rw [one t fun x => nt ⟨_, x.symm⟩, Function.comp_apply, Function.comp_apply, cv]
      exact one_apply_eq _
    · rw [Function.comp_apply, Function.comp_apply, cv, co]

end MainClauses.ArithmeticGeometry.Rest.TensorInduction₂
