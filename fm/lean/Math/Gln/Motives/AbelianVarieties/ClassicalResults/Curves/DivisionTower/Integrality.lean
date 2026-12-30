import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

theorem finite_orbit {C : Tower ℓ g r} {d δ} (G : Generic' C d δ) (f : C.A) :
    (Set.range fun a => C.deck a f).Finite := by
  obtain ⟨j, hj⟩ := G.exists_level f
  have : NeZero (ℓ ^ j) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let φ : (HomologyBasisIndex g → ℤ_[ℓ]) → HomologyBasisIndex g → ZMod (ℓ ^ j) := fun a k => PadicInt.toZModPow j (a k)
  refine (Set.finite_range fun z => C.deck (Function.invFun φ z) f).subset ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨φ a, G.deck_congr hj (congrFun (Function.invFun_eq (f := φ) ⟨a, rfl⟩))⟩

theorem exists_monic_level_zero {C : Tower ℓ g r} {d δ} (G : Generic' C d δ) (f : C.A) :
    ∃ p : C.A[X], p.Monic ∧ p.eval f = 0 ∧ ∀ n, p.coeff n ∈ C.level 0 := by
  refine ⟨∏ o ∈ (finite_orbit G f).toFinset, (X - Polynomial.C o), monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _,
    ?_, fun n => Tower.mem_level.2 fun a => ?_⟩
  · rw [eval_prod]
    refine Finset.prod_eq_zero (i := f) ?_ (by simp)
    rw [Set.Finite.mem_toFinset]
    exact ⟨0, by simp [G.deck_zero]⟩
  · generalize ℓ ^ 0 • a = b
    change (C.deck b).toRingEquiv.toRingHom _ = _
    rw [← coeff_map, Polynomial.map_prod]
    refine congrArg (fun p : C.A[X] => p.coeff n) ?_
    refine Finset.prod_equiv (C.deck b).toEquiv (fun o => ?_) (fun o _ => ?_)
    · simp only [Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨b + c, (G.deck_deck b c f).symm⟩
      · rintro ⟨c, hc⟩
        refine ⟨c - b, (C.deck b).injective ?_⟩
        rw [G.deck_deck, add_sub_cancel]
        exact hc
    · rw [Polynomial.map_sub, map_X, map_C]
      rfl

variable (ℓ g r)

theorem lIntegral : LIntegral ℓ g r := by
  rintro C d δ G ⟨n, u, hu⟩ f
  let _ : Algebra Qbar[X] C.A := (aeval (R := Qbar) C.t).toRingHom.toAlgebra
  have := G.domain
  have ht (P : Qbar[X]) : aeval C.t P ∈ C.level 0 := Tower.mem_level.2 fun a => G.deck_aeval _ P
  let S : Subalgebra Qbar[X] C.A := { (C.level 0).toSubsemiring with algebraMap_mem' := ht }
  have fg : S.toSubmodule.FG := by
    rw [Submodule.fg_iff_exists_fin_generating_family]
    refine ⟨n, fun i => u i, le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (u i).2
    · obtain ⟨P, rfl⟩ := hu x hx
      exact sum_mem fun i _ => Submodule.smul_mem _ (P i) (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨p, m, e, c⟩ := exists_monic_level_zero G f
  have hd : p.natDegree ≠ 0 := fun h => by
    rw [m.natDegree_eq_zero.1 h] at e
    simp at e
  change IsIntegral Qbar[X] f
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff m hd ?_ fun i => IsIntegral.of_mem_of_fg S fg _ (c i)
  rw [e]
  exact isIntegral_zero

end AbelianMotives.ClassicalResults₂.Curves
