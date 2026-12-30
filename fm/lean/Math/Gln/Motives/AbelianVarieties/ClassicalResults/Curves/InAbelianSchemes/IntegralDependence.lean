import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.Pencils.FiniteProjection

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian MvPolynomial Pre

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n}

theorem totalDegree_eval₂_affine {ι κ : Type} [Fintype ι] (q : ι → MvPolynomial κ R) (hq : ∀ i, (q i).totalDegree ≤ 1)
    (c : MvPolynomial ι R) : (eval₂ C q c).totalDegree ≤ c.totalDegree := by
  rw [eval₂_eq']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => (totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hq i)).trans (mul_one _).le)

theorem hasRelations_of (hM : M.IsModel g) (hN : HomogeneousNullstellensatzInFamily) : HasRelations M g := by
  intro s
  let l : Fin (n + 1 + 1) → V n R := Fin.cons s.τ fun k => Pi.single k 1 - s.o k • s.σ
  obtain ⟨m, hm⟩ := pencil_relations hM hN s.pencil l
  refine ⟨m, fun i => ?_⟩
  obtain ⟨a, b, c, ha, hb, -, e⟩ := hm i
  let q : Fin (n + 1) → MvPolynomial (Fin (n + 1 + 1)) R := fun k => X k.succ + C (s.o k)
  have hq : ∀ k, (q k).totalDegree ≤ 1 := fun k => (totalDegree_add _ _).trans
    (max_le (isHomogeneous_X R k.succ).totalDegree_le (by rw [totalDegree_C]; exact Nat.zero_le _))
  refine ⟨eval₂ C q a, eval₂ C q b, (totalDegree_eval₂_affine q hq a).trans ha, (totalDegree_eval₂_affine q hq b).trans hb,
    fun S _ φ p hp => ?_⟩
  intro y
  have h0 : y 0 = lin φ s.τ p := rfl
  have hs : ∀ k, y k.succ = p k - φ (s.o k) * lin φ s.σ p := fun k => rfl
  have h1 : ∀ c, eval₂ φ y (eval₂ C q c) = eval₂ φ p c := fun c => by
    have := eval₂_comp_left (eval₂Hom φ y) C q c
    rw [eval₂Hom_comp_C] at this
    refine this.trans (congrArg (eval₂ φ · c) (funext fun k => ?_))
    simp only [Function.comp, q, map_add, eval₂Hom_X', eval₂Hom_C, hs, hp.2.1, mul_one, sub_add_cancel]
  have h2 : ∀ i, y i = lin φ (l i) p := fun i => by
    refine Fin.cases rfl (fun k => ?_) i
    rw [hs, ← lin_single φ k p]
    simp only [l, Fin.cons_succ, lin, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [h1, h1, h0, h2, e S φ p hp.1, hp.2.1]
  simp only [hp.2.2, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
  rw [mul_comm]

end AbelianMotives.ClassicalResults₂.Cv
