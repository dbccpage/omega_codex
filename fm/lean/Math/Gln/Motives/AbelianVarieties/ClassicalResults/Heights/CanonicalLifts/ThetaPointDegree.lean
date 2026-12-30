import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix Polynomial IntermediateField
open SiegelFamily (sym siegel)

namespace ThetaPointDegree
variable {g : ℕ}

theorem finrank_adjoin_le {R : ℚ[X]} (hR : R ≠ 0) (s : Finset ℂ) (hs : ∀ a ∈ s, aeval a R = 0) :
    Module.finrank ℚ (adjoin ℚ (s : Set ℂ)) ≤ R.natDegree ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | insert a s ha ih =>
    have h := hs a (Finset.mem_insert_self _ _)
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.card_insert_of_notMem ha, pow_succ']
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (ih fun b hb => hs b (Finset.mem_insert_of_mem hb)))
    rw [adjoin.finrank (IsAlgebraic.isIntegral ⟨R, hR, h⟩)]
    exact natDegree_le_of_dvd (minpoly.dvd ℚ a h) hR

theorem exists_field {R : ℚ[X]} (hR : R ≠ 0) {d : ℕ} (hd : 0 < d) (le : R.natDegree ≤ d) : ∃ K : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ d ^ d ∧ ∀ a : ℂ, aeval a R = 0 → a ∈ K := by
  classical
  have mem (a : ℂ) : a ∈ (R.aroots ℂ).toFinset ↔ aeval a R = 0 := by
    rw [Multiset.mem_toFinset, mem_aroots]
    exact and_iff_right hR
  refine ⟨adjoin ℚ ((R.aroots ℂ).toFinset : Set ℂ),
    finiteDimensional_adjoin fun a ha => IsAlgebraic.isIntegral ⟨R, hR, (mem a).1 ha⟩,
    (finrank_adjoin_le hR _ fun a => (mem a).1).trans ((Nat.pow_le_pow_left le _).trans (Nat.pow_le_pow_right hd ?_)),
    fun a ha => subset_adjoin _ _ ((mem a).2 ha)⟩
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans le))

theorem ex_pow {z : ℂ} {n k : ℕ} (h : n * z = k) : ex z ^ n = 1 := by
  rw [ex, ← Complex.exp_nat_mul, mul_left_comm, h, mul_comm, Complex.exp_nat_mul_two_pi_mul_I]

def gen (M : ℕ) (τ : sym g) (o : Option ((HomologyBasisIndex g → Fin M) × (HomologyBasisIndex g → Fin M))) : ℂ :=
  o.elim (ex (1 / (8 * M ^ 2))) fun c => thetaConstantOfLevel M τ c.1 / thetaConstantOfLevel M τ c.2

theorem Par.div {ι : Type} {x y : ι → ℂ} (h : Par x y) (i k : ι) : x i / x k = y i / y k := by
  obtain ⟨c, hc, rfl⟩ := h
  exact mul_div_mul_left _ _ hc

end ThetaPointDegree
open ThetaPointDegree

theorem fDegree : IgusaTransformationFormula → ACount → AOrbit → FDegree := by
  classical
  intro tr count orbit g M X hM two mk same
  obtain ⟨C, hC⟩ := count g (2 * M ^ 2) (by positivity)
  have hn : 0 < 8 * M ^ 2 := by positivity
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨C + (2 * g + 8 * M ^ 2) ^ (2 * g + 8 * M ^ 2), fun p Q j D e x f T τ hp sep dQ cm hτ per => ?_⟩
  obtain ⟨S, hS, rep⟩ := hC p j hp
  obtain ⟨K, fin, dK, mem⟩ := exists_field (R := Q.map (Int.castRingHom ℚ) * (Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1))
    (mul_ne_zero sep.ne_zero (X_pow_sub_C_ne_zero hn 1)) (d := 2 * g + 8 * M ^ 2) (by omega)
    (natDegree_mul_le.trans (add_le_add (natDegree_map_le.trans dQ) natDegree_X_pow_sub_C.le))
  have root (a : ℂ) (ha : aeval a Q = 0) : a ∈ K := mem a (by
    rw [map_mul, ← algebraMap_int_eq, aeval_map_algebraMap, ha, zero_mul])
  have unity (a : ℂ) (ha : a ^ (8 * M ^ 2) = 1) : a ∈ K := mem a (by simp [ha])
  have m₈ : ex (1 / (8 * M ^ 2)) ∈ K := unity _ (ex_pow (k := 1) (by push_cast; field_simp))
  have m₂ : ex (1 / (2 * M ^ 2)) ∈ K := unity _ (ex_pow (k := 4) (by push_cast; field_simp; norm_num))
  obtain ⟨h₁, h₂⟩ := orbit _ K (gen M τ) (S.image (gen M)) fun σ hσ => by
    obtain ⟨τ', u, m, -, par⟩ := mk σ (hσ _ m₂) τ hτ
    obtain ⟨τ'', hτ'', s, γ, rel, cong⟩ := rep τ' (same p Q j D e x f T τ τ' u σ sep cm per m fun a ha => hσ a (root a ha))
    refine Finset.mem_image.2 ⟨τ'', hτ'', funext fun o => ?_⟩
    rcases o with _ | c
    · exact (hσ _ m₈).symm
    · exact ((map_div₀ σ _ _).trans ((Par.div par c.1 c.2).trans (Par.div (tr g M τ' τ'' γ hM two m.tgt s rel cong) c.1 c.2))).symm
  refine ⟨h₁, h₂.trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (Finset.card_image_le.trans hS) (dK.trans (Nat.lt_pow_self hp).le)

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
