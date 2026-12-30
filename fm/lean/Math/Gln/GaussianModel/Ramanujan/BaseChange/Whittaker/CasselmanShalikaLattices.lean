import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.Basic

noncomputable section
namespace RamanujanBound.Change.Whittaker
open RamanujanBound.Lat Finset IsLocalRing Constant
open AddMonoidAlgebra (single prod_single single_mul_single)
variable {n a b : ℕ} {t : ℂ}

def roots (t : ℂ) (n : ℕ) : Laurent n := ∏ i, ∏ k, if i < k then 1 + single (Pi.single i 1 - Pi.single k 1) t else 1

def cross (t : ℂ) (a b : ℕ) : Laurent (a + b) := ∏ p : Fin a × Fin b, (1 + single (join (-Pi.single p.1 1) (Pi.single p.2 1)) t)

theorem roots_add : roots t (a + b) = cross t a b * (late (roots t a) * early (roots t b)) := by
  have ne (i : Fin a) (j : Fin b) : Fin.castAdd b i ≠ .natAdd a j := Fin.ne_of_lt (Nat.lt_add_right _ i.2)
  have l (i) : Pi.single (turn a b (.castAdd b i)) 1 = join (Pi.single i 1) 0 := by simp [eq_join, Pi.single_apply, (ne _ _).symm]
  have r (i) : Pi.single (turn a b (.natAdd a i)) 1 = join 0 (Pi.single i 1) := by simp [eq_join, Pi.single_apply, ne]
  have s (μ μ' : Fin a → ℤ) (ν ν' : Fin b → ℤ) : join μ ν - join μ' ν' = join (μ - μ') (ν - ν') := by simp [eq_join]
  have lt (i : Fin b) (j : ℕ) : i < b + j ∧ ¬b + j < i := by omega
  have e (f : Fin (a + b) → Laurent (a + b)) := (Equiv.prod_comp (turn a b) f).symm.trans (Fin.prod_univ_add _)
  simp only [roots, cross, e, Fintype.prod_prod_type_right, map_prod, apply_ite late, apply_ite early, map_add, map_one, jacquetLatticeSum_single, early_single, l, r, s,
    Fin.lt_def, turn_castAdd, turn_natAdd, lt, add_lt_add_iff_left, ite_true, ite_false, prod_const_one, prod_mul_distrib, sub_zero, zero_sub]
  ring

theorem cross_eq (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) : cross t a b =
    ∑ S : Finset (Fin a × Fin b), t ^ #S • (late (single (-∑ p ∈ S, Pi.single (σ p.1) 1) 1) * early (single (∑ p ∈ S, Pi.single (τ p.2) 1) 1)) := by
  rw [cross, ← Equiv.prod_comp (σ.prodCongr τ), prod_one_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_single, jacquetLatticeSum_single, early_single, single_mul_single, AddMonoidAlgebra.smul_single]
  congr 1 <;> simp [eq_join]

theorem cross_one : cross t 1 b = ∑ j ∈ range (b + 1), t ^ j • (late (single (fun _ => -j) 1) * early (satake (gen b j))) := by
  rw [cross, Fintype.prod_prod_type, Fin.prod_univ_one, prod_one_add, sum_powerset, card_fin]
  simp only [satake_gen, map_sum, mul_sum, smul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun S m => ?_
  rw [prod_single, jacquetLatticeSum_single, early_single, single_mul_single, AddMonoidAlgebra.smul_single]
  congr 1 <;> simp [eq_join, mem_powersetCard_univ.1 m, ind]

open MvPolynomial in
theorem exists_mean {κ : Type} (S : Finset κ) (e : κ → Fin n) :
    ∃ h, Small #S h ∧ satake h = (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), single (∑ p ∈ S, Pi.single (σ (e p)) 1) 1 := by
  let P : MvPolynomial (Fin n) ℂ := C (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∏ p ∈ S, X (σ (e p))
  obtain ⟨h, d, v⟩ := exists_value (P := P) (d := #S) (fun τ => by
    simp only [P, map_mul, rename_C, map_sum, map_prod, rename_X]
    exact congrArg _ (Fintype.sum_equiv (.mulLeft τ) _ _ fun _ => rfl))
    (.C_mul (.sum _ _ _ fun σ _ => by simpa using IsHomogeneous.prod S _ _ fun p _ => isHomogeneous_X ℂ (σ (e p))) _)
  refine ⟨h, ⟨d, fun α u => ?_⟩, ?_⟩
  · simp only [v, P, map_mul, eval_C, map_sum, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ ((norm_sum_le ..).trans (by simp [u, Fintype.card_perm])) (norm_nonneg _)
  have : satake = (aeval fun i => single (Pi.single i 1) 1).comp (aeval fun j : Fin n => esymm (Fin n) ℂ (j + 1)) := algHom_ext fun j => by
    simp only [satake, AlgHom.comp_apply, aeval_X, esymm, map_sum, map_prod, prod_single, prod_const_one]
    congr! with S; ext; simp [ind]
  rw [this, AlgHom.comp_apply, MvPolynomial.funext fun α => value_eq_eval.symm.trans (v α)]
  simp only [P, C_mul', map_smul, map_sum, map_prod, aeval_X, prod_single, prod_const_one]

theorem exists_cross (a b : ℕ) : ∃ (h : Finset (Fin a × Fin b) → Hecke a) (h' : Finset (Fin a × Fin b) → Hecke b), (∀ S, Small #Sᶜ (h S) ∧ Small #S (h' S)) ∧
    ∀ t, cross t a b = 1 + ∑ S ∈ {∅}ᶜ, t ^ #S • (late (single (fun _ : Fin a => -(b : ℤ)) (1 : ℂ) * satake (h S)) * early (satake (h' S))) := by
  choose h s e using fun S : Finset (Fin a × Fin b) => exists_mean Sᶜ Prod.fst
  choose h' s' e' using fun S : Finset (Fin a × Fin b) => exists_mean S Prod.snd
  refine ⟨h, h', fun S => ⟨s S, s' S⟩, fun t => eq_add_of_sub_eq' ?_⟩
  have compl (σ : Equiv.Perm (Fin a)) (S : Finset (Fin a × Fin b)) : (fun _ => -b : Fin a → ℤ) + ∑ p ∈ Sᶜ, Pi.single (σ p.1) 1 = -∑ p ∈ S, Pi.single (σ p.1) 1 := by
    rw [eq_neg_iff_add_eq_zero, add_assoc, sum_compl_add_sum, Fintype.sum_prod_type_right]
    ext; simp [Equiv.sum_comp σ fun i => (Pi.single i 1 : Fin a → ℤ)]
  have mean (n : ℕ) (P : Laurent (a + b)) : (n.factorial : ℂ)⁻¹ • ∑ _ : Equiv.Perm (Fin n), P = P := by
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (mod_cast n.factorial_ne_zero)]
  have (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) := (cross_eq (t := t) σ τ).trans (Fintype.sum_eq_add_sum_compl ∅ _)
  simp only [card_empty, pow_zero, one_smul, sum_empty, neg_zero, ← AddMonoidAlgebra.one_def, map_one, mul_one, ← sub_eq_iff_eq_add'] at this
  have := congr((b.factorial : ℂ)⁻¹ • ∑ τ, (a.factorial : ℂ)⁻¹ • ∑ σ, $(this σ τ))
  rw [mean, mean] at this
  simp only [this, e, e', mul_smul_comm, smul_mul_assoc, map_smul, map_sum, mul_sum, sum_mul, smul_sum, single_mul_single, compl, mul_one, smul_comm (t ^ _)]
  exact sum_comm_cycle

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [Finite (ResidueField O)] {ψ : AddChar K ℂ}

theorem Dual.jac_base (d : Dual O ψ) (n) : jac (base O ψ n) = coeffs (roots (-(residues O : ℂ)⁻¹) n) := by
  have small {n} (l : n ≤ 1) : jac (base O ψ n) = coeffs (roots (-(residues O : ℂ)⁻¹) n) := funext fun μ => by
    have (i k : Fin n) : ¬i < k := by omega
    rw [jac_eq {Lat.diag O K μ} (by simp) fun A e _ => ?_]
    · have b := d.base_upper 0 μ
      rw [upper_zero, one_smul] at b
      rw [sum_singleton, b]
      by_cases z : μ = 0 <;> simp [roots, coeffs, half, height, this, z]
    obtain ⟨ν, y, rfl⟩ := exists_iwasawa A
    rw [upper_fix.2 fun p => (this _ _ p.2).elim] at e ⊢
    simp [← e]
  induction n with
  | zero => exact small zero_le_one
  | succ n ih =>
    rw [add_comm]
    ext ξ
    obtain ⟨μ, ν, rfl⟩ : ∃ μ ν, ξ = join μ ν := ⟨_, _, eq_join.2 ⟨fun _ => rfl, fun _ => rfl⟩⟩
    rw [← tame_base.jac_push, d.push_one, roots_add, cross_one]
    simp only [sum_mul, smul_mul_assoc, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, jac₂_tensor (tame_base.jac_scale (small le_rfl) _) (tame_base.jac_act ih _), map_mul]
    exact sum_congr rfl fun j _ => by rw [mul_mul_mul_comm]

theorem Dual.push_base (d : Dual O ψ) {ι : Type} {s : Finset ι} {c : ι → ℂ} {h : ι → Hecke a} {h' : ι → Hecke b} {m}
    (e : cross (-(residues O : ℂ)⁻¹) a b = 1 + ∑ i ∈ s, c i • (late (single (fun _ => m) 1 * satake (h i)) * early (satake (h' i)))) :
    push (base O ψ (a + b)) = tensor (base O ψ a) (base O ψ b) +
      ∑ i ∈ s, c i • tensor (fun A : Lat O K a => act O (h i) (base O ψ a) (A.scale m)) (act O (h' i) (base O ψ b)) := by
  refine sub_eq_zero.1 (eq_zero_of_jac (ψ := ψ) (sub_mem (nice_push d.isWhittakerEquivariant_base tame_base) (add_mem (nice_tensor d.isWhittakerEquivariant_base d.isWhittakerEquivariant_base tame_base tame_base) (sum_mem fun i _ =>
    Submodule.smul_mem _ _ (nice_tensor (fun y A => ?_) (d.isWhittakerEquivariant_base.act _) ((tame_base.act _).scale _) (tame_base.act _))))) fun μ ν => ?_)
  · rw [← smul_scale, d.isWhittakerEquivariant_base.act]
  rw [map_sub, sub_eq_zero, tame_base.jac_push, d.jac_base, roots_add, e]
  simp only [add_mul, one_mul, sum_mul, smul_mul_assoc, map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_mul,
    jac₂_tensor (d.jac_base a) (d.jac_base b), jac₂_tensor ((tame_base.act _).jac_scale (tame_base.jac_act (d.jac_base a) _) _) (tame_base.jac_act (d.jac_base b) _)]
  exact congrArg _ (sum_congr rfl fun j _ => by rw [mul_mul_mul_comm, mul_assoc (late _)])

end RamanujanBound.Change.Whittaker
