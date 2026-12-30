import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.LeadingValuation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Lemma
open NumberField MeasureTheory GaussianFoundations.Ideles Matrix Filter Topology Metric Quadratic RamanujanBound.Lat
attribute [-simp] Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_lt_iff Valued.toNormedField.norm_le_one_iff
variable {n d : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {ψ : AddChar (Loc v) ℂ} {t : Fin n → (Loc v)ˣ} {h : Hecke n}

theorem mean_factor (s : SelfDual ψ) (e : HasDegree d h) (l : d < ∑ i, val (t i)) : (split n v).mean ψ t (h * factor n v) = 0 := by
  rw [Side.mean_eq _ s]
  by_contra ne
  obtain ⟨y, ne⟩ := exists_of_orb ne
  have k := disc_zero.symm.trans (disc_orbit (t := t) y)
  generalize move (upper y).1 (unitDiagonal t) = X at k ne
  lift X to GL (Fin n) (Loc v) using (isUnit_iff_isUnit_det X).2 (k ▸ Units.isUnit _)
  have on (A : LocalLattices₂ n v) : (split n v).IsIntegralOnLattice X.1 A ↔ A ≤ X⁻¹ • base n v := by
    rw [← smul_le_smul (g := X), smul_inv_smul, Side.IsIntegralOnLattice, split_hom, move_onRight, ← Units.val_mul, ← smul_base_le, mul_smul, rep_smul]
  refine ne ((split n v).sum_factor e fun A m => ⟨X⁻¹ • base n v, fun le => ?_, by simp +contextual [on]⟩)
  have a := val_det (g := X⁻¹)
  rw [map_inv, show X.det = _ from Units.ext k, val_inv, val_prod] at a
  have := (level_mono le).trans (mem_above.1 m).2.le
  rw [level_std] at this; omega

theorem factor_dvd (u : Unramified ψ 0) {N : ℕ} (z : ∀ t : Fin n → (Loc v)ˣ, N ≤ ∑ i, val (t i) → (split n v).mean ψ t h = 0) : factor n v ∣ h := by
  let P (h : Hecke n) := ∃ Q, ∀ t, (split n v).mean ψ t (Q * factor n v) = if N ≤ ∑ i, val (t i) then 0 else (split n v).mean ψ t h
  have large {d h} (e : HasDegree d h) (l : N ≤ d) : P h := ⟨0, fun t => by
    have := ((split n v).sharp u e).le_sum (t := t)
    rw [zero_mul, map_zero, Side.mean_eq _ u.1]; grind⟩
  have key (k) : ∀ {d h}, HasDegree d h → N ≤ d + k → P h := by
    induction k with
    | zero => exact large
    | succ k ih =>
      refine fun {d h} e l => (le_or_gt N d).elim (large e) fun lt => ?_
      choose Q a using fun j => ih (e.mul (degree_gen (j := j + 1))) (by omega)
      obtain ⟨x, b⟩ : ∃ x : ℂ, h * factor n v = ∑ j ∈ .range n, x ^ (j + 1) • (h * gen n (j + 1)) + h :=
        ⟨_, by simp only [factor, euler, Finset.sum_range_succ', mul_add, Finset.mul_sum, mul_smul_comm]; exact congrArg _ (by simp [gen])⟩
      refine ⟨h - ∑ j ∈ .range n, x ^ (j + 1) • Q j, fun t => ?_⟩
      simp only [sub_mul, map_sub, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, a]
      split
      · simpa using mean_factor u.1 e (by omega)
      · simp [b]
  obtain ⟨Q, e⟩ : P h := by
    clear z
    induction h using MvPolynomial.induction_on' with
    | monomial m r => exact key N (MvPolynomial.isWeightedHomogeneous_monomial _ m r rfl) (by omega)
    | add _ _ p q => obtain ⟨⟨a, p⟩, b, q⟩ := And.intro p q; exact ⟨a + b, fun t => by simp only [add_mul, map_add, p, q, ite_add_ite, add_zero]⟩
  exact Dvd.intro_left Q (sub_eq_zero.1 (eq_zero_of_mean u.1 fun m _ => by rw [map_sub, e]; grind))

theorem eq_zero_of_roots {B : ℕ → Hecke n} (e : ∀ j, HasDegree (2 * (d + j)) (B j)) (first : B 0 = 0) {x : ℂ} (ne : x ≠ 0)
    (z : ∀ (α : Fin n → ℂ) i, x * α i = 1 → ∑ j ∈ .range (n + 1), (-x ^ 2) ^ j * value α (B j) = 0) (j : Fin n) : B (j + 1) = 0 := by
  refine eq_of_value fun α => value_eq_eval.trans (.trans (congrArg _ ?_) value_eq_eval.symm)
  refine MvPolynomial.funext_set (fun i : Fin n => .range fun k : ℕ => ((i.1.pair k + 1 : ℕ) : ℂ))
    (fun i => Set.infinite_range_of_injective fun _ _ => by simp) fun α m => ?_
  choose k m using Set.mem_univ_pi.1 m
  have p (i) : α i ≠ 0 := m i ▸ Nat.cast_ne_zero.2 (by simp)
  rw [← value_eq_eval, map_zero, map_zero]
  refine congrFun (eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun i => -(α i ^ 2)⁻¹) (v := fun j => value α (B (j + 1))) (fun a b q => ?_) fun i => ?_) j
  · simp only [neg_inj, _root_.inv_inj, ← m] at q
    norm_cast at q; simp at q; omega
  have := z ((x * α i)⁻¹ • α) i (by simp [field, p])
  simp only [Finset.sum_range_succ', first, map_zero, mul_zero, add_zero, value_smul (e _)] at this
  refine eq_zero_of_ne_zero_of_mul_left_eq_zero (x := ((x * α i)⁻¹ ^ 2) ^ d * -(α i ^ 2)⁻¹) (by simp [ne, p]) (.trans ?_ this)
  rw [Finset.sum_range, Finset.mul_sum, show -(α i ^ 2)⁻¹ = -x ^ 2 * (x * α i)⁻¹ ^ 2 by field_simp]
  generalize (x * α i)⁻¹ = y; generalize -x ^ 2 = y'
  exact Finset.sum_congr rfl fun _ _ => by ring

end RamanujanBound.Change.Lemma
