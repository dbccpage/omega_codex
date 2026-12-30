import Gln.Reciprocity.LocalLanglands.GodementJacquet.Propositions
import Gln.Reciprocity.LocalLanglands.GodementJacquet.InvolutionsFubini
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

namespace IntegralComparison

section
variable {F : Type} [NormedField F] {n j : ℕ}

theorem toGL_eq {M : Matrix (Fin n) (Fin n) F} {g : GL (Fin n) F} (h : g.val = M) : toGL M = g :=
  Units.ext ((Classical.epsilon_spec (p := fun x : GL (Fin n) F => x.val = M) ⟨g, h⟩).trans h.symm)

theorem extend_eq (c : GL (Fin n) F → ℂ) {y : WeightedShifting.Mx n F} {g : GL (Fin n) F} (h : g.val = of y) : WeightedShifting.extend c y = c g := by
  rw [WeightedShifting.extend, dif_pos ⟨g, h⟩]
  exact congrArg c (Units.ext h.symm)

theorem det_firstCol (c : Fin (j + 1) → F) : (of (WeightedShifting.firstCol (n + 1) c)).det = c 0 :=
  (det_col _ fun i k h => if_neg fun e => h (Fin.ext e)).trans (by simp [WeightedShifting.firstCol])

theorem entry_ne (h : GL (Fin 1) F) : h.val 0 0 ≠ 0 := det_fin_one h.val ▸ h.det_ne_zero

theorem dualWhittaker_eq {J w : GL (Fin (n + 1)) F} (hJ : J.val = perm Fin.rev) (hw : w.val = perm fun a => -a) (W : GL (Fin (n + 1)) F → ℂ) (g) :
    WeightedShifting.dualWhittaker W g = W (J * tr (g * w)⁻¹) := by
  rw [WeightedShifting.dualWhittaker, extend_eq (g := tr (J * (g * w))), WeightedShifting.inverted, tr_inv, _root_.mul_inv_rev J, tr_mul, inv_val Fin.rev_involutive hJ,
    tr_perm Fin.rev_involutive hJ]
  ext k i
  show (J.val * (g.val * w.val)) i k = _
  rw [hJ, hw, perm_mul, mul_perm neg_involutive]
  rfl
end

variable {x : Pt} {n j : ℕ}

theorem blk_eq (W : GLv (Fin (n + 1)) x.v → ℂ) (h : GLv (Fin 1) x.v) (y : Fin j → Fin 1 → x.K) :
    W (blk (n + 1) h y) = WeightedShifting.extend W (WeightedShifting.firstCol (n + 1) (Fin.cons (h.val 0 0) fun a => y a 0 : Fin (j + 1) → x.K)) := by
  obtain ⟨g, e⟩ : IsUnit (of (WeightedShifting.firstCol (n + 1) (Fin.cons (h.val 0 0) fun a => y a 0 : Fin (j + 1) → x.K))) := by
    rw [isUnit_iff_isUnit_det, det_firstCol]
    exact (entry_ne h).isUnit
  rw [extend_eq W e]
  refine congrArg W (toGL_eq (e.trans ?_))
  refine Matrix.ext fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_
  rcases b with _ | b
  · rcases a with _ | a
    · rfl
    · show (if k : a + 1 < j + 1 then _ else 0) = if k : a < j then y ⟨a, k⟩ 0 else 0
      by_cases k : a < j
      · rw [dif_pos k, dif_pos (Nat.succ_lt_succ k)]
        rfl
      · rw [dif_neg k, dif_neg fun l => k (Nat.lt_of_succ_lt_succ l)]
  · simp [WeightedShifting.firstCol]

theorem wnm_val_eq_perm_neg : (partialLongWeylElement₂ (n + 1) 1 x.v).val = perm fun a => -a := by
  rw [partialLongWeylElement₂, perm_neg, toGL_eq (g := ⟨_, _, perm_sq neg_involutive, perm_sq neg_involutive⟩) rfl]

theorem tilde_eq (W : GLv (Fin n) x.v → ℂ) (g) : tilde W g = W (SymplecticTransfer.Jn n _ * tr g⁻¹) := by rw [tilde, toGL_eq (M := g⁻¹.valᵀ) (g := tr g⁻¹) rfl]

end IntegralComparison

open IntegralComparison in
theorem godementJacquetIntegrals_of (measure : J_measure) (torus : J_torus) : GodementJacquetIntegrals := fun x ψ psi => by
  obtain ⟨⟨δ, sd⟩, prod, -⟩ := measure x ψ psi
  have haar : (selfDual x ψ).IsAddHaarMeasure := sd.haar
  obtain ⟨κ, κ0, hκ⟩ := torus x _ haar
  refine ⟨⟨δ, sd⟩, κ, κ0, fun n j W b s le int => ?_, fun W Φ b s int => ?_, fun n W pos => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨i, e⟩ := fubini (selfDual x ψ) int
    refine (hκ _ _ (i.const_mul b) fun h => ?_).trans (by rw [integral_const_mul, e, mul_assoc]; rfl)
    have p := prod j fun c => WeightedShifting.extend W (WeightedShifting.firstCol (n + 1) (Fin.cons (h.val 0 0) c : Fin (j + 1) → x.K))
    have z : s - (((n + 1 : ℕ) : ℂ) - (1 : ℕ)) / 2 = s - ((n + 1 : ℕ) + 1) / 2 + 1 := by push_cast; ring
    simp only [blk_eq, Function.comp_apply, WeightedShifting.weighted, det_firstCol, Fin.cons_zero, integral_mul_const]
    rw [p, det_fin_one, z, cpow_eq (norm_pos_iff.2 (entry_ne h)), WeightedShifting.vec]
    ring
  · obtain ⟨i, e⟩ := single (selfDual x ψ) int
    refine (hκ _ _ (i.const_mul b) fun h => ?_).trans (by rw [integral_const_mul, e, mul_assoc]; rfl)
    have m : h.val = of fun _ _ => h.val 0 0 := Matrix.ext fun a b => by rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; rfl
    have r : ![SymplecticTransfer.eA 1 x.K ᵥ* h.val] = fun _ _ => h.val 0 0 := by
      funext a c
      rw [Subsingleton.elim a 0, Subsingleton.elim c 0]
      simp [vecMul, dotProduct, SymplecticTransfer.eA]
    have z : s = s - ((1 : ℕ) + 1) / 2 + 1 := by push_cast; ring
    show W h * b * Φ ![SymplecticTransfer.eA 1 x.K ᵥ* h.val] * (‖h.val.det‖ : ℂ) ^ s = _
    rw [Pi.mul_apply, WeightedShifting.weighted, extend_eq W m, ← m, r, det_fin_one]
    conv_lhs => rw [z, cpow_eq (norm_pos_iff.2 (entry_ne h))]
    ring
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hJ : (SymplecticTransfer.Jn (n + 1) x.K).val = perm Fin.rev := Matrix.ext SymplecticTransfer.Jn_val
    refine ⟨funext fun g => (tilde_eq W _).trans (dualWhittaker_eq hJ wnm_val_eq_perm_neg W g).symm, funext fun g => ?_⟩
    rw [dualWhittaker_eq hJ wnm_val_eq_perm_neg, tilde_eq, SymplecticTransfer.rt, _root_.mul_inv_rev, tr_mul, ← tr_inv (partialLongWeylElement₂ _ _ _), tr_perm neg_involutive wnm_val_eq_perm_neg, mul_assoc,
      inv_mul_cancel_right]

end LocalLanglandsTheory
