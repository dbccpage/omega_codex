import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.Artin.RootsOfUnity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Matrix
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Cpt tr IrrOn isCh_tr_rep val_pow)
open GeneralLinearForms.Unique.CharP (orthonormal sum_irr irr_of_tr)
open scoped ComplexConjugate Classical

namespace MainClauses.ArithmeticGeometry.Name
open Lift (U)

namespace Norm

theorem tr_pow {G : Cpt} {d : ℕ} (t : G →ₜ* U d) {g u : G} (c : IsConj g u) (k : ℕ) : tr t (u ^ k) = ((unitaryMatrixEigenvalues (t g)).map (· ^ k)).sum := by
  have := Artin.trace_pow_eq (Matrix.toLin' (t g).val) k
  rw [← toLin'_pow, trace_toLin'_eq, charpoly_toLin'] at this
  rw [← (isCh_tr_rep t).isConj (c.pow k), tr, val_pow]
  exact this

theorem card_one {κ α : Type} [Fintype κ] (f : κ → α) (h : ∑ k, ∑ l, (if f k = f l then 1 else 0 : ℂ) = 1) : Fintype.card κ = 1 := by
  have e : ∑ k, ∑ l, (if f k = f l then 1 else 0 : ℕ) = 1 := by exact_mod_cast h
  have l : Fintype.card κ ≤ 1 := by
    refine le_of_le_of_eq ?_ e
    rw [Fintype.card, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa using Finset.single_le_sum (f := fun l => if f k = f l then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  refine le_antisymm l (Nat.pos_of_ne_zero fun z => ?_)
  have := Fintype.card_eq_zero_iff.1 z
  simp at e

end Norm

theorem s_tw : St_tw := fun _ _ _ _ t t' x x' h => h.mono fun v e u u' c c' k => by
  rw [Norm.tr_pow t c, Norm.tr_pow t' c']
  exact congrArg (fun m : Multiset ℂ => (m.map (· ^ k)).sum) e

theorem s_norm : St_norm := fun G d r _ _ μ _ _ => by
  refine ⟨fun h => (orthonormal μ h h).trans (ite_eq_left rfl), fun h => ?_⟩
  obtain ⟨κ, _, n, σ, i, e⟩ := sum_irr (isCh_tr_rep r)
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul
  have : ContinuousAdd ℂ := SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd
  have int (k l : κ) : Integrable (fun g => tr (σ k) g * conj (tr (σ l) g)) μ :=
    ((isCh_tr_rep (σ k)).continuous.mul (Complex.continuous_conj.comp (isCh_tr_rep (σ l)).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have s : ∑ k, ∑ l, (if tr (σ k) = tr (σ l) then 1 else 0 : ℂ) = 1 := by
    refine Eq.trans ?_ h
    rw [e]
    simp only [Finset.sum_apply, map_sum, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => int k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => int k l]
    exact Finset.sum_congr rfl fun l _ => (orthonormal μ (i k) (i l)).symm
  obtain ⟨k, u⟩ := Fintype.card_eq_one_iff.1 (Norm.card_one (fun k => tr (σ k)) s)
  exact irr_of_tr (i k) (e.trans (Finset.sum_eq_single k (fun l _ ne => (ne (u l)).elim) fun m => (m (Finset.mem_univ k)).elim))

end MainClauses.ArithmeticGeometry.Name
