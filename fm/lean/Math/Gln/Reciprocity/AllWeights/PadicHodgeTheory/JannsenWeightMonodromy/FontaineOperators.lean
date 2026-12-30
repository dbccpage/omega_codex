import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.WeilGroupDegree
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.FontaineOperatorsAbstract

set_option maxHeartbeats 200000

noncomputable section

open Matrix TensorProduct PadicHodge

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p r : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {L L' : LRep p r} {D D' : Γ p → Matrix (Fin r) (Fin r) (Qp p)}
  {N : Matrix (Fin r) (Fin r) (Qp p)}

theorem Operators.der_frob (x : Qp p ⊗[ℤ_[p]] Bst p) :
    BstMonodromy.baseChange (Qp p) (algClosureTensorMap φS x) = (p : Qp p) • algClosureTensorMap φS (BstMonodromy.baseChange (Qp p) x) :=
  Operators.frob_baseChange (d := BstMonodromy) (φ := φS) (q := p) (fun f => by
    change -Polynomial.derivative (φS f) = p • φS (-Polynomial.derivative f)
    rw [Operators.derivative_frob (ψ := φB) PadicHodge.W.φS_C PadicHodge.W.φS_X, _root_.map_neg, _root_.smul_neg]) x

theorem wd_mul (h : IsWeilDeligneRepOf H L D N) {g k : Γ p} (hg : g ∈ H) (hk : k ∈ H) {a b c d : ℕ} (dg : Deg g a b) (dk : Deg k c d) :
    D (g * k) = D g * D k := by
  obtain ⟨hL, U, W, -, -, -, -, e⟩ := h
  haveI := (PadicHodge.V.nontrivial_tens (p := p)).2.1
  have e3 := e (g * k) (H.mul_mem hg hk) _ _ (deg_mul dg dk)
  rw [act, hL.2.1 g hg k hk, Units.val_mul] at e3
  exact Operators.mul_abs (PadicHodge.W.algClosureTensorMap_mul PadicHodge.W.galois_bst_mul g k) (PadicHodge.W.tmap_tmap_eq_of_comm_sq (PadicHodge.W.galois_frobenius_comm_bst g)) W (e g hg a b dg) (e k hk c d dk) e3

theorem wd_smooth (h : IsWeilDeligneRepOf H L D N) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, Deg g 0 0 → D g = 1 := by
  obtain ⟨-, U, W, hU, le, fix, -, e⟩ := h
  haveI := (PadicHodge.V.nontrivial_tens (p := p)).2.1
  refine ⟨U, hU, fun g hg dg => Operators.one_abs W ?_⟩
  have e1 := e g (le hg) 0 0 dg
  rwa [fix g hg, Function.iterate_zero, Matrix.map_id] at e1

theorem wd_rel (h : IsWeilDeligneRepOf H L D N) {g : Γ p} (hg : g ∈ H) {a b : ℕ} (dg : Deg g a b) :
    (p : Qp p) ^ b • (D g * N) = (p : Qp p) ^ a • (N * D g) := by
  obtain ⟨-, U, W, -, -, -, eN, e⟩ := h
  haveI := (PadicHodge.V.nontrivial_tens (p := p)).2.1
  exact Operators.rel_abs Operators.der_frob (PadicHodge.W.baseChange_NS_tmap_comm g) W eN (e g hg a b dg)

theorem wd_congr (h : IsWeilDeligneRepOf H L D N) (e : ∀ g ∈ H, ∀ a b, Deg g a b → D g = D' g) : IsWeilDeligneRepOf H L D' N := by
  obtain ⟨hL, U, W, hU, le, fix, eN, e'⟩ := h
  refine ⟨hL, U, W, hU, le, fix, eN, fun g hg a b dg => ?_⟩
  rw [← e g hg a b dg]
  exact e' g hg a b dg

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
