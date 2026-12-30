import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.FontaineOperatorsAbstract

set_option maxHeartbeats 200000

noncomputable section

open Matrix TensorProduct PadicHodge

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p r : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {L L' : LRep p r} {D D' : Γ p → Matrix (Fin r) (Fin r) (Qp p)}
  {N : Matrix (Fin r) (Fin r) (Qp p)}

theorem Move.leibniz (x y : Qp p ⊗[ℤ_[p]] Bst p) :
    BstMonodromy.baseChange (Qp p) (x * y) = x * BstMonodromy.baseChange (Qp p) y + BstMonodromy.baseChange (Qp p) x * y :=
  Operators.leibniz_baseChange (d := BstMonodromy) (fun f g => by
    change -Polynomial.derivative (f * g) = f * -Polynomial.derivative g + -Polynomial.derivative f * g
    rw [Polynomial.derivative_mul]; ring) x y

theorem Move.of_period (τ : GL (Fin r) (Qp p ⊗[ℤ_[p]] Bst p)) (frob : τ.val.map (algClosureTensorMap φS) = τ.val)
    (der : τ.val.map (BstMonodromy.baseChange (Qp p)) = 0) (comm : ∀ g ∈ H, act σS L g τ.val = τ.val * (L' g).val.map (algebraMap _ _))
    (hL : IsRepL H L) (h : IsWeilDeligneRepOf H L' D N) : IsWeilDeligneRepOf H L D N := by
  obtain ⟨-, U, W, hU, le, fix, eN, e⟩ := h
  have mv : ∀ g ∈ H, act σS L g (τ.val * W.val) = τ.val * act σS L' g W.val :=
    fun g hg => Operators.move_act (comm g hg) W.val
  refine ⟨hL, U, τ * W, hU, le, fun g hg => ?_, ?_, fun g hg a b dg => ?_⟩
  · rw [Units.val_mul, mv g (le hg), fix g hg]
  · rw [Units.val_mul, Operators.move_der Move.leibniz der, eN, Matrix.mul_assoc]
  · rw [Units.val_mul, mv g hg, Operators.move_frob frob, Operators.move_frob frob, e g hg a b dg, Matrix.mul_assoc]

theorem Move.conj (X : GL (Fin r) (Qp p)) (e : ∀ g ∈ H, L g = X * L' g * X⁻¹) (ho : IsOpen (H : Set (Γ p))) :
    (DeR H L' → DeR H L) ∧ ∀ D N, IsWeilDeligneRepOf H L' D N → IsWeilDeligneRepOf H L D N := by
  have u : ∀ g : Γ p, 1⁻¹ * g * 1 = g := fun g => by group
  have k := (local_admissibility_laws p).res r H H L' L X 1 ho (fun g hg => by rwa [u]) (fun g hg => by rw [u]; exact e g hg)
  refine ⟨k.2.2.1, fun D N h => ?_⟩
  have k' := k.2.2.2.2 D N h
  simp only [u] at k'
  exact k'

theorem isWeilDeligne_iff_of_period_matrix (τ : GL (Fin r) (Qp p ⊗[ℤ_[p]] Bst p)) (frob : τ.val.map (algClosureTensorMap φS) = τ.val)
    (der : τ.val.map (BstMonodromy.baseChange (Qp p)) = 0) (comm : ∀ g ∈ H, act σS L g τ.val = τ.val * (L' g).val.map (algebraMap _ _))
    (hL : IsRepL H L) (hL' : IsRepL H L') : IsWeilDeligneRepOf H L D N ↔ IsWeilDeligneRepOf H L' D N :=
  ⟨Move.of_period τ⁻¹ (Operators.fix_inv τ frob) (Operators.der_inv Move.leibniz τ der)
    (fun g hg => Operators.comm_inv τ (comm g hg)) hL', Move.of_period τ frob der comm hL⟩

theorem IsPureAtP.of_iff {w : ℕ} (h : IsPureAtP H L' w) (dR : DeR H L) (same : ∀ D N, IsWeilDeligneRepOf H L D N ↔ IsWeilDeligneRepOf H L' D N) : IsPureAtP H L w :=
  ⟨dR, h.2.1.imp fun D => Exists.imp fun N => (same D N).2, fun D N k => h.2.2 D N ((same D N).1 k)⟩

theorem IsPureAtP.conj {w : ℕ} (h : IsPureAtP H L' w) (X : GL (Fin r) (Qp p)) (e : ∀ g ∈ H, L g = X * L' g * X⁻¹) : IsPureAtP H L w := by
  have ho := h.1.1.1
  have e' : ∀ g ∈ H, L' g = X⁻¹ * L g * X⁻¹⁻¹ := fun g hg => by rw [e g hg]; group
  exact h.of_iff ((Move.conj X e ho).1 h.1) fun D N => ⟨(Move.conj X⁻¹ e' ho).2 D N, (Move.conj X e ho).2 D N⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
