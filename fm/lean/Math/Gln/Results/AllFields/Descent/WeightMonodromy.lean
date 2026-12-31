import Gln.Results.AllFields.Descent.ArithmeticRepresentations
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Assembly
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Main
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionMain

set_option autoImplicit false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open Model (Geometric semisimple_iff)

section
variable {E : Type} [Field E] {n q : ℕ} (T : GL (Fin n) E) {Φ N : Matrix (Fin n) (Fin n) E}

theorem charpoly_conj : (T.val * Φ * T⁻¹.val).charpoly = Φ.charpoly := by rw [charpoly_mul_comm, T.inv_mul_cancel_left]

theorem isPure_conj {w : ℤ} (h : ReciprocityAllWeights.WeightMonodromy₂.IsPure Φ N q w) : ReciprocityAllWeights.WeightMonodromy₂.IsPure (T.val * Φ * T⁻¹.val) (T.val * N * T⁻¹.val) q w :=
  have a (X : Matrix (Fin n) (Fin n) E) : X * T⁻¹.val = T⁻¹.val * (T.val * X * T⁻¹.val) := by rw [mul_assoc, T.inv_mul_cancel_left]
  h.of_retract T.mul_inv (a Φ) (T.inv_mul_cancel_right _) (a N) (T.inv_mul_cancel_right _)

theorem isSemisimple_conj : Module.End.IsSemisimple Φ.mulVecLin → Module.End.IsSemisimple (T.val * Φ * T⁻¹.val).mulVecLin :=
  (LinearEquiv.isSemisimple_iff _ _ (GeneralLinearGroup.toLin T).toLinearEquiv (LinearMap.ext fun y =>
    show T.val *ᵥ (Φ *ᵥ y) = (T.val * Φ * T⁻¹.val) *ᵥ (T.val *ᵥ y) by rw [mulVec_mulVec, mulVec_mulVec, T.inv_mul_cancel_right])).1
end

theorem st_weight : St_weight := fun F _ _ At model => by
  obtain ⟨-, adic, -, -, -, proper⟩ := Proper.lFunctions.1
  obtain ⟨a, ε, rec, L⟩ := adic.1.2.1.2.2.1
  obtain ⟨⟨⟨k, _, ⟨σ⟩⟩, chart, iso⟩, hw⟩ := proper a ε rec L F
  obtain ⟨θ, x⟩ := chart k σ
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨t, -, W⟩ := (Field.st_galois F k σ).2.2.2.2 θ x
  have t := t c
  have geo {ℓ r} [Fact ℓ.Prime] {ρ : Galois F (PadicAlgCl ℓ) r} (g : Geometric ρ) := (Field.geometric_iff Field.st_galois x c).1 g
  have pure {ℓ r} [Fact ℓ.Prime] {ρ : Galois F (PadicAlgCl ℓ) r} (g : Geometric ρ) (ι w) (p : Field.IsPure ι ρ w) : At ρ (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · w) :=
    model k σ θ x ℓ r ρ _ g.1 (fun T _ _ _ => isPure_conj T)
      (WeightMonodromyEveryPrime.st_move k ℓ r _ _ (fun T _ _ _ => isPure_conj T) (pureWeilDeligne k c ℓ ι r _ w (geo g) (((W ℓ r ρ).2.1 ι w).1 p)))
  refine ⟨fun ℓ r _ ρ pos g h => ?_, fun ℓ r _ ρ g => ⟨pure g, fun ss => model k σ θ x ℓ r ρ _ g.1 (fun T _ _ _ => isSemisimple_conj T)
    (WeightMonodromyEveryPrime.st_move k ℓ r _ _ (fun T _ _ _ => isSemisimple_conj T) fun v => ?_)⟩, fun ℓ r w _ ρ u ar h => model k σ θ x ℓ r ρ _ u (fun T Φ N q p => ?_) ?_,
    fun X f d ℓ i _ s => ?_⟩
  · obtain ⟨w, m, -, p, int, tw, -⟩ := WeightMonodromyEveryPrime.result.2.2.2.2.1 k c ℓ r _ pos (geo g) (h.imp (semisimple_iff θ ρ).2.2 (.imp fun e =>
      (Field.Galois.frequently_equiv _ (forall_frobenius x fun g => ∀ α β, (ρ g).val.charpoly.IsRoot α → (ρ g).val.charpoly.IsRoot β → ‖e α‖ = ‖e β‖)).1))
    rw [← Field.comp_eq] at tw
    exact ⟨w, m, fun ι w' => ((W ℓ r ρ).2.1 ι w').trans (p ι w'), (hasArithmeticTwist_iff t).2 tw,
      model k σ θ x ℓ r ρ _ g.1 (fun T _ _ _ h => by rwa [charpoly_conj]) int⟩
  · obtain ⟨ι⟩ := iso ℓ
    have R := isobaricReciprocity.2 k c ℓ ι
    have ss := (semisimple_iff c.autCongr.symm _).1.2 ((semisimple_iff θ ρ).1.2 ss)
    obtain ⟨A, -, m⟩ := R.automorphic r _ (geo g) ss
    obtain ⟨wt, ex⟩ := (R.compatible r _ A (geo g) ss m).2.2
    rw [← PureGeometricRepresentations.comp_comp c (ρ.comp _)]
    exact ⟨(ex.finite v).1, fun V hV Φ deg => R.frobenius r _ (geo g) ss v V hV Φ fun mem =>
      absurd (deg.symm.trans ((WeilDeligneTheory.weil.ker (WeilDeligneTheory.ptV k v) _ Φ.2).1.2 mem)) (by decide)⟩
  · obtain ⟨ι⟩ := iso ℓ
    have int (α) : Φ.charpoly.IsRoot α → IsIntegral ℤ α := WeightMonodromyEveryPrime.Arith.isIntegral_of_span p.1
    simp only [WeightMonodromyEveryPrime.Arith.weightSpace_eq ι.toRingHom int, WeightMonodromyEveryPrime.Arith.weightSpace_eq ι.toRingHom ((charpoly_conj T).symm ▸ int), ← sub_eq_add_neg] at p ⊢
    exact isPure_conj T p
  · rw [← PureGeometricRepresentations.comp_comp c (ρ.comp _), ← Field.comp_eq]
    exact WeightMonodromyEveryPrime.arithmetic k c ℓ r w _ (u.comp t.continuous) (ar.comp t) (h.imp (isDeRham_comp t) (semisimple_iff _ ρ).1.2)
  · obtain ⟨b, B, -, ψ, D, m, S, P, H⟩ := hw X f d s i
    obtain ⟨ι⟩ := iso ℓ
    refine ⟨⟨b, (B ℓ).1⟩, fun r ρ h => ?_⟩
    obtain rfl := (B ℓ).2 r ρ h
    obtain ⟨g, p⟩ := (H.galois ℓ ι ρ h).1.geometric
    exact ⟨g, pure g ι i p⟩

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
