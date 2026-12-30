import Gln.Reciprocity.LocalLanglands.Conjugates.ChosenObjects
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FormParameters
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField

namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open AutomorphicRepresentationsGL (Cusp restrictRealParameterToComplex)
open ReciprocityAllWeights.GaloisAwayFromEll ReciprocityAllWeights.GaloisConjugates ReciprocityAllWeights.LocalGlobalCompatibility FontaineMazurTheory.Automorphy.CMFields

theorem sum_eq (u : ℂ) (f : SymmetricPowerDeduction.RI × ℝ → ℂ) : ∃ (g : ℤ × ℂ → ℂ) (c : ℂ), ∀ φ : Multiset (SymmetricPowerDeduction.RI × ℝ), (∀ a ∈ restrictRealParameterToComplex φ, a.2 = u) →
    (φ.map f).sum = ((restrictRealParameterToComplex φ).map g).sum + c * (φ.map traceOfJ).sum := by
  refine ⟨fun a => if 0 < a.1 then f (.inr (a.1.toNat.toPNat', u.im), u.re) else
      if a.1 = 0 then (f (.inl (false, u.im), u.re) + f (.inl (true, u.im), u.re)) / 2 else 0,
    (f (.inl (false, u.im), u.re) - f (.inl (true, u.im), u.re)) / 2, fun φ h => ?_⟩
  rw [restrictRealParameterToComplex, Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  rintro ⟨⟨b, t⟩ | ⟨k, t⟩, x⟩ mem
  · obtain rfl : (x : ℂ) + t * Complex.I = u := h (0, _) (Multiset.mem_bind.2 ⟨_, mem, Multiset.mem_singleton_self _⟩)
    cases b <;> simp [traceOfJ] <;> ring
  · obtain rfl : (x : ℂ) + t * Complex.I = u := h (((k : ℕ) : ℤ), _) (Multiset.mem_bind.2 ⟨_, mem, Multiset.mem_cons_self ..⟩)
    simp [traceOfJ]

theorem eq_of_restriction_eq_of_traceOfJ_eq {φ ψ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {u : ℂ} (one : ∀ a ∈ restrictRealParameterToComplex ψ, a.2 = u) (res : restrictRealParameterToComplex φ = restrictRealParameterToComplex ψ)
    (sign : (φ.map traceOfJ).sum = (ψ.map traceOfJ).sum) : φ = ψ := by
  classical
  refine Multiset.ext.2 fun a => Nat.cast_injective (R := ℂ) ?_
  have count (s : Multiset (SymmetricPowerDeduction.RI × ℝ)) : (s.count a : ℂ) = (s.map fun b => if a = b then (1 : ℂ) else 0).sum := by
    induction s using Multiset.induction with
    | empty => simp
    | cons b s ih => rw [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ← ih, add_comm]; simp
  obtain ⟨g, c, h⟩ := sum_eq u fun b => if a = b then (1 : ℂ) else 0
  rw [count, count, h φ (res ▸ one), h ψ one, res, sign]

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {r : ℕ} {P : Cusp F (Fin r)}

theorem parE_embedding_eq_resRC_parR (P : Cusp F (Fin r)) (v : AutomorphicRepresentationsGL.RP F) : P.parameterAtEmbedding v.1.embedding = restrictRealParameterToComplex (P.parR v) :=
  (AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_real P (v.1.mk_embedding.symm ▸ v.2)).trans (congrArg (fun v => restrictRealParameterToComplex (P.parR v)) (Subtype.ext v.1.mk_embedding))

omit [NumberField F] in
theorem exists_conjugation (v : InfinitePlace F) (real : v.IsReal) : ∃ (e : CharactersWithLocalConditions.Qb →+* ℂ) (c : Gal(CharactersWithLocalConditions.Qb/F)),
    InfinitePlace.mk (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) = v ∧ ComplexEmbedding.IsConj e c := by
  have : Algebra.IsAlgebraic F CharactersWithLocalConditions.Qb := .tower_top (K := ℚ) F
  have above := ComplexEmbedding.lift_comp_algebraMap CharactersWithLocalConditions.Qb v.embedding
  obtain ⟨c, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := F) _ (ComplexEmbedding.conjugate (ComplexEmbedding.lift CharactersWithLocalConditions.Qb v.embedding))
    (above.trans ((InfinitePlace.isReal_iff.1 real).symm.trans (congrArg ComplexEmbedding.conjugate above.symm)))
  exact ⟨_, c.symm, above.symm ▸ v.mk_embedding, h.symm⟩

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {w : ℤ} (h : IsExact σ R P w)
include h

theorem exponents (e : F →+* ℂ) : ∀ x ∈ P.parameterAtEmbedding e, ∃ a : ℤ, x = (w - 2 * a, -(w : ℂ) / 2) := fun x mem => by
  obtain ⟨e', above⟩ := exists_lift (σ.symm.toRingHom.comp e)
  obtain ⟨⟨H, weights, -⟩, eq⟩ := h.weights e'
  have back : e = σ.toRingHom.comp (e'.comp (algebraMap F CharactersWithLocalConditions.Qb)) := above ▸ RingHom.ext fun x => (σ.apply_symm_apply _).symm
  rw [back, eq H weights] at mem
  exact (Multiset.mem_map.1 mem).imp fun a k => k.2.symm

theorem fixed (γ : ℂ ≃+* ℂ) (v : AutomorphicRepresentationsGL.RP F) : γ (Complex.I ^ w * signature P v) = Complex.I ^ w * signature P v := by
  rw [signature, ← Multiset.sum_map_mul_left, map_multiset_sum, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  rintro ⟨⟨b, t⟩ | k, x⟩ mem
  · obtain ⟨a, eq⟩ := exponents h v.1.embedding (0, x + t * Complex.I)
      (Multiset.mem_of_le (parE_embedding_eq_resRC_parR P v).ge (Multiset.mem_bind.2 ⟨_, mem, Multiset.mem_singleton_self _⟩))
    obtain rfl : w = (2 : ℕ) * a := sub_eq_zero.1 (congrArg Prod.fst eq).symm
    rw [zpow_mul, zpow_natCast, Complex.I_sq]
    cases b <;> simp [traceOfJ]
  · simp [traceOfJ]
end

theorem infinity : St_infinity := fun F _ r γ Q Q' pos algebraic conjugate => by
  obtain ⟨reciprocity, -, -, arithmetic, untwisted, -⟩ := Collection.Top.reciprocity
  replace algebraic := (choices F r Q pos).algebraic.1 algebraic
  have : IsAlgClosure F CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) F⟩
  have i := IsAlgClosure.equiv F CharactersWithLocalConditions.Qb (AlgebraicClosure F)
  obtain ⟨σ, -⟩ := FontaineMazurTheory.Automorphy.Completion.exists_equiv_comp (ℓ := 2) (algebraMap ℚ _) (algebraMap ℚ ℂ)
  obtain ⟨ρ, geometric, matching⟩ := (reciprocity.2 F i 2 σ r pos).galois _ algebraic
  obtain ⟨w, h⟩ := untwisted reciprocity F i 2 σ r ρ _ pos geometric matching
  obtain ⟨w', h'⟩ := untwisted reciprocity F i 2 (σ.trans γ) r ρ _ pos geometric ((isConjugate_iff matching).1 conjugate)
  obtain ⟨P', -, everywhere, unique⟩ := (arithmetic F r _ pos algebraic).conjugate γ
  obtain rfl := unique _ conjugate
  have par (e : F →+* ℂ) : Q'.parameterAtEmbedding (γ.toRingHom.comp e) = Q.parameterAtEmbedding e :=
    Multiset.map_injective (fun a b k => Prod.ext (Prod.mk.inj k).1 (add_right_cancel (Prod.mk.inj k).2))
      ((archimedeanParameter_twist_abs Q' _ _).symm.trans ((everywhere.infinite e).trans (archimedeanParameter_twist_abs Q _ e)))
  have sign (v) : signature Q' v = signature Q v := by
    have twist (Q : Cusp F (Fin r)) : signature (lTwist Q) v = signature Q v := lTwist_real Q ▸ traceOfJ_twAbs pos _ v
    obtain ⟨x, mem⟩ := Multiset.card_pos_iff_exists_mem.1 (pos.trans_eq (card_archimedeanParameter (lTwist Q) v.1.embedding).symm)
    obtain ⟨a, rfl⟩ := exponents h _ x mem
    obtain ⟨a', eq⟩ := exponents h' _ _ (Multiset.mem_of_le (everywhere.infinite _).ge mem)
    obtain rfl : w = w' := Int.cast_injective (α := ℂ) (by linear_combination -2 * (Prod.mk.inj eq).2)
    obtain ⟨e, c, place, conj⟩ := exists_conjugation v.1 v.2
    rw [← twist, ← twist Q]
    exact mul_left_cancel₀ (zpow_ne_zero w Complex.I_ne_zero)
      ((h'.sign v e c place conj).symm.trans ((congrArg γ (h.sign v e c place conj)).trans (fixed h γ v)))
  refine ⟨fun e => ⟨par e, by rw [infinitesimalCharacter_eq_of_archimedeanParameter, infinitesimalCharacter_eq_of_archimedeanParameter, par]⟩, sign, fun v φ res k => ?_⟩
  refine eq_of_restriction_eq_of_traceOfJ_eq (u := -(w' : ℂ) / 2 - (1 - (r : ℂ)) / 2) (fun a mem => ?_) (res.trans ((par _).symm.trans (.trans (congrArg Q'.parameterAtEmbedding
    (RingHom.ext fun x => γ.apply_symm_apply _)) (parE_embedding_eq_resRC_parR Q' v)))) (k.trans (sign v).symm)
  obtain ⟨b, eq⟩ := exponents h' v.1.embedding _ (Multiset.mem_of_le (archimedeanParameter_twist_abs Q' _ _).ge (Multiset.mem_map_of_mem _ (parE_embedding_eq_resRC_parR Q' v ▸ mem)))
  exact eq_sub_of_add_eq (Prod.mk.inj eq).2

end LocalLanglandsTheory.ConjugatesUnderAutComplex
