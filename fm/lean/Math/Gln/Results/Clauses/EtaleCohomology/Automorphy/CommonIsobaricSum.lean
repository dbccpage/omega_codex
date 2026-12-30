import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilDeligneIndependenceStatement
import Gln.Results.Clauses.LFunctions.SerreFactors.UnitaryTwist
import Gln.Results.Clauses.LFunctions.SerreFactors.InvolutionsAndEmbeddings
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.AlmostEverywhereMatching
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.StrongCompatibility
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.IntegerCoefficients

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Polynomial Matrix Filter Cardinal

namespace MainClauses.ArithmeticGeometry.Etale

theorem nonempty_ringEquiv (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (PadicAlgCl ℓ ≃+* ℂ) := by
  have lo : 𝔠 ≤ #(PadicAlgCl ℓ) := continuum_le_cardinal_of_module ℚ_[ℓ] _
  have hi : #(PadicAlgCl ℓ) ≤ #ℂ := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] _).trans
    (max_le (ReciprocityAllWeights.EtaleCohomologyOfVarieties.IntegerCoefficientPolynomial.mk_padic_le ℓ) ReciprocityAllWeights.EtaleCohomologyOfVarieties.IntegerCoefficientPolynomial.aleph0_lt_complex.le)
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le lo) (Cardinal.eq.1 (hi.antisymm (mk_complex.trans_le lo)))

theorem rational_of_fixed {z : ℂ} (h : ∀ γ : ℂ ≃+* ℂ, γ z = z) : ∃ a : ℚ, z = a := by
  obtain ⟨a, e⟩ := IntermediateField.mem_bot.1 (ReciprocityAllWeights.GaloisConjugates.mem_of_fixed ReciprocityAllWeights.GaloisConjugates.extension ⊥ fun γ _ => h γ)
  exact ⟨a, e.symm⟩

section

variable {x : WeilDeligneTheory.Pt} {E : Type} [Field E] {n : ℕ}

theorem map_map (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E n) (σ : E ≃+* ℂ) (γ : ℂ ≃+* ℂ) : (V.map σ.toRingHom).map γ.toRingHom = V.map (σ.trans γ).toRingHom := rfl

theorem isFrobeniusSemisimplification_map {V V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n} (h : V.IsFrobeniusSemisimplification V') (γ : ℂ →+* ℂ) : (V.map γ).IsFrobeniusSemisimplification (V'.map γ) := by
  obtain ⟨N, Φ, u, frob, nil, comm, ss, eq⟩ := h
  have comm' : Commute (Matrix.GeneralLinearGroup.map γ u).val ((V.map γ).ρ Φ) := by
    have := comm.map γ.mapMatrix
    exact this
  refine ⟨congrArg (·.map γ) N, Φ, Matrix.GeneralLinearGroup.map γ u, frob, ?_, comm', ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple.map ss γ, fun g => ?_⟩
  · have := nil.map γ.mapMatrix
    rw [map_sub, map_one] at this
    exact this
  · have := congrArg γ.mapMatrix (eq g)
    rw [map_mul] at this
    rw [← map_zpow]
    exact this

theorem trace_eq_of_iso {V V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E n} (h : V.Iso V') (g) : (V.ρ g).trace = (V'.ρ g).trace := by
  obtain ⟨T, -, eq⟩ := h
  rw [← Matrix.trace_units_conj T (V.ρ g), eq, Units.mul_inv_cancel_right]

end

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ ℓ' r r' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {σ' : PadicAlgCl ℓ' ≃+* ℂ}
  {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r') (PadicAlgCl ℓ')} {A : AutomorphicTensorProduct.Isob F} {w : ℤ}
  {D D' : LocalFactors F}

theorem finite_eq (h : IsExact σ R A fun _ => w) (k : IsSerreFactors σ R D w) : D.linv = LocalLanglandsTheory.localLFactorInv A ∧ D.eps = LocalLanglandsTheory.localEpsilonFactor A := by
  have key (v) : D.linv v = LocalLanglandsTheory.localLFactorInv A v ∧ D.eps v = LocalLanglandsTheory.localEpsilonFactor A v := by
    obtain ⟨V, hV⟩ := (h.finite v).1
    unfold LocalLanglandsTheory.localLFactorInv LocalLanglandsTheory.localEpsilonFactor
    rw [← (h.finite v).2 V hV, ((k.finite v).2 V hV).1, ((k.finite v).2 V hV).2]
    exact ⟨funext fun s => (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.L (WeilDeligneTheory.ptV F v) r _ s).symm, funext fun s =>
      ((WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 (WeilDeligneTheory.ptV F v) r _ _ s (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1.std _).2).symm⟩
  exact ⟨funext fun v => (key v).1, funext fun v => (key v).2⟩

theorem hodge_eq (h : IsExact σ R A fun _ => w) (k : IsSerreFactors σ R D w) : D.hodge = Factor.hodge A w := funext fun τ => by
  obtain ⟨e, rfl⟩ := (Factor.embeddings F).1 ℓ σ τ
  exact (k.weights e).unique (Factor.hasWeights h e)

theorem plus_eq (h : IsExact σ R A fun _ => w) (k : IsSerreFactors σ R D w) (v : AutomorphicRepresentationsGL.RP F) : ((D.plus v + (D.lower w v).card : ℕ) : ℂ) =
    2⁻¹ * (AutomorphicTensorProduct.rank A + (-1) ^ (w / 2) * (A.map fun π => Complex.I ^ w * ((π.f.parR v).map FontaineMazurTheory.Automorphy.CMFields.traceOfJ).sum).sum) := by
  obtain ⟨e, c, place, conj⟩ := (Factor.embeddings F).2.1 v
  have := congrArg σ (Factor.finrank_eigenspace (M := (R c).val) (u := (-1) ^ (w / 2)) (by rw [← _root_.mul_zpow]; simp)
    (by rw [← Units.val_mul, ← map_mul, (Factor.embeddings F).2.2 e c conj, map_one, Units.val_one]))
  rw [(k.sign v e c place conj).1, map_natCast] at this
  rw [this, ← h.sign v e c place conj, h.rank]
  simp [map_ofNat]

theorem factors_eq (h : IsExact σ R A fun _ => w) (h' : IsExact σ' R' A fun _ => w) (k : IsSerreFactors σ R D w) (k' : IsSerreFactors σ' R' D' w) :
    D = D' := by
  have hodge := (hodge_eq h k).trans (hodge_eq h' k').symm
  have plus : D.plus = D'.plus := funext fun v => by
    have := Nat.cast_injective ((plus_eq h k v).trans (plus_eq h' k' v).symm)
    unfold LocalFactors.lower at this
    rw [hodge] at this
    exact Nat.add_right_cancel this
  have minus : D.minus = D'.minus := funext fun v => by
    have a := k.middle v
    rw [hodge, ← k'.middle v, plus] at a
    exact Nat.add_left_cancel a
  have e1 := (finite_eq h k).1.trans (finite_eq h' k').1.symm
  have e2 := (finite_eq h k).2.trans (finite_eq h' k').2.symm
  cases D
  cases D'
  rw [LocalFactors.mk.injEq]
  exact ⟨e1, e2, hodge, plus, minus⟩

def eulerPolynomial (Z : Multiset ℂ) : ℂ[X] := (Z.map fun α => 1 - C α * X).prod

theorem eval_eulerPolynomial (Z : Multiset ℂ) (t : ℂ) : (eulerPolynomial Z).eval t = (Z.map fun α => 1 - α * t).prod := by
  simp [eulerPolynomial, eval_multiset_prod]

theorem map_eulerPolynomial (Z : Multiset ℂ) (γ : ℂ ≃+* ℂ) : (eulerPolynomial Z).map γ.toRingHom = eulerPolynomial (Z.map γ) := by
  simp [eulerPolynomial, Polynomial.map_multiset_prod]

theorem exists_rational {Z : Multiset ℂ} {q : ℕ} (one : 1 < q)
    (h : ∀ (γ : ℂ ≃+* ℂ) (s : ℂ), ((Z.map γ).map fun α => 1 - α * (q : ℂ) ^ (-s)).prod = (Z.map fun α => 1 - α * (q : ℂ) ^ (-s)).prod) :
    ∃ Q : ℚ[X], ∀ t : ℂ, (Z.map fun α => 1 - α * t).prod = aeval t Q := by
  have fixed (γ : ℂ ≃+* ℂ) : (eulerPolynomial Z).map γ.toRingHom = eulerPolynomial Z := by
    rw [map_eulerPolynomial]
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((q ^ n : ℕ) : ℂ))
      (Nat.cast_injective.comp (Nat.pow_right_injective one)) fun n => ?_)
    have := h γ (-n)
    rw [neg_neg, Complex.cpow_natCast, ← Nat.cast_pow] at this
    exact (eval_eulerPolynomial _ _).trans (this.trans (eval_eulerPolynomial _ _).symm)
  have mem : eulerPolynomial Z ∈ Polynomial.lifts (algebraMap ℚ ℂ) := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ?_
    obtain ⟨a, e⟩ := rational_of_fixed (z := (eulerPolynomial Z).coeff n) fun γ =>
      (Polynomial.coeff_map γ.toRingHom n).symm.trans (congrArg (Polynomial.coeff · n) (fixed γ))
    exact ⟨a, e.symm⟩
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts _).1 mem
  exact ⟨Q, fun t => by rw [← eval_eulerPolynomial, ← hQ, eval_map_algebraMap]⟩

variable {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem matches_singleton {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} (pos : 0 < r) : Matches σ ρ {AutomorphicTensorProduct.cf P pos} ↔ ReciprocityAllWeights.GaloisAwayFromEll.Matches σ ρ P := by
  refine eventually_congr (.of_forall fun v => ?_)
  have e : AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf P pos} : AutomorphicTensorProduct.Isob F) v = AutomorphicTensorProduct.sat (P.loc v) := Multiset.singleton_bind ..
  rw [e]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨α, a, b⟩ => ⟨fun π mem => ?_, fun 𝔓 x y g z => (b 𝔓 x y g z).trans (IsobaricReciprocityDirectSums.sat_eq a).symm⟩⟩
  · obtain ⟨α, a⟩ := a _ (Multiset.mem_singleton_self _)
    exact ⟨α, a, fun 𝔓 x y g z => (b 𝔓 x y g z).trans (IsobaricReciprocityDirectSums.sat_eq a)⟩
  · obtain rfl := Multiset.mem_singleton.1 mem
    exact ⟨α, a⟩

theorem card_eq_one_iff (rec : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity) (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (g : IsGeometric ρ) (alg : IsLAlgebraic A)
    (h : Matches σ ρ A) : A.card = 1 ↔ IsIrreducible ρ := by
  refine ⟨fun one => ?_, fun irr => ?_⟩
  · obtain ⟨⟨⟨n, P⟩, pos⟩, rfl⟩ := Multiset.card_eq_one.1 one
    have rank : AutomorphicTensorProduct.rank ({AutomorphicTensorProduct.cf P pos} : AutomorphicTensorProduct.Isob F) = n := by simp [AutomorphicTensorProduct.rank]
    obtain rfl : r = n := (IsobaricReciprocityDirectSums.rank_eq h).symm.trans rank
    obtain ⟨ρ₀, g₀, h₀⟩ := (rec.2 F c ℓ σ _ pos).galois P (alg _ (Multiset.mem_singleton_self _))
    obtain ⟨T, hT⟩ := (ReciprocityAllWeights.GaloisAwayFromEll.representation_unique pos g₀ g.continuous h₀).1 ((matches_singleton pos).1 h)
    refine ⟨pos, fun W hW => ?_⟩
    have onto : Function.Surjective T.val.mulVecLin := fun y => ⟨T⁻¹.val *ᵥ y, by
      rw [mulVecLin_apply, mulVec_mulVec, T.mul_inv, one_mulVec]⟩
    have back := Submodule.map_comap_eq_of_surjective onto W
    refine (g₀.irreducible (W.comap T.val.mulVecLin) fun s y hy => ?_).imp (fun e => by rw [← back, e, Submodule.map_bot])
      fun e => by rw [← back, e, Submodule.map_top, LinearMap.range_eq_top.2 onto]
    have comm : (ρ s).val * T.val = T.val * (ρ₀ s).val := congrArg Units.val (show ρ s * T = T * ρ₀ s by rw [hT, inv_mul_cancel_right])
    have := hW s (T.val *ᵥ y) hy
    rw [mulVec_mulVec, comm, ← mulVec_mulVec] at this
    exact this
  · obtain ⟨P, -, hP⟩ := (rec.2 F c ℓ σ r irr.1).automorphic ρ ⟨g.1, irr.2, g.2, g.3⟩
    rw [IsobaricReciprocityDirectSums.form_unique h ((matches_singleton irr.1).2 hP), Multiset.card_singleton]

end MainClauses.ArithmeticGeometry.Etale
