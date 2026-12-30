import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.EigensystemUniqueness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LevelComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Main
section
open scoped NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GenericElementOffSubset
open GenericElementExistence₂
variable [Rank]
section gen
variable {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {S₀ S : Finset (Pl E)} {J : LocalLevelFamily E}
  (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S))
theorem off_sub (hsub : S₀ ⊆ S) (hcj : ∀ w, cP w ∈ S₀ ↔ w ∈ S₀)
    (hX : ∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S, LocOp a x.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * Rank.r)))
      (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2)) (MvPolynomial.X x)) : IsSupportedAwayFrom a S₀ := by
  intro t
  refine MvPolynomial.induction_on (motive := fun t => ∃ x, a.op t - x ∈ (unitaryLevelAwayFrom (Ol p) S₀ J).ideal ∧ Good S₀ x) t ?_ ?_ ?_
  · intro c
    refine ⟨algebraMap (Ol p) _ c, ?_, good_alg c⟩
    rw [← MvPolynomial.algebraMap_eq]
    exact a.alg c
  · intro s t hs ht
    obtain ⟨x, hx, gx⟩ := hs
    obtain ⟨y, hy, gy⟩ := ht
    refine ⟨x + y, ?_, good_add gx gy⟩
    have e : a.op (s + t) - (x + y) = (a.op (s + t) - (a.op s + a.op t)) + ((a.op s - x) + (a.op t - y)) := by abel
    rw [e]
    exact Ideal.add_mem _ (a.add s t) (Ideal.add_mem _ hx hy)
  · intro s n hs
    obtain ⟨x, hx, gx⟩ := hs
    obtain ⟨hc, j, hj, hy⟩ := hX n
    have hn : n.1.1 ∉ S₀ := fun h => n.1.2.1 (hsub h)
    refine ⟨x * MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup n.1.1 (Fin (2 * Rank.r)))
      (UnitaryTraceFormula.tk n.1.1 (2 * Rank.r) n.2)), ?_, good_mul gx (good_map hj hn (fun h => hn ((hcj _).mp h)) _)⟩
    have hk : ∀ z ∈ (unitaryLevelAwayFrom (Ol p) S₀ J).ideal, z * a.op (MvPolynomial.X n) ∈ (unitaryLevelAwayFrom (Ol p) S₀ J).ideal :=
      fun z hz => a.mem _ z hz
    have e : ∀ y : MonoidAlgebra (Ol p) (UUa E), a.op (s * MvPolynomial.X n) - x * y =
        (a.op (s * MvPolynomial.X n) - a.op s * a.op (MvPolynomial.X n)) +
        ((a.op s - x) * a.op (MvPolynomial.X n) + x * (a.op (MvPolynomial.X n) - y)) := fun y => by noncomm_ring
    rw [e]
    exact Ideal.add_mem _ (a.mul _ _) (Ideal.add_mem _ (hk _ hx) (Ideal.mul_mem_left _ _ hy))
end gen
theorem isGen_and_offSupport_of_subset : ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)),
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → ∀ (S₀ : Finset (Pl E)) (J : LocalLevelFamily E)
    (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S)), S₀ ⊆ S → (∀ w, cP w ∈ S₀ ↔ w ∈ S₀) →
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S, LocOp a x.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * Rank.r)))
      (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2)) (MvPolynomial.X x)) →
    IsGen a ℓ (WeightedShifting.gen p (2 * Rank.r) S ℓ) ∧ IsSupportedAwayFrom a S₀ := by
  intro E _ _ p _ S
  refine ⟨S.biUnion fun w => (Ideal.absNorm w.asIdeal).primeFactors, ?_⟩
  intro ℓ hℓ hb hspl S₀ J a hsub hcj hX
  refine ⟨⟨WeightedShifting.tu p (2 * Rank.r) S, rfl, fun w hw => ⟨?_, fun i h1 h2 => ?_⟩⟩, off_sub a hsub hcj hX⟩
  · simp [WeightedShifting.tu]
  · have hS := not_mem_of S hℓ hb hw
    have hc : cP w ≠ w := AutomorphicCohomology.splitC_ne _ ℓ hℓ hspl w hw
    have e : WeightedShifting.tu p (2 * Rank.r) S w i = MvPolynomial.X (⟨w, hS, hc⟩, ⟨i, by omega⟩) := by
      unfold WeightedShifting.tu
      rw [if_neg (by omega), dif_pos ⟨hS, hc, h2⟩]
    rw [e]
    exact hX (⟨w, hS, hc⟩, ⟨i, by omega⟩)
end GenericElementOffSubset
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MvPolynomial (X C)
namespace AutomorphicCohomology
namespace AnnihilatorIdealCancel
open CharZeroLiftStatements MultiplicativeActionEigenvalues SphericalOperatorEigenvalues TorsionFiniteness
variable {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] {f : Λ →+* ℂ}
  {M : Type} [AddCommGroup M] [Module (MvPolynomial T ℂ) M]
def operatorAnnihilatorIdeal (h : Mult f T M) (m : M) : Ideal T where
  carrier := {t | (X t : MvPolynomial T ℂ) • m = 0}
  add_mem' := fun {s t} hs ht => by
    show (X (s + t) : MvPolynomial T ℂ) • m = 0
    have a : (X s : MvPolynomial T ℂ) • m = 0 := hs
    have b : (X t : MvPolynomial T ℂ) • m = 0 := ht
    rw [h.add, a, b, add_zero]
  zero_mem' := by
    show (X (0 : T) : MvPolynomial T ℂ) • m = 0
    simpa using h.sca 0 m
  smul_mem' := fun c t ht => by
    show (X (c * t) : MvPolynomial T ℂ) • m = 0
    have b : (X t : MvPolynomial T ℂ) • m = 0 := ht
    rw [h.mul, b, smul_zero]
theorem cancel (h : Mult f T M) {c : Λ} (c0 : f c ≠ 0) {Q : T} {m : M}
    (hm : (X (algebraMap Λ T c * Q) : MvPolynomial T ℂ) • m = 0) : (X Q : MvPolynomial T ℂ) • m = 0 := by
  rw [h.mul, h.sca] at hm
  have e : (C (f c)⁻¹ : MvPolynomial T ℂ) • (C (f c) : MvPolynomial T ℂ) • (X Q : MvPolynomial T ℂ) • m = 0 := by
    rw [hm, smul_zero]
  rwa [smul_smul, ← map_mul, inv_mul_cancel₀ c0, map_one, one_smul] at e
end AnnihilatorIdealCancel
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MvPolynomial (X C)
namespace AutomorphicCohomology
namespace PolynomialModuleComparison
open CharZeroLiftStatements MultiplicativeActionEigenvalues SphericalOperatorEigenvalues TorsionFiniteness AnnihilatorIdealCancel
variable [Rank]
theorem fin_absA (h5 : Small) (lu : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {S₀ S : Finset (Pl E)}
    (ι : Ql p ≃+* ℂ) {T : Type} [CommRing T] [Algebra (Ol p) T] {L₀ : Level (Ol p) (UUa E)} (a : L₀.Act T) (g : T)
    {I : Type} [Fintype I] (l : I → UnitaryWeight E) (L : I → Level ℂ (UUa E)) (a' : ∀ i, (L i).Act (MvPolynomial T ℂ))
    (hl : ∀ i w z t, w ∉ S₀ → LocOp a w z t → LocOp (a' i) w (zC ι z) (X t))
    {H : Type} [AddCommGroup H] [Module T H] {H' : I → Type} [∀ i, AddCommGroup (H' i)] [∀ i, Module (MvPolynomial T ℂ) (H' i)]
    {β : ∀ i, H →+ H' i} (hβ : Cmp (T := T) (toC ι) β) (s : ∀ i, Finset (H' i))
    (hs1 : ∀ i x, ∃ z : H' i → ℂ, x = ∑ y ∈ s i, algebraMap ℂ (MvPolynomial T ℂ) (z y) • y)
    (out : ∀ q : {q : Σ i, s i // (X g : MvPolynomial T ℂ) • q.2.1 ≠ 0}, ∃ Pi : Cusp E (Fin (2 * Rank.r)),
      UnitaryTraceFormula.Coh (l q.1.1).a Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ Loc (a' q.1.1) S q.1.2.1 Pi.loc) :
    ∃ (m : ℕ) (i : Fin m → I) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh (l (i j)).a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧
      ∀ w e, cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (L (i j)) e ((Pi j).loc w) y) ∧
    ∀ Q : T, (∀ j, ∃ n : ℕ, (p : T) ^ n * Q ∈ Ideal.span {t : T | ∃ w z, w ∉ S₀ ∧ LocOp a w z t ∧ ∀ e y, IsLocalUnitaryEmbedding w e →
        IsoAt (L (i j)) e ((Pi j).loc w) y → ((Pi j).loc w).π.asAlgebraHom (zC ι z) y = 0}) →
      ∀ y : H, (g * Q) • y ∈ powerTorsionSubmodule (algebraMap (Ol p) T p) H := by
  choose Pi o1 o2 o3 using out
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {q : Σ i, s i // (X g : MvPolynomial T ℂ) • q.2.1 ≠ 0}
  refine ⟨m, fun j => (e.symm j).1.1, fun j => Pi (e.symm j), fun j => ⟨o1 _, o2 _, fun w hw => ?_,
    fun w k hw hk => (o3 _ w k hw hk).2.1⟩, fun Q hQ y => ?_⟩
  · by_cases hw' : cP w = w
    · exact o2 _ w hw'
    · exact (o3 _ w _ hw' (lu E w hw').exists.choose_spec).1 hw
  have key : ∀ q : {q : Σ i, s i // (X g : MvPolynomial T ℂ) • q.2.1 ≠ 0},
      (X (g * Q) : MvPolynomial T ℂ) • q.1.2.1 = 0 := e.symm.surjective.forall.2 fun j => by
    obtain ⟨n, hn⟩ := hQ j
    have hk : (p : T) ^ n * Q ∈ operatorAnnihilatorIdeal (mult_of hβ (e.symm j).1.1) (e.symm j).1.2.1 := by
      refine (Ideal.span_le.2 ?_) hn
      rintro t ⟨w, z, hw, ho, hz⟩
      obtain ⟨sp, f, hf, ho'⟩ := hl (e.symm j).1.1 _ _ _ hw ho
      have := (o3 (e.symm j) _ f sp hf).2.2 _ _ 0 ho' fun y hy => by rw [hz f y hf hy, zero_smul]
      show (X t : MvPolynomial T ℂ) • _ = 0
      rw [this, map_zero, zero_smul]
    have hp : (p : T) ^ n = algebraMap (Ol p) T ((p : Ol p) ^ n) := by rw [map_pow, map_natCast]
    have c0 : toC ι ((p : Ol p) ^ n) ≠ 0 := by
      rw [map_pow, map_natCast]
      exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have hQ0 := cancel (mult_of hβ _) c0 (hp ▸ hk)
    rw [(mult_of hβ _).mul, hQ0, smul_zero]
  obtain ⟨c', c0, hc'⟩ := hβ.ker ((g * Q) • y) fun i => by
    obtain ⟨r, hr⟩ := hs1 i (β i y)
    rw [hβ.act, hr, Finset.smul_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [smul_comm]
    refine smul_eq_zero_of_right _ ?_
    by_cases h0 : (X g : MvPolynomial T ℂ) • x = 0
    · rw [(mult_of hβ i).mul, smul_comm, h0, smul_zero]
    exact key ⟨⟨i, x, hx⟩, h0⟩
  exact tors h5 c0 hc'
end PolynomialModuleComparison
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MvPolynomial (X C)
namespace AutomorphicCohomology
namespace GenericSupportConclusion
open CharZeroLiftStatements MultiplicativeActionEigenvalues SphericalOperatorEigenvalues TorsionFiniteness CuspFormFromEigensystem PolynomialModuleComparison
variable [Rank]
theorem finalA : BrU → ShrunkLevelAction → SphSc → Small → LiftAOf := by
  intro h1 h3 h4 h5 hV hC _ _ hU _ _ lu _ d
  obtain ⟨n₁, hV⟩ := hV d
  refine ⟨n₁, fun E _ _ p _ S J₀ hd hq hE => ?_⟩
  obtain ⟨v, v', aux⟩ := (h5.1 E S).1
  choose b0 hb0 using fun v : Pl E => (h5.1 E (insert v (insert (cP v) S))).2
  choose b1 hb1 using fun v : Pl E =>
    hV E p (insert v (insert (cP v) S)) (Function.update J₀ v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)) hd hq hE
  refine ⟨(b0 v ∪ b1 v) ∪ (b0 v' ∪ b1 v'), fun ℓ hℓ hb hs S₀ J hS hJ => ?_⟩
  simp only [Finset.mem_union, not_or] at hb
  intro ι T N _ _ _ _ a ρ g I _ l L u hg _ hp hf hf' D
  have D' : WeightTypeDecomposition ι ρ I l L u := ⟨D.K, D.off, D.eqv, D.bc⟩
  obtain ⟨a', hl, hβ⟩ := h1 E p S₀ S J ι T N a ρ I l L u hE.1.1 hS hf hf' D'
  obtain ⟨β, hβ⟩ := hβ (middleDegree E)
  have nl : ∀ v, v ∉ S → cP v ≠ v → ℓ ∉ b0 v → ℓ ∉ b1 v → ∀ i (x : coefficientCohomology (a' i) (matRep (l i).ρ) (rationalToAdelicUnitary₂ E) (middleDegree E)) θ,
      (∀ t w n, w ∉ S → SphOp (a' i) w n t → t • x = algebraMap ℂ (MvPolynomial T ℂ) (θ t) • x) →
      (X g : MvPolynomial T ℂ) • x ≠ 0 → NoLowF (a' i) (matRep (l i).ρ) S θ v := fun v hv hv' e0 e1 i x θ hθ h0 =>
    noLow h1 h3 h4 h5 hU hE.1.1 ι a ρ hS hg hp hf hf' D' hv hv' (hb0 v ℓ hℓ e0) (n₁ := n₁)
      (fun shp a₁ ρ₁ g₁ p₁ => (hb1 v ℓ hℓ e1 hs S₀ _ shp (fun w hw => by
        by_cases e : w = v
        · subst e; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne e, Function.update_of_ne e, hJ w hw]) T N a₁ ρ₁ g g₁ p₁ hf hf').1)
      i (a' i) (hl i) (mult_of hβ i) x θ hθ h0
  choose s hs1 hs2 using fun i => chr_out h4 lu hC hE (l i) (a' i) (D.lev i).1 (D.lev i).2 aux (middleDegree E)
  exact fin_absA h5 lu ι a g l L a' hl hβ s hs1 fun q => hs2 q.1.1 q.1.2.1 q.1.2.2 fun θ hθ =>
    ⟨nl v aux.1 aux.2.2.1 hb.1.1 hb.1.2 _ _ θ hθ q.2, nl v' aux.2.1 aux.2.2.2.1 hb.2.1 hb.2.2 _ _ θ hθ q.2⟩
end GenericSupportConclusion
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem liftAOf_holds [IwahoriModel.Rank] : LiftAOf :=
  fun a b c d e f g i j => GenericSupportConclusion.finalA (unitaryBridgeImplication_holds (AbstractCohomologyComparison.bridgeOf c d j) e f g) HeckeSupportLevel.shrunkLevelAction_holds sphSc_holds small_holds
    a b c d e f g i j
end AutomorphicCohomology
end
