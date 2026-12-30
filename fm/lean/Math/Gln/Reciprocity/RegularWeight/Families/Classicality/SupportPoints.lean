import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.ProductPointApproximation
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.Families.Classicality.CochainExactness
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace AnnihilatorSmallness
def SmallOnImageAnnihilator : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
  (α : PS E h →+* ∀ n, R n) (T' T : ComplexTower₂ R) (f : T'.Hom T) (j : ℕ) (y : (∀ n, R n) →+* Ql l) [IsLocalRing (PS E h)],
  FiniteDimensional ℚ_[l] E → T'.Bdd U → T.Bdd U → Tendsto f.σ atTop atTop →
  (∀ x ∈ IsLocalRing.maximalIdeal (PS E h), T.Nil U (α x)) → IsFiniteUpToPower α l (T.L U j) → IsIntegralPoint₂ (α.comp MvPowerSeries.C) y →
  ¬ ZeroAt (RingHom.ker y) (LinearMap.range (f.lm U j)) →
  ∀ K : ℕ, ∃ i, ∀ b : ∀ n, R n, (∀ᶠ n in (U : Filter ℕ), KillsCohomologyImage f j i n (b n)) → ‖y b‖ ≤ ‖(l : Ql l)‖ ^ K
end AnnihilatorSmallness
end Classicality
end
end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace Classicality
namespace IntegralPointOfSupport

theorem intPt_of (hK : AnnihilatorSmallness.SmallOnImageAnnihilator) : Classicality.T.IntPt := by
  intro l _ E h R _ U α T' T f j y _ fd hT' hT hσ hnil hfu hy hz K
  obtain ⟨i, hi⟩ := hK l E h R U α T' T f j y fd hT' hT hσ hnil hfu hy hz K
  let L : ∀ n, R n →ₗ[R n] (ComplexCohomology (T'.X n (f.σ i)) j → ComplexCohomology (T.X n i) j) := fun n =>
    { toFun := fun r v => r • hm (f.f n i) j v
      map_add' := fun a b => funext fun v => add_smul a b _
      map_smul' := fun a b => funext fun v => mul_smul a b _ }
  let k : ∀ n, Ideal (R n) := fun n => LinearMap.ker (L n)
  have hkk : ∀ n b, b ∈ k n ↔ KillsCohomologyImage f j i n b := fun n b =>
    ⟨fun hb v => congrFun (LinearMap.mem_ker.1 hb) v, fun hb => LinearMap.mem_ker.2 (funext hb)⟩
  obtain ⟨c, hc⟩ := hT i j
  obtain ⟨c', hc'⟩ := hT' (f.σ i) j
  have hfin : ∀ n ∈ {n | (Finite (ComplexCohomology (T.X n i) j) ∧ Nat.card (ComplexCohomology (T.X n i) j) ≤ c) ∧
      (Finite (ComplexCohomology (T'.X n (f.σ i)) j) ∧ Nat.card (ComplexCohomology (T'.X n (f.σ i)) j) ≤ c')},
      Finite (R n ⧸ k n) ∧ Nat.card (R n ⧸ k n) ≤ (c + 1) ^ c' := by
    rintro n ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    haveI := h1
    haveI := h3
    let eq := (L n).quotKerEquivRange
    haveI : Finite (LinearMap.range (L n)) := inferInstance
    refine ⟨Finite.of_equiv _ eq.toEquiv.symm, ?_⟩
    rw [Nat.card_congr eq.toEquiv]
    calc Nat.card (LinearMap.range (L n)) ≤ Nat.card (ComplexCohomology (T'.X n (f.σ i)) j → ComplexCohomology (T.X n i) j) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.card (ComplexCohomology (T.X n i) j) ^ Nat.card (ComplexCohomology (T'.X n (f.σ i)) j) := Nat.card_fun
      _ ≤ (c + 1) ^ Nat.card (ComplexCohomology (T'.X n (f.σ i)) j) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (c + 1) ^ c' := Nat.pow_le_pow_right (by omega) h4
  have hy1 : ∀ b, ‖y b‖ ≤ 1 := by
    obtain ⟨E', -, hE'⟩ := hy.fin
    exact fun b => (LocalLiftingRing.mem_coefficientRing_iff.1 (hE' b)).2
  obtain ⟨x, h1, h2⟩ := IntegralPointAssembly.assemble U k ((c + 1) ^ c') _ (hc.and hc') hfin y (‖(l : Ql l)‖ ^ K) hy1
    fun b hb => hi b (hb.mono fun n hn => (hkk n (b n)).1 hn)
  exact ⟨i, x, h1.mono fun n hn => ⟨fun b hb => hn.1 b ((hkk n b).2 hb), hn.2⟩, h2⟩

end IntegralPointOfSupport
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DegreewiseTowerProperties
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
def HasBoundedOrderInDegree (T : ComplexTower₂ R) (j : ℕ) : Prop := ∀ i, ∃ c : ℕ, ∀ᶠ n in (U : Filter ℕ), Finite (ComplexCohomology (T.X n i) j) ∧ Nat.card (ComplexCohomology (T.X n i) j) ≤ c
def CohomologyVanishesInDegree (T : ComplexTower₂ R) (j : ℕ) : Prop := ∀ i, ∀ᶠ n in (U : Filter ℕ), Subsingleton (ComplexCohomology (T.X n i) j)
def IsConeTorsionInDegree (θ b : ∀ n, R n) (T : ComplexTower₂ R) (j : ℕ) : Prop := ∃ e : ℕ, ∀ x : (T.cone θ).L U j, b ^ e • x = 0
end
namespace T
def LadderExists : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (Γ Γ' Y Y' : Type) [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y]
  (π : Γ →* Γ') (s : Γ' →* Γ) (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (𝒩 : RepTower R Γ), Infl π s 𝒜' ℬ' 𝒜 ℬ →
  ∃ Q Q' Ac : ℕ → ComplexTower₂ R, HasStrictShortExact U ((𝒩.uH π s 0).cy 𝒜 ℬ) (𝒩.cy 𝒜' ℬ') (Q 0) ∧ (∀ b, HasStrictShortExact U (Q b) (Ac b) (Q' b)) ∧
    (∀ b, HasStrictShortExact U ((𝒩.uH π s (b + 1)).cy 𝒜 ℬ) (Q' b) (Q (b + 1))) ∧ ∀ b, Acyc U (Ac b)
def ShortExactLevelwiseCalculus : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ T₁ T₂ T₃ : ComplexTower₂ R, HasStrictShortExact U T₁ T₂ T₃ →
  (∀ j, HasBoundedOrderInDegree U T₁ j → HasBoundedOrderInDegree U T₃ j → HasBoundedOrderInDegree U T₂ j) ∧ (∀ j, CohomologyVanishesInDegree U T₁ j → CohomologyVanishesInDegree U T₃ j → CohomologyVanishesInDegree U T₂ j) ∧
  (Acyc U T₂ → CohomologyVanishesInDegree U T₁ 0 ∧ ∀ j, (HasBoundedOrderInDegree U T₃ j → HasBoundedOrderInDegree U T₁ (j + 1)) ∧ (CohomologyVanishesInDegree U T₃ j → CohomologyVanishesInDegree U T₁ (j + 1)))
def ShortExactLimitCalculus : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (θ b : ∀ n, R n) (T₁ T₂ T₃ : ComplexTower₂ R), HasStrictShortExact U T₁ T₂ T₃ →
  T₁.Bdd U → T₂.Bdd U → T₃.Bdd U →
  (∀ j, IsConeTorsionInDegree U θ b T₁ j → IsConeTorsionInDegree U θ b T₃ j → IsConeTorsionInDegree U θ b T₂ j) ∧
  ((∀ j, IsConeTorsionInDegree U θ b T₁ j) → ∀ j, Isog b ((T₂.cone θ).L U j) ((T₃.cone θ).L U j)) ∧
  ((∀ j, IsConeTorsionInDegree U θ b T₃ j) → ∀ j, Isog b ((T₁.cone θ).L U j) ((T₂.cone θ).L U j)) ∧
  (Acyc U T₂ → IsConeTorsionInDegree U θ b T₁ 0 ∧ ∀ j, Isog b ((T₃.cone θ).L U j) ((T₁.cone θ).L U (j + 1)))
def LadderCalculus : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (T : ComplexTower₂ R) (G Q Q' Ac : ℕ → ComplexTower₂ R), HasStrictShortExact U (G 0) T (Q 0) →
  (∀ b, HasStrictShortExact U (Q b) (Ac b) (Q' b)) → (∀ b, HasStrictShortExact U (G (b + 1)) (Q' b) (Q (b + 1))) → (∀ b, Acyc U (Ac b)) →
  (∀ b, (G b).Bdd U) → T.Bdd U ∧
    (∀ D ρ, (∀ b, (G b).Top U D) → (∀ b > ρ, Acyc U (G b)) → T.Top U (D + ρ)) ∧
    ∀ θ β, ((∀ b, ConeCohomologyPowerTorsion U θ β (G b)) → ConeCohomologyPowerTorsion U θ β T) ∧
      ∀ b₀, (∀ b ≠ b₀, ConeCohomologyPowerTorsion U θ β (G b)) → ConeIsogenousShift U θ β T (G b₀) b₀
end T
theorem hs_of (hE : T.LadderExists) (hC : T.LadderCalculus) : Classicality.T.HS := by
  unfold T.LadderExists at hE
  unfold T.LadderCalculus at hC
  intro R _ U Γ Γ' Y Y' _ _ _ _ π s 𝒜' ℬ' 𝒜 ℬ 𝒩 hI hB
  obtain ⟨Q, Q', Ac, h0, h1, h2, h3⟩ := hE R U Γ Γ' Y Y' π s 𝒜' ℬ' 𝒜 ℬ 𝒩 hI
  exact hC R U _ (fun b => (𝒩.uH π s b).cy 𝒜 ℬ) Q Q' Ac h0 h1 h2 h3 hB
end DegreewiseTowerProperties
end Classicality
end
end
section

open ChangeOfWeight Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LadderCalculusIsogeny
open DegreewiseTowerProperties
section isog
variable {S : Type} [CommRing S] (b : S) {M M' M'' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
  [AddCommGroup M''] [Module S M'']
theorem isog_refl : Isog b M M := ⟨0, LinearMap.id, LinearMap.id, fun x => by simp, fun x => by simp⟩
variable {b}
theorem isog_symm (h : Isog b M M') : Isog b M' M := by
  obtain ⟨e, φ, ψ, h1, h2⟩ := h
  exact ⟨e, ψ, φ, h2, h1⟩
theorem isog_trans (h : Isog b M M') (h' : Isog b M' M'') : Isog b M M'' := by
  obtain ⟨e, φ, ψ, h1, h2⟩ := h
  obtain ⟨e', φ', ψ', h1', h2'⟩ := h'
  refine ⟨e + e', φ' ∘ₗ φ, ψ ∘ₗ ψ', fun x => ?_, fun y => ?_⟩
  · show ψ (ψ' (φ' (φ x))) = _
    rw [h1', map_smul, h1, ← mul_smul, ← pow_add, add_comm e e']
  · show φ' (φ (ψ (ψ' y))) = _
    rw [h2, map_smul, h2', ← mul_smul, ← pow_add]
theorem kill_of_isog (h : Isog b M M') (hk : ∃ e : ℕ, ∀ x : M, b ^ e • x = 0) : ∃ e : ℕ, ∀ y : M', b ^ e • y = 0 := by
  obtain ⟨e, φ, ψ, h1, h2⟩ := h
  obtain ⟨f, hf⟩ := hk
  exact ⟨f + e, fun y => by rw [pow_add, mul_smul, ← h2 y, ← map_smul, hf, map_zero]⟩
end isog
section lad
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}
theorem cohomology_shift_of_acyclic (hL : DegreewiseTowerProperties.T.ShortExactLevelwiseCalculus) {T₁ T₂ T₃ : ComplexTower₂ R} (h : HasStrictShortExact U T₁ T₂ T₃) :
    (∀ j, HasBoundedOrderInDegree U T₁ j → HasBoundedOrderInDegree U T₃ j → HasBoundedOrderInDegree U T₂ j) ∧ (∀ j, CohomologyVanishesInDegree U T₁ j → CohomologyVanishesInDegree U T₃ j → CohomologyVanishesInDegree U T₂ j) ∧
    (Acyc U T₂ → CohomologyVanishesInDegree U T₁ 0 ∧ ∀ j, (HasBoundedOrderInDegree U T₃ j → HasBoundedOrderInDegree U T₁ (j + 1)) ∧ (CohomologyVanishesInDegree U T₃ j → CohomologyVanishesInDegree U T₁ (j + 1))) := by
  unfold DegreewiseTowerProperties.T.ShortExactLevelwiseCalculus at hL
  exact hL R U T₁ T₂ T₃ h
theorem shortExact_limit_negligible_isogeny (hM : DegreewiseTowerProperties.T.ShortExactLimitCalculus) (θ b : ∀ n, R n) {T₁ T₂ T₃ : ComplexTower₂ R} (h : HasStrictShortExact U T₁ T₂ T₃)
    (b1 : T₁.Bdd U) (b2 : T₂.Bdd U) (b3 : T₃.Bdd U) :
    (∀ j, IsConeTorsionInDegree U θ b T₁ j → IsConeTorsionInDegree U θ b T₃ j → IsConeTorsionInDegree U θ b T₂ j) ∧
    ((∀ j, IsConeTorsionInDegree U θ b T₁ j) → ∀ j, Isog b ((T₂.cone θ).L U j) ((T₃.cone θ).L U j)) ∧
    ((∀ j, IsConeTorsionInDegree U θ b T₃ j) → ∀ j, Isog b ((T₁.cone θ).L U j) ((T₂.cone θ).L U j)) ∧
    (Acyc U T₂ → IsConeTorsionInDegree U θ b T₁ 0 ∧ ∀ j, Isog b ((T₃.cone θ).L U j) ((T₁.cone θ).L U (j + 1))) := by
  unfold DegreewiseTowerProperties.T.ShortExactLimitCalculus at hM
  exact hM R U θ b T₁ T₂ T₃ h b1 b2 b3
theorem bddD_of_cohomologyVanishesInDegree {T : ComplexTower₂ R} {j : ℕ} (h : CohomologyVanishesInDegree U T j) : HasBoundedOrderInDegree U T j := fun i =>
  ⟨1, (h i).mono fun n hn => by
    have := hn
    exact ⟨inferInstance, by first | exact Finite.card_le_one_iff_subsingleton.2 hn⟩⟩
theorem isConeTorsionInDegree_of_tower {θ β : ∀ n, R n} {T : ComplexTower₂ R} (h : ConeCohomologyPowerTorsion U θ β T) (j : ℕ) : IsConeTorsionInDegree U θ β T j := by
  unfold ConeCohomologyPowerTorsion at h
  exact h j
theorem bdd_of {T : ComplexTower₂ R} (h : ∀ j, HasBoundedOrderInDegree U T j) : T.Bdd U := fun i j => h j i
variable (hL : DegreewiseTowerProperties.T.ShortExactLevelwiseCalculus) {T : ComplexTower₂ R} {G Q Q' Ac : ℕ → ComplexTower₂ R}
  (h0 : HasStrictShortExact U (G 0) T (Q 0)) (h1 : ∀ b, HasStrictShortExact U (Q b) (Ac b) (Q' b))
  (h2 : ∀ b, HasStrictShortExact U (G (b + 1)) (Q' b) (Q (b + 1))) (h3 : ∀ b, Acyc U (Ac b))
include hL h0 h1 h2 h3
theorem bdd_q (hB : ∀ b, (G b).Bdd U) : ∀ q b, HasBoundedOrderInDegree U (Q b) q := by
  intro q
  induction q with
  | zero => intro b; exact bddD_of_cohomologyVanishesInDegree ((cohomology_shift_of_acyclic hL (h1 b)).2.2 (h3 b)).1
  | succ q ih =>
    intro b
    exact (((cohomology_shift_of_acyclic hL (h1 b)).2.2 (h3 b)).2 q).1 ((cohomology_shift_of_acyclic hL (h2 b)).1 q (fun i => hB (b + 1) i q) (ih (b + 1)))
theorem bdd_all (hB : ∀ b, (G b).Bdd U) : (∀ b, (Q b).Bdd U) ∧ (∀ b, (Q' b).Bdd U) ∧ (∀ b, (Ac b).Bdd U) ∧ T.Bdd U := by
  have hQ := bdd_q hL h0 h1 h2 h3 hB
  refine ⟨fun b => bdd_of fun q => hQ q b, fun b => bdd_of fun q => ?_, fun b => bdd_of fun q => ?_, ?_⟩
  · exact (cohomology_shift_of_acyclic hL (h2 b)).1 q (fun i => hB (b + 1) i q) (hQ q (b + 1))
  · exact bddD_of_cohomologyVanishesInDegree fun i => h3 b i q
  · exact bdd_of fun q => (cohomology_shift_of_acyclic hL h0).1 q (fun i => hB 0 i q) (hQ q 0)
theorem quotient_cohomology_vanishes_of_lt (D ρ : ℕ) (hT : ∀ b, (G b).Top U D) (hA : ∀ b > ρ, Acyc U (G b)) :
    ∀ q b, D + ρ < q + b → CohomologyVanishesInDegree U (Q b) q := by
  intro q
  induction q with
  | zero => intro b _; exact ((cohomology_shift_of_acyclic hL (h1 b)).2.2 (h3 b)).1
  | succ q ih =>
    intro b hq
    refine (((cohomology_shift_of_acyclic hL (h1 b)).2.2 (h3 b)).2 q).2 ((cohomology_shift_of_acyclic hL (h2 b)).2.1 q ?_ (ih (b + 1) (by omega)))
    by_cases hb : ρ < b + 1
    · exact fun i => hA (b + 1) hb i q
    · exact fun i => hT (b + 1) i q (by omega)
theorem top_t (D ρ : ℕ) (hT : ∀ b, (G b).Top U D) (hA : ∀ b > ρ, Acyc U (G b)) : T.Top U (D + ρ) := by
  intro i j hj
  exact (cohomology_shift_of_acyclic hL h0).2.1 j (fun i' => hT 0 i' j (by omega)) (quotient_cohomology_vanishes_of_lt hL h0 h1 h2 h3 D ρ hT hA j 0 (by omega)) i
variable (hM : DegreewiseTowerProperties.T.ShortExactLimitCalculus) (hB : ∀ b, (G b).Bdd U) (θ β : ∀ n, R n)
include hM hB
theorem neg_q (b₀ : ℕ) (hN : ∀ b, b₀ < b → ∀ j, IsConeTorsionInDegree U θ β (G b) j) : ∀ q b, b₀ ≤ b → IsConeTorsionInDegree U θ β (Q b) q := by
  obtain ⟨BQ, BQ', BA, BT⟩ := bdd_all hL h0 h1 h2 h3 hB
  intro q
  induction q with
  | zero => intro b _; exact ((shortExact_limit_negligible_isogeny hM θ β (h1 b) (BQ b) (BA b) (BQ' b)).2.2.2 (h3 b)).1
  | succ q ih =>
    intro b hb
    exact kill_of_isog (((shortExact_limit_negligible_isogeny hM θ β (h1 b) (BQ b) (BA b) (BQ' b)).2.2.2 (h3 b)).2 q)
      ((shortExact_limit_negligible_isogeny hM θ β (h2 b) (hB (b + 1)) (BQ' b) (BQ (b + 1))).1 q (hN (b + 1) (by omega) q) (ih (b + 1) (by omega)))
theorem neg_t (hN : ∀ b, ConeCohomologyPowerTorsion U θ β (G b)) : ConeCohomologyPowerTorsion U θ β T := by
  obtain ⟨BQ, BQ', BA, BT⟩ := bdd_all hL h0 h1 h2 h3 hB
  intro j
  exact (shortExact_limit_negligible_isogeny hM θ β h0 (hB 0) BT (BQ 0)).1 j (isConeTorsionInDegree_of_tower (hN 0) j)
    (neg_q hL h0 h1 h2 h3 hM hB θ β 0 (fun b _ j => isConeTorsionInDegree_of_tower (hN b) j) j 0 le_rfl)
theorem rel_q (b₀ : ℕ) (hN : ∀ b ≠ b₀, ConeCohomologyPowerTorsion U θ β (G b)) : ∀ k b, b + k + 1 = b₀ →
    (∀ q, Isog β (((Q b).cone θ).L U (q + k + 1)) (((G b₀).cone θ).L U q)) ∧ ∀ q ≤ k, IsConeTorsionInDegree U θ β (Q b) q := by
  obtain ⟨BQ, BQ', BA, BT⟩ := bdd_all hL h0 h1 h2 h3 hB
  have hQ0 := neg_q hL h0 h1 h2 h3 hM hB θ β b₀ (fun b hb j => isConeTorsionInDegree_of_tower (hN b (by omega)) j)
  have A := fun b => ((shortExact_limit_negligible_isogeny hM θ β (h1 b) (BQ b) (BA b) (BQ' b)).2.2.2 (h3 b))
  have C := fun b => shortExact_limit_negligible_isogeny hM θ β (h2 b) (hB (b + 1)) (BQ' b) (BQ (b + 1))
  intro k
  induction k with
  | zero =>
    intro b hb
    subst hb
    refine ⟨fun q => isog_symm (isog_trans ((C b).2.2.1 (fun j => hQ0 j (b + 1) (by omega)) q) ((A b).2 q)), fun q hq => ?_⟩
    obtain rfl : q = 0 := by omega
    exact (A b).1
  | succ k ih =>
    intro b hb
    obtain ⟨I, N⟩ := ih (b + 1) (by omega)
    have hG : ∀ j, IsConeTorsionInDegree U θ β (G (b + 1)) j := fun j => isConeTorsionInDegree_of_tower (hN (b + 1) (by omega)) j
    refine ⟨fun q => isog_trans (isog_symm ((A b).2 (q + k + 1))) (isog_trans ((C b).2.1 hG (q + k + 1)) (I q)), fun q hq => ?_⟩
    cases q with
    | zero => exact (A b).1
    | succ q => exact kill_of_isog ((A b).2 q) ((C b).1 q (hG q) (N q (by omega)))
theorem rel_t (b₀ : ℕ) (hN : ∀ b ≠ b₀, ConeCohomologyPowerTorsion U θ β (G b)) : ConeIsogenousShift U θ β T (G b₀) b₀ := by
  obtain ⟨BQ, BQ', BA, BT⟩ := bdd_all hL h0 h1 h2 h3 hB
  have E := shortExact_limit_negligible_isogeny hM θ β h0 (hB 0) BT (BQ 0)
  cases b₀ with
  | zero =>
    have hQ0 := neg_q hL h0 h1 h2 h3 hM hB θ β 0 (fun b hb j => isConeTorsionInDegree_of_tower (hN b (by omega)) j)
    exact ⟨fun q => isog_symm (E.2.2.1 (fun j => hQ0 j 0 le_rfl) q), fun q hq => absurd hq (Nat.not_lt_zero q)⟩
  | succ k =>
    obtain ⟨I, N⟩ := rel_q hL h0 h1 h2 h3 hM hB θ β (k + 1) hN k 0 (by omega)
    have hG : ∀ j, IsConeTorsionInDegree U θ β (G 0) j := fun j => isConeTorsionInDegree_of_tower (hN 0 (by omega)) j
    exact ⟨fun q => isog_trans (E.2.1 hG (q + k + 1)) (I q), fun q hq => E.1 q (hG q) (N q (by omega))⟩
end lad
theorem ladCalc (hL : DegreewiseTowerProperties.T.ShortExactLevelwiseCalculus) (hM : DegreewiseTowerProperties.T.ShortExactLimitCalculus) : DegreewiseTowerProperties.T.LadderCalculus := by
  unfold DegreewiseTowerProperties.T.LadderCalculus
  intro R _ U T G Q Q' Ac h0 h1 h2 h3 hB
  exact ⟨(bdd_all hL h0 h1 h2 h3 hB).2.2.2, fun D ρ hT hA => top_t hL h0 h1 h2 h3 D ρ hT hA,
    fun θ β => ⟨neg_t hL h0 h1 h2 h3 hM hB θ β, rel_t hL h0 h1 h2 h3 hM hB θ β⟩⟩
end LadderCalculusIsogeny
end Classicality
end
end
section

open ChangeOfWeight

noncomputable section
namespace Classicality
namespace IsogenyFromKilledKernel
variable {T : Type} [CommRing T] (b : T)
variable {M N P Q : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N] [AddCommGroup P] [Module T P]
  [AddCommGroup Q] [Module T Q]

def psiOf (g : M →ₗ[T] N) (a c : ℕ) (ha : ∀ x, g x = 0 → b ^ a • x = 0) (hc : ∀ y, ∃ x, g x = b ^ c • y) :
    N →ₗ[T] M where
  toFun y := b ^ a • (hc y).choose
  map_add' y y' := by
    have h1 := (hc y).choose_spec
    have h2 := (hc y').choose_spec
    have h3 := (hc (y + y')).choose_spec
    have : g ((hc (y + y')).choose - (hc y).choose - (hc y').choose) = 0 := by
      rw [map_sub, map_sub, h1, h2, h3, smul_add]; abel
    have h4 := ha _ this
    rw [smul_sub, smul_sub, sub_sub, sub_eq_zero] at h4
    rw [h4]
  map_smul' r y := by
    have h1 := (hc y).choose_spec
    have h3 := (hc (r • y)).choose_spec
    have : g ((hc (r • y)).choose - r • (hc y).choose) = 0 := by
      rw [map_sub, map_smul, h1, h3, smul_comm, sub_self]
    have h4 := ha _ this
    rw [smul_sub, sub_eq_zero] at h4
    rw [h4, RingHom.id_apply, smul_comm]

theorem isogOf (g : M →ₗ[T] N) (a c : ℕ) (ha : ∀ x, g x = 0 → b ^ a • x = 0) (hc : ∀ y, ∃ x, g x = b ^ c • y) :
    Isog b M N := by
  refine ⟨a + c, g, psiOf b g a c ha hc, fun x => ?_, fun y => ?_⟩
  · have h1 := (hc (g x)).choose_spec
    have : g ((hc (g x)).choose - b ^ c • x) = 0 := by rw [map_sub, map_smul, h1, sub_self]
    have h4 := ha _ this
    rw [smul_sub, sub_eq_zero] at h4
    show b ^ a • (hc (g x)).choose = _
    rw [h4, smul_smul, pow_add]
  · show g (b ^ a • (hc y).choose) = _
    rw [map_smul, (hc y).choose_spec, smul_smul, pow_add]

theorem isogSymm (h : Isog b M N) : Isog b N M := by
  obtain ⟨e, φ, ψ, h1, h2⟩ := h
  exact ⟨e, ψ, φ, h2, h1⟩

theorem isogRefl : Isog b M M := ⟨0, LinearMap.id, LinearMap.id, fun x => by simp, fun y => by simp⟩

theorem isogTrans (h : Isog b M N) (h' : Isog b N P) : Isog b M P := by
  obtain ⟨e, φ, ψ, h1, h2⟩ := h
  obtain ⟨e', φ', ψ', h1', h2'⟩ := h'
  refine ⟨e + e', φ' ∘ₗ φ, ψ ∘ₗ ψ', fun x => ?_, fun y => ?_⟩
  · simp only [LinearMap.comp_apply, h1', map_smul, h1, smul_smul, pow_add, mul_comm]
  · simp only [LinearMap.comp_apply, h2, map_smul, h2', smul_smul, pow_add]

theorem isogMul (h : Isog b M N) (b' : T) : Isog (b * b') M N := by
  obtain ⟨e, φ, ψ, h1, h2⟩ := h
  refine ⟨e, φ, b' ^ e • ψ, fun x => ?_, fun y => ?_⟩
  · simp only [LinearMap.smul_apply, h1, smul_smul, mul_pow, mul_comm]
  · simp only [LinearMap.smul_apply, map_smul, h2, smul_smul, mul_pow, mul_comm]

theorem isogOfLin (e : M ≃ₗ[T] N) : Isog b M N :=
  ⟨0, e.toLinearMap, e.symm.toLinearMap, fun x => by simp, fun y => by simp⟩

theorem pow_smul_eq_zero_of_isogenous (h : Isog b M N) (e : ℕ) (hN : ∀ y : N, b ^ e • y = 0) : ∃ e' : ℕ, ∀ x : M, b ^ e' • x = 0 := by
  obtain ⟨k, φ, ψ, h1, -⟩ := h
  refine ⟨k + e, fun x => ?_⟩
  rw [pow_add, mul_comm, ← smul_smul, ← h1, ← map_smul, hN, map_zero]

theorem pow_smul_ker_eq_zero_of_exact (u : P →ₗ[T] M) (v : M →ₗ[T] N) (h : LinearMap.range u = LinearMap.ker v) (a : ℕ)
    (hP : ∀ z : P, b ^ a • z = 0) : ∀ x, v x = 0 → b ^ a • x = 0 := fun x hx => by
  have : x ∈ LinearMap.ker v := hx
  rw [← h] at this
  obtain ⟨z, rfl⟩ := this
  rw [← map_smul, hP, map_zero]

theorem exists_eq_pow_smul_of_exact (v : M →ₗ[T] N) (w : N →ₗ[T] P) (h : LinearMap.range v = LinearMap.ker w) (c : ℕ)
    (hP : ∀ z : P, b ^ c • z = 0) : ∀ y, ∃ x, v x = b ^ c • y := fun y => by
  have : b ^ c • y ∈ LinearMap.ker w := by rw [LinearMap.mem_ker, map_smul, hP]
  rw [← h] at this
  exact this

theorem pow_add_smul_eq_zero_of_exact (v : M →ₗ[T] N) (w : N →ₗ[T] P) (h : LinearMap.range v = LinearMap.ker w) (a c : ℕ)
    (hM : ∀ z : M, b ^ a • z = 0) (hP : ∀ z : P, b ^ c • z = 0) : ∀ y : N, b ^ (a + c) • y = 0 := fun y => by
  obtain ⟨x, hx⟩ := exists_eq_pow_smul_of_exact b v w h c hP y
  rw [pow_add, ← smul_smul, ← hx, ← map_smul, hM, map_zero]

theorem pow_smul_eq_zero_of_injective (v : M →ₗ[T] N) (hv : Function.Injective v) (c : ℕ) (hN : ∀ z : N, b ^ c • z = 0) :
    ∀ x : M, b ^ c • x = 0 := fun x => hv (by rw [map_smul, hN, map_zero])

theorem injKer (v : M →ₗ[T] N) (hv : Function.Injective v) : ∀ x, v x = 0 → b ^ 0 • x = 0 := fun x hx => by
  rw [pow_zero, one_smul]; exact hv (by rw [hx, map_zero])
end IsogenyFromKilledKernel
end Classicality
end
end
section

open ChangeOfWeight Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CellFiltration
def Filt : Prop := T.ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ (𝔓 : Type) [Group 𝔓] (j : 𝔓 →* 𝒢) (r : ℕ)
  (ℓ : 𝒢 → Fin r) (w : Fin r → 𝒢) (Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ) (φ : ∀ c, (Q c).Δ →* P.Δ) (M : ProfiniteCoefficientModule A P.Δ), Cells P j ℓ w Q φ →
  ∃ T : ℕ → ComplexTower₂ (fun n => MvPolynomial σ (R n)), (∀ n i k, Subsingleton (((T r).X n i).X k)) ∧
    HasStrictShortExact U (T r) ((𝒳.tw P M).cy 𝒜 ℬ) (T 0) ∧
    ∀ c : Fin r, HasStrictShortExact U (T (c.val + 1)) (T c.val) ((𝒳.tw (Q c) (resP (φ c) M)).cy 𝒜 ℬ)
end CellFiltration
end Classicality
end
end
section

open ChangeOfWeight Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CellFiltrationAssembly
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
theorem hc_sub {S : Type} [CommRing S] (C : NonnegCochainComplex S) (k : ℕ) (h : Subsingleton (C.X k)) : Subsingleton (ComplexCohomology C k) := by
  unfold ComplexCohomology NonnegCochainComplex.H
  infer_instance
theorem zero_bdd (Z : ComplexTower₂ R) (hZ : ∀ n i k, Subsingleton ((Z.X n i).X k)) : Z.Bdd U := fun i k =>
  ⟨1, Eventually.of_forall fun n => by
    have := hc_sub (Z.X n i) k (hZ n i k)
    exact ⟨Finite.of_subsingleton, Finite.card_le_one_iff_subsingleton.mpr inferInstance⟩⟩
theorem zero_top (Z : ComplexTower₂ R) (hZ : ∀ n i k, Subsingleton ((Z.X n i).X k)) (D : ℕ) : Z.Top U D := fun i k _ =>
  Eventually.of_forall fun n => hc_sub (Z.X n i) k (hZ n i k)
theorem kil_of_subsingleton (Z : ComplexTower₂ R) (hZ : ∀ n i k, Subsingleton ((Z.X n i).X k)) (k : ℕ) (b : ∀ n, R n) : Z.KillsCohomology₂ U k b := fun i =>
  Eventually.of_forall fun n x => by have := hc_sub (Z.X n i) k (hZ n i k); exact Subsingleton.elim _ _
end
set_option maxHeartbeats 400000 in
theorem cellDevissage_of_filtration (hC : T.Calc) (hF : CellFiltration.Filt) : T.CellDecomposition := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ 𝔓 _ j r ℓ w Q φ M hc hB
  obtain ⟨T, hZ, h0, hs⟩ := hF A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ 𝔓 j r ℓ w Q φ M hc
  have C := hC (fun n => MvPolynomial σ (R n)) U
  have hS := fun θ b => (C θ b).1
  have ses : ∀ c k (hk : c < r), c + 1 = k → HasStrictShortExact U (T k) (T c) ((𝒳.tw (Q ⟨c, hk⟩) (resP (φ ⟨c, hk⟩) M)).cy 𝒜 ℬ) :=
    fun c k hk e => e ▸ hs ⟨c, hk⟩
  have bd : ∀ m c, c + m = r → (T c).Bdd U := by
    intro m
    induction m with
    | zero => intro c e; subst e; exact zero_bdd U _ hZ
    | succ m ih => intro c e; exact ((hS 0 0) _ _ _ (ses c (c + 1) (by omega) rfl)).1 (ih (c + 1) (by omega)) (hB _)
  have bdr : ∀ c ≤ r, (T c).Bdd U := fun c h => bd (r - c) c (by omega)
  refine ⟨((hS 0 0) _ _ _ h0).1 (zero_bdd U _ hZ) (bdr 0 (Nat.zero_le _)), fun D hD => ?_, fun θ β c₀ hN => ?_⟩
  · have tp : ∀ m c, c + m = r → (T c).Top U D := by
      intro m
      induction m with
      | zero => intro c e; subst e; exact zero_top U _ hZ D
      | succ m ih => intro c e; exact ((hS 0 0) _ _ _ (ses c (c + 1) (by omega) rfl)).2.2.2.1 D (ih (c + 1) (by omega)) (hD _)
    exact ((hS 0 0) _ _ _ h0).2.2.2.1 D (zero_top U _ hZ D) (tp r 0 (by omega))
  · obtain ⟨hS', hTr, hRl, hT, _⟩ := C θ β
    have zn : ConeCohomologyPowerTorsion U θ β (T r) := (hT _).2.1 fun k => ⟨0, kil_of_subsingleton U _ hZ k _⟩
    have ng : ∀ m c, c + m = r → c₀.val < c → ConeCohomologyPowerTorsion U θ β (T c) := by
      intro m
      induction m with
      | zero => intro c e _; subst e; exact zn
      | succ m ih =>
        intro c e hlt
        have h1 := ((hS' _ _ _ (ses c (c + 1) (by omega) rfl)).2.2.2.2 (bdr _ (by omega)) (hB _)).2.2.1
        exact h1 (ih (c + 1) (by omega) (by omega)) (hN _ fun h => by rw [← h] at hlt; exact lt_irrefl _ hlt)
    have at0 : ConeIsogenousShift U θ β (T c₀.val) ((𝒳.tw (Q c₀) (resP (φ c₀) M)).cy 𝒜 ℬ) 0 :=
      ((hS' _ _ _ (hs c₀)).2.2.2.2 (bdr _ (by omega)) (hB _)).1 (ng (r - (c₀.val + 1)) _ (by omega) (by omega))
    have below : ∀ m c, c + m = c₀.val → ConeIsogenousShift U θ β (T c) ((𝒳.tw (Q c₀) (resP (φ c₀) M)).cy 𝒜 ℬ) 0 := by
      intro m
      induction m with
      | zero => intro c e; subst e; exact at0
      | succ m ih =>
        intro c e
        have hc' : c < r := by omega
        have h1 := ((hS' _ _ _ (ses c (c + 1) hc' rfl)).2.2.2.2 (bdr _ (by omega)) (hB _)).2.1
          (hN _ fun h => by have := congrArg Fin.val h; simp at this; omega)
        exact hTr _ _ _ 0 0 h1 (ih (c + 1) (by omega))
    exact hTr _ _ _ 0 0 (((hS' _ _ _ h0).2.2.2.2 (zero_bdd U _ hZ) (bdr 0 (Nat.zero_le _))).1 zn) (below c₀.val 0 (by omega))
end CellFiltrationAssembly
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CellFiltrationInjSurj
section
variable {A R Γ 𝒢 σ 𝔓 : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group 𝔓] {P : HeckeMonoidDatum Γ 𝒢 σ} {j : 𝔓 →* 𝒢}
  {r : ℕ} {ℓ : 𝒢 → Fin r} {w : Fin r → 𝒢} {Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ} {φ : ∀ c, (Q c).Δ →* P.Δ} (hc : Cells P j ℓ w Q φ)
include hc
theorem l_rk (h k : 𝒢) (hk : k ∈ P.K) : ℓ (h * k) = ℓ h := by
  obtain ⟨x, k', hk', e⟩ := (hc.cell h (ℓ h)).1 rfl
  exact (hc.cell _ _).2 ⟨x, k' * k, mul_mem hk' hk, by nth_rewrite 1 [e]; simp [mul_assoc]⟩
theorem cellIndex_parabolic_mul (x : 𝔓) (h : 𝒢) : ℓ (j x * h) = ℓ h := by
  obtain ⟨x', k', hk', e⟩ := (hc.cell h (ℓ h)).1 rfl
  exact (hc.cell _ _).2 ⟨x * x', k', hk', by nth_rewrite 1 [e]; simp [mul_assoc]⟩
theorem cellIndex_parabolic_mul_rep (x : 𝔓) (c : Fin r) : ℓ (j x * w c) = c := (hc.cell _ _).2 ⟨x, 1, one_mem _, by simp⟩
theorem cellIndex_iota_mul (γ : Γ) (g : 𝒢) : ℓ (P.ι γ * g) = ℓ g := by rw [← hc.iot (ℓ g) γ, cellIndex_parabolic_mul hc]
theorem phi_K (c : Fin r) (k : (Q c).Δ) (hk : (k : 𝔓) ∈ (Q c).K) : ((φ c k : P.Δ) : 𝒢) ∈ P.K := by
  rw [hc.conj]; exact (hc.lev c k).1 hk
theorem phi_val (c : Fin r) (k : (Q c).Δ) : ((φ c k : P.Δ) : 𝒢) = (w c)⁻¹ * j k * w c := hc.conj c k
end
section
variable {A R Γ 𝒢 σ 𝔓 : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group 𝔓] {P : HeckeMonoidDatum Γ 𝒢 σ} {j : 𝔓 →* 𝒢}
  {r : ℕ} {ℓ : 𝒢 → Fin r} {w : Fin r → 𝒢} {Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ} {φ : ∀ c, (Q c).Δ →* P.Δ} (hc : Cells P j ℓ w Q φ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : ProfiniteCoefficientModule A P.Δ) (i : ℕ) (c : Fin r)
def cellRestriction : IndS P F (M.q i) →ₗ[R] IndS (Q c) F ((resP (φ c) M).q i) where
  toFun f := ⟨fun x => f.1 (j x * w c), fun k hk x => by
    have e : j (x * k) * w c = (j x * w c) * ((φ c ⟨k, (Q c).le k hk⟩ : P.Δ) : 𝒢) := by
      rw [phi_val hc, map_mul]; simp [mul_assoc]
    show fm F ((M.q i).act (φ c ⟨k, (Q c).le k hk⟩)) (f.1 (j (x * k) * w c)) = f.1 (j x * w c)
    rw [e]; exact f.2 _ (phi_K hc c _ hk) _⟩
  map_add' f f' := rfl
  map_smul' a f := rfl
theorem cellRestriction_val (f : IndS P F (M.q i)) (x : 𝔓) : (cellRestriction hc F M i c f).1 x = f.1 (j x * w c) := rfl
end
section
variable {A R Γ 𝒢 σ 𝔓 : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group 𝔓] {P : HeckeMonoidDatum Γ 𝒢 σ} {j : 𝔓 →* 𝒢}
  {r : ℕ} {ℓ : 𝒢 → Fin r} {w : Fin r → 𝒢} {Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ} {φ : ∀ c, (Q c).Δ →* P.Δ} (hc : Cells P j ℓ w Q φ)
include hc
theorem t_val (c : Fin r) (a : σ) : ((P.t a : P.Δ) : 𝒢) = (w c)⁻¹ * j ((Q c).t a) * w c := by
  rw [← hc.tt c a, phi_val hc]
theorem lev' (c : Fin r) (x : 𝔓) (hx : x ∈ (Q c).K) : (w c)⁻¹ * j x * w c ∈ P.K := (hc.lev c x).1 hx
theorem ex_s (c : Fin r) (a : σ) (y' : (Q c).Δ) (hy : y' ∈ (Q c).rep a) :
    ∃ y ∈ P.rep a, ((y : 𝒢))⁻¹ * ((φ c y' : P.Δ) : 𝒢) ∈ P.K := by
  obtain ⟨q1, h1, q2, h2, e⟩ := (Q c).dc a y' hy
  obtain ⟨y, ⟨hy, hyK⟩, _⟩ := P.uniq a _ (lev' hc c q1 h1)
  refine ⟨y, hy, ?_⟩
  have : ((φ c y' : P.Δ) : 𝒢) = (w c)⁻¹ * j q1 * w c * (P.t a : 𝒢) * ((w c)⁻¹ * j q2 * w c) := by
    rw [phi_val hc, e, t_val hc c a, map_mul, map_mul]; group
  rw [this, ← mul_assoc]
  exact mul_mem hyK (lev' hc c q2 h2)
end
section
variable {Γ G σ : Type} [Group Γ] [Group G]
theorem rep_eq (P' : HeckeMonoidDatum Γ G σ) (a : σ) (z1 z2 : P'.Δ) (h1 : z1 ∈ P'.rep a) (h2 : z2 ∈ P'.rep a)
    (hK : (z1 : G)⁻¹ * z2 ∈ P'.K) : z1 = z2 := by
  obtain ⟨k1, hk1, k2, hk2, e⟩ := P'.dc a z1 h1
  have h0 : (z1 : G)⁻¹ * (k1 * P'.t a) ∈ P'.K := by
    rw [e, show (k1 * (P'.t a : G) * k2)⁻¹ * (k1 * P'.t a) = k2⁻¹ by group]; exact inv_mem hk2
  refine (P'.uniq a k1 hk1).unique ⟨h1, h0⟩ ⟨h2, ?_⟩
  rw [show (z2 : G)⁻¹ * (k1 * P'.t a) = ((z1 : G)⁻¹ * z2)⁻¹ * ((z1 : G)⁻¹ * (k1 * P'.t a)) by group]
  exact mul_mem (inv_mem hK) h0
end
section
variable {A R Γ 𝒢 σ 𝔓 : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group 𝔓] {P : HeckeMonoidDatum Γ 𝒢 σ} {j : 𝔓 →* 𝒢}
  {r : ℕ} {ℓ : 𝒢 → Fin r} {w : Fin r → 𝒢} {Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ} {φ : ∀ c, (Q c).Δ →* P.Δ} (hc : Cells P j ℓ w Q φ)
include hc
theorem s_inj (c : Fin r) (a : σ) (y1 y2 : (Q c).Δ) (h1 : y1 ∈ (Q c).rep a) (h2 : y2 ∈ (Q c).rep a) (z : P.Δ)
    (hz1 : (z : 𝒢)⁻¹ * ((φ c y1 : P.Δ) : 𝒢) ∈ P.K) (hz2 : (z : 𝒢)⁻¹ * ((φ c y2 : P.Δ) : 𝒢) ∈ P.K) : y1 = y2 := by
  refine rep_eq (Q c) a y1 y2 h1 h2 ((hc.lev c _).2 ?_)
  have := mul_mem (inv_mem hz1) hz2
  rw [phi_val hc, phi_val hc] at this
  convert this using 1
  rw [map_mul, map_inv]; group
theorem s_surj (c : Fin r) (a : σ) (x : 𝔓) (y : P.Δ) (hy : y ∈ P.rep a) (hl : ℓ (j x * w c * y) = c) :
    ∃ y' ∈ (Q c).rep a, ((y : 𝒢))⁻¹ * ((φ c y' : P.Δ) : 𝒢) ∈ P.K := by
  obtain ⟨k1, hk1, k2, hk2, e⟩ := P.dc a y hy
  have hw : ℓ (w c * (k1 * P.t a)) = c := by
    have : w c * (k1 * P.t a) = j x⁻¹ * (j x * w c * y) * k2⁻¹ := by rw [e, map_inv]; group
    rw [this, l_rk hc _ _ (inv_mem hk2), cellIndex_parabolic_mul hc]; exact hl
  obtain ⟨k', hk', hst⟩ := hc.stay c a k1 hk1 hw
  obtain ⟨y', ⟨hy', hyK⟩, _⟩ := (Q c).uniq a k' hk'
  refine ⟨y', hy', ?_⟩
  have h3 : ((φ c ⟨k', (Q c).le k' hk'⟩ * P.t a : P.Δ) : 𝒢)⁻¹ * ((φ c y' : P.Δ) : 𝒢) ∈ P.K := by
    have := lev' hc c _ (inv_mem hyK)
    convert this using 1
    rw [Submonoid.coe_mul, phi_val hc, t_val hc c, phi_val hc]
    simp only [map_inv, map_mul]; group
  have h1 : ((y : 𝒢))⁻¹ * (k1 * P.t a) ∈ P.K := by
    rw [e, show (k1 * (P.t a : 𝒢) * k2)⁻¹ * (k1 * P.t a) = k2⁻¹ by group]; exact inv_mem hk2
  rw [show ((y : 𝒢))⁻¹ * ((φ c y' : P.Δ) : 𝒢) = ((y : 𝒢)⁻¹ * (k1 * P.t a)) *
      (((φ c ⟨k', (Q c).le k' hk'⟩ * P.t a : P.Δ) : 𝒢)⁻¹ * (k1 * P.t a))⁻¹ *
      (((φ c ⟨k', (Q c).le k' hk'⟩ * P.t a : P.Δ) : 𝒢)⁻¹ * ((φ c y' : P.Δ) : 𝒢)) by group]
  exact mul_mem (mul_mem h1 (inv_mem hst)) h3
end
end CellFiltrationInjSurj
end Classicality
end
end
