import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace DeRhamInducedPairPreparation
set_option linter.dupNamespace false

structure DeRhamInducedTensorData (p n : ℕ) [Fact p.Prime] (I : Type) where
  N : ℕ
  m : ℕ
  d : ℕ
  n₀ : ℕ
  m₀ : ℕ
  ρ : Rep N (Ol p)
  B : Rep N (Ol p)
  A : Rep m (Ol p)
  X : Rep d (Ol p)
  eN : Fin N ≃ I × Fin (n * d)
  μρ : HodgeTateWeightFamily p
  μB : HodgeTateWeightFamily p
  νA : HodgeTateWeightFamily p
  νX : HodgeTateWeightFamily p
  eB : ℤ
  u : ℤ
  Yp : Fld

structure PreS {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (Y' : Fld) (r : Rep n (Ol p)) (L₂ M₂ : Fld)
    [NumberField L₂] [NumberField M₂] {I : Type} [Fintype I] (σ : I → G) (κ : ℤ) {J : Type} {e : J → ℕ}
    (τ : ∀ l, Rep (e l) (Ol p)) (P : DeRhamInducedTensorData p n I) : Prop where
  n1 : 1 < P.N
  m2 : 2 * P.N + 1 < P.m
  mr : n * P.d + 1 < P.m
  mτ : ∀ l, e l * P.d + 1 < P.m
  av : IsAvoidField L₂ P.Yp
  yle : Y' ≤ P.Yp
  rep : IsRep (Gal L₂) P.ρ
  unr : AutomorphyLifting.UnrAe L₂ P.ρ
  dr : DrW L₂ P.μρ P.ρ
  card : ∀ j, (P.μρ j).card = P.N
  autB : ∃ π : Cusp L₂ (Fin P.N), IsAttachedToUnitaryCuspForm False L₂ ι P.eB P.μB P.B π
  drB : DrW L₂ P.μB P.B
  secondBlockPure : IsPureOverP ι L₂ P.eB P.B
  span : RegularElementsSpan₂ L₂ P.ρ P.B
  mon : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → MonEq L₂ Q P.ρ P.B ∧ IsGenericAfterTensoring ι L₂ Q P.B
  sd : ∃ α : Cusp L₂ (Fin P.m), IsInitialAutomorphicRep True L₂ ι (AutomorphyLifting.E.hf (P.N * P.m) - P.eB) P.νA P.A α
  cong : Cong L₂ (tn P.ρ P.A) (tn P.B P.A)
  nod : ∀ j, (multisetSumset (P.μρ j) (P.νA j)).Nodup ∧ (multisetSumset (P.μB j) (P.νA j)).Nodup
  st : ∃ h : P.N * P.m = P.n₀ * P.m₀, StBase (h ▸ tn P.B P.A) (h ▸ tn P.ρ P.A)
  repX : IsRep (Gal M₂) P.X
  ind : IsInducedInBasis L₂ M₂ σ P.eN (tn r P.X) P.ρ
  wρ : P.μρ = inducedWeights σ fun j => multisetSumset (μ j) (P.νX j)
  autX : ∃ α : Cusp M₂ (Fin P.d), Aut M₂ ι P.u P.νX P.X α
  drX : DrW M₂ P.νX P.X
  strX : IsStronglyCyclotomicIrreducible M₂ P.X
  freeXr : TensorPreservesIrreducible M₂ P.X r
  freeX : ∀ l, TensorPreservesIrreducible M₂ P.X (τ l)
  gap : Gap κ fun j => multisetSumset (P.νX j) (P.νA j)
  nodup_weights_tensor : ∀ j, (multisetSumset (P.νX j) (P.νA j)).Nodup

abbrev InductionIndex {p n : ℕ} [Fact p.Prime] (D : DeRhamFrameParameters p n) : Type := Fin D.c × Fin (2 * (D.c * D.rk))

def UpTo {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n) (M₁ M L₂ Yp : Fld)
    (σ₁ : Fin D.c → G) (σ₂ : Fin (2 * (D.c * D.rk)) → G) : Prop :=
  ∀ (Y'' L₃ : Fld) [NumberField (M₁ ⊔ L₃ : Fld)] [NumberField (M ⊔ L₃ : Fld)], Yp ≤ Y'' → Ext L₂ L₃ Y'' →
    ∃ σ₁' σ₂', RepresentativesMovedUp M₁ M σ₁ σ₁' σ₂ σ₂' ∧ Frame ι K Y r D L₃ (M₁ ⊔ L₃) (M ⊔ L₃) σ₁' σ₂'

def OneFillerPreparation : Prop := In → FrUp → DeRhamAuxiliaryInduction → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n) (L M₁ M : Fld) [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G)
  (σ₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)),
  DeRhamRepHypotheses K Y μ r → Frame ι K Y r D L M₁ M σ₁ σ₂ → IsAvoidField L Y' →
  (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l) ∧ ∃ ν, DrW M ν (τ l)) →
  ∃ (L₂ : Fld) (_ : NumberField L₂) (_ : NumberField (M₁ ⊔ L₂ : Fld)) (_ : NumberField (M ⊔ L₂ : Fld))
    (σ₁₂ : Fin D.c → G) (σ₂₂ : Fin (2 * (D.c * D.rk)) → G) (P : DeRhamInducedTensorData p n (InductionIndex D)),
    Ext L L₂ Y' ∧ RepresentativesMovedUp M₁ M σ₁ σ₁₂ σ₂ σ₂₂ ∧ Frame ι K Y r D L₂ (M₁ ⊔ L₂) (M ⊔ L₂) σ₁₂ σ₂₂ ∧
    PreS ι μ Y' r L₂ (M ⊔ L₂) (prG σ₁₂ σ₂₂) κ τ P ∧ UpTo ι K Y r D M₁ M L₂ P.Yp σ₁ σ₂

def FillerAutomorphicFree : Prop := In → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (K M Y' : Fld) (r : Rep n (Ol p))
  (L₂ M₂ M₃ : Fld) [NumberField L₂] [NumberField M₂] [NumberField M₃] (I : Type) [Fintype I] (σ : I → G) (κ : ℤ)
  (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (P : DeRhamInducedTensorData p n I), PreS ι μ Y' r L₂ M₂ σ κ τ P →
  Fd L₂ → Fd M₂ → Fd M₃ → L₂ ≤ M₂ → M₂ ≤ M₃ → K ≤ M₂ → M ≤ M₂ → IsRep (Gal K) r → (∀ l, IsRep (Gal M) (τ l)) →
  ∃ α : Cusp M₃ (Fin (P.d * P.m)), Aut M₃ ι (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) (fun j => multisetSumset (P.νX j) (P.νA j))
    (tn P.X P.A) α ∧ IsStronglyCyclotomicIrreducible M₃ (tn P.X P.A) ∧ TensorPreservesIrreducible M₃ (tn P.X P.A) r ∧ ∀ l, TensorPreservesIrreducible M₃ (tn P.X P.A) (τ l)

def DeRhamAuxiliaryFormFromTensorForm : Prop := In → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
  (D : DeRhamFrameParameters p n) (L₂ M₁ M : Fld) [NumberField M₁] [NumberField M] [NumberField L₂] [NumberField (M₁ ⊔ L₂ : Fld)]
  [NumberField (M ⊔ L₂ : Fld)] (σ₁₂ : Fin D.c → G) (σ₂₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ)
  (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (P : DeRhamInducedTensorData p n (InductionIndex D)) (L₃ : Fld) [NumberField L₃]
  [NumberField (M₁ ⊔ L₃ : Fld)] [NumberField (M ⊔ L₃ : Fld)] (σ₁₃ : Fin D.c → G) (σ₂₃ : Fin (2 * (D.c * D.rk)) → G)
  (e' : ℤ) (Ψ : Cusp L₃ (Fin (P.N * P.m))) (α : Cusp (M ⊔ L₃ : Fld) (Fin (P.d * P.m))), DeRhamRepHypotheses K Y μ r →
  Frame ι K Y r D L₂ (M₁ ⊔ L₂) (M ⊔ L₂) σ₁₂ σ₂₂ → PreS ι μ Y' r L₂ (M ⊔ L₂) (prG σ₁₂ σ₂₂) κ τ P →
  Ext L₂ L₃ P.Yp → RepresentativesMovedUp M₁ M σ₁₂ σ₁₃ σ₂₂ σ₂₃ → Frame ι K Y r D L₃ (M₁ ⊔ L₃) (M ⊔ L₃) σ₁₃ σ₂₃ →
  IsAttachedToUnitaryCuspForm False L₃ ι e' (fun j => multisetSumset (P.μρ j) (P.νA j)) (tn P.ρ P.A) Ψ →
  Aut (M ⊔ L₃) ι (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) (fun j => multisetSumset (P.νX j) (P.νA j)) (tn P.X P.A) α →
  IsStronglyCyclotomicIrreducible (M ⊔ L₃) (tn P.X P.A) → TensorPreservesIrreducible (M ⊔ L₃) (tn P.X P.A) r →
  ∃ w : ℤ, IsDeRhamAutomorphicFiller ι r μ (M ⊔ L₃) (prG σ₁₃ σ₂₃) (tn P.X P.A) (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) w
    (fun j => multisetSumset (P.νX j) (P.νA j))

end DeRhamInducedPairPreparation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open RegularReciprocity (W0)
namespace DeRhamOneFillerReduction
open DeRhamInducedPairPreparation

def DeRhamFrameFromTensorForm : Prop := In → FrUp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n) (L M₁ M : Fld) [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G)
  (σ₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (L₂ : Fld) [NumberField L₂] [NumberField (M₁ ⊔ L₂ : Fld)] [NumberField (M ⊔ L₂ : Fld)] (σ₁₂ : Fin D.c → G)
  (σ₂₂ : Fin (2 * (D.c * D.rk)) → G) (P : DeRhamInducedTensorData p n (InductionIndex D)), DeRhamRepHypotheses K Y μ r → Frame ι K Y r D L M₁ M σ₁ σ₂ → IsAvoidField L Y' →
  (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l) ∧ ∃ ν, DrW M ν (τ l)) → Ext L L₂ Y' → RepresentativesMovedUp M₁ M σ₁ σ₁₂ σ₂ σ₂₂ →
  Frame ι K Y r D L₂ (M₁ ⊔ L₂) (M ⊔ L₂) σ₁₂ σ₂₂ → DeRhamInducedPairPreparation.PreS ι μ Y' r L₂ (M ⊔ L₂) (prG σ₁₂ σ₂₂) κ τ P →
  UpTo ι K Y r D M₁ M L₂ P.Yp σ₁ σ₂ → ∀ (L₃ : Fld) [NumberField L₃] (e' : ℤ) (Ψ : Cusp L₃ (Fin (P.N * P.m))),
  Ext L₂ L₃ P.Yp → IsAttachedToUnitaryCuspForm False L₃ ι e' (fun j => multisetSumset (P.μρ j) (P.νA j)) (tn P.ρ P.A) Ψ →
  ∃ (_ : NumberField (M₁ ⊔ L₃ : Fld)) (_ : NumberField (M ⊔ L₃ : Fld)) (σ₁₃ : Fin D.c → G)
    (σ₂₃ : Fin (2 * (D.c * D.rk)) → G) (a : ℕ) (A : Rep a (Ol p)) (u w : ℤ) (ν : HodgeTateWeightFamily p),
    Ext L L₃ Y' ∧ RepresentativesMovedUp M₁ M σ₁ σ₁₃ σ₂ σ₂₃ ∧ Frame ι K Y r D L₃ (M₁ ⊔ L₃) (M ⊔ L₃) σ₁₃ σ₂₃ ∧
    IsDeRhamAutomorphicFiller ι r μ (M ⊔ L₃) (prG σ₁₃ σ₂₃) A u w ν ∧ Gap κ ν ∧ ∀ l, TensorPreservesIrreducible (M ⊔ L₃) A (τ l)

theorem mv_tr {c c₂ : ℕ} {M₁ M : Fld} {σ₁ σ₁' σ₁'' : Fin c → G} {σ₂ σ₂' σ₂'' : Fin c₂ → G}
    (h : RepresentativesMovedUp M₁ M σ₁ σ₁' σ₂ σ₂') (h' : RepresentativesMovedUp M₁ M σ₁ σ₁'' σ₂ σ₂'') : RepresentativesMovedUp M₁ M σ₁' σ₁'' σ₂' σ₂'' := by
  refine ⟨fun i => ?_, fun x => ?_⟩
  · have := mul_mem (inv_mem (h.1 i)) (h'.1 i)
    simpa [mul_assoc] using this
  · have := mul_mem (inv_mem (h.2 x)) (h'.2 x)
    simpa [mul_assoc] using this

theorem one_of (h1 : OneFillerPreparation) (h2 : DeRhamFrameFromTensorForm) : OneOf := by
  intro hin fu xl p n _ ι K Y Y' μ r D L M₁ M _ _ σ₁ σ₂ κ J _ e τ hr fr av ht
  obtain ⟨L₂, _, _, _, σ₁₂, σ₂₂, P, hE, hmv, fr₂, ps, up⟩ :=
    h1 hin fu xl p n ι K Y Y' μ r D L M₁ M σ₁ σ₂ κ J e τ hr fr av ht
  obtain ⟨π, hπ⟩ := ps.autB
  obtain ⟨α, hα⟩ := ps.sd
  obtain ⟨hh, hst⟩ := ps.st
  obtain ⟨L₃, _, e', Ψ, hE₃, hΨ⟩ := hin.pts p P.N P.m P.n₀ P.m₀ ι L₂ P.Yp P.μρ P.μB P.νA P.eB P.ρ P.B P.A π α hh
    ps.n1 ps.m2 fr₂.fl1.fdL fr₂.fl1.mu ps.av ps.rep ps.unr ps.dr ps.card hπ ps.drB ps.secondBlockPure ps.span ps.mon hα ps.cong
    ps.nod hst
  obtain ⟨_, _, σ₁₃, σ₂₃, a, A, u, w, ν, hE', hmv', fr₃, fil, gap, free⟩ :=
    h2 hin fu p n ι K Y Y' μ r D L M₁ M σ₁ σ₂ κ J e τ L₂ σ₁₂ σ₂₂ P hr fr av ht hE hmv fr₂ ps up L₃ e' Ψ hE₃ hΨ
  exact ⟨L₃, ‹_›, ‹_›, σ₁₃, σ₂₃, a, A, u, w, ν, hE', hmv', fr₃, fil, gap, free⟩

end DeRhamOneFillerReduction
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open RegularReciprocity (W0)
namespace DeRhamFillerFrameAssembly
open DeRhamInducedPairPreparation DeRhamOneFillerReduction

theorem oneFillerConclusion_of_parts (h1 : FillerAutomorphicFree) (h2 : DeRhamAuxiliaryFormFromTensorForm) : DeRhamFrameFromTensorForm := by
  intro hin fu p n _ ι K Y Y' μ r D L M₁ M _ _ σ₁ σ₂ κ J _ e τ L₂ _ _ _ σ₁₂ σ₂₂ P hr fr av ht hE hmv fr₂ ps up
    L₃ _ e' Ψ hE₃ hΨ
  have kit := hin.old.sharedTransfer.avoidFieldsTransfer
  have hle : L₂ ≤ L₃ := kit.2.2.2.1 _ _ _ hE₃
  have hEL : Ext L L₃ Y' := kit.2.1 L L₂ L₃ Y' P.Yp hE hE₃ ps.yle
  have : FiniteDimensional ℚ (M ⊔ L₃ : Fld) := inferInstance
  have : FiniteDimensional ℚ (M₁ ⊔ L₃ : Fld) := inferInstance
  let _ : NumberField (M ⊔ L₃ : Fld) := CharactersWithLocalConditions.nf _
  let _ : NumberField (M₁ ⊔ L₃ : Fld) := CharactersWithLocalConditions.nf _
  obtain ⟨σ₁₃, σ₂₃, hmv₃, fr₃⟩ := up P.Yp L₃ le_rfl hE₃
  have hM : (M ⊔ L₂ : Fld) ≤ M ⊔ L₃ := sup_le_sup_left hle M
  have hKM : K ≤ (M ⊔ L₂ : Fld) := le_trans (kit.2.2.2.1 _ _ _ fr.extM) le_sup_left
  obtain ⟨α, hα, hstr, hfr, hft⟩ := h1 hin p n ι μ K M Y' r L₂ (M ⊔ L₂) (M ⊔ L₃) (InductionIndex D) (prG σ₁₂ σ₂₂) κ J e τ P ps
    fr₂.fl1.fdL fr₂.fl2.fdM fr₃.fl2.fdM le_sup_right hM hKM le_sup_left hr.rep (fun l => (ht l).1)
  obtain ⟨w, fil⟩ := h2 hin p n ι K Y Y' μ r D L₂ M₁ M σ₁₂ σ₂₂ κ J e τ P L₃ σ₁₃ σ₂₃ e' Ψ α hr fr₂ ps hE₃
    (mv_tr hmv hmv₃) fr₃ hΨ hα hstr hfr
  exact ⟨‹_›, ‹_›, σ₁₃, σ₂₃, _, _, _, w, _, hEL, hmv₃, fr₃, fil, ps.gap, hft⟩

end DeRhamFillerFrameAssembly
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW StBase)
open RegularReciprocity (W0)
namespace DeRhamFillerAutomorphy
open DeRhamInducedPairPreparation

theorem d_pos {p n : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (P : DeRhamInducedTensorData p n I) (h : 1 < P.N) : 0 < P.d ∧ P.d ≤ n * P.d := by
  have e := Fintype.card_congr P.eN
  simp only [Fintype.card_fin, Fintype.card_prod] at e
  rcases Nat.eq_zero_or_pos n with h1 | h1
  · have : Fintype.card I * (n * P.d) = 0 := by simp [h1]
    omega
  rcases Nat.eq_zero_or_pos P.d with h0 | h0
  · rw [h0, Nat.mul_zero, Nat.mul_zero] at e
    omega
  · exact ⟨h0, Nat.le_mul_of_pos_left _ h1⟩

theorem fillerAutomorphicFree_holds : FillerAutomorphicFree := by
  intro hin p n _ ι μ K M Y' r L₂ M₂ M₃ _ _ _ I _ σ₂ κ J _ e τ P ps fL₂ fM₂ fM₃ hLM hMM hKM hMM' hr hτ
  have jd1 := hin.old.sharedTransfer.jd1 hin.old.sharedTransfer.jd0
  have spanT := hin.old.sharedTransfer.spanT
  obtain ⟨αA, sd⟩ := ps.sd
  have rA : IsRep (Gal L₂) P.A := sd.aut.att.1
  have m0 : 0 < P.m := by have := ps.m2; omega
  have d0 : 0 < P.d := (d_pos P ps.n1).1
  have dle : P.d ≤ n * P.d := (d_pos P ps.n1).2
  have fdL : FiniteDimensional ℚ L₂ := inferInstance
  have big : ∀ N : Fld, M₃ ≤ N → FiniteDimensional ℚ N → HasBigAdjointImage N P.A := fun N hN fN =>
    ((jd1 p P.m P.m L₂ P.A P.A fdL rA rA sd.big).2.2.2 N ((hLM.trans hMM).trans hN) fN).2
  have repA : ∀ N : Fld, M₃ ≤ N → IsRep (Gal N) P.A := fun N hN => rA.mono (Gal_anti ((hLM.trans hMM).trans hN))
  have repX : ∀ N : Fld, M₃ ≤ N → IsRep (Gal N) P.X := fun N hN => ps.repX.mono (Gal_anti (hMM.trans hN))
  have repr : ∀ N : Fld, M₃ ≤ N → IsRep (Gal N) r := fun N hN => hr.mono (Gal_anti ((hKM.trans hMM).trans hN))
  have repτ : ∀ l, ∀ N : Fld, M₃ ≤ N → IsRep (Gal N) (τ l) := fun l N hN =>
    (hτ l).mono (Gal_anti ((hMM'.trans hMM).trans hN))
  have irrXA : ∀ N : Fld, M₃ ≤ N → FiniteDimensional ℚ N → IsIrreducibleOnCyclotomicTower N (tn P.X P.A) := fun N hN fN =>
    (spanT p P.m P.d N P.A P.X P.X m0 fN (repA N hN) (repX N hN) (repX N hN)).1
      ((jd1 p P.m P.d N P.A P.X fN (repA N hN) (repX N hN) (big N hN fN)).1 (by have := ps.mr; omega))
      (ps.strX N (hMM.trans hN) fN)
  have free : ∀ (k : ℕ) (ρ : Rep k (Ol p)), (∀ N : Fld, M₃ ≤ N → IsRep (Gal N) ρ) → k * P.d + 1 < P.m →
      TensorPreservesIrreducible M₂ P.X ρ → TensorPreservesIrreducible M₃ (tn P.X P.A) ρ := fun k ρ hρ hk hf N hN fN hi =>
    TensorAssocIrreducibility.irreducible_tensor_assoc N ρ P.X P.A
      ((spanT p P.m (k * P.d) N P.A (tn ρ P.X) (tn ρ P.X) m0 fN (repA N hN) (PolarisedDeformation.ka.isRep_tensorRep (hρ N hN) (repX N hN))
        (PolarisedDeformation.ka.isRep_tensorRep (hρ N hN) (repX N hN))).1
        ((jd1 p P.m (k * P.d) N P.A (tn ρ P.X) fN (repA N hN) (PolarisedDeformation.ka.isRep_tensorRep (hρ N hN) (repX N hN))
          (big N hN fN)).1 hk)
        (hf N (hMM.trans hN) fN hi))
  have fM : FiniteDimensional ℚ M₃ := inferInstance
  have irr : ∀ (k : ℕ) (ρ : Rep k (Ol p)), IsRep (Gal M₃) ρ → IsIrreducibleOnCyclotomicTower M₃ ρ → Irr (Gal M₃) (gen ρ) := fun k ρ hρ hi =>
    (spanT p P.m k M₃ P.A ρ ρ m0 fM (repA M₃ le_rfl) hρ hρ).2.2.2 hi
  obtain ⟨αX, hαX⟩ := ps.autX
  obtain ⟨αX', hαX', sX⟩ := hin.old.sharedTransfer.bc p P.d ι M₂ M₃ P.u P.νX P.X αX d0 fM₂ fM₃ hMM hαX
    (irr _ _ (repX M₃ le_rfl) (ps.strX M₃ hMM fM))
  obtain ⟨αA', hαA', sA⟩ := hin.old.sharedTransfer.bc p P.m ι L₂ M₃ _ P.νA P.A αA m0 fL₂ fM₃ (hLM.trans hMM) sd.aut
    (irr _ _ (repA M₃ le_rfl) (jd1 p P.m P.m M₃ P.A P.A fM (repA M₃ le_rfl) (repA M₃ le_rfl) (big M₃ le_rfl fM)).2.2.1)
  obtain ⟨Φ, hΦ, sΦ⟩ := hin.old.sharedTransfer.tensorProductTransfer₂ p P.d P.m ι M₃ _ _ P.νX P.νA P.X P.A αX' αA' d0 m0 fM₃ hαX' hαA' ps.nodup_weights_tensor
    (irr _ _ (PolarisedDeformation.ka.isRep_tensorRep (repX M₃ le_rfl) (repA M₃ le_rfl)) (irrXA M₃ le_rfl fM))
  refine ⟨Φ, hΦ, irrXA,
    free n r repr ps.mr ps.freeXr, fun l => free (e l) (τ l) (repτ l) (ps.mτ l) (ps.freeX l)⟩

end DeRhamFillerAutomorphy
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace DeRhamUninductionHyp
open DeRhamInducedPairPreparation

structure Hy {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (D : DeRhamFrameParameters p n) (L₂ M₁ M : Fld) [NumberField M₁] [NumberField M] [NumberField L₂] [NumberField (M₁ ⊔ L₂ : Fld)]
    [NumberField (M ⊔ L₂ : Fld)] (σ₁₂ : Fin D.c → G) (σ₂₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ)
    {J : Type} {e : J → ℕ} (τ : ∀ l, Rep (e l) (Ol p)) (P : DeRhamInducedTensorData p n (InductionIndex D)) (L₃ : Fld) [NumberField L₃]
    [NumberField (M₁ ⊔ L₃ : Fld)] [NumberField (M ⊔ L₃ : Fld)] (σ₁₃ : Fin D.c → G)
    (σ₂₃ : Fin (2 * (D.c * D.rk)) → G) (e' : ℤ) (Ψ : Cusp L₃ (Fin (P.N * P.m)))
    (α : Cusp (M ⊔ L₃ : Fld) (Fin (P.d * P.m))) : Prop where
  i : In
  hr : DeRhamRepHypotheses K Y μ r
  f₂ : Frame ι K Y r D L₂ (M₁ ⊔ L₂) (M ⊔ L₂) σ₁₂ σ₂₂
  ps : DeRhamInducedPairPreparation.PreS ι μ Y' r L₂ (M ⊔ L₂) (prG σ₁₂ σ₂₂) κ τ P
  ext : Ext L₂ L₃ P.Yp
  mv : RepresentativesMovedUp M₁ M σ₁₂ σ₁₃ σ₂₂ σ₂₃
  f₃ : Frame ι K Y r D L₃ (M₁ ⊔ L₃) (M ⊔ L₃) σ₁₃ σ₂₃
  aΨ : IsAttachedToUnitaryCuspForm False L₃ ι e' (fun j => multisetSumset (P.μρ j) (P.νA j)) (tn P.ρ P.A) Ψ
  aα : Aut (M ⊔ L₃) ι (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) (fun j => multisetSumset (P.νX j) (P.νA j)) (tn P.X P.A) α
  str : IsStronglyCyclotomicIrreducible (M ⊔ L₃) (tn P.X P.A)
  fr : TensorPreservesIrreducible (M ⊔ L₃) (tn P.X P.A) r

end DeRhamUninductionHyp
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace DeRhamUninduction
open DeRhamInducedPairPreparation
open DeRhamUninductionHyp

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y Y' : Fld} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {D : DeRhamFrameParameters p n}
  {L₂ M₁ M : Fld} [NumberField M₁] [NumberField M] [NumberField L₂] [NumberField (M₁ ⊔ L₂ : Fld)]
  [NumberField (M ⊔ L₂ : Fld)] {σ₁₂ : Fin D.c → G} {σ₂₂ : Fin (2 * (D.c * D.rk)) → G} {κ : ℤ} {J : Type} {e : J → ℕ}
  {τ : ∀ l, Rep (e l) (Ol p)} {P : DeRhamInducedTensorData p n (InductionIndex D)} {L₃ : Fld} [NumberField L₃] [NumberField (M₁ ⊔ L₃ : Fld)]
  [NumberField (M ⊔ L₃ : Fld)] {σ₁₃ : Fin D.c → G} {σ₂₃ : Fin (2 * (D.c * D.rk)) → G} {e' : ℤ}
  {Ψ : Cusp L₃ (Fin (P.N * P.m))} {α : Cusp (M ⊔ L₃ : Fld) (Fin (P.d * P.m))}

theorem d_pos (ps : DeRhamInducedPairPreparation.PreS ι μ Y' r L₂ (M ⊔ L₂) (prG σ₁₂ σ₂₂) κ τ P) : 0 < P.d := by
  rcases Nat.eq_zero_or_pos P.d with h0 | h0
  · have := Fintype.card_congr P.eN
    have h1 := ps.n1
    simp [h0] at this
    omega
  · exact h0

theorem un (H : Hy ι K Y Y' μ r D L₂ M₁ M σ₁₂ σ₂₂ κ τ P L₃ σ₁₃ σ₂₃ e' Ψ α) :
    ∃ β : W0.C (M ⊔ L₃ : Fld), RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {β} e' (gen (tn r (tn P.X P.A))) ∧
      ∀ j : Qb →+* Ql p, ∑ x, W0.inf β ((ι.toRingHom.comp j).comp (prG σ₁₃ σ₂₃ x : Qb →+* Qb)) =
        (multisetSumset (P.μρ j) (P.νA j)).map fun a : ℤ => (e' : ℂ) / 2 - (a : ℂ) := by
  have T := H.i.old.sharedTransfer
  have B := T.win.basic
  have ps := H.ps
  have fl₂ := H.f₂.fl2
  have fl₃ := H.f₃.fl2
  have fL₂ : FiniteDimensional ℚ L₂ := fl₂.fdL.1.fd
  have fM₂ : FiniteDimensional ℚ (M ⊔ L₂ : Fld) := fl₂.fdM.1.fd
  have fL₃ : FiniteDimensional ℚ L₃ := fl₃.fdL.1.fd
  have fM₃ : FiniteDimensional ℚ (M ⊔ L₃ : Fld) := fl₃.fdM.1.fd
  have hK₂ : K ≤ L₂ := InducedTensorReindex.chain_le H.f₂.extL.chain
  have hKM₃ : K ≤ M ⊔ L₃ := InducedTensorReindex.chain_le H.f₃.extM.chain
  have h₂₃ : L₂ ≤ L₃ := InducedTensorReindex.chain_le H.ext.chain
  have hM₂ : L₂ ≤ M ⊔ L₂ := le_sup_right
  have hd := d_pos ps
  have hm : 0 < P.m := by have := ps.m2; omega
  have hNm : 0 < P.N * P.m := Nat.mul_pos (by have := ps.n1; omega) hm
  have hn : 0 < n * (P.d * P.m) := Nat.mul_pos (by have := H.hr.one; omega) (Nat.mul_pos hd hm)
  have rK := H.hr.rep
  have rA : IsRep (Gal L₂) P.A := by obtain ⟨a, ha⟩ := ps.sd; exact ha.aut.att.1
  have rZ : IsRep (Gal (M ⊔ L₂)) (tn r P.X) :=
    InducedTensorReindex.isRep_tensor T fM₂ (InducedTensorReindex.rep_res T rK (hK₂.trans hM₂)) ps.repX
  have rZA : IsRep (Gal (M ⊔ L₂)) (tn (tn r P.X) P.A) := InducedTensorReindex.isRep_tensor T fM₂ rZ (InducedTensorReindex.rep_res T rA hM₂)
  have rρA : IsRep (Gal L₂) (tn P.ρ P.A) := InducedTensorReindex.isRep_tensor T fL₂ ps.rep rA
  have iL := H.i.old.indL B T.win.hodge T.brG T.relT p P.N (n * P.d) L₂ (M ⊔ L₂) (InductionIndex D) (prG σ₁₂ σ₂₂) D.B₀ P.eN
    (tn r P.X) fl₂ rZ
  have ind₂ := (iL.2 P.ρ ps.ind ps.rep).2.2.2.1 P.m P.A rA
  have gsup₂ : Gal (M ⊔ L₂) = Gal M ⊓ Gal L₂ := (B.gal.1 M L₂).2.1
  have hy : ∀ i, prG σ₁₃ σ₂₃ i ∈ Gal L₃ ∧ (prG σ₁₂ σ₂₂ i)⁻¹ * prG σ₁₃ σ₂₃ i ∈ Gal (M ⊔ L₂) := fun i => by
    refine ⟨fl₃.cosetRepresentatives.1 i, ?_⟩
    rw [gsup₂]
    exact ⟨H.mv.2 i, (Gal L₂).mul_mem ((Gal L₂).inv_mem (fl₂.cosetRepresentatives.1 i)) (InducedTensorReindex.gal_anti T h₂₃ (fl₃.cosetRepresentatives.1 i))⟩
  have rZA' := ((T.brG p _ _ fM₂).1 _).1.mp rZA
  have rρA' := ((T.brG p _ _ fL₂).1 _).1.mp rρA
  have ai := (B.ind p (n * P.d * P.m) L₂ (M ⊔ L₂) (InductionIndex D) (prG σ₁₂ σ₂₂) (gen (tn (tn r P.X) P.A)) fM₂ hM₂ rZA').2
    (P.N * P.m) (gen (tn P.ρ P.A)) rρA' ind₂
  have ind₃ := ai.2.2.2.2.2.2 L₃ (prG σ₁₃ σ₂₃) h₂₃ hy
  have eqF : L₃ ⊔ (M ⊔ L₂) = M ⊔ L₃ := by
    rw [sup_comm, sup_assoc, sup_eq_right.mpr h₂₃]
  rw [eqF] at ind₃
  have ind₃' := InducedTensorReindex.isInd_reindex (InducedTensorReindex.asE n P.d P.m) (InducedTensorReindex.gen_tn_assoc_eq_reindex r P.X P.A) ind₃
  let ε : Fin (Fintype.card (InductionIndex D)) ≃ InductionIndex D := (Fintype.equivFin (InductionIndex D)).symm
  have ind₄ := InducedRepEquiv.isInd_equiv ε ind₃'
  have rσ : IsRep (Gal (M ⊔ L₃)) (tn r (tn P.X P.A)) :=
    InducedTensorReindex.isRep_tensor T fM₃ (InducedTensorReindex.rep_res T rK hKM₃) H.aα.att.1
  have irrH : IsIrreducibleOnCyclotomicTower (M ⊔ L₃) (tn r (tn P.X P.A)) :=
    H.fr (M ⊔ L₃) le_rfl fM₃ (H.hr.irr _ hKM₃ fM₃ H.f₃.extM.disj)
  have brN := T.brG p (n * (P.d * P.m)) (M ⊔ L₃) fM₃
  have rσ' := (brN.1 _).1.mp rσ
  have irrσ : RegularReciprocity.St.Irr (M ⊔ L₃) (gen (tn r (tn P.X P.A))) :=
    IrreducibleDescentStep.irr_of_irrInf (((brN.1 _).2.2.2.2.1 hn rσ).mp irrH)
  have niceL₃ := CharacterWeightRegularity.nice_of_fd T fl₃.fdL
  have niceM₃ := CharacterWeightRegularity.nice_of_fd T fl₃.fdM
  obtain ⟨-, bA⟩ := T.brA T.win.laws p (P.N * P.m) ι L₃ niceL₃
  obtain ⟨-, -, hinf, -, hatt⟩ := bA Ψ hNm H.aΨ.uni
  have att := (hatt e' (tn P.ρ P.A)).mp H.aΨ.att
  have wt : RegularReciprocity.World.WtI (W := W0) ι {RegularReciprocity.ofUnitaryCuspForm Ψ hNm H.aΨ.uni} e' (fun j => multisetSumset (P.μρ j) (P.νA j)) := fun j => by
    simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind]
    rw [← hinf, H.aΨ.inf j]
  have brL := T.brG p (P.N * P.m) L₃ fL₃
  have st : RegularReciprocity.Stable (Gal L₃) (M ⊔ L₃) := (((T.brG p 1 L₃ fL₃).2.2.2.1 (M ⊔ L₃)).1.1 fl₃.gal).2
  obtain ⟨β, mt, -, hsum, -⟩ := H.i.old.unind p ι False H.i.old.gal L₃ (M ⊔ L₃) (P.N * P.m) (n * (P.d * P.m))
    (Fintype.card (InductionIndex D)) (prG σ₁₃ σ₂₃ ∘ ε)
    (gen (tn r (tn P.X P.A))) (gen (tn P.ρ P.A)) (RegularReciprocity.ofUnitaryCuspForm Ψ hNm H.aΨ.uni) e' niceL₃ niceM₃ le_sup_right st rσ' irrσ
    ((brL.1 _).1.mp att.1) ((brL.1 _).2.1.mp att.2.1) ind₄ att.2.2 (CharacterWeightRegularity.alg_of_wt wt)
    (CharacterWeightRegularity.reg_of_wt wt H.aΨ.reg) (fun h => h.elim)
  refine ⟨β, mt, fun j => ?_⟩
  rw [← Equiv.sum_comp ε (fun x => W0.inf β ((ι.toRingHom.comp j).comp (prG σ₁₃ σ₂₃ x : Qb →+* Qb)))]
  have h := hsum (ι.toRingHom.comp j)
  simp only [Function.comp_apply] at h
  rw [h]
  have := wt j
  simpa [RegularReciprocity.World.isobaricInfinityType] using this

end DeRhamUninduction
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace DeRhamUninducedRegular
open DeRhamInducedPairPreparation
open DeRhamUninductionHyp

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y Y' : Fld} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {D : DeRhamFrameParameters p n}
  {L₂ M₁ M : Fld} [NumberField M₁] [NumberField M] [NumberField L₂] [NumberField (M₁ ⊔ L₂ : Fld)]
  [NumberField (M ⊔ L₂ : Fld)] {σ₁₂ : Fin D.c → G} {σ₂₂ : Fin (2 * (D.c * D.rk)) → G} {κ : ℤ} {J : Type} {e : J → ℕ}
  {τ : ∀ l, Rep (e l) (Ol p)} {P : DeRhamInducedTensorData p n (InductionIndex D)} {L₃ : Fld} [NumberField L₃] [NumberField (M₁ ⊔ L₃ : Fld)]
  [NumberField (M ⊔ L₃ : Fld)] {σ₁₃ : Fin D.c → G} {σ₂₃ : Fin (2 * (D.c * D.rk)) → G} {e' : ℤ}
  {Ψ : Cusp L₃ (Fin (P.N * P.m))} {α : Cusp (M ⊔ L₃ : Fld) (Fin (P.d * P.m))}

theorem ar (H : Hy ι K Y Y' μ r D L₂ M₁ M σ₁₂ σ₂₂ κ τ P L₃ σ₁₃ σ₂₃ e' Ψ α) (β : W0.C (M ⊔ L₃ : Fld))
    (hs : ∀ j : Qb →+* Ql p, ∑ x, W0.inf β ((ι.toRingHom.comp j).comp (prG σ₁₃ σ₂₃ x : Qb →+* Qb)) =
      (multisetSumset (P.μρ j) (P.νA j)).map fun a : ℤ => (e' : ℂ) / 2 - (a : ℂ)) :
    RegularReciprocity.World.Alg (W := W0) {β} e' ∧ RegularReciprocity.World.Reg (W := W0) {β} := by
  have T := H.i.old.sharedTransfer
  have fl₃ := H.f₃.fl2
  have niceM₃ := CharacterWeightRegularity.nice_of_fd T fl₃.fdM
  obtain ⟨i₀, hi₀, -⟩ := fl₃.cosetRepresentatives.2 1 (Gal L₃).one_mem
  have hi : prG σ₁₃ σ₂₃ i₀ ∈ Gal (M ⊔ L₃) := by
    have := (Gal (M ⊔ L₃)).inv_mem hi₀
    simpa using this
  have bl := (T.win.laws.bas (M ⊔ L₃) niceM₃ β).2.2.2.2
  have key : ∀ x : Qb →+* ℂ, W0.inf β x ≤ (multisetSumset (P.μρ (ι.symm.toRingHom.comp x)) (P.νA (ι.symm.toRingHom.comp x))).map
      fun a : ℤ => (e' : ℂ) / 2 - (a : ℂ) := fun x => by
    have hx : ι.toRingHom.comp (ι.symm.toRingHom.comp x) = x := by ext y; simp
    have h1 : W0.inf β (x.comp (prG σ₁₃ σ₂₃ i₀ : Qb →+* Qb)) = W0.inf β x := (bl _).2 _ fun y hy => by
      have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hi y hy
      simp [h]
    rw [← hs (ι.symm.toRingHom.comp x), hx]
    calc W0.inf β x = W0.inf β (x.comp (prG σ₁₃ σ₂₃ i₀ : Qb →+* Qb)) := h1.symm
      _ ≤ _ := Finset.single_le_sum (f := fun i => W0.inf β (x.comp (prG σ₁₃ σ₂₃ i : Qb →+* Qb)))
          (fun i _ => Multiset.zero_le _) (Finset.mem_univ i₀)
  refine ⟨fun x z hz => ?_, fun x => ?_⟩
  · simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind] at hz
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le (key x) hz)
    exact ⟨a, rfl⟩
  · simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind]
    refine Multiset.nodup_of_le (key x) ((H.ps.nod _).1.map ?_)
    intro a b hab
    simpa using hab

end DeRhamUninducedRegular
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace UninducedDeRham
open DeRhamInducedPairPreparation
open DeRhamUninductionHyp

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y Y' : Fld} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {D : DeRhamFrameParameters p n}
  {L₂ M₁ M : Fld} [NumberField M₁] [NumberField M] [NumberField L₂] [NumberField (M₁ ⊔ L₂ : Fld)]
  [NumberField (M ⊔ L₂ : Fld)] {σ₁₂ : Fin D.c → G} {σ₂₂ : Fin (2 * (D.c * D.rk)) → G} {κ : ℤ} {J : Type} {e : J → ℕ}
  {τ : ∀ l, Rep (e l) (Ol p)} {P : DeRhamInducedTensorData p n (InductionIndex D)} {L₃ : Fld} [NumberField L₃] [NumberField (M₁ ⊔ L₃ : Fld)]
  [NumberField (M ⊔ L₃ : Fld)] {σ₁₃ : Fin D.c → G} {σ₂₃ : Fin (2 * (D.c * D.rk)) → G} {e' : ℤ}
  {Ψ : Cusp L₃ (Fin (P.N * P.m))} {α : Cusp (M ⊔ L₃ : Fld) (Fin (P.d * P.m))}

theorem dr (H : Hy ι K Y Y' μ r D L₂ M₁ M σ₁₂ σ₂₂ κ τ P L₃ σ₁₃ σ₂₃ e' Ψ α) : DrW (M ⊔ L₃) (fun j => multisetSumset (P.νX j) (P.νA j)) (tn P.X P.A) := by
  have T := H.i.old.sharedTransfer
  have dl := H.i.drL
  have fl₂ := H.f₂.fl2
  have fl₃ := H.f₃.fl2
  have hL : L₂ ≤ L₃ := InducedTensorReindex.chain_le H.ext.chain
  have h23 : M ⊔ L₂ ≤ M ⊔ L₃ := sup_le_sup_left hL M
  have hA3 : L₂ ≤ M ⊔ L₃ := hL.trans le_sup_right
  obtain ⟨αA, sA⟩ := H.ps.sd
  have rA : IsRep (Gal L₂) P.A := sA.aut.att.1
  obtain ⟨ν', pc, hν⟩ := sA.pcr
  have hν' : ν' = P.νA := hν trivial
  subst hν'
  have dA : DrW L₂ P.νA P.A := fun Q hQ hp => (pc Q hQ hp).2
  have dX3 := (((dl p ι (M ⊔ L₂) fl₂.fdM).1 P.d P.X P.νX H.ps.repX H.ps.drX).1 (M ⊔ L₃) h23 fl₃.fdM).1
  have dA3 := (((dl p ι L₂ fl₂.fdL).1 P.m P.A P.νA rA dA).1 (M ⊔ L₃) hA3 fl₃.fdM).1
  have rX3 := InducedTensorReindex.rep_res T H.ps.repX h23
  have rA3 := InducedTensorReindex.rep_res T rA hA3
  exact (((dl p ι (M ⊔ L₃) fl₃.fdM).1 P.d P.X P.νX rX3 dX3).2.2.1 P.m P.A P.νA rA3 dA3).1

end UninducedDeRham
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
