import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InductionStep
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
namespace DeRhamUntensorStatements

open DeRhamReciprocity.N.UntensorStages (Fil)

variable {p n : ℕ} [Fact p.Prime]

structure FilB (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (M : Fld) [NumberField M] {I : Type} [Fintype I]
    (σ : I → G) (f : Fil M p) : Prop where
  pos : 0 < f.a
  aut : ∃ α : Cusp M (Fin f.a), Aut M ι f.u f.ν f.A α
  dr : DrW M f.ν f.A
  str : IsStronglyCyclotomicIrreducible M f.A
  fr : TensorPreservesIrreducible M f.A r
  sw : DeRhamReciprocity.N.ConjugateWeightSumEq ι n μ f.w
  mt : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {f.β} (f.w + f.u) (gen (tn r f.A))
  alg : RegularReciprocity.World.Alg (W := W0) {f.β} (f.w + f.u)
  reg : RegularReciprocity.World.Reg (W := W0) {f.β}
  sum : ∀ j : Qb →+* Ql p, ∑ i, W0.inf f.β ((ι.toRingHom.comp j).comp (σ i : Qb →+* Qb)) =
      (∑ i, multisetSumset (μ j) (f.ν (j.comp (σ i : Qb →+* Qb)))).map fun m : ℤ => ((f.w + f.u : ℤ) : ℂ) / 2 - m

structure DeRhamUntensoringStage (ι : Ql p ≃+* ℂ) (K Y : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFrameParameters p n) (t : ℕ) (L M₁ M : Fld)
    [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G) (σ₂ : Fin (2 * (D.c * D.rk)) → G) (f : Fin t → Fil M p) :
    Prop where
  fr : DeRhamReciprocity.DeRhamPotentialAutomorphy.Frame ι K Y r D L M₁ M σ₁ σ₂
  fil : ∀ j, FilB ι r μ M (prG σ₁ σ₂) (f j)
  free0 : ∀ i j : Fin t, i.val = 0 → i ≠ j → TensorPreservesIrreducible M (f j).A (tn r (f i).A)
  free : ∀ i j : Fin t, i < j → TensorPreservesIrreducible M (f j).A (f i).A
  nd0 : ∀ i j : Fin t, i.val = 0 → i ≠ j → ∀ e : Qb →+* ℂ,
    (multisetSumset (W0.inf (f i).β e) (((f j).ν (ι.symm.toRingHom.comp e)).map fun m : ℤ => ((f j).u : ℂ) / 2 - m)).Nodup
  nd : ∀ i j : Fin t, i < j → ∀ e, (multisetSumset ((f i).ν e) ((f j).ν e)).Nodup

def IuY : Prop := SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (K Y : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)), 1 < n → Fd K →
  IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → DrW K μ r → DworkFamily.IsRegularHodgeTate n μ →
  (∀ j, ∀ g ∈ Gal K, μ (j.comp (g : Qb →+* Qb)) = μ j) → IsIrreducibleOnCyclotomicTower K r →
  ∃ Y₀ : Fld, IsAvoidField K Y₀ ∧ DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamRepHypotheses K Y₀ μ r ∧ ∀ L : Fld, Ext K L Y₀ → Ext K L Y

def DeRhamUntensoringStep : Prop := DeRhamReciprocity.DeRhamPotentialAutomorphy.In → DeRhamReciprocity.DeRhamPotentialAutomorphy.One → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (D : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFrameParameters p n) (t : ℕ) (L M₁ M : Fld) [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G)
  (σ₂ : Fin (2 * (D.c * D.rk)) → G) (f : Fin t → Fil M p),
  DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamRepHypotheses K Y μ r → DeRhamUntensoringStage ι K Y μ r D t L M₁ M σ₁ σ₂ f →
  ∃ (L' M₁' M' : Fld) (_ : NumberField M₁') (_ : NumberField M') (σ₁' : Fin D.c → G) (σ₂' : Fin (2 * (D.c * D.rk)) → G)
    (f' : Fin (t + 1) → Fil M' p),
    DeRhamUntensoringStage ι K Y μ r D (t + 1) L' M₁' M' σ₁' σ₂' f' ∧ ∀ h : 0 < t, (f' ⟨0, by omega⟩).a = (f ⟨0, h⟩).a

def DeRhamUntensoringConclusion : Prop := DeRhamReciprocity.DeRhamPotentialAutomorphy.In → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (D : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFrameParameters p n) (t : ℕ) (L M₁ M : Fld) [NumberField M₁] [NumberField M] (σ₁ : Fin D.c → G)
  (σ₂ : Fin (2 * (D.c * D.rk)) → G) (f : Fin t → Fil M p),
  DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamRepHypotheses K Y μ r → DeRhamUntensoringStage ι K Y μ r D t L M₁ M σ₁ σ₂ f → (h : 0 < t) →
  (f ⟨0, h⟩).a ^ 2 * (n * (f ⟨0, h⟩).a ^ 2) ^ 2 + 1 < t →
  ∃ (e : ℤ) (s : W0.C M), AutW SemistableCompatibility.locSt False M ι e μ r s

theorem deRhamUntensoringStage_zero {ι : Ql p ≃+* ℂ} {K Y : Fld} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {D : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFrameParameters p n} {L M₁ M : Fld}
    [NumberField M₁] [NumberField M] {σ₁ : Fin D.c → G} {σ₂ : Fin (2 * (D.c * D.rk)) → G}
    (h : DeRhamReciprocity.DeRhamPotentialAutomorphy.Frame ι K Y r D L M₁ M σ₁ σ₂) : DeRhamUntensoringStage ι K Y μ r D 0 L M₁ M σ₁ σ₂ (fun j => j.elim0) :=
  ⟨h, fun j => j.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem stages (hS : DeRhamUntensoringStep) (I : DeRhamReciprocity.DeRhamPotentialAutomorphy.In) (hO : DeRhamReciprocity.DeRhamPotentialAutomorphy.One) {ι : Ql p ≃+* ℂ} {K Y : Fld} {μ : HodgeTateWeightFamily p}
    {r : Rep n (Ol p)} {D : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFrameParameters p n} {L M₁ M : Fld} [NumberField M₁] [NumberField M] {σ₁ : Fin D.c → G}
    {σ₂ : Fin (2 * (D.c * D.rk)) → G} (H : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamRepHypotheses K Y μ r) (hF : DeRhamReciprocity.DeRhamPotentialAutomorphy.Frame ι K Y r D L M₁ M σ₁ σ₂) :
    ∃ m₀ : ℕ, ∀ k : ℕ, ∃ (L' M₁' M' : Fld) (_ : NumberField M₁') (_ : NumberField M') (σ₁' : Fin D.c → G)
      (σ₂' : Fin (2 * (D.c * D.rk)) → G) (f : Fin (k + 1) → Fil M' p),
      DeRhamUntensoringStage ι K Y μ r D (k + 1) L' M₁' M' σ₁' σ₂' f ∧ (f ⟨0, by omega⟩).a = m₀ := by
  obtain ⟨L₁, M₁₁, M₂, i₁, j₁, σ₁₁, σ₂₁, f₁, h₁, -⟩ := hS I hO p n ι K Y μ r D 0 L M₁ M σ₁ σ₂ _ H (deRhamUntensoringStage_zero hF)
  refine ⟨(f₁ ⟨0, by omega⟩).a, fun k => ?_⟩
  induction k with
  | zero => exact ⟨L₁, M₁₁, M₂, i₁, j₁, σ₁₁, σ₂₁, f₁, h₁, rfl⟩
  | succ k ih =>
    obtain ⟨L₂, N₂, M₂', i₂, j₂, σa, σb, f₂, h₂, e₂⟩ := ih
    obtain ⟨L₃, N₃, M₃, i₃, j₃, σc, σd, f₃, h₃, e₃⟩ := hS I hO p n ι K Y μ r D (k + 1) L₂ N₂ M₂' σa σb f₂ H h₂
    exact ⟨L₃, N₃, M₃, i₃, j₃, σc, σd, f₃, h₃, (e₃ (by omega)).trans e₂⟩

theorem potentialAutomorphyOf_of_parts (hY : IuY) (hS : DeRhamUntensoringStep) (hE : DeRhamUntensoringConclusion) : DeRhamReciprocity.DeRhamPotentialAutomorphy.PotentialAutomorphyOf := by
  intro I _ hX hO p n _ ι K Y μ r h1 hK hMu hav hr hu hdr hreg hinv hirr
  obtain ⟨Y₀, hav₀, H, hext⟩ := hY I.old.sharedTransfer p n K Y μ r h1 hK hav hr hu hdr hreg hinv hirr
  obtain ⟨D, L, M₁, M, i1, iM, σ₁, σ₂, hF⟩ := hX p n ι K Y₀ r μ h1 hK hMu hav₀ hr hu hdr
  obtain ⟨m₀, hk⟩ := stages hS I hO H hF
  obtain ⟨L', M₁', M', i1', iM', σ₁', σ₂', f, hs, e⟩ := hk (m₀ ^ 2 * (n * m₀ ^ 2) ^ 2 + 1)
  obtain ⟨e', s, hs'⟩ := hE I p n ι K Y₀ μ r D _ L' M₁' M' σ₁' σ₂' f H hs (by omega) (by rw [e]; omega)
  exact ⟨M', e', s, hext M' hs.fr.extM, hs'⟩

end DeRhamUntensorStatements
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
namespace DeRhamUntensorAvoidance

theorem iuY_holds : DeRhamUntensorStatements.IuY := by
  intro T p n _ K Y μ r h1 hK hav hr hu hdr hreg hinv hirr
  obtain ⟨Y₀, hav₀, hle, hP⟩ := T.frattiniAvoidField₂ p K Unit (fun _ => n) (fun _ => r) Y hK (fun _ => hr) hav.fin
  refine ⟨Y₀, hav₀, ⟨h1, hK, hav₀.fin, hr, hu, hdr, hreg, hinv, fun N hKN hN hD => ?_⟩,
    fun L h => DeRhamReciprocity.N.UntensorAvoidance.ext_mono hle h⟩
  unfold IsIrreducibleOnCyclotomicTower Spans at hirr ⊢
  refine top_unique (hirr.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨g, ⟨hg, he⟩, rfl⟩
  obtain ⟨x, hx, hex, -, hrx⟩ := hP N hKN hN hD g hg
  refine ⟨x, ⟨hx, hex.trans he⟩, ?_⟩
  show (gen r x).val = (gen r g).val
  unfold gen
  rw [hrx ()]

end DeRhamUntensorAvoidance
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
namespace DeRhamFillerTransfer

open DeRhamReciprocity.N.UntensorStages (Fil)
open DeRhamUntensorStatements (FilB)

variable {p n : ℕ} [Fact p.Prime]

theorem nf_of_fd {M : Fld} (h : Fd M) : NumberField M := by
  have : FiniteDimensional ℚ M := h.1.fd
  exact NumberField.mk

theorem rep_of_fil (T : SharedTransferHypotheses) {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {M : Fld} [NumberField M] {I : Type}
    [Fintype I] {σ : I → G} (hM : Fd M) (f : Fil M p) (hf : FilB ι r μ M σ f) :
    IsRep (Gal M) f.A ∧ AutomorphyLifting.UnrAe M f.A := by
  obtain ⟨α, haut⟩ := hf.aut
  exact FillerTensorIrreducible.rep_of_aut T ι M hM f.a hf.pos _ _ _ _ haut

theorem nodup_filler_weights {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {M : Fld} [NumberField M] {I : Type}
    [Fintype I] {σ : I → G} (f : Fil M p) (hf : FilB ι r μ M σ f) (e : Qb →+* Ql p) : (f.ν e).Nodup := by
  obtain ⟨α, haut⟩ := hf.aut
  exact (haut.reg e).1

theorem moveFil (T : SharedTransferHypotheses) (hg : W0.GaloisRepOfForms False) (hD : DeRhamReciprocity.DeRhamPotentialAutomorphy.DrL) (ι : Ql p ≃+* ℂ) {K Y : Fld} {μ : HodgeTateWeightFamily p}
    {r : Rep n (Ol p)} (H : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamRepHypotheses K Y μ r) {M M' : Fld} [NumberField M] [NumberField M'] (hM : Fd M)
    (hM' : Fd M') (le : M ≤ M') (hext : Ext K M' Y) (hKM : K ≤ M) (hKM' : K ≤ M') {I : Type} [Fintype I]
    {σ σ' : I → G} (hσ : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) (f : Fil M p) (hf : FilB ι r μ M σ f) :
    ∃ β' : W0.C M', (∀ e, W0.inf β' e = W0.inf f.β e) ∧ FilB ι r μ M' σ' ⟨f.a, f.A, f.u, f.w, f.ν, β'⟩ := by
  obtain ⟨α, haut⟩ := hf.aut
  have hpos := hf.pos
  have fin' : FiniteDimensional ℚ M' := inferInstance
  obtain ⟨hrA, huA⟩ := FillerTensorIrreducible.rep_of_aut T ι M hM f.a hpos _ _ _ _ haut
  have hrA' : IsRep (Gal M') f.A := RestrictionToExtension.rep_up hrA le
  have hiA : Irr (Gal M') (gen f.A) := FillerTensorIrreducibility.irreducible_generic_of_irrH T f.A f.A hpos hrA' hrA' (hf.str M' le fin')
  obtain ⟨α', haut', -⟩ := T.bc p f.a ι M M' f.u f.ν f.A α hpos hM hM' le haut hiA
  have hrM : IsRep (Gal M) r := RestrictionToExtension.rep_up H.rep hKM
  have huM : AutomorphyLifting.UnrAe M r := RestrictionToExtension.unramifiedAlmostEverywhere_of_le H.unr hKM
  have tl := T.auxiliaryHypothesis₃ p n f.a M r r f.A hM hrM hrM hrA
  have hIT : IsIrreducibleOnCyclotomicTower M' (tn r f.A) := hf.fr M' le fin' (H.irr M' hKM' fin' hext.disj)
  have hrT' : IsRep (Gal M') (tn r f.A) := RestrictionToExtension.rep_up tl.1 le
  have hna : 0 < n * f.a := Nat.mul_pos (by have := H.one; omega) hpos
  have hiT := FillerTensorIrreducibility.irreducible_generic_of_irrH T (tn r f.A) (tn r f.A) hna hrT' hrT' hIT
  obtain ⟨β', h1, h2, h3, -, h5⟩ := AutomorphicFormAscent.exists_baseChange_same_infinityType T hg ι M M' hM hM' le (n * f.a) hna (tn r f.A) (f.w + f.u) f.β
    tl.1 (tl.2.2.2.1 huM huA) hiT hf.mt hf.alg hf.reg
  have hdr : DrW M' f.ν f.A := (((hD p ι M hM).1 f.a f.A f.ν hrA hf.dr).1 M' le hM').1
  refine ⟨β', h5, ⟨hpos, ⟨α', haut'⟩, hdr, InfinityTypeTransport.strH_up hf.str le, InfinityTypeTransport.freeT_up hf.fr le, hf.sw, h1, h2, h3,
    fun j => ?_⟩⟩
  have e1 : ∀ i, σ' i = σ i * ((σ i)⁻¹ * σ' i) := fun i => by rw [mul_inv_cancel_left]
  have hs := hf.sum j
  have ea : ∑ i, W0.inf β' ((ι.toRingHom.comp j).comp (σ' i : Qb →+* Qb)) =
      ∑ i, W0.inf f.β ((ι.toRingHom.comp j).comp (σ i : Qb →+* Qb)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [h5, e1 i, AutomorphicFormAscent.coe_mul, ← RingHom.comp_assoc, InfinityTypeTransport.inf_comp M f.β _ (hσ i)]
  have eb : ∑ i, multisetSumset (μ j) (f.ν (j.comp (σ' i : Qb →+* Qb))) = ∑ i, multisetSumset (μ j) (f.ν (j.comp (σ i : Qb →+* Qb))) :=
    Finset.sum_congr rfl fun i _ => by
      rw [e1 i, AutomorphicFormAscent.coe_mul, ← RingHom.comp_assoc, AutomorphicFormAscent.nu_comp haut _ (hσ i)]
  show ∑ i, W0.inf β' ((ι.toRingHom.comp j).comp (σ' i : Qb →+* Qb)) =
    (∑ i, multisetSumset (μ j) (f.ν (j.comp (σ' i : Qb →+* Qb)))).map fun m : ℤ => ((f.w + f.u : ℤ) : ℂ) / 2 - m
  rw [ea, eb]
  exact hs

end DeRhamFillerTransfer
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
namespace DeRhamFillerStep

open DeRhamReciprocity.N.UntensorStages (Fil)
open DeRhamUntensorStatements (FilB DeRhamUntensoringStage)
open DeRhamReciprocity.N.FillerRepDistinctWeights (τe τr fin_cases')

variable {p n : ℕ} [Fact p.Prime]

theorem isRep_unramified_deRham_stage_list (I : DeRhamReciprocity.DeRhamPotentialAutomorphy.In) {ι : Ql p ≃+* ℂ} {K Y : Fld} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {D : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFrameParameters p n} {t : ℕ}
    {L M₁ M : Fld} [NumberField M₁] [NumberField M] {σ₁ : Fin D.c → G} {σ₂ : Fin (2 * (D.c * D.rk)) → G}
    {f : Fin t → Fil M p} (H : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamRepHypotheses K Y μ r) (hs : DeRhamUntensoringStage ι K Y μ r D t L M₁ M σ₁ σ₂ f) :
    ∀ l, IsRep (Gal M) (τr r f l) ∧ AutomorphyLifting.UnrAe M (τr r f l) ∧ ∃ ν, DrW M ν (τr r f l) := by
  have T := I.old.sharedTransfer
  have hM : Fd M := hs.fr.fl2.fdM
  have hKM : K ≤ M := T.avoidFieldsTransfer.2.2.2.1 K M Y hs.fr.extM
  intro l
  rcases l with i | i
  · exact ⟨(DeRhamFillerTransfer.rep_of_fil T hM (f i) (hs.fil i)).1, (DeRhamFillerTransfer.rep_of_fil T hM (f i) (hs.fil i)).2, _,
      (hs.fil i).dr⟩
  · have hrM : IsRep (Gal M) r := RestrictionToExtension.rep_up H.rep hKM
    have ⟨hrA, huA⟩ := DeRhamFillerTransfer.rep_of_fil T hM (f i) (hs.fil i)
    have tl := T.auxiliaryHypothesis₃ p n (f i).a M r r (f i).A hM hrM hrM hrA
    have := DeRhamFillerTransfer.nf_of_fd H.fd
    have hdrM : DrW M μ r := (((I.drL p ι K H.fd).1 n r μ H.rep H.dr).1 M hKM hM).1
    exact ⟨tl.1, tl.2.2.2.1 (RestrictionToExtension.unramifiedAlmostEverywhere_of_le H.unr hKM) huA, _,
      (((I.drL p ι M hM).1 n r μ hrM hdrM).2.2.1 (f i).a (f i).A (f i).ν hrA (hs.fil i).dr).1⟩

theorem deRham_untensoring_step_holds : DeRhamUntensorStatements.DeRhamUntensoringStep := by
  intro I hO p n _ ι K Y μ r D t L M₁ M _ _ σ₁ σ₂ f H hs
  have T := I.old.sharedTransfer
  have hL : Fd L := hs.fr.fl2.fdL
  have hM : Fd M := hs.fr.fl2.fdM
  have hKM : K ≤ M := T.avoidFieldsTransfer.2.2.2.1 K M Y hs.fr.extM
  have kl := T.avoidFieldsTransfer.2.2.2.2.2.2.2.2.2
  have hC : ∀ i : Fin t, ∃ C : ℤ, ∀ e, ∀ x ∈ (f i).ν e, ∀ y ∈ (f i).ν e, |x - y| ≤ C := fun i => by
    obtain ⟨α, ha⟩ := (hs.fil i).aut
    exact kl p _ M ι _ _ _ α ha
  choose C hC using hC
  have hB : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ h : 0 < t, ∀ e, ∀ x ∈ W0.inf (f ⟨0, h⟩).β e, ∀ y ∈ W0.inf (f ⟨0, h⟩).β e,
      ‖x - y‖ ≤ C0 := by
    by_cases h : 0 < t
    · obtain ⟨C0, h0, hC0⟩ := InfinityTypeTransport.inf_bd M (f ⟨0, h⟩).β
      exact ⟨C0, h0, fun _ => hC0⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  obtain ⟨C0, hC00, hC0⟩ := hB
  set κ : ℤ := ⌈C0⌉ + ∑ i, |C i| with hκ
  have hS : 0 ≤ ∑ i, |C i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hκ0 : C0 ≤ (κ : ℝ) := by
    have h1 := Int.le_ceil C0
    have h2 : ((⌈C0⌉ : ℤ) : ℝ) ≤ (κ : ℝ) := by rw [hκ]; exact_mod_cast (by omega)
    linarith
  have hκi : ∀ i, C i ≤ κ := fun i => by
    have := Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := le_abs_self (C i)
    have h4 : 0 ≤ ⌈C0⌉ := Int.ceil_nonneg hC00
    omega
  obtain ⟨Y', hY', -⟩ := T.avoidFieldsTransfer.1 L Y hL H.fin
  obtain ⟨L', iM₁', iM', σ₁', σ₂', a, A, u, w, ν, -, hmv, hfr, hfil, hgap, hfree⟩ :=
    hO p n ι K Y Y' μ r D L M₁ M σ₁ σ₂ κ (Fin t ⊕ Fin t) (τe f) (τr r f) H hs.fr hY' (isRep_unramified_deRham_stage_list I H hs)
  have le : M ≤ M ⊔ L' := le_sup_left
  have hM' : Fd (M ⊔ L') := hfr.fl2.fdM
  have hKM' : K ≤ M ⊔ L' := T.avoidFieldsTransfer.2.2.2.1 K _ Y hfr.extM
  have hmv' := fun i => DeRhamFillerTransfer.moveFil T I.old.gal I.drL ι H hM hM' le hfr.extM hKM hKM' hmv.2 (f i) (hs.fil i)
  choose β' hβ' hFB using hmv'
  obtain ⟨βn, hmt, halg, hreg, hsum⟩ := hfil.beta
  let g : Fin t → Fil (M ⊔ L') p := fun i => ⟨(f i).a, (f i).A, (f i).u, (f i).w, (f i).ν, β' i⟩
  let gn : Fil (M ⊔ L') p := ⟨a, A, u, w, ν, βn⟩
  have hgn : FilB ι r μ (M ⊔ L') (prG σ₁' σ₂') gn :=
    ⟨hfil.pos, hfil.aut, hfil.dr, hfil.str, hfil.fr, hfil.sw, hmt, halg, hreg, hsum⟩
  have hνn : ∀ e, (ν e).Nodup := DeRhamFillerTransfer.nodup_filler_weights gn hgn
  let f' : Fin (t + 1) → Fil (M ⊔ L') p := Fin.snoc (α := fun _ => Fil (M ⊔ L') p) g gn
  have fl : f' (Fin.last t) = gn := Fin.snoc_last (α := fun _ => Fil (M ⊔ L') p) _ _
  have fc : ∀ i, f' (Fin.castSucc i) = g i := fun i => Fin.snoc_castSucc (α := fun _ => Fil (M ⊔ L') p) _ _ _
  refine ⟨L', M₁ ⊔ L', M ⊔ L', iM₁', iM', σ₁', σ₂', f', ⟨hfr, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    rcases fin_cases' j with rfl | ⟨j, rfl⟩
    · rw [fl]; exact hgn
    · rw [fc]; exact hFB j
  · intro i j hi0 hij
    rcases fin_cases' j with rfl | ⟨j, rfl⟩
    · rcases fin_cases' i with rfl | ⟨i, rfl⟩
      · exact absurd rfl hij
      · rw [fl, fc]; exact hfree (.inr i)
    · rcases fin_cases' i with rfl | ⟨i, rfl⟩
      · exact absurd j.isLt (by simp at hi0; omega)
      · rw [fc, fc]; exact InfinityTypeTransport.freeT_up (hs.free0 i j hi0 (fun h => hij (by rw [h]))) le
  · intro i j hij
    rcases fin_cases' j with rfl | ⟨j, rfl⟩
    · rcases fin_cases' i with rfl | ⟨i, rfl⟩
      · exact absurd hij (lt_irrefl _)
      · rw [fl, fc]; exact hfree (.inl i)
    · rcases fin_cases' i with rfl | ⟨i, rfl⟩
      · exact absurd hij (not_lt.2 (Fin.le_last _))
      · rw [fc, fc]; exact InfinityTypeTransport.freeT_up (hs.free i j (Fin.castSucc_lt_castSucc_iff.1 hij)) le
  · intro i j hi0 hij e
    rcases fin_cases' j with rfl | ⟨j, rfl⟩
    · rcases fin_cases' i with rfl | ⟨i, rfl⟩
      · exact absurd rfl hij
      · rw [fl, fc]
        show (multisetSumset (W0.inf (β' i) e) ((ν (ι.symm.toRingHom.comp e)).map fun m : ℤ => (u : ℂ) / 2 - m)).Nodup
        rw [hβ' i e]
        have ht : 0 < t := i.pos
        have hi : i = ⟨0, ht⟩ := Fin.ext hi0
        subst hi
        refine InfinityTypeTransport.nodup_sumM_of_large_gaps _ _ _ C0 ?_ (hνn _) (hC0 ht e) fun x hx y hy hxy => ?_
        · have := (hs.fil ⟨0, ht⟩).reg e; rwa [AutomorphicFormAscent.infinityType_single] at this
        · have h5 : (κ : ℝ) < ((|x - y| : ℤ) : ℝ) := by exact_mod_cast hgap _ x hx y hy hxy
          linarith
    · rcases fin_cases' i with rfl | ⟨i, rfl⟩
      · exact absurd j.isLt (by simp at hi0; omega)
      · rw [fc, fc]
        show (multisetSumset (W0.inf (β' i) e) (((f j).ν (ι.symm.toRingHom.comp e)).map
          fun m : ℤ => ((f j).u : ℂ) / 2 - m)).Nodup
        rw [hβ' i e]
        exact hs.nd0 i j hi0 (fun h => hij (by rw [h])) e
  · intro i j hij e
    rcases fin_cases' j with rfl | ⟨j, rfl⟩
    · rcases fin_cases' i with rfl | ⟨i, rfl⟩
      · exact absurd hij (lt_irrefl _)
      · rw [fl, fc]
        exact WeightSumMultiset.nodup_sumset₃ _ _ (C i) (DeRhamFillerTransfer.nodup_filler_weights (f i) (hs.fil i) e) (hνn e) (hC i e)
          fun x hx y hy hxy => lt_of_le_of_lt (hκi i) (hgap e x hx y hy hxy)
    · rcases fin_cases' i with rfl | ⟨i, rfl⟩
      · exact absurd hij (not_lt.2 (Fin.le_last _))
      · rw [fc, fc]; exact hs.nd i j (Fin.castSucc_lt_castSucc_iff.1 hij) e
  · intro h
    have e0 : (⟨0, by omega⟩ : Fin (t + 1)) = Fin.castSucc ⟨0, h⟩ := rfl
    rw [e0, fc]

end DeRhamFillerStep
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
namespace DeRhamUntensorConclusion

open DeRhamReciprocity.N.UntensorStages (Fil)
open DeRhamUntensorStatements (FilB DeRhamUntensoringStage)

variable {p : ℕ} [Fact p.Prime]

theorem fil_a (T : SharedTransferHypotheses) {M : Fld} [NumberField M] (hMd : Fd M) {ι : Ql p ≃+* ℂ} {a : ℕ} {A : Rep a (Ol p)}
    {u : ℤ} {ν : HodgeTateWeightFamily p} (hpos : 0 < a) (h : ∃ α : Cusp M (Fin a), Aut M ι u ν A α) :
    ∃ α' : W0.C M, IsRep (Gal M) A ∧ AutomorphyLifting.UnrAe M A ∧ RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {α'} u (gen A) ∧
      RegularReciprocity.World.WtI (W := W0) ι {α'} u ν ∧ RegularReciprocity.World.IsPolarisedIf (W := W0) False {α'} := by
  obtain ⟨α, ha⟩ := h
  obtain ⟨h1, h2, h3, h4, -⟩ := F.AutomorphyTransferEquivalence.fwd T.win.laws T.brG T.brA ι M u ν A α hpos hMd ha
  exact ⟨_, h1, h2, h3, h4, fun h => h.elim⟩

theorem iuEnd_holds : DeRhamUntensorStatements.DeRhamUntensoringConclusion := by
  intro I p n _ ι K Y μ r D t L M₁ M _ _ σ₁ σ₂ f H hs ht0 norms_le_uniformBound
  have T := I.old.sharedTransfer
  have hn : 0 < n := by have := H.one; omega
  have fr := hs.fr
  have hMd : Fd M := fr.fl2.fdM
  have hfin : FiniteDimensional ℚ M := inferInstance
  have hKM : K ≤ M := DeRhamReciprocity.N.FillerWeightSums.chain_le' fr.extM.chain
  have hKL : K ≤ L := DeRhamReciprocity.N.FillerWeightSums.chain_le' fr.extL.chain
  have hrM : IsRep (Gal M) r := DeRhamReciprocity.N.FillerWeightSums.rep_mono hKM H.rep
  have huM : AutomorphyLifting.UnrAe M r := DeRhamReciprocity.N.FillerWeightSums.unr_mono hKM H.unr
  have hrI : IsIrreducibleOnCyclotomicTower M r := H.irr M hKM hfin fr.extM.disj
  have hN : RegularReciprocity.Nice M := F.AutomorphyTransferEquivalence.nice_of T.brG p M hMd
  set N := (f ⟨0, ht0⟩).a ^ 2 * (n * (f ⟨0, ht0⟩).a ^ 2) ^ 2 + 1 with hNdef
  let g : Fin (N + 1) → Fin t := fun j => ⟨j.val, by have := j.2; omega⟩
  have g0v : (g 0).val = 0 := Fin.val_zero (N + 1)
  have g0 : g 0 = ⟨0, ht0⟩ := Fin.ext g0v
  have hgi : Function.Injective g := fun i j h => Fin.ext (congrArg Fin.val h : (g i).val = (g j).val)
  have hglt : ∀ i j : Fin (N + 1), i < j → g i < g j := fun i j h => h
  choose α' hα' using fun j : Fin (N + 1) => fil_a T hMd (hs.fil (g j)).pos (hs.fil (g j)).aut
  have hw : ∀ j : Fin t, (f j).w = (f ⟨0, ht0⟩).w := fun j => DeRhamReciprocity.N.FillerWeightSums.conjugateWeightSumEq_unique hn (hs.fil j).sw (hs.fil _).sw
  have hgr := (T.brG p n M hfin).1 r
  have hrA : ∀ j : Fin (N + 1), IsRep (Gal M) (f (g j)).A := fun j => (hα' j).1
  have hAI : ∀ j : Fin (N + 1), IsIrreducibleOnCyclotomicTower M (f (g j)).A := fun j => (hs.fil (g j)).str M le_rfl hfin
  have hR0 : IsRep (Gal M) (tn r (f (g 0)).A) := (T.auxiliaryHypothesis₃ p _ _ M r r (f (g 0)).A hMd hrM hrM (hrA 0)).1
  have hR0I : IsIrreducibleOnCyclotomicTower M (tn r (f (g 0)).A) := (hs.fil (g 0)).fr M le_rfl hfin hrI
  obtain ⟨s, hmt, -, -, polarization_condition, hten⟩ := I.old.unten p ι False I.old.gal M n N (fun j => (f (g j)).a) (gen r)
    (fun j => gen (f (g j)).A) (fun j => gen (tn r (f (g j)).A)) α' (fun j => (f (g j)).β) (f ⟨0, ht0⟩).w
    (fun j => (f (g j)).u) hN hn (by simp only [g0]; omega) (hgr.1.1 hrM) (hgr.2.1.1 huM) (fun h => h.elim)
    (fun j => by
      have hF := hs.fil (g j)
      have hA := (T.brG p _ M hfin).1 (f (g j)).A
      have hmtj := hF.mt
      have halgj := hF.alg
      rw [hw (g j)] at hmtj halgj
      exact ⟨hA.1.1 (hα' j).1, hA.2.1.1 (hα' j).2.1, hA.2.2.2.2.2.1.1 (DeRhamReciprocity.N.FillerWeightSums.strIrr_of T hF.pos (hα' j).1 hF.str),
        hgr.2.2.2.2.2.2.2.2.2 _ (f (g j)).A, (hα' j).2.2.1, F.AutomorphyTransferEquivalence.alg_of_wt (hα' j).2.2.2.1,
        (hα' j).2.2.2.2, hmtj, halgj, hF.reg⟩)
    (fun j hj0 => by
      have hne : g 0 ≠ g j := fun h => hj0 (hgi h).symm
      refine ⟨fun τ hτ => DeRhamReciprocity.N.UntensorConclusion.irr_pair T hMd (hs.fil (g j)).pos hR0 (hrA j) hR0I
        (hs.free0 (g 0) (g j) g0v hne) τ hτ, fun e => ?_⟩
      rw [DeRhamReciprocity.FillerWeights.inf_of_wt (hα' j).2.2.2.1]
      exact hs.nd0 (g 0) (g j) g0v hne e)
    (fun i j hne => by
      refine ⟨fun τ hτ => ?_, fun e => ?_⟩
      · rcases lt_or_gt_of_ne hne with h | h
        · exact DeRhamReciprocity.N.UntensorConclusion.irr_pair T hMd (hs.fil (g j)).pos (hrA i) (hrA j) (hAI i) (hs.free (g i) (g j) (hglt i j h)) τ hτ
        · have ht := ((T.brG p _ M hfin).1 (f (g j)).A).2.2.2.2.2.2.2.2.2 _ (f (g i)).A
          exact DeRhamReciprocity.TensorSwap.swap_tens hτ ht (DeRhamReciprocity.N.UntensorConclusion.irr_pair T hMd (hs.fil (g i)).pos (hrA j) (hrA i) (hAI j)
            (hs.free (g j) (g i) (hglt j i h)) _ ht)
      · rw [DeRhamReciprocity.FillerWeights.inf_of_wt (hα' i).2.2.2.1, DeRhamReciprocity.FillerWeights.inf_of_wt (hα' j).2.2.2.1]
        rcases lt_or_gt_of_ne hne with h | h
        · exact DeRhamReciprocity.FillerWeights.nodup_multisetSumset_map_half_sub _ _ _ _ (hs.nd (g i) (g j) (hglt i j h) _)
        · rw [DeRhamReciprocity.TensorSwap.multisetSumset_comm]
          exact DeRhamReciprocity.FillerWeights.nodup_multisetSumset_map_half_sub _ _ _ _ (hs.nd (g j) (g i) (hglt j i h) _))
  have hF0 := hs.fil (g 0)
  refine ⟨(f ⟨0, ht0⟩).w, s, hmt, fun j' => ?_, polarization_condition, fun h => False.elim h⟩
  · rw [F.AutomorphyTransferEquivalence.infinityType_singleton]
    obtain ⟨α0, ha0⟩ := hF0.aut
    have hsum := hF0.sum j'
    rw [hw (g 0)] at hsum
    have h1 : ∀ i, W0.inf (f (g 0)).β ((ι.toRingHom.comp j').comp (prG σ₁ σ₂ i : Qb →+* Qb)) =
        multisetSumset (W0.inf s (ι.toRingHom.comp j'))
          (((f (g 0)).ν (j'.comp (prG σ₁ σ₂ i : Qb →+* Qb))).map fun m : ℤ => ((f (g 0)).u : ℂ) / 2 - m) := fun i => by
      have h := (hten 0).2 ((ι.toRingHom.comp j').comp (prG σ₁ σ₂ i : Qb →+* Qb))
      beta_reduce at h
      rw [← h, DeRhamReciprocity.AttachedFormConjugationInvariance.conj_inv T ι r (f ⟨0, ht0⟩).w s hMd fr.fl2.gal hKL H.rep (hgr.1.1 hrM)
        (hgr.2.1.1 huM) hmt (prG σ₁ σ₂ i) (fr.fl2.cosetRepresentatives.1 i), DeRhamReciprocity.FillerWeights.inf_of_wt (hα' 0).2.2.2.1]
      have he : ι.symm.toRingHom.comp ((ι.toRingHom.comp j').comp (prG σ₁ σ₂ i : Qb →+* Qb)) = j'.comp (prG σ₁ σ₂ i : Qb →+* Qb) :=
        RingHom.ext fun x => by simp
      rw [he]
      exact (DeRhamReciprocity.N.UntensorConclusion.sumset_eq_sumset _ _).symm
    rw [Finset.sum_congr rfl (fun i _ => h1 i), DeRhamReciprocity.N.FillerWeightSums.sum_sumset_right, DeRhamReciprocity.N.FillerWeightSums.sum_sumset_right, ← DeRhamReciprocity.N.FillerWeightSums.multiset_map_finsetSum] at hsum
    set V := ∑ i, (f (g 0)).ν (j'.comp (prG σ₁ σ₂ i : Qb →+* Qb)) with hV
    have hr : (multisetSumset (μ j') V).map (fun m : ℤ => (((f ⟨0, ht0⟩).w + (f (g 0)).u : ℤ) : ℂ) / 2 - m) =
        multisetSumset ((μ j').map fun m : ℤ => ((f ⟨0, ht0⟩).w : ℂ) / 2 - m)
          (V.map fun m : ℤ => ((f (g 0)).u : ℂ) / 2 - m) := by
      simp only [DeRhamReciprocity.N.UntensorConclusion.sumset_eq_sumset]
      rw [DeRhamReciprocity.FillerWeights.multisetSumset_map_half_sub]
      congr 1
      funext m
      push_cast
      ring
    have hcard : ∀ x, ((f (g 0)).ν x).card = (f (g 0)).a := fun x => (ha0.reg x).2
    have hne0 : V.map (fun m : ℤ => ((f (g 0)).u : ℂ) / 2 - m) ≠ 0 := by
      intro hz
      have hc := congrArg Multiset.card hz
      rw [Multiset.card_map, hV, Multiset.card_sum] at hc
      simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul,
        Multiset.card_zero] at hc
      have h1 := fr.c1
      have h2 := hF0.pos
      have hrk : 0 < D.rk := Nat.mul_pos hn (Finset.prod_pos fun _ _ => Nat.succ_pos _)
      have h3 : 0 < D.c * (2 * (D.c * D.rk)) * (f (g 0)).a :=
        Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by norm_num) (Nat.mul_pos (by omega) hrk))) h2
      omega
    exact T.win.basic.ms.2.1 _ _ _ hne0 (hsum.trans hr)
end DeRhamUntensorConclusion
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem potentialAutomorphyOf_holds : PotentialAutomorphyOf :=
  DeRhamUntensorStatements.potentialAutomorphyOf_of_parts DeRhamUntensorAvoidance.iuY_holds DeRhamFillerStep.deRham_untensoring_step_holds DeRhamUntensorConclusion.iuEnd_holds

end DeRhamReciprocity.DeRhamPotentialAutomorphy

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
namespace DeRhamExtensionStep
variable {p : ℕ} [Fact p.Prime]

def AreUnramifiedDeRhamReps (M : Fld) {J : Type} {e : J → ℕ} (τ : ∀ l, Rep (e l) (Ol p)) : Prop :=
  ∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l) ∧ ∃ ν, DrW M ν (τ l)

structure DeRhamInductionInvariant {d : ℕ} (ι : Ql p ≃+* ℂ) (M₁ M : Fld) [NumberField M₁] (X : Rep d (Ol p)) (u : ℤ) (ν : Multiset ℤ)
    (x : Ideal Zb → Multiset ℤ) (κ C : ℤ) {J : Type} {e : J → ℕ} (τ : ∀ l, Rep (e l) (Ol p)) : Prop where
  xp : DeRhamPolarisedFactor ι M₁ M X u ν x κ τ
  rep : IsRep (Gal M₁) X
  unr : AutomorphyLifting.UnrAe M₁ X
  bd : ∀ y ∈ ν, |y| ≤ C

def DeRhamInductionBase : Prop := In → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n)
  (L M₁ M : Fld) [NumberField M₁] [NumberField M] σ₁ σ₂ (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ)
  (τ : ∀ l, Rep (e l) (Ol p)), Frame ι K Y r D L M₁ M σ₁ σ₂ → AreUnramifiedDeRhamReps M τ →
  ∃ (u C : ℤ), DeRhamInductionInvariant ι M₁ M (c1 (fun _ : G => (1 : (Ol p)ˣ))) u {0} (fun _ => {0}) κ C τ

def XStepF : Prop := In → FrUp → ∀ (p n d : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (r : Rep n (Ol p))
  (D : DeRhamFrameParameters p n) (L₀ L M₁ M : Fld) [NumberField M₁] [NumberField M] σ₁ σ₂ (t₀ : Fin D.s) (X : Rep d (Ol p)) (u : ℤ)
  (ν : Multiset ℤ) (x : Ideal Zb → Multiset ℤ) (κ C κ' : ℤ) (J : Type) [Fintype J] (e : J → ℕ)
  (τ : ∀ l, Rep (e l) (Ol p)),
  0 < d → IsRep (Gal K) r → FiniteDimensional ℚ Y → Frame ι K Y r D L M₁ M σ₁ σ₂ → IsAvoidField L₀ Y' → (L = L₀ ∨ Ext L₀ L Y') →
  AreUnramifiedDeRhamReps M τ → DeRhamInductionInvariant ι M₁ M X u ν x κ C τ →
  ∃ (L' : Fld) (_ : NumberField (M₁ ⊔ L' : Fld)) (_ : NumberField (M ⊔ L' : Fld)) (σ₁' : Fin D.c → G)
    (σ₂' : Fin (2 * (D.c * D.rk)) → G) (a b : ℤ) (Yn : Rep 2 (Ol p)) (πn π' : Cusp (M₁ ⊔ L' : Fld) (Fin 2)),
    L ≤ L' ∧ Ext L₀ L' Y' ∧ RepresentativesMovedUp M₁ M σ₁ σ₁' σ₂ σ₂' ∧ Frame ι K Y r D L' (M₁ ⊔ L') (M ⊔ L') σ₁' σ₂' ∧ a + b = 1 ∧
    κ' < b - a ∧ RankTwoBlockWithMonodromy ι (M₁ ⊔ L') (D.Uw t₀) a b Yn πn ∧ Aut (M₁ ⊔ L') ι 1 (fun _ => {a, b}) Yn π' ∧
    DeRhamInductionInvariant ι (M₁ ⊔ L') (M ⊔ L') X u ν x κ C τ ∧ Dens (M₁ ⊔ L') Yn X ∧ (∀ l, Dens (M ⊔ L') Yn (tn (τ l) X)) ∧
    AreUnramifiedDeRhamReps (M ⊔ L') τ

def XStepA : Prop := In → ∀ (p d k : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M₁ M : Fld) [NumberField M₁] [NumberField M]
  (U : Set (Ideal Zb)) (a b : ℤ) (Yn : Rep 2 (Ol p)) (πn π' : Cusp M₁ (Fin 2)) (X : Rep d (Ol p)) (u : ℤ)
  (ν : Multiset ℤ) (x : Ideal Zb → Multiset ℤ) (κ C : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)),
  Fd M₁ → Fd M → M₁ ≤ M → 0 < d → RankTwoBlockWithMonodromy ι M₁ U a b Yn πn → Aut M₁ ι 1 (fun _ => {a, b}) Yn π' → a + b = 1 →
  2 * C + |κ| < b - a → DeRhamInductionInvariant ι M₁ M X u ν x κ C τ → Dens M₁ Yn X → (∀ l, Dens M Yn (tn (τ l) X)) → AreUnramifiedDeRhamReps M τ →
  ∃ (S : Rep (k + 1) (Ol p)) (u' : ℤ) (ν' : Multiset ℤ) (C' : ℤ), IsSym k (Gal M₁) Yn S ∧
    DeRhamInductionInvariant ι M₁ M (tn X S) u' ν' (fun Q => multisetSumset (x Q) (symPowerCharacterAtPlace U k Q)) κ C' τ

end DeRhamExtensionStep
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
open DeRhamExtensionStep
namespace DeRhamLocalMovePreorder
variable {p : ℕ} [Fact p.Prime]

theorem int_sumset_comm (s t : Multiset ℤ) : multisetSumset s t = multisetSumset t s := by
  simp only [multisetSumset]
  rw [Multiset.bind_map_comm]
  exact Multiset.bind_congr fun b _ => Multiset.map_congr rfl fun a _ => add_comm _ _

theorem gal_anti {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A := by
  intro g hg
  have hg' : g ∈ IntermediateField.fixingSubgroup B := hg
  show g ∈ IntermediateField.fixingSubgroup A
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg' ⊢
  exact fun x hx => hg' x (h hx)

theorem frame_eq {n : ℕ} {ι : Ql p ≃+* ℂ} {K Y : Fld} {r : Rep n (Ol p)} {D : DeRhamFrameParameters p n} {L M₁ M₁' M M' : Fld}
    [NumberField M₁] [NumberField M₁'] [NumberField M] [NumberField M'] {σ₁ σ₂} (h₁ : M₁ = M₁') (h : M = M')
    (hF : Frame ι K Y r D L M₁ M σ₁ σ₂) : Frame ι K Y r D L M₁' M' σ₁ σ₂ := by
  subst h₁; subst h; exact hF

theorem xi_eq {d : ℕ} {ι : Ql p ≃+* ℂ} {M₁ M₁' M M' : Fld} [NumberField M₁] [NumberField M₁'] {X : Rep d (Ol p)}
    {u : ℤ} {ν : Multiset ℤ} {x : Ideal Zb → Multiset ℤ} {κ C : ℤ} {J : Type} {e : J → ℕ} {τ : ∀ l, Rep (e l) (Ol p)}
    (h₁ : M₁ = M₁') (h : M = M') (hX : DeRhamInductionInvariant ι M₁ M X u ν x κ C τ) : DeRhamInductionInvariant ι M₁' M' X u ν x κ C τ := by
  subst h₁; subst h; exact hX

theorem mv_trans {c c₂ : ℕ} {M₁ M M₁' M' : Fld} {σ₁ σ₁' σ₁'' : Fin c → G} {σ₂ σ₂' σ₂'' : Fin c₂ → G}
    (h₁ : M₁ ≤ M₁') (h : M ≤ M') (hA : RepresentativesMovedUp M₁ M σ₁ σ₁' σ₂ σ₂') (hB : RepresentativesMovedUp M₁' M' σ₁' σ₁'' σ₂' σ₂'') :
    RepresentativesMovedUp M₁ M σ₁ σ₁'' σ₂ σ₂'' := by
  refine ⟨fun i => ?_, fun x => ?_⟩
  · have e : (σ₁ i)⁻¹ * σ₁'' i = ((σ₁ i)⁻¹ * σ₁' i) * ((σ₁' i)⁻¹ * σ₁'' i) := by group
    rw [e]; exact mul_mem (hA.1 i) (gal_anti h₁ (hB.1 i))
  · have e : (prG σ₁ σ₂ x)⁻¹ * prG σ₁'' σ₂'' x =
        ((prG σ₁ σ₂ x)⁻¹ * prG σ₁' σ₂' x) * ((prG σ₁' σ₂' x)⁻¹ * prG σ₁'' σ₂'' x) := by group
    rw [e]; exact mul_mem (hA.2 x) (gal_anti h (hB.2 x))

theorem mv_refl {c c₂ : ℕ} (M₁ M : Fld) (σ₁ : Fin c → G) (σ₂ : Fin c₂ → G) : RepresentativesMovedUp M₁ M σ₁ σ₁ σ₂ σ₂ :=
  ⟨fun i => by simp [(Gal M₁).one_mem], fun x => by simp [(Gal M).one_mem]⟩

end DeRhamLocalMovePreorder
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
