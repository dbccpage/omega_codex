import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.TensorProductIrreducibility
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace InfinityTypeTransport
variable {p : ℕ} [Fact p.Prime]

theorem inf_congr (M : Fld) (β : W0.C M) (e e' : Qb →+* ℂ) (h : rsC M e = rsC M e') :
    W0.inf β e = W0.inf β e' := by
  unfold rsC at h
  show RegularReciprocity.W0.inf β e = RegularReciprocity.W0.inf β e'
  simp only [RegularReciprocity.W0]
  rw [h]

theorem restrictComplexEmbedding_comp (M : Fld) (m : G) (hm : m ∈ Gal M) (e : Qb →+* ℂ) :
    rsC M (e.comp (m : Qb →+* Qb)) = rsC M e := by
  ext x
  simp [rsC]
  rw [(IntermediateField.mem_fixingSubgroup_iff M m).1 hm x x.2]

theorem inf_comp (M : Fld) (β : W0.C M) (m : G) (hm : m ∈ Gal M) (e : Qb →+* ℂ) :
    W0.inf β (e.comp (m : Qb →+* Qb)) = W0.inf β e :=
  inf_congr M β _ _ (restrictComplexEmbedding_comp M m hm e)

def totalSpread (s : Multiset ℂ) : ℝ := (s.map fun x => (s.map fun y => ‖x - y‖).sum).sum

theorem norm_sub_le_spread (s : Multiset ℂ) (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s) : ‖x - y‖ ≤ totalSpread s := by
  have h1 : ‖x - y‖ ≤ (s.map fun y => ‖x - y‖).sum :=
    Multiset.single_le_sum (fun a ha => by
      obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha; exact norm_nonneg _) _ (Multiset.mem_map_of_mem _ hy)
  have h2 : (s.map fun y => ‖x - y‖).sum ≤ totalSpread s :=
    Multiset.single_le_sum (fun a ha => by
      obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
      exact Multiset.sum_nonneg fun c hc => by
        obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 hc; exact norm_nonneg _) _
      (Multiset.mem_map_of_mem (fun x => (s.map fun y => ‖x - y‖).sum) hx)
  exact h1.trans h2

theorem spread_nonneg₂ (s : Multiset ℂ) : 0 ≤ totalSpread s :=
  Multiset.sum_nonneg fun a ha => by
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
    exact Multiset.sum_nonneg fun c hc => by
      obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 hc; exact norm_nonneg _

theorem inf_bd (M : Fld) [NumberField M] (β : W0.C M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, ∀ x ∈ W0.inf β e, ∀ y ∈ W0.inf β e, ‖x - y‖ ≤ C := by
  let R : (M →+* ℂ) → Multiset ℂ := fun φ => W0.inf β (Classical.epsilon fun e => rsC M e = φ)
  refine ⟨∑ φ, totalSpread (R φ), Finset.sum_nonneg fun φ _ => spread_nonneg₂ _, fun e x hx y hy => ?_⟩
  have hs : rsC M (Classical.epsilon fun e' => rsC M e' = rsC M e) = rsC M e :=
    Classical.epsilon_spec (p := fun e' => rsC M e' = rsC M e) ⟨e, rfl⟩
  have he : W0.inf β e = R (rsC M e) := inf_congr M β _ _ hs.symm
  rw [he] at hx hy
  exact (norm_sub_le_spread _ x y hx hy).trans
    (Finset.single_le_sum (f := fun φ => totalSpread (R φ)) (fun φ _ => spread_nonneg₂ _) (Finset.mem_univ _))

theorem nodup_sumM_of_large_gaps (s : Multiset ℂ) (t : Multiset ℤ) (c0 : ℂ) (C : ℝ) (hs : s.Nodup) (ht : t.Nodup)
    (hsc : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ C) (hg : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → C < |x - y|) :
    (multisetSumset s (t.map fun m : ℤ => c0 - m)).Nodup := by
  have hinj : Function.Injective fun m : ℤ => c0 - (m : ℂ) := fun a b h => by
    simpa using h
  simp only [multisetSumset]
  refine Multiset.nodup_bind.2 ⟨fun a _ => (ht.map hinj).map (add_right_injective a),
    hs.pairwise fun a ha b hb hab => ?_⟩
  show Disjoint _ _
  rw [Multiset.disjoint_left]
  intro z hz hz'
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨v', hv', e⟩ := Multiset.mem_map.1 hz'
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hv
  obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.1 hv'
  have hab' : a - b = ((y - y' : ℤ) : ℂ) := by push_cast; linear_combination -e
  by_cases hyy : y = y'
  · subst hyy; exact hab (sub_eq_zero.1 (by simpa using hab'))
  · have h1 := hg y hy y' hy' hyy
    have h2 := hsc a ha b hb
    rw [hab', Complex.norm_intCast] at h2
    push_cast at h1 h2
    linarith

theorem freeT_up {m d : ℕ} {M M' : Fld} {A : Rep m (Ol p)} {σ : Rep d (Ol p)} (h : TensorPreservesIrreducible M A σ) (le : M ≤ M') :
    TensorPreservesIrreducible M' A σ := fun N hN => h N (le.trans hN)

theorem strH_up {m : ℕ} {M M' : Fld} {A : Rep m (Ol p)} (h : IsStronglyCyclotomicIrreducible M A) (le : M ≤ M') : IsStronglyCyclotomicIrreducible M' A :=
  fun N hN => h N (le.trans hN)

end InfinityTypeTransport
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace AutomorphicFormAscent
open InfinityTypeTransport UntensorStages
variable {p n : ℕ} [Fact p.Prime]

theorem coe_mul (s m : G) : ((s * m : G) : Qb →+* Qb) = (s : Qb →+* Qb).comp (m : Qb →+* Qb) := by
  ext x; rfl

theorem nu_comp {a : ℕ} {M : Fld} [NumberField M] {ι : Ql p ≃+* ℂ} {u : ℤ} {ν : HodgeTateWeightFamily p} {A : Rep a (Ol p)}
    {α : Cusp M (Fin a)} (h : Aut M ι u ν A α) (m : G) (hm : m ∈ Gal M) (j : Qb →+* Ql p) :
    ν (j.comp (m : Qb →+* Qb)) = ν j := by
  have h1 := h.inf (j.comp (m : Qb →+* Qb))
  have e : ι.toRingHom.comp (j.comp (m : Qb →+* Qb)) = (ι.toRingHom.comp j).comp (m : Qb →+* Qb) := rfl
  rw [e, restrictComplexEmbedding_comp M m hm, h.inf j] at h1
  have hinj : Function.Injective fun a : ℤ => (u : ℂ) / 2 - (a : ℂ) := fun a b hab => by simpa using hab
  exact (Multiset.map_injective hinj h1).symm

theorem infinityType_single {M : Fld} (x : W0.C M) (j : Qb →+* ℂ) : RegularReciprocity.World.isobaricInfinityType (W := W0) {x} j = W0.inf x j := by
  simp [RegularReciprocity.World.isobaricInfinityType]

theorem exists_baseChange_same_infinityType (T : SharedTransferHypotheses) (hg : W0.GaloisRepOfForms False) (ι : Ql p ≃+* ℂ) (M M' : Fld) [NumberField M] [NumberField M']
    (hM : Fd M) (hM' : Fd M') (le : M ≤ M') (N : ℕ) (hN : 0 < N) (R : Rep N (Ol p)) (w : ℤ) (β : W0.C M)
    (hrep : IsRep (Gal M) R) (hunr : AutomorphyLifting.UnrAe M R) (hirr : Irr (Gal M') (gen R))
    (hmt : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {β} w (gen R)) (halg : RegularReciprocity.World.Alg (W := W0) {β} w)
    (hreg : RegularReciprocity.World.Reg (W := W0) {β}) :
    ∃ β' : W0.C M', RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {β'} w (gen R) ∧ RegularReciprocity.World.Alg (W := W0) {β'} w ∧
      RegularReciprocity.World.Reg (W := W0) {β'} ∧ (∀ P : Ideal Zb, P.IsMaximal → W0.sph β P → W0.sph β' P) ∧
      ∀ e, W0.inf β' e = W0.inf β e := by
  obtain ⟨nL, -⟩ := FirstFillerConstruction.nice_of T p M hM
  obtain ⟨nL', -⟩ := FirstFillerConstruction.nice_of T p M' hM'
  have hrep' : IsRep (Gal M') R := RestrictionToExtension.rep_up hrep le
  have hunr' : AutomorphyLifting.UnrAe M' R := RestrictionToExtension.unramifiedAlmostEverywhere_of_le hunr le
  have gL := (T.brG p N M inferInstance).1 R
  have gL' := (T.brG p N M' inferInstance).1 R
  obtain ⟨A', hA'⟩ := T.win.laws.bc M M' nL nL' le {β}
  have hm := (T.win.calc'.m M nL p ι N {β} w (gen R) (gL.1.1 hrep) (gL.2.1.1 hunr)).2 hmt
  have hmt' : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι A' w (gen R) := (hm.2.2.2.1 M' A' nL' le).1 hA'
  have hi := T.win.laws.baseChangeInput M M' nL nL' le {β} A' hA'
  have halg' : RegularReciprocity.World.Alg (W := W0) A' w := fun j z hz => halg j z (by rw [hi] at hz; exact hz)
  have hreg' : RegularReciprocity.World.Reg (W := W0) A' := fun j => by rw [hi]; exact hreg j
  have hpA : RegularReciprocity.World.IsPolarisedIf (W := W0) False A' := fun h => h.elim
  obtain ⟨β', rfl⟩ := (T.win.cusp p ι False hg M' A' w nL' halg' hreg' hpA).2 N (gen R) hN (gL'.1.1 hrep')
    (gL'.2.1.1 hunr') (gL'.2.2.1.1 hirr) hmt'
  refine ⟨β', hmt', halg', hreg', fun P hP hs => ?_, fun e => ?_⟩
  · have := (T.win.laws.bcx M M' nL nL' le {β} {β'} hA' P hP (by simpa [RegularReciprocity.World.isobaricSpherical] using hs)).1
    simpa [RegularReciprocity.World.isobaricSpherical] using this
  · have := hi e
    rwa [infinityType_single, infinityType_single] at this

end AutomorphicFormAscent
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace FillerTransport
open InfinityTypeTransport AutomorphicFormAscent UntensorStages
variable {p n : ℕ} [Fact p.Prime]

theorem moveFil (T : SharedTransferHypotheses) (hg : W0.GaloisRepOfForms False) (ι : Ql p ≃+* ℂ) {K Y : Fld} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    (H : IrreducibleRepHypotheses K Y μ r) {M M' : Fld} [NumberField M] [NumberField M'] (hM : Fd M) (hM' : Fd M') (le : M ≤ M')
    (hext : Ext K M' Y) (hKM : K ≤ M) (hKM' : K ≤ M') {I : Type} [Fintype I] {σ σ' : I → G}
    (hσ : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) (f : Fil M p) (hf : FilB ι r μ M σ f) :
    ∃ β' : W0.C M', (∀ e, W0.inf β' e = W0.inf f.β e) ∧ FilB ι r μ M' σ' ⟨f.a, f.A, f.u, f.w, f.ν, β'⟩ := by
  obtain ⟨α, haut, hsph⟩ := hf.aut
  have hpos := hf.pos
  have fin' : FiniteDimensional ℚ M' := inferInstance
  obtain ⟨hrA, huA⟩ := FillerTensorIrreducible.rep_of_aut T ι M hM f.a hpos _ _ _ _ haut
  have hrA' : IsRep (Gal M') f.A := RestrictionToExtension.rep_up hrA le
  have hiA : Irr (Gal M') (gen f.A) := FillerTensorIrreducibility.irreducible_generic_of_irrH T f.A f.A hpos hrA' hrA' (hf.str M' le fin')
  obtain ⟨α', haut', hsp'⟩ := T.bc p f.a ι M M' f.u f.ν f.A α hpos hM hM' le haut hiA
  have hrM : IsRep (Gal M) r := RestrictionToExtension.rep_up H.rep hKM
  have huM : AutomorphyLifting.UnrAe M r := RestrictionToExtension.unramifiedAlmostEverywhere_of_le H.unr hKM
  have tl := T.auxiliaryHypothesis₃ p n f.a M r r f.A hM hrM hrM hrA
  have hIT : IsIrreducibleOnCyclotomicTower M' (tn r f.A) := hf.fr M' le fin' (H.irr M' hKM' fin' hext.disj)
  have hrT' : IsRep (Gal M') (tn r f.A) := RestrictionToExtension.rep_up tl.1 le
  have hna : 0 < n * f.a := Nat.mul_pos (by have := H.one; omega) hpos
  have hiT := FillerTensorIrreducibility.irreducible_generic_of_irrH T (tn r f.A) (tn r f.A) hna hrT' hrT' hIT
  obtain ⟨β', h1, h2, h3, h4, h5⟩ := exists_baseChange_same_infinityType T hg ι M M' hM hM' le (n * f.a) hna (tn r f.A) (f.w + f.u) f.β tl.1
    (tl.2.2.2.1 huM huA) hiT hf.mt hf.alg hf.reg
  refine ⟨β', h5, ⟨hpos, ⟨α', haut', fun P hP hpP => hsp' P hP (hsph P hP hpP)⟩, strH_up hf.str le,
    freeT_up hf.fr le, hf.sw, h1, h2, h3, fun P hP hpP => h4 P hP (hf.sph P hP hpP), fun j => ?_⟩⟩
  have e1 : ∀ i, σ' i = σ i * ((σ i)⁻¹ * σ' i) := fun i => by rw [mul_inv_cancel_left]
  have hs := hf.sum j
  have ea : ∑ i, W0.inf β' ((ι.toRingHom.comp j).comp (σ' i : Qb →+* Qb)) =
      ∑ i, W0.inf f.β ((ι.toRingHom.comp j).comp (σ i : Qb →+* Qb)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [h5, e1 i, coe_mul, ← RingHom.comp_assoc, inf_comp M f.β _ (hσ i)]
  have eb : ∑ i, multisetSumset (μ j) (f.ν (j.comp (σ' i : Qb →+* Qb))) = ∑ i, multisetSumset (μ j) (f.ν (j.comp (σ i : Qb →+* Qb))) :=
    Finset.sum_congr rfl fun i _ => by
      rw [e1 i, coe_mul, ← RingHom.comp_assoc, nu_comp haut _ (hσ i)]
  show ∑ i, W0.inf β' ((ι.toRingHom.comp j).comp (σ' i : Qb →+* Qb)) =
    (∑ i, multisetSumset (μ j) (f.ν (j.comp (σ' i : Qb →+* Qb)))).map fun m : ℤ => ((f.w + f.u : ℤ) : ℂ) / 2 - m
  rw [ea, eb]
  exact hs

end FillerTransport
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace FillerRepDistinctWeights
open InfinityTypeTransport AutomorphicFormAscent FillerTransport UntensorStages
variable {p n : ℕ} [Fact p.Prime]

theorem fin_cases' {t : ℕ} (k : Fin (t + 1)) : k = Fin.last t ∨ ∃ i : Fin t, k = Fin.castSucc i := by
  induction k using Fin.lastCases with
  | last => exact Or.inl rfl
  | cast i => exact Or.inr ⟨i, rfl⟩

def τe {M : Fld} {t : ℕ} (f : Fin t → Fil M p) : Fin t ⊕ Fin t → ℕ := Sum.elim (fun i => (f i).a) (fun i => n * (f i).a)

def τr {M : Fld} {t : ℕ} (r : Rep n (Ol p)) (f : Fin t → Fil M p) : ∀ l, Rep (τe (n := n) f l) (Ol p)
  | .inl i => (f i).A
  | .inr i => tn r (f i).A

theorem rep_of_fil (T : SharedTransferHypotheses) {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {M : Fld} [NumberField M] {I : Type}
    [Fintype I] {σ : I → G} (hM : Fd M) (f : Fil M p) (hf : FilB ι r μ M σ f) :
    IsRep (Gal M) f.A ∧ AutomorphyLifting.UnrAe M f.A := by
  obtain ⟨α, haut, -⟩ := hf.aut
  exact FillerTensorIrreducible.rep_of_aut T ι M hM f.a hf.pos _ _ _ _ haut

theorem nodup_filtration_weights {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {M : Fld} [NumberField M] {I : Type}
    [Fintype I] {σ : I → G} (f : Fil M p) (hf : FilB ι r μ M σ f) (e : Qb →+* Ql p) : (f.ν e).Nodup := by
  obtain ⟨α, haut, -⟩ := hf.aut
  exact (haut.reg e).1

end FillerRepDistinctWeights
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace UntensorStep
open InfinityTypeTransport AutomorphicFormAscent FillerTransport FillerRepDistinctWeights UntensorStages
variable {p n : ℕ} [Fact p.Prime]

theorem inductionStep_holds : UntensoringStep := by
  intro I hU hO p n _ ι K Y μ r D t L M _ σ f H hs
  have T := I.sharedTransfer
  have hL : Fd L := hs.fr.splitFieldPair₃.fdL
  have hM : Fd M := hs.fr.splitFieldPair₃.fdM
  have hKM : K ≤ M := T.avoidFieldsTransfer.2.2.2.1 K M Y hs.fr.extM
  have kl := T.avoidFieldsTransfer.2.2.2.2.2.2.2.2.2
  have hC : ∀ i : Fin t, ∃ C : ℤ, ∀ e, ∀ x ∈ (f i).ν e, ∀ y ∈ (f i).ν e, |x - y| ≤ C := fun i => by
    obtain ⟨α, ha, -⟩ := (hs.fil i).aut
    exact kl p _ M ι _ _ _ α ha
  choose C hC using hC
  have hB : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ h : 0 < t, ∀ e, ∀ x ∈ W0.inf (f ⟨0, h⟩).β e, ∀ y ∈ W0.inf (f ⟨0, h⟩).β e,
      ‖x - y‖ ≤ C0 := by
    by_cases h : 0 < t
    · obtain ⟨C0, h0, hC0⟩ := inf_bd M (f ⟨0, h⟩).β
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
  have hτ : ∀ l, IsRep (Gal M) (τr r f l) ∧ AutomorphyLifting.UnrAe M (τr r f l) := fun l => by
    rcases l with i | i
    · exact rep_of_fil T hM (f i) (hs.fil i)
    · have hrM : IsRep (Gal M) r := RestrictionToExtension.rep_up H.rep hKM
      have ⟨hrA, huA⟩ := rep_of_fil T hM (f i) (hs.fil i)
      have tl := T.auxiliaryHypothesis₃ p n (f i).a M r r (f i).A hM hrM hrM hrA
      exact ⟨tl.1, tl.2.2.2.1 (RestrictionToExtension.unramifiedAlmostEverywhere_of_le H.unr hKM) huA⟩
  obtain ⟨Y', hY', -⟩ := T.avoidFieldsTransfer.1 L Y hL H.fin
  obtain ⟨L', iM', σ', a, A, u, w, ν, -, hσ, hfr, hfil, hgap, hfree⟩ :=
    hO p n ι K Y Y' μ r D L M σ κ (Fin t ⊕ Fin t) (τe f) (τr r f) H hs.fr hY' hτ
  have le : M ≤ M ⊔ L' := le_sup_left
  have hM' : Fd (M ⊔ L') := hfr.splitFieldPair₃.fdM
  have hKM' : K ≤ M ⊔ L' := T.avoidFieldsTransfer.2.2.2.1 K _ Y hfr.extM
  have hmv := fun i => moveFil T I.gal ι H hM hM' le hfr.extM hKM hKM' hσ (f i) (hs.fil i)
  choose β' hβ' hFB using hmv
  obtain ⟨βn, hmt, halg, hreg, hsph, hsum⟩ := hfil.beta
  let g : Fin t → Fil (M ⊔ L') p := fun i => ⟨(f i).a, (f i).A, (f i).u, (f i).w, (f i).ν, β' i⟩
  let gn : Fil (M ⊔ L') p := ⟨a, A, u, w, ν, βn⟩
  have hgn : FilB ι r μ (M ⊔ L') σ' gn := ⟨hfil.pos, hfil.aut, hfil.str, hfil.fr, hfil.sw, hmt, halg, hreg, hsph, hsum⟩
  have hνn : ∀ e, (ν e).Nodup := nodup_filtration_weights gn hgn
  let f' : Fin (t + 1) → Fil (M ⊔ L') p := Fin.snoc (α := fun _ => Fil (M ⊔ L') p) g gn
  have fl : f' (Fin.last t) = gn := Fin.snoc_last (α := fun _ => Fil (M ⊔ L') p) _ _
  have fc : ∀ i, f' (Fin.castSucc i) = g i := fun i => Fin.snoc_castSucc (α := fun _ => Fil (M ⊔ L') p) _ _ _
  refine ⟨L', M ⊔ L', iM', σ', f', ⟨hfr, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
      · rw [fc, fc]; exact freeT_up (hs.free0 i j hi0 (fun h => hij (by rw [h]))) le
  · intro i j hij
    rcases fin_cases' j with rfl | ⟨j, rfl⟩
    · rcases fin_cases' i with rfl | ⟨i, rfl⟩
      · exact absurd hij (lt_irrefl _)
      · rw [fl, fc]; exact hfree (.inl i)
    · rcases fin_cases' i with rfl | ⟨i, rfl⟩
      · exact absurd hij (not_lt.2 (Fin.le_last _))
      · rw [fc, fc]; exact freeT_up (hs.free i j (Fin.castSucc_lt_castSucc_iff.1 hij)) le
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
        refine nodup_sumM_of_large_gaps _ _ _ C0 ?_ (hνn _) (hC0 ht e) fun x hx y hy hxy => ?_
        · have := (hs.fil ⟨0, ht⟩).reg e; rwa [infinityType_single] at this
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
        exact WeightSumMultiset.nodup_sumset₃ _ _ (C i) (nodup_filtration_weights (f i) (hs.fil i) e) (hνn e) (hC i e)
          fun x hx y hy hxy => lt_of_le_of_lt (hκi i) (hgap e x hx y hy hxy)
    · rcases fin_cases' i with rfl | ⟨i, rfl⟩
      · exact absurd hij (not_lt.2 (Fin.le_last _))
      · rw [fc, fc]; exact hs.nd i j (Fin.castSucc_lt_castSucc_iff.1 hij) e
  · intro h
    have e0 : (⟨0, by omega⟩ : Fin (t + 1)) = Fin.castSucc ⟨0, h⟩ := rfl
    rw [e0, fc]

end UntensorStep
end DeRhamReciprocity.N
end
end
section

namespace DeRhamReciprocity.N.UntensorStages

theorem untensoringStep_holds : UntensoringStep := DeRhamReciprocity.N.UntensorStep.inductionStep_holds

end DeRhamReciprocity.N.UntensorStages

end
