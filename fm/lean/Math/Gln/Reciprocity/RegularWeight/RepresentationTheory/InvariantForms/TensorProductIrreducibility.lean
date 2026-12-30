import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.TensorPermutation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Substatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open RegularReciprocity (W0)
namespace FillerTensorStatements
open FillerStages

def FillerTensorsIrreducible : Prop := SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (L : Fld) [NumberField L] (ρ B : Rep n (Ol p)) (t : ℕ)
  (f : ℕ → Fil L p), 0 < n → Fd L → IsRep (Gal L) ρ → IsRep (Gal L) B → RegularElementsSpan₂ L ρ B →
  (∀ j < t, IsRep (Gal L) (f j).A ∧ HasBigAdjointImage L (f j).A) → (0 < t → n + 1 < (f 0).m) →
  (∀ j < t, 0 < j → n * (f 0).m + 1 < (f j).m) → (∀ i < t, ∀ j < t, i < j → (f i).m + 1 < (f j).m) →
  (∀ j < t, 0 < j → ∀ τ, RegularReciprocity.IsTens (Gal L) (gen (tn ρ (f 0).A)) (gen (f j).A) τ → RegularReciprocity.St.Irr L τ) ∧
  ∀ i < t, ∀ j < t, i ≠ j → ∀ τ, RegularReciprocity.IsTens (Gal L) (gen (f i).A) (gen (f j).A) τ → RegularReciprocity.St.Irr L τ

def SphericalOfTensor : Prop := RegularReciprocity.W0.Laws → RegularReciprocity.W0.Calc → ∀ (L : Fld), RegularReciprocity.Nice L → ∀ (s α β : W0.C L) (u v : ℤ) (P : Ideal Zb),
  P.IsMaximal → RegularReciprocity.World.IsSatakeTensor₂ (W := W0) {s} {α} {β} → RegularReciprocity.World.Alg (W := W0) {α} u → RegularReciprocity.World.Alg (W := W0) {β} v →
  W0.sph α P → W0.sph β P → W0.sph s P

end FillerTensorStatements
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace FillerTensorIrreducibility
open FillerTensorStatements TensorSwap

variable {p : ℕ} [Fact p.Prime]

theorem irrH_of_span {n : ℕ} {L : Fld} {ρ B : Rep n (Ol p)} (h : RegularElementsSpan₂ L ρ B) : IsIrreducibleOnCyclotomicTower L ρ := by
  unfold IsIrreducibleOnCyclotomicTower Spans
  apply top_unique
  rw [← h.1]
  exact Submodule.span_mono (Set.image_mono fun g hg => hg.1)

theorem irr_tens (T : SharedTransferHypotheses) {a b : ℕ} {L : Fld} [NumberField L] (X : Rep a (Ol p)) (Y : Rep b (Ol p))
    (h : Irr (Gal L) (gen (tn X Y))) (τ : DworkFamily.St.Rep p (a * b)) (hτ : RegularReciprocity.IsTens (Gal L) (gen X) (gen Y) τ) :
    RegularReciprocity.St.Irr L τ := by
  have hb := (T.brG p (a * b) L inferInstance).1 (tn X Y)
  have ht := ((T.brG p a L inferInstance).1 X).2.2.2.2.2.2.2.2.2 b Y
  refine irr_congr (fun g hg => ?_) (hb.2.2.1.1 h)
  apply Units.ext
  rw [hτ g hg, ht g hg]

theorem irrH_tensor_of_dense (T : SharedTransferHypotheses) {m k : ℕ} {L : Fld} [NumberField L] (A : Rep m (Ol p)) (X : Rep k (Ol p))
    (hA : IsRep (Gal L) A) (norms_le_uniformBound : HasBigAdjointImage L A) (hX : IsRep (Gal L) X) (hk : k + 1 < m) (hXi : IsIrreducibleOnCyclotomicTower L X) :
    IsIrreducibleOnCyclotomicTower L (tn X A) := by
  have hm : 0 < m := by omega
  have hd := (T.jd1 T.jd0 p m k L A X inferInstance hA hX norms_le_uniformBound).1 hk
  exact (T.spanT p m k L A X X hm inferInstance hA hX hX).1 hd hXi

theorem irreducible_generic_of_irrH (T : SharedTransferHypotheses) {m k : ℕ} {L : Fld} [NumberField L] (A : Rep m (Ol p)) (X : Rep k (Ol p))
    (hm : 0 < m) (hA : IsRep (Gal L) A) (hX : IsRep (Gal L) X) (h : IsIrreducibleOnCyclotomicTower L X) : Irr (Gal L) (gen X) :=
  (T.spanT p m k L A X X hm inferInstance hA hX hX).2.2.2 h

theorem fillerTensorsIrreducible_holds : FillerTensorsIrreducible := by
  intro T p n _ L _ ρ B t f hn hLd hρ hB hsp hA h0 norms_le_uniformBound hinc
  have hρi := irrH_of_span hsp
  have hAi : ∀ j < t, IsIrreducibleOnCyclotomicTower L (f j).A := fun j hj =>
    (T.jd1 T.jd0 p _ n L _ ρ inferInstance (hA j hj).1 hρ (hA j hj).2).2.2.1
  have hpos : ∀ j < t, 0 < (f j).m := fun j hj => by have := (hA j hj).2.1; omega
  have hpair : ∀ i < t, ∀ j < t, i < j → Irr (Gal L) (gen (tn (f i).A (f j).A)) := by
    intro i hi j hj hij
    have h1 := irrH_tensor_of_dense T (f j).A (f i).A (hA j hj).1 (hA j hj).2 (hA i hi).1 (hinc i hi j hj hij) (hAi i hi)
    have hr := (T.auxiliaryHypothesis₃ p _ _ L (f i).A (f i).A (f j).A hLd (hA i hi).1 (hA i hi).1 (hA j hj).1).1
    exact irreducible_generic_of_irrH T (f j).A _ (hpos j hj) (hA j hj).1 hr h1
  refine ⟨fun j hj hj0 τ hτ => ?_, fun i hi j hj hij τ hτ => ?_⟩
  · have ht0 : 0 < t := by omega
    have hR := (T.auxiliaryHypothesis₃ p _ _ L ρ ρ (f 0).A hLd hρ hρ (hA 0 ht0).1).1
    have hRi := irrH_tensor_of_dense T (f 0).A ρ (hA 0 ht0).1 (hA 0 ht0).2 hρ (h0 ht0) hρi
    have h2 := irrH_tensor_of_dense T (f j).A (tn ρ (f 0).A) (hA j hj).1 (hA j hj).2 hR (norms_le_uniformBound j hj hj0) hRi
    have hr := (T.auxiliaryHypothesis₃ p _ _ L (tn ρ (f 0).A) (tn ρ (f 0).A) (f j).A hLd hR hR (hA j hj).1).1
    exact irr_tens T _ _ (irreducible_generic_of_irrH T (f j).A _ (hpos j hj) (hA j hj).1 hr h2) τ hτ
  · rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact irr_tens T _ _ (hpair i hi j hj h) τ hτ
    · have ht := ((T.brG p _ L inferInstance).1 (f j).A).2.2.2.2.2.2.2.2.2 _ (f i).A
      exact swap_tens hτ ht (irr_tens T _ _ (hpair j hj i hi h) _ ht)

end FillerTensorIrreducibility
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical

noncomputable section
namespace DeRhamReciprocity
open RegularReciprocity (W0)
namespace TensorFactorSphericity
open FillerTensorStatements

theorem innerProduct_single₂ {L : DworkFamily.St.Fld} (x : W0.C L) (T : RegularReciprocity.W0.I L) : RegularReciprocity.World.ip (W := W0) {x} T = T.count x := by
  simp [RegularReciprocity.World.ip]

theorem sphericalOfTensor_holds : SphericalOfTensor := by
  intro hL hC L hN s α β u v P hP hten hα hβ hsa hsb
  have hA := hC.a L hN
  have htempered : RegularReciprocity.World.IsTemperedAlmostEverywhere₂ (W := W0) {β} := ((hA.1 {β}).2.2.2.2.2.1 v hβ).1
  obtain ⟨π', -, hdu, -⟩ := hL.du L hN α
  have hD : RegularReciprocity.World.IsSatakeDual (W := W0) {α} {π'} := by
    obtain ⟨S, hS⟩ := (hA.1 {α}).1
    refine ⟨S, fun Q hQ hoff => ?_⟩
    have h1 := (hS Q hQ hoff).1 α (Multiset.mem_singleton_self _)
    simp only [RegularReciprocity.World.satI, Multiset.singleton_bind]
    exact (hdu Q hQ).2 h1
  obtain ⟨T', hT'⟩ := hL.ten L hN {β} {π'} htempered
  have hip := (hA.2.1 {s} {α} {β} {β} hten).2.2 {π'} T' hD hT'
  rw [innerProduct_single₂, innerProduct_single₂, Multiset.count_singleton_self] at hip
  have hmem : s ∈ T' := Multiset.count_pos.1 (by omega)
  have hsph := (hL.tensorExactSpherical₂ L hN {β} {π'} T' htempered hT' P hP (fun x hx => by
    rw [Multiset.mem_singleton] at hx; subst hx; exact hsb) (fun x hx => by
    rw [Multiset.mem_singleton] at hx; subst hx; exact (hdu P hP).1.2 hsa)).1
  exact hsph s hmem

end TensorFactorSphericity
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open RegularReciprocity (W0)
namespace FillerWeights
open FillerStages FillerTensorStatements TensorSwap

variable {p n : ℕ} [Fact p.Prime]

theorem fil_w (T : SharedTransferHypotheses) {𝓛 : LocalTheoryOverP} {b : Prop} {L : Fld} [NumberField L] {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p}
    {ρ : Rep n (Ol p)} {f : Fil L p} (hLd : Fd L) (hF : FillerProperties 𝓛 b L ι μ ρ f) (hm : 0 < f.m) :
    ∃ α' : W0.C L, IsRep (Gal L) f.A ∧ AutomorphyLifting.UnrAe L f.A ∧
      RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {α'} (AutomorphyLifting.E.hf (n * f.m) - AutomorphyLifting.E.hf n) (gen f.A) ∧
      RegularReciprocity.World.WtI (W := W0) ι {α'} (AutomorphyLifting.E.hf (n * f.m) - AutomorphyLifting.E.hf n) f.ν ∧
      (∀ P, Sph f.α P → W0.sph α' P) ∧ RegularReciprocity.World.IsPolarisedIf (W := W0) b {α'} := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := F.AutomorphyTransferEquivalence.fwd T.win.laws T.brG T.brA ι L _ f.ν f.A f.α hm hLd hF.sd.aut
  have hb := (T.brA T.win.laws p f.m ι L (F.AutomorphyTransferEquivalence.nice_of T.brG p L hLd)).2 f.α hm hF.sd.aut.conjSelfDual₂.1
  exact ⟨_, h1, h2, h3, h4, fun P hP => h5 P hP _ (Multiset.mem_singleton_self _),
    fun _ => ⟨1, F.AutomorphyTransferEquivalence.sgn_of T.brG p L hLd, ((hb.2.2.2.1 hLd).1 hF.sd.aut.conjSelfDual₂)⟩⟩

theorem sub_inj' (c : ℂ) : Function.Injective fun z : ℤ => c - (z : ℂ) := by
  intro a b h
  simpa using h

theorem multisetSumset_map_half_sub (c1 c2 : ℤ) (s t : Multiset ℤ) :
    RegularReciprocity.pairwiseSums (s.map fun m : ℤ => (c1 : ℂ) / 2 - m) (t.map fun m : ℤ => (c2 : ℂ) / 2 - m) =
      (RegularReciprocity.pairwiseSums s t).map fun m : ℤ => ((c1 : ℂ) / 2 + (c2 : ℂ) / 2) - m :=
  multisetSumset_map s t _ _ _ fun x y => by push_cast; ring

theorem nodup_multisetSumset_map_half_sub (c1 c2 : ℤ) (s t : Multiset ℤ) (h : (RegularReciprocity.pairwiseSums s t).Nodup) :
    (RegularReciprocity.pairwiseSums (s.map fun m : ℤ => (c1 : ℂ) / 2 - m) (t.map fun m : ℤ => (c2 : ℂ) / 2 - m)).Nodup := by
  rw [multisetSumset_map_half_sub]
  exact h.map (sub_inj' _)

theorem inf_of_wt {L : Fld} {ι : Ql p ≃+* ℂ} {x : W0.C L} {w : ℤ} {ν : HodgeTateWeightFamily p} (h : RegularReciprocity.World.WtI (W := W0) ι {x} w ν)
    (e : Qb →+* ℂ) : W0.inf x e = (ν (ι.symm.toRingHom.comp e)).map fun m : ℤ => (w : ℂ) / 2 - m := by
  have := h (ι.symm.toRingHom.comp e)
  rw [F.AutomorphyTransferEquivalence.comp_symm, F.AutomorphyTransferEquivalence.infinityType_singleton] at this
  exact this

end FillerWeights
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open RegularReciprocity (W0)
namespace UntensorFinalStage
open FillerStages FillerTensorStatements TensorSwap FillerWeights

theorem untensoringGivesForm_of (hI : FillerTensorsIrreducible) (hS : SphericalOfTensor) : UntensoringGivesForm := by
  intro 𝓛 b T hl hg hu p n _ ι K Y _ μ ρ B π h t L _ π₁ f hs ht
  obtain ⟨h1, -, -, -, -, -⟩ := h
  have hn : 0 < n := by omega
  have hLd : Fd L := hs.ext.fd
  have hN : RegularReciprocity.Nice L := F.AutomorphyTransferEquivalence.nice_of T.brG p L hLd
  have hfin : FiniteDimensional ℚ L := inferInstance
  have hbigA : ∀ j < t, HasBigAdjointImage L (f j).A := fun j hj => (hs.fil j hj).sd.big
  have hpos : ∀ j < t, 0 < (f j).m := fun j hj => by have := (hbigA j hj).1; omega
  have hrepA : ∀ j < t, IsRep (Gal L) (f j).A := fun j hj =>
    (F.AutomorphyTransferEquivalence.fwd T.win.laws T.brG T.brA ι L _ _ _ _ (hpos j hj) hLd (hs.fil j hj).sd.aut).1
  have hrepB : IsRep (Gal L) B := (F.AutomorphyTransferEquivalence.fwd T.win.laws T.brG T.brA ι L _ _ _ _ hn hLd hs.mat.aut).1
  obtain ⟨hi0, hij⟩ := hI T p n L ρ B t f hn hLd hs.mat.rep hrepB hs.mat.span
    (fun j hj => ⟨hrepA j hj, hbigA j hj⟩) hs.big0 hs.big hs.inc
  set N := (f 0).m ^ 2 * (n * (f 0).m ^ 2) ^ 2 + 1 with hNdef
  have hjt : ∀ j : Fin (N + 1), j.val < t := fun j => by have := j.2; omega
  choose α' hα' using fun j : Fin (N + 1) => fil_w T hLd (hs.fil j.val (hjt j)) (hpos _ (hjt j))
  have hgρ := (T.brG p n L hfin).1 ρ
  have hpolif : RegularReciprocity.PolIf b L ι (gen ρ) := fun hb =>
    ⟨_, 1, F.AutomorphyTransferEquivalence.sgn_of T.brG p L hLd, PolarisedTraceIdentity.polarisedTraces_of_isSymmetricallyPolarised ι L _ ρ hs.mat.rep.1 (hs.pol hb)⟩
  have e0 : ((0 : Fin (N + 1)) : ℕ) = 0 := Fin.val_zero _
  have hwu : ∀ m : ℕ, AutomorphyLifting.E.hf n + (AutomorphyLifting.E.hf (n * m) - AutomorphyLifting.E.hf n) = AutomorphyLifting.E.hf (n * m) := fun m => by ring
  obtain ⟨s, hmt, halg, hreg, polarization_condition, hten⟩ := hu p ι b hg L n N (fun j => (f j.val).m) (gen ρ)
    (fun j => gen (f j.val).A) (fun j => gen (tn ρ (f j.val).A)) α' (fun j => (f j.val).β) (AutomorphyLifting.E.hf n)
    (fun j => AutomorphyLifting.E.hf (n * (f j.val).m) - AutomorphyLifting.E.hf n) hN hn (by simp only [e0]; omega)
    (hgρ.1.1 hs.mat.rep) (hgρ.2.1.1 hs.mat.unr) hpolif
    (fun j => by
      have hj := hjt j
      have hA := (T.brG p _ L hfin).1 (f j.val).A
      have hF := hs.fil j.val hj
      refine ⟨hA.1.1 (hα' j).1, hA.2.1.1 (hα' j).2.1,
        hA.2.2.2.2.2.1.1 (T.jd1 T.jd0 p _ n L _ ρ hfin (hrepA _ hj) hs.mat.rep (hbigA _ hj)).2.1,
        hgρ.2.2.2.2.2.2.2.2.2 _ (f j.val).A, (hα' j).2.2.1, F.AutomorphyTransferEquivalence.alg_of_wt (hα' j).2.2.2.1, (hα' j).2.2.2.2.2,
        ?_, ?_, ?_⟩
      · simp only [hwu]; exact hF.mt
      · simp only [hwu]; exact F.AutomorphyTransferEquivalence.alg_of_wt hF.wt
      · exact F.AutomorphyTransferEquivalence.reg_of_wt hF.wt fun e => (hF.reg e).1)
    (fun j hj0 => by
      have hj := hjt j
      have hjp : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext (by rw [h, e0])))
      refine ⟨fun τ hτ => ?_, fun e => ?_⟩
      · exact hi0 j.val hj hjp τ hτ
      · simp only [e0]
        rw [inf_of_wt (hs.fil 0 (by omega)).wt, inf_of_wt (hα' j).2.2.2.1]
        exact nodup_multisetSumset_map_half_sub _ _ _ _ (hs.nd0 j.val hj hjp _))
    (fun i j hne => by
      have hi := hjt i
      have hj := hjt j
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      refine ⟨fun τ hτ => hij i.val hi j.val hj hne' τ hτ, fun e => ?_⟩
      rw [inf_of_wt (hα' i).2.2.2.1, inf_of_wt (hα' j).2.2.2.1]
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact nodup_multisetSumset_map_half_sub _ _ _ _ (hs.nd i.val hi j.val hj h _)
      · rw [multisetSumset_comm]
        exact nodup_multisetSumset_map_half_sub _ _ _ _ (hs.nd j.val hj i.val hi h _))
  have hF0 := hs.fil (0 : Fin (N + 1)).val (hjt 0)
  refine ⟨L, s, hs.ext, ⟨hmt, fun j' => ?_, polarization_condition, fun hsph P hP hpP => ?_⟩⟩
  · have h0 := (hten 0).2 (ι.toRingHom.comp j')
    have ha := (hα' 0).2.2.2.1 j'
    have hb := hF0.wt j'
    rw [F.AutomorphyTransferEquivalence.infinityType_singleton] at ha hb
    rw [F.AutomorphyTransferEquivalence.infinityType_singleton]
    rw [ha] at h0
    have hb' : W0.inf (f (0 : Fin (N + 1)).val).β (ι.toRingHom.comp j') = _ := hb
    have hcard := (hF0.sd.aut.reg j').2
    have hpos0 := hpos _ (hjt 0)
    refine T.win.basic.ms.2.1 _ _ _ (fun hz => ?_) (h0.trans (hb'.trans ?_))
    · have := congrArg Multiset.card hz
      rw [Multiset.card_map, hcard, Multiset.card_zero] at this
      omega
    · rw [multisetSumset_map_half_sub]
      congr 1
      funext z
      push_cast
      ring
  · exact hS T.win.laws T.win.calc' L hN s (α' 0) (f (0 : Fin (N + 1)).val).β _ _ P hP (hten 0).1
      (F.AutomorphyTransferEquivalence.alg_of_wt (hα' 0).2.2.2.1) (F.AutomorphyTransferEquivalence.alg_of_wt hF0.wt)
      ((hα' 0).2.2.2.2.1 P (hF0.sd.sph P hP hpP)) (hF0.sph hsph P hP hpP)

end UntensorFinalStage
end DeRhamReciprocity
end
end
section

namespace DeRhamReciprocity
namespace FillerStages

theorem untensoringGivesForm_holds : UntensoringGivesForm := UntensorFinalStage.untensoringGivesForm_of FillerTensorIrreducibility.fillerTensorsIrreducible_holds TensorFactorSphericity.sphericalOfTensor_holds

end FillerStages
end DeRhamReciprocity

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DeRhamReciprocity.InducedTensorStatements
namespace TowerInclusion

theorem le_of_tower₃ {L M : Fld} (h : PolarisedDeformation.FieldTower₃ L M) : L ≤ M := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨d, hd⟩ := hs
    exact ih.trans hd.2.2.2.1

end TowerInclusion

theorem compositeFieldAdmissible_holds : CompositeFieldAdmissible := by
  intro L M L' hL hM hL' hLL' hT _ _
  rw [sup_comm]
  exact PolarisedDeformation.hf.fd_sup hL hM hL' (TowerInclusion.le_of_tower₃ hT) hLL'

end DeRhamReciprocity.InducedTensorStatements

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.InducedTensorStatements.InducingCharacter

theorem gal_sup {A B : Fld} {g : G} : g ∈ Gal (A ⊔ B) ↔ g ∈ Gal A ∧ g ∈ Gal B := by
  show g ∈ (A ⊔ B).fixingSubgroup ↔ g ∈ A.fixingSubgroup ∧ g ∈ B.fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup]; rfl

theorem gal_le {A B : Fld} (h : A ≤ B) {g : G} (hg : g ∈ Gal B) : g ∈ Gal A :=
  IntermediateField.fixingSubgroup_antitone h hg

variable {c : ℕ} {L M L' : Fld} {σ y : Fin c → G}

theorem reps (hL : L ≤ L') (hu : ∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal M) (hy : ∀ i, y i ∈ Gal L')
    (hm : ∀ i, (σ i)⁻¹ * y i ∈ Gal M) : RegularReciprocity.Reps L' (L' ⊔ M) y := by
  refine ⟨hy, fun g hg => ?_⟩
  have key : ∀ i, (y i)⁻¹ * g ∈ Gal M ↔ (σ i)⁻¹ * g ∈ Gal M := fun i => by
    have e : (σ i)⁻¹ * g = ((σ i)⁻¹ * y i) * ((y i)⁻¹ * g) := by group
    constructor
    · intro h; rw [e]; exact mul_mem (hm i) h
    · intro h
      have e2 : (y i)⁻¹ * g = ((σ i)⁻¹ * y i)⁻¹ * ((σ i)⁻¹ * g) := by group
      rw [e2]; exact mul_mem (inv_mem (hm i)) h
  obtain ⟨i, hi, hiu⟩ := hu g (gal_le hL hg)
  refine ⟨i, gal_sup.2 ⟨mul_mem (inv_mem (hy i)) hg, (key i).2 hi⟩, fun j hj => hiu j ((key j).1 (gal_sup.1 hj).2)⟩

theorem col_uniq (hσ : ∀ i, σ i ∈ Gal L) (hu : ∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal M) {g : G} (hg : g ∈ Gal L)
    (i j j' : Fin c) (hj : (σ i)⁻¹ * g * σ j ∈ Gal M) (hj' : (σ i)⁻¹ * g * σ j' ∈ Gal M) : j = j' := by
  obtain ⟨k, -, hk⟩ := hu (g⁻¹ * σ i) (mul_mem (inv_mem hg) (hσ i))
  have t : ∀ l, (σ i)⁻¹ * g * σ l ∈ Gal M → (σ l)⁻¹ * (g⁻¹ * σ i) ∈ Gal M := fun l hl => by
    have := inv_mem hl
    simpa [mul_assoc] using this
  exact (hk j (t j hj)).trans (hk j' (t j' hj')).symm

theorem th_mul {A : Type} [CommRing A] {θ : G → Aˣ} {W : AutomorphyLiftingStatement.Rep c A} (hσ : ∀ i, σ i ∈ Gal L)
    (hu : ∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal M) (hW : TensorProductLifting.IsInd L M σ θ W) (hWh : IsHom (Gal L) W)
    {x x' : G} (hx : x ∈ Gal L) (hxM : x ∈ Gal M) (hx' : x' ∈ Gal L) (hxM' : x' ∈ Gal M) :
    θ (x * x') = θ x * θ x' := by
  obtain ⟨i, -, -⟩ := hu 1 (one_mem _)
  have hg : σ i * x * (σ i)⁻¹ ∈ Gal L := mul_mem (mul_mem (hσ i) hx) (inv_mem (hσ i))
  have hg' : σ i * x' * (σ i)⁻¹ ∈ Gal L := mul_mem (mul_mem (hσ i) hx') (inv_mem (hσ i))
  have e1 : (σ i)⁻¹ * (σ i * x * (σ i)⁻¹) * σ i = x := by group
  have e2 : (σ i)⁻¹ * (σ i * x' * (σ i)⁻¹) * σ i = x' := by group
  have e3 : (σ i)⁻¹ * (σ i * x * (σ i)⁻¹ * (σ i * x' * (σ i)⁻¹)) * σ i = x * x' := by group
  have h := congrArg (fun u : GL (Fin c) A => u.val i i) (hWh _ hg _ hg')
  simp only [Units.val_mul, Matrix.mul_apply] at h
  rw [hW _ (mul_mem hg hg'), e3, if_pos (mul_mem hxM hxM')] at h
  rw [Finset.sum_eq_single i] at h
  · rw [hW _ hg, hW _ hg', e1, e2, if_pos hxM, if_pos hxM'] at h
    exact Units.ext (by rw [Units.val_mul]; exact h)
  · intro k _ hk
    rw [hW _ hg i k, if_neg, zero_mul]
    intro hk'
    exact hk (col_uniq hσ hu hg i k i hk' (by rw [e1]; exact hxM))
  · simp

theorem th_one {A : Type} [CommRing A] {θ : G → Aˣ} {W : AutomorphyLiftingStatement.Rep c A} (hσ : ∀ i, σ i ∈ Gal L)
    (hu : ∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal M) (hW : TensorProductLifting.IsInd L M σ θ W) (hWh : IsHom (Gal L) W) :
    θ 1 = 1 := by
  have h := th_mul hσ hu hW hWh (one_mem (Gal L)) (one_mem (Gal M)) (one_mem (Gal L)) (one_mem (Gal M))
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

theorem th_inv {A : Type} [CommRing A] {θ : G → Aˣ} {W : AutomorphyLiftingStatement.Rep c A} (hσ : ∀ i, σ i ∈ Gal L)
    (hu : ∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal M) (hW : TensorProductLifting.IsInd L M σ θ W) (hWh : IsHom (Gal L) W)
    {x : G} (hx : x ∈ Gal L) (hxM : x ∈ Gal M) : θ x⁻¹ = (θ x)⁻¹ := by
  have h := th_mul hσ hu hW hWh (inv_mem hx) (inv_mem hxM) hx hxM
  rw [inv_mul_cancel, th_one hσ hu hW hWh] at h
  exact eq_inv_of_mul_eq_one_left h.symm

end DeRhamReciprocity.InducedTensorStatements.InducingCharacter
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.InducedTensorStatements.TensorBlockEntries

variable {n c : ℕ}

theorem tensor_apply_finProdFinEquiv {A : Type} [CommRing A] (r : AutomorphyLiftingStatement.Rep n A) (W : AutomorphyLiftingStatement.Rep c A) (g : G) (a b : Fin n) (i j : Fin c) :
    (PolarisedDeformation.tn r W g).val (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) = (r g).val a b * (W g).val i j := by
  simp [PolarisedDeformation.tn]
  rfl

def ec (n c : ℕ) : Fin c × Fin n ≃ Fin (n * c) := (Equiv.prodComm (Fin c) (Fin n)).trans finProdFinEquiv

def bE (K : Type) [Field K] (n c : ℕ) : (Fin (n * c) → K) ≃ₗ[K] (Fin c → Fin n → K) :=
  (LinearEquiv.funCongrLeft K K (ec n c)).trans (LinearEquiv.curry K K (Fin c) (Fin n))

theorem blockEquiv_apply (K : Type) [Field K] (v : Fin (n * c) → K) (i : Fin c) (a : Fin n) :
    bE K n c v i a = v (finProdFinEquiv (a, i)) := rfl

def glE {K : Type} [Field K] (X : GL (Fin n) K) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin X.val) (Matrix.mulVecLin X⁻¹.val)
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec])

theorem glLinearEquiv_apply {K : Type} [Field K] (X : GL (Fin n) K) (v : Fin n → K) : glE X v = X.val *ᵥ v := rfl

theorem gen_ent {p m : ℕ} [Fact p.Prime] (X : AutomorphyLiftingStatement.Rep m (Ol p)) (g : G) (s t : Fin m) :
    (gen X g).val s t = algebraMap (Ol p) (Ql p) ((X g).val s t) := rfl

theorem blk_mul {p : ℕ} [Fact p.Prime] (r : AutomorphyLiftingStatement.Rep n (Ol p)) (W : AutomorphyLiftingStatement.Rep c (Ol p)) (g : G) (i i' : Fin c)
    (h0 : ∀ j, j ≠ i' → (W g).val i j = 0) (v : Fin (n * c) → Ql p) :
    bE (Ql p) n c ((gen (PolarisedDeformation.tn r W) g).val *ᵥ v) i =
      algebraMap (Ol p) (Ql p) ((W g).val i i') • ((gen r g).val *ᵥ bE (Ql p) n c v i') := by
  funext a
  rw [blockEquiv_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single i']
  · rw [gen_ent, tensor_apply_finProdFinEquiv, gen_ent, blockEquiv_apply, map_mul]; ring
  · intro j _ hj
    rw [gen_ent, tensor_apply_finProdFinEquiv, h0 j hj, mul_zero, map_zero, zero_mul]
  · simp

end DeRhamReciprocity.InducedTensorStatements.TensorBlockEntries
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.InducedTensorStatements.BlockChangeOfBasis
open TensorBlockEntries

variable {p n : ℕ} [Fact p.Prime]

def aU (θ : G → (Ol p)ˣ) (x : G) : (Ql p)ˣ := Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (θ x)

theorem unitsAlgebraMap_val (θ : G → (Ol p)ˣ) (x : G) : ((aU θ x : (Ql p)ˣ) : Ql p) = algebraMap (Ol p) (Ql p) (θ x : Ol p) := rfl

theorem tw_val (r : AutomorphyLiftingStatement.Rep n (Ol p)) (θ : G → (Ol p)ˣ) (g : G) :
    (gen (TensorProductLifting.tw r θ) g).val = ((aU θ g : (Ql p)ˣ) : Ql p) • (gen r g).val := by
  ext s t
  rw [gen_ent, Matrix.smul_apply, gen_ent, unitsAlgebraMap_val, smul_eq_mul, ← map_mul]
  congr 1
  simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul]

theorem gen_mul {H : Subgroup G} {r : AutomorphyLiftingStatement.Rep n (Ol p)} (hr : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    gen r (a * b) = gen r a * gen r b := by
  simp [gen, hr a ha b hb]

theorem rep_inv {H : Subgroup G} {r : AutomorphyLiftingStatement.Rep n (Ol p)} (hr : IsHom H r) {a : G} (ha : a ∈ H) :
    r a⁻¹ = (r a)⁻¹ := by
  have h1 : r 1 = 1 := by
    have := hr 1 (one_mem H) 1 (one_mem H)
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  apply eq_inv_of_mul_eq_one_left
  rw [← hr _ (inv_mem ha) _ ha, inv_mul_cancel, h1]

theorem gen_inv {H : Subgroup G} {r : AutomorphyLiftingStatement.Rep n (Ol p)} (hr : IsHom H r) {a : G} (ha : a ∈ H) :
    gen r a⁻¹ = (gen r a)⁻¹ := by
  simp [gen, rep_inv hr ha]

def D (r : AutomorphyLiftingStatement.Rep n (Ol p)) (θ : G → (Ol p)ˣ) (m y : G) : GL (Fin n) (Ql p) :=
  Matrix.GeneralLinearGroup.scalar (Fin n) (aU θ m)⁻¹ * (gen r y)⁻¹

theorem D_mulVec (r : AutomorphyLiftingStatement.Rep n (Ol p)) (θ : G → (Ol p)ˣ) (m y : G) (u : Fin n → Ql p) :
    (D r θ m y).val *ᵥ u = (((aU θ m)⁻¹ : (Ql p)ˣ) : Ql p) • ((gen r y)⁻¹.val *ᵥ u) := by
  rw [D, Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec]

end DeRhamReciprocity.InducedTensorStatements.BlockChangeOfBasis
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.InducedTensorStatements.BlockChangeOfBasisStep
open InducingCharacter TensorBlockEntries BlockChangeOfBasis

variable {p n c : ℕ} [Fact p.Prime]

theorem aU_mul_of_map_mul (θ : G → (Ol p)ˣ) {a b : G} (h : θ (a * b) = θ a * θ b) : aU θ (a * b) = aU θ a * aU θ b := by
  simp [aU, h]

theorem step {L M L' : Fld} {σ y : Fin c → G} {θ : G → (Ol p)ˣ} {W : AutomorphyLiftingStatement.Rep c (Ol p)} {r : AutomorphyLiftingStatement.Rep n (Ol p)}
    (hL : L ≤ L') (hσ : ∀ i, σ i ∈ Gal L) (hu : ∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal M)
    (hW : TensorProductLifting.IsInd L M σ θ W) (hWh : IsHom (Gal L) W) (hr : IsHom (Gal L) r) (hy : ∀ i, y i ∈ Gal L')
    (hm : ∀ i, (σ i)⁻¹ * y i ∈ Gal M) {g : G} (hg : g ∈ Gal L') (v : Fin (n * c) → Ql p) (i i' : Fin c)
    (hi : (y i)⁻¹ * g * y i' ∈ Gal (L' ⊔ M)) :
    (D r θ ((σ i)⁻¹ * y i) (y i)).val *ᵥ bE (Ql p) n c ((gen (PolarisedDeformation.tn r W) g).val *ᵥ v) i =
      (gen (TensorProductLifting.tw r θ) ((y i)⁻¹ * g * y i')).val *ᵥ
        ((D r θ ((σ i')⁻¹ * y i') (y i')).val *ᵥ bE (Ql p) n c v i') := by
  have hgL := gal_le hL hg
  have hyL : ∀ j, y j ∈ Gal L := fun j => gal_le hL (hy j)
  have hmL : ∀ j, (σ j)⁻¹ * y j ∈ Gal L := fun j => mul_mem (inv_mem (hσ j)) (hyL j)
  have hhM := (gal_sup.1 hi).2
  have ex : (σ i)⁻¹ * g * σ i' = ((σ i)⁻¹ * y i) * ((y i)⁻¹ * g * y i') * ((σ i')⁻¹ * y i')⁻¹ := by group
  have hxM : (σ i)⁻¹ * g * σ i' ∈ Gal M := by rw [ex]; exact mul_mem (mul_mem (hm i) hhM) (inv_mem (hm i'))
  have hxL : (σ i)⁻¹ * g * σ i' ∈ Gal L := mul_mem (mul_mem (inv_mem (hσ i)) hgL) (hσ i')
  have eh : (y i)⁻¹ * g * y i' = ((σ i)⁻¹ * y i)⁻¹ * ((σ i)⁻¹ * g * σ i') * ((σ i')⁻¹ * y i') := by group
  have h0 : ∀ j, j ≠ i' → (W g).val i j = 0 := fun j hj => by
    rw [hW g hgL i j, if_neg]; exact fun h => hj (col_uniq hσ hu hgL i j i' h hxM)
  rw [blk_mul r W g i i' h0 v, hW g hgL i i', if_pos hxM]
  have th : aU θ ((y i)⁻¹ * g * y i') =
      (aU θ ((σ i)⁻¹ * y i))⁻¹ * aU θ ((σ i)⁻¹ * g * σ i') * aU θ ((σ i')⁻¹ * y i') := by
    rw [eh, aU_mul_of_map_mul θ (th_mul hσ hu hW hWh (mul_mem (inv_mem (hmL i)) hxL) (mul_mem (inv_mem (hm i)) hxM) (hmL i') (hm i')),
      aU_mul_of_map_mul θ (th_mul hσ hu hW hWh (inv_mem (hmL i)) (inv_mem (hm i)) hxL hxM)]
    congr 2
    rw [aU, aU, th_inv hσ hu hW hWh (hmL i) (hm i), map_inv]
  have gh : gen r ((y i)⁻¹ * g * y i') = (gen r (y i))⁻¹ * gen r g * gen r (y i') := by
    rw [gen_mul hr (mul_mem (inv_mem (hyL i)) hgL) (hyL i'), gen_mul hr (inv_mem (hyL i)) hgL, gen_inv hr (hyL i)]
  have km : ((gen r (y i))⁻¹ * gen r g * gen r (y i')).val * (gen r (y i'))⁻¹.val = (gen r (y i))⁻¹.val * (gen r g).val := by
    rw [← Units.val_mul, show (gen r (y i))⁻¹ * gen r g * gen r (y i') * (gen r (y i'))⁻¹ = (gen r (y i))⁻¹ * gen r g by group,
      Units.val_mul]
  rw [tw_val, gh, D_mulVec, D_mulVec, ← unitsAlgebraMap_val, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, km, smul_smul, th, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  congr 2
  group

end DeRhamReciprocity.InducedTensorStatements.BlockChangeOfBasisStep
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.InducedTensorStatements
open InducingCharacter TensorBlockEntries BlockChangeOfBasis BlockChangeOfBasisStep

theorem x_holds : TensorInducedRestriction := by
  intro p n c _ L M L' σ y θ W r hL hσ hu hW hWr hr hy hm
  refine ⟨reps hL hu hy hm,
    (bE (Ql p) n c).trans (LinearEquiv.piCongrRight fun i => glE (D r θ ((σ i)⁻¹ * y i) (y i))),
    fun g hg v i i' hi => ?_⟩
  exact step hL hσ hu hW hWr.1 hr hy hm hg v i i' hi

end DeRhamReciprocity.InducedTensorStatements

end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace DualUnipotent
open TameTaylorWilesSystems.TameRingJordanTypes
variable {K : Type} [Field K] {a : ℕ}

lemma comm_inv (u : GL (Fin a) K) :
    Commute (u⁻¹ : GL (Fin a) K).val (-(u.val - 1)) := by
  have c : Commute (u⁻¹ : GL (Fin a) K).val u.val := by
    show _ * _ = _ * _
    rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, mul_inv_cancel]
  exact (c.sub_right (Commute.one_right _)).neg_right

lemma rank_inv (u : GL (Fin a) K) (m : ℕ) :
    ((((u⁻¹ : GL (Fin a) K).val)ᵀ - 1) ^ m).rank = ((u.val - 1) ^ m).rank := by
  have e : ((u⁻¹ : GL (Fin a) K).val)ᵀ - 1 = ((u⁻¹ : GL (Fin a) K).val * (-(u.val - 1)))ᵀ := by
    rw [Matrix.mul_neg, Matrix.mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
      neg_sub, Matrix.transpose_sub, Matrix.transpose_one]
  rw [e, ← Matrix.transpose_pow, Matrix.rank_transpose, (comm_inv u).mul_pow, neg_pow,
    Matrix.rank_mul_eq_right_of_isUnit_det, Matrix.rank_mul_eq_right_of_isUnit_det]
  · exact (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one.neg.pow m)
  · exact (Matrix.isUnit_iff_isUnit_det _).1 ((Units.isUnit _).pow m)

lemma inter {M1 M2 J g1 g2 w : Matrix (Fin a) (Fin a) K} (e1 : M1 * g1 = g1 * J) (e2 : M2 * g2 = g2 * J)
    (hw : g2 * w = 1) (hw' : w * g2 = 1) : M1 * (g1 * w) = (g1 * w) * M2 := by
  have : M2 = g2 * J * w := by rw [← e2, Matrix.mul_assoc, hw, Matrix.mul_one]
  rw [this, ← Matrix.mul_assoc, e1, Matrix.mul_assoc g1 w, ← Matrix.mul_assoc w, ← Matrix.mul_assoc w, hw',
    Matrix.one_mul, Matrix.mul_assoc]

theorem dual_field (u : GL (Fin a) K) (hu : IsNilpotent (u.val - 1)) :
    ∃ Y : GL (Fin a) K, Y.val * (u⁻¹).valᵀ = u.val * Y.val := by
  obtain ⟨e, he⟩ := hu
  obtain ⟨μ, hμ⟩ := jordan (u.val - 1) he
  have h2 : IsConjugateToJordanModel μ (((u⁻¹ : GL (Fin a) K).val)ᵀ - 1) :=
    conj_jordan_of_rank_pow_eq μ _ fun m => by rw [rank_inv]; exact hμ.rank m
  obtain ⟨g1, hg1, e1⟩ := hμ
  obtain ⟨g2, hg2, e2⟩ := h2
  refine ⟨hg1.unit * hg2.unit⁻¹, ?_⟩
  have hw : g2 * ((hg2.unit⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = 1 := by
    exact hg2.mul_val_inv
  have hw' : ((hg2.unit⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * g2 = 1 := by
    exact hg2.val_inv_mul
  have i := inter e1 e2 hw hw'
  rw [Units.val_mul, hg1.unit_spec]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one] at i
  have := congrArg (· + g1 * ((hg2.unit⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)) i
  simp only [sub_add_cancel] at this
  exact this.symm

end DualUnipotent
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B IsLocalRing TameTaylorWilesSystems.TameRingComponents Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace MonodromyLift
open DworkFamily.GrothendieckQuasiUnipotentMonodromy
variable {l a : ℕ} [Fact l.Prime]

lemma divisible_transpose {k : ℕ} {M : Matrix (Fin a) (Fin a) (Ol l)} (h : MatrixDivisibleByPow k M) : MatrixDivisibleByPow k Mᵀ := by
  obtain ⟨Z, rfl⟩ := h
  exact ⟨Zᵀ, by rw [Matrix.transpose_smul]⟩

lemma divisible_neg {k : ℕ} {M : Matrix (Fin a) (Fin a) (Ol l)} (h : MatrixDivisibleByPow k M) : MatrixDivisibleByPow k (-M) := by
  obtain ⟨Z, rfl⟩ := h
  exact ⟨-Z, by rw [smul_neg]⟩

lemma inter_pow {Y : Matrix (Fin a) (Fin a) (Ol l)} {T : GL (Fin a) (Ol l)}
    (h : Y * ((T⁻¹ : GL (Fin a) (Ol l)).val)ᵀ = T.val * Y) (i : ℕ) :
    Y * (((T ^ i)⁻¹ : GL (Fin a) (Ol l)).val)ᵀ = (T ^ i).val * Y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_inv_rev, Units.val_mul, Matrix.transpose_mul, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, h, ← Matrix.mul_assoc, Units.val_mul]

lemma intertwine_inv_transpose_of_approx_pow {Y : Matrix (Fin a) (Fin a) (Ol l)} {T A : GL (Fin a) (Ol l)}
    (h : Y * ((T⁻¹ : GL (Fin a) (Ol l)).val)ᵀ = T.val * Y)
    (hA : ∀ n, ∃ i : ℕ, MatrixDivisibleByPow n (A.val - (T ^ i).val)) :
    Y * ((A⁻¹ : GL (Fin a) (Ol l)).val)ᵀ = A.val * Y := by
  have z : Y * ((A⁻¹ : GL (Fin a) (Ol l)).val)ᵀ - A.val * Y = 0 := eq_zero_of_forall_matrixDivisibleByPow fun n => by
    obtain ⟨i, hi⟩ := hA n
    have e1 : (A⁻¹ : GL (Fin a) (Ol l)).val - ((T ^ i)⁻¹ : GL (Fin a) (Ol l)).val =
        -((A⁻¹ : GL (Fin a) (Ol l)).val * (A.val - (T ^ i).val) * ((T ^ i)⁻¹ : GL (Fin a) (Ol l)).val) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
        Matrix.mul_assoc, ← Units.val_mul (T ^ i), mul_inv_cancel, Units.val_one, Matrix.mul_one, neg_sub]
    have d1 : MatrixDivisibleByPow n ((A⁻¹ : GL (Fin a) (Ol l)).val - ((T ^ i)⁻¹ : GL (Fin a) (Ol l)).val) := by
      rw [e1]; exact divisible_neg ((hi.mul_left _).mul_right _)
    have e2 : Y * ((A⁻¹ : GL (Fin a) (Ol l)).val)ᵀ - A.val * Y =
        Y * ((A⁻¹ : GL (Fin a) (Ol l)).val - ((T ^ i)⁻¹ : GL (Fin a) (Ol l)).val)ᵀ +
          -((A.val - (T ^ i).val) * Y) := by
      rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, inter_pow h i]; abel
    rw [e2]; exact ((divisible_transpose d1).mul_left Y).add (divisible_neg (hi.mul_right Y))
  exact sub_eq_zero.1 z

lemma map_inj : Function.Injective
    (fun M : Matrix (Fin a) (Fin a) (Ol l) => M.map (algebraMap (Ol l) (Ql l))) :=
  Matrix.map_injective Subtype.val_injective

lemma lift_iff {Y : Matrix (Fin a) (Fin a) (Ql l)} {Y' : Matrix (Fin a) (Fin a) (Ol l)} {c : Ql l}
    (hc : c ≠ 0) (hY : Y'.map (algebraMap (Ol l) (Ql l)) = c • Y) (A B : Matrix (Fin a) (Fin a) (Ol l)) :
    Y * (B.map (algebraMap (Ol l) (Ql l)))ᵀ = A.map (algebraMap (Ol l) (Ql l)) * Y ↔ Y' * Bᵀ = A * Y' := by
  have key : (Y' * Bᵀ - A * Y').map (algebraMap (Ol l) (Ql l)) =
      c • (Y * (B.map (algebraMap (Ol l) (Ql l)))ᵀ - A.map (algebraMap (Ol l) (Ql l)) * Y) := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, hY, ← Matrix.transpose_map, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub]
  rw [← sub_eq_zero, ← sub_eq_zero (a := Y' * Bᵀ)]
  constructor
  · intro h
    apply map_inj (l := l)
    simp only []
    rw [key, h, smul_zero, Matrix.map_zero _ (map_zero _)]
  · intro h
    rw [h, Matrix.map_zero _ (map_zero _)] at key
    exact (smul_eq_zero.1 key.symm).resolve_left hc

end MonodromyLift
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B IsLocalRing TameTaylorWilesSystems.TameRingComponents Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace ContragredientIntertwiner
open DworkFamily.GrothendieckQuasiUnipotentMonodromy DeRhamReciprocity.MonodromyLift
variable {l a : ℕ} [Fact l.Prime]

lemma mem_integers_of_norm_le_one₂ {x : Ql l} (h : ‖x‖ ≤ 1) : x ∈ Ol l := by
  exact mem_padicClosureIntegers_iff_norm_le_one₂.2 h

lemma scale (Y : Matrix (Fin a) (Fin a) (Ql l)) : ∃ (k : ℕ) (Y' : Matrix (Fin a) (Fin a) (Ol l)),
    Y'.map (algebraMap (Ol l) (Ql l)) = ((l : Ql l) ^ k) • Y := by
  have hk : ∀ x : Ql l, ∃ k : ℕ, ‖(l : Ql l)‖ ^ k * ‖x‖ ≤ 1 := fun x => by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖x‖ + 1) by positivity) (LocalLiftingRing.norm_l (l := l))
    refine ⟨k, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hk
    nlinarith [pow_nonneg (norm_nonneg (l : Ql l)) k]
  choose k hk using hk
  let K := Finset.univ.sup (fun ij : Fin a × Fin a => k (Y ij.1 ij.2))
  have le : ∀ i j, ‖(l : Ql l) ^ K * Y i j‖ ≤ 1 := fun i j => by
    rw [norm_mul, norm_pow]
    have : k (Y i j) ≤ K :=
      Finset.le_sup (f := fun ij : Fin a × Fin a => k (Y ij.1 ij.2)) (Finset.mem_univ (i, j))
    calc ‖(l : Ql l)‖ ^ K * ‖Y i j‖ ≤ ‖(l : Ql l)‖ ^ k (Y i j) * ‖Y i j‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le this) (norm_nonneg _)
      _ ≤ 1 := hk _
  exact ⟨K, Matrix.of fun i j => ⟨(l : Ql l) ^ K * Y i j, mem_integers_of_norm_le_one₂ (le i j)⟩, by ext i j; simp⟩

lemma gen_val (R : Rep a (Ol l)) (g : G) :
    (gen R g).val = (R g).val.map (algebraMap (Ol l) (Ql l)) := rfl

lemma gen_inv_val (R : Rep a (Ol l)) (g : G) :
    ((gen R g)⁻¹).val = ((R g)⁻¹ : GL (Fin a) (Ol l)).val.map (algebraMap (Ol l) (Ql l)) := by
  rw [gen, ← map_inv]; rfl

lemma intertwine_inv_transpose_generic {R : Rep a (Ol l)} {τ g : G} (hA : ∀ n, ∃ i : ℕ, MatrixDivisibleByPow n ((R g).val - ((R τ) ^ i).val))
    (Y : GL (Fin a) (Ql l)) (hY : Y.val * ((gen R τ)⁻¹).valᵀ = (gen R τ).val * Y.val) :
    Y.val * ((gen R g)⁻¹).valᵀ = (gen R g).val * Y.val := by
  obtain ⟨k, Y', hY'⟩ := scale Y.val
  have hc : ((l : Ql l) ^ k) ≠ 0 := pow_ne_zero _ LocalLiftingRing.l_ne
  rw [gen_val, gen_inv_val] at hY ⊢
  exact (lift_iff hc hY' _ _).2 (intertwine_inv_transpose_of_approx_pow ((lift_iff hc hY' _ _).1 hY) hA)

end ContragredientIntertwiner
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B IsLocalRing TameTaylorWilesSystems.TameRingComponents Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace GrothendieckMonodromy
open DworkFamily.GrothendieckQuasiUnipotentMonodromy DeRhamReciprocity.MonodromyLift DeRhamReciprocity.ContragredientIntertwiner

theorem mono : GrothendieckMonodromyStatements.GrothendieckMonodromyUnipotent := by
  intro l a _ K R hK hR0 P hP hl
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have hR : IsRep (AutomorphyLiftingStatement.loc K P) R :=
    ⟨fun x hx y hy => hR0.1 x hx.2 y hy.2, hR0.2.mono fun g hg => hg.2⟩
  obtain ⟨N₂, f2, h2⟩ := cong_open hR 2
  have fK1 : FiniteDimensional ℚ (K ⊔ N₂ : Fld) := fd_sup fK f2
  have A : TameTaylorWilesSystems.Away l (K ⊔ N₂) P := ⟨fK1, hP, hl⟩
  obtain ⟨τ, hτ⟩ := exists_inertia_generator A
  have := nf (K ⊔ N₂)
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob (K ⊔ N₂) P
  have φ1 : φ ∈ AutomorphyLiftingStatement.loc (K ⊔ N₂) P := LocalLiftingRing.B.frob_loc fK1 hP hφ
  have sub : AutomorphyLiftingStatement.loc (K ⊔ N₂) P ≤ AutomorphyLiftingStatement.loc K P := fun g hg => ⟨hg.1, Gal_sup_le_left hg.2⟩
  have c2 : ∀ g ∈ AutomorphyLiftingStatement.loc (K ⊔ N₂) P, qm a 2 (R g) = 1 :=
    fun g hg => h2 g (sub hg) (Gal_sup_le_right hg.2)
  have il : ∀ {g}, g ∈ Ine P ⊓ Gal (K ⊔ N₂) → g ∈ AutomorphyLiftingStatement.loc (K ⊔ N₂) P := fun h => LocalLiftingRing.B.mem_loc_of_mem_inertia h
  have fh : ∀ n, IsHom (Ine P ⊓ Gal (K ⊔ N₂)) (fun g => qm a n (R g)) := fun n x hx y hy => by
    simp only []
    rw [hR.1 x (sub (il hx)) y (sub (il hy)), map_mul]
  have fs : ∀ n, Sm (Ine P ⊓ Gal (K ⊔ N₂)) (fun g => qm a n (R g)) := fun n => by
    obtain ⟨M, fM, hM⟩ := cong_open hR n
    exact ⟨M, fM, fun g hg hg' => hM g (sub (il hg)) hg'⟩
  have ft : ∀ n, ∀ g ∈ Ine P ⊓ Gal (K ⊔ N₂), ∃ b : ℕ, qm a n (R g) ^ l ^ b = 1 :=
    fun n g hg => ⟨n, torsion_qm_pow_prime_pow_eq_one (c2 g (il hg)) n⟩
  have rel : ∀ n, qm a n (R (φ * τ * φ⁻¹)) =
      qm a n (R τ) ^ Nat.card (NumberField.RingOfIntegers (K ⊔ N₂ : Fld) ⧸
        P.under (NumberField.RingOfIntegers (K ⊔ N₂ : Fld))) := fun n =>
    trel A (fh n) (fs n) φ1 hφ.2 hτ.1 ⟨n, by
      rw [← map_pow, ← map_inv, ← map_mul]
      refine torsion_qm_pow_prime_pow_eq_one ?_ n
      rw [map_mul, map_inv, map_pow, c2 _ (il (cI φ1 hτ.1)), c2 _ (il hτ.1)]
      simp⟩
  have rel' := eq_of_forall_reductionModPow_eq (X := R (φ * τ * φ⁻¹)) fun n => by rw [map_pow]; exact rel n
  have conj : R φ * R τ * (R φ)⁻¹ = R τ ^ Nat.card (NumberField.RingOfIntegers (K ⊔ N₂ : Fld) ⧸
      P.under (NumberField.RingOfIntegers (K ⊔ N₂ : Fld))) := by
    rw [← rel']
    have p1 := sub φ1
    have p2 := sub (il hτ.1)
    have p3 := (AutomorphyLiftingStatement.loc K P).inv_mem p1
    rw [hR.1 _ ((AutomorphyLiftingStatement.loc K P).mul_mem p1 p2) _ p3, hR.1 _ p1 _ p2, AutomorphyLiftingStatement.IsHom.inv hR.1 p1]
  have q2 : 2 ≤ Nat.card (NumberField.RingOfIntegers (K ⊔ N₂ : Fld) ⧸
      P.under (NumberField.RingOfIntegers (K ⊔ N₂ : Fld))) := TensorProductLifting.ST.two_le_residueCard_of_isMaximal fK1 hP
  have nil := unip q2 (reductionModPow_eq_one_iff.1 (c2 τ (il hτ.1))) conj
  have cl : ∀ g ∈ Ine P ⊓ Gal (K ⊔ N₂), ∀ n, ∃ i : ℕ, MatrixDivisibleByPow n ((R g).val - ((R τ) ^ i).val) :=
    fun g g1 n => by
      have mz := hτ.2 _ (fun g => qm a n (R g)) (fh n) (fs n) (ft n) g g1
      have fo : IsOfFinOrder (qm a n (R τ)) := isOfFinOrder_iff_pow_eq_one.2
        ⟨l ^ n, pow_pos (Fact.out : l.Prime).pos n, torsion_qm_pow_prime_pow_eq_one (c2 τ (il hτ.1)) n⟩
      obtain ⟨i, hi⟩ := fo.mem_powers_iff_mem_zpowers.2 mz
      exact ⟨i, reductionModPow_eq_iff.1 (by rw [map_pow]; exact hi.symm)⟩
  refine ⟨K ⊔ N₂, τ, fK1, ⟨⟨hτ.1.1, Gal_sup_le_left hτ.1.2⟩, hτ.1.2⟩, ⟨a, ?_⟩, ?_⟩
  · have e2 : (gen R τ).val - 1 = (algebraMap (Ol l) (Ql l)).mapMatrix ((R τ).val - 1) := by
      rw [map_sub, map_one]; rfl
    rw [e2, ← map_pow, nil, map_zero]
  · rintro Y hY g ⟨⟨gI, -⟩, gN⟩
    exact intertwine_inv_transpose_generic (cl g ⟨gI, gN⟩) Y hY

end GrothendieckMonodromy
end DeRhamReciprocity
end
end
section

namespace DeRhamReciprocity
namespace GrothendieckMonodromyStatements

theorem dualUnip_holds : DualUnip := fun _ _ _ u hu => DeRhamReciprocity.DualUnipotent.dual_field u hu

theorem grothendieckMonodromyUnipotent_holds : GrothendieckMonodromyUnipotent := DeRhamReciprocity.GrothendieckMonodromy.mono

end GrothendieckMonodromyStatements
end DeRhamReciprocity

end
