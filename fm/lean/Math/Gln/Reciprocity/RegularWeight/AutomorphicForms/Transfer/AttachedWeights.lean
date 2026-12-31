import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.IsomorphismInvariance
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.AdjointGramMatrix
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.AttachedFormPolarisationWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

namespace AttachedFormWeights

theorem act {K : Fld} (hK : CM (kp K) K) (φ : Qb →+* ℂ) {s : G} (hs : s ∈ Gal (kp K)) (hs' : s ∉ Gal K) :
    ∀ x ∈ K, φ (s x) = (starRingEnd ℂ) (φ x) := by
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hcc : GreenbergWilesCohomology.Conj c := ⟨φ, hc⟩
  have hc1 : c ∈ Gal (kp K) := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    have hx2 : x ∈ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) :=
      (IntermediateField.mem_inf.1 hx).2
    exact (IntermediateField.mem_fixedField_iff _ _).1 hx2 c (Subgroup.subset_closure hcc)
  have hc2 : c ∉ Gal K := hK.cx c hcc
  have h3 : c⁻¹ * s ∈ Gal K := hK.two _ (inv_mem hc1) _ hs (fun h => hc2 (inv_mem_iff.1 h)) hs'
  intro x hx
  have h4 : (c⁻¹ * s) x = x := CharactersWithLocalConditions.mem_Gal.1 h3 x hx
  have h5 : s x = c x := by
    have h6 := congrArg c h4
    rw [AlgEquiv.mul_apply] at h6
    simpa using h6
  rw [h5, hc]

theorem inj (e : ℤ) {s t : Multiset ℤ}
    (h : s.map (fun a : ℤ => (e : ℂ) / 2 - (a : ℂ)) = t.map (fun a : ℤ => (e : ℂ) / 2 - (a : ℂ))) : s = t := by
  refine Multiset.map_injective (fun a b hab => ?_) h
  have h1 : (a : ℂ) = b := by simpa using hab
  exact_mod_cast h1

end AttachedFormWeights

theorem attachedWeightsInvariant_holds : AttachedWeightsInvariant := by
  intro hW _ hA p n _ ι K _ e μ r π hn hFd hAut
  obtain ⟨u, hcm, -⟩ := hAut.conjSelfDual₂
  have hN : RegularReciprocity.Nice K := ⟨inferInstance, Or.inr hcm⟩
  have hL := hW.laws
  have hinf : ∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = RegularReciprocity.W0.inf (RegularReciprocity.ofUnitaryCuspForm π hn u) φ :=
    fun φ => ((hA hL p n ι K hN).2 π hn u).2.2.1 φ
  have hAlg : RegularReciprocity.World.Alg (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn u} e := by
    intro j z hz
    simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind] at hz
    have hj : ι.toRingHom.comp (ι.symm.toRingHom.comp j) = j := by
      ext x; simp
    rw [← hinf, ← hj, hAut.inf] at hz
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨a, rfl⟩
  have hbar : ∀ φ : Qb →+* ℂ, π.inf (rsC K (RegularReciprocity.conjugateEmbedding₂ φ)) = (π.inf (rsC K φ)).map (- ·) := by
    intro φ
    rw [hinf, hinf]
    exact (hL.ram K hN (RegularReciprocity.ofUnitaryCuspForm π hn u) e hAlg).2 φ
  intro τ
  refine ⟨fun g hg => ?_, fun s hs hs' => ?_⟩
  · apply AttachedFormWeights.inj e
    rw [← hAut.inf, ← hAut.inf]
    congr 1
    ext x
    show ι (τ (g (x : Qb))) = ι (τ x)
    rw [CharactersWithLocalConditions.mem_Gal.1 hg x x.2]
  · apply AttachedFormWeights.inj e
    rw [← hAut.inf]
    have hk : rsC K (ι.toRingHom.comp (τ.comp (s : Qb →+* Qb))) = rsC K (RegularReciprocity.conjugateEmbedding₂ (ι.toRingHom.comp τ)) := by
      ext x
      exact AttachedFormWeights.act hFd.1 (ι.toRingHom.comp τ) hs hs' x x.2
    rw [hk, hbar, hAut.inf, Multiset.map_map, Multiset.map_map]
    congr 1
    funext a
    simp only [Function.comp_apply]
    push_cast
    ring

end DeRhamReciprocity.F.AttachedFormPolarisationWeights

end
end
section

namespace DeRhamReciprocity.F

theorem trA_holds : TrA := AutomorphicPolarisationAssembly.transfer_of₂ AttachedFormPolarisationWeights.polAut_holds AttachedFormPolarisationWeights.attachedWeightsInvariant_holds

end DeRhamReciprocity.F

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open RegularReciprocity (W0)
namespace FillerStages

structure Fil (L : Fld) [NumberField L] (p : ℕ) [Fact p.Prime] where
  m : ℕ
  A : Rep m (Ol p)
  ν : HodgeTateWeightFamily p
  α : Cusp L (Fin m)
  β : W0.C L

variable {p n : ℕ} [Fact p.Prime]

structure FillerProperties (𝓛 : LocalTheoryOverP) (b : Prop) (L : Fld) [NumberField L] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (ρ : Rep n (Ol p))
    (f : Fil L p) : Prop where
  sd : IsInitialAutomorphicRep False L ι (AutomorphyLifting.E.hf (n * f.m) - AutomorphyLifting.E.hf n) f.ν f.A f.α
  reg : DworkFamily.IsRegularHodgeTate (n * f.m) fun j => multisetSumset (μ j) (f.ν j)
  mt : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {f.β} (AutomorphyLifting.E.hf (n * f.m)) (gen (tn ρ f.A))
  wt : RegularReciprocity.World.WtI (W := W0) ι {f.β} (AutomorphyLifting.E.hf (n * f.m)) fun j => multisetSumset (μ j) (f.ν j)
  pol : RegularReciprocity.World.IsPolarisedIf (W := W0) b {f.β}
  sph : 𝓛.sph → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W0.sph f.β P

structure MatchedPairStage (𝓛 : LocalTheoryOverP) (b : Prop) (ι : Ql p ≃+* ℂ) (K Y : Fld) (μ : HodgeTateWeightFamily p) (ρ B : Rep n (Ol p)) (t : ℕ) (L : Fld)
    [NumberField L] (π : Cusp L (Fin n)) (f : ℕ → Fil L p) : Prop where
  ext : Ext K L Y
  mat : MatchG 𝓛 L ι (AutomorphyLifting.E.hf n) μ ρ B π
  pol : b → IsSymmetricallyPolarised L (AutomorphyLifting.E.hf n) ρ
  mu : ContainsTwoPRootsOfUnity p L
  fil : ∀ j < t, FillerProperties 𝓛 b L ι μ ρ (f j)
  big0 : 0 < t → n + 1 < (f 0).m
  big : ∀ j < t, 0 < j → n * (f 0).m + 1 < (f j).m
  inc : ∀ i < t, ∀ j < t, i < j → (f i).m + 1 < (f j).m
  nd0 : ∀ j < t, 0 < j → ∀ e, (multisetSumset (multisetSumset (μ e) ((f 0).ν e)) ((f j).ν e)).Nodup
  nd : ∀ i < t, ∀ j < t, i < j → ∀ e, (multisetSumset ((f i).ν e) ((f j).ν e)).Nodup

def Hyp (𝓛 : LocalTheoryOverP) (b : Prop) (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (ρ B : Rep n (Ol p))
    (π : Cusp K (Fin n)) : Prop :=
  1 < n ∧ Fd K ∧ ContainsTwoPRootsOfUnity p K ∧ IsAvoidField K Y ∧ MatchG 𝓛 K ι (AutomorphyLifting.E.hf n) μ ρ B π ∧ (b → IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) ρ)

def FirstFillerExists : Prop := ∀ (𝓛 : LocalTheoryOverP) (b : Prop), SharedTransferHypotheses → 𝓛.Laws → W0.GaloisRepOfForms b → PT 𝓛 b →
  ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (ρ B : Rep n (Ol p))
    (π : Cusp K (Fin n)), Hyp 𝓛 b ι K Y μ ρ B π →
  ∃ (L : Fld) (_ : NumberField L) (π' : Cusp L (Fin n)) (f : ℕ → Fil L p), MatchedPairStage 𝓛 b ι K Y μ ρ B 1 L π' f

def NextFillerExists : Prop := ∀ (𝓛 : LocalTheoryOverP) (b : Prop), SharedTransferHypotheses → 𝓛.Laws → W0.GaloisRepOfForms b → PT 𝓛 b →
  ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (ρ B : Rep n (Ol p))
    (π : Cusp K (Fin n)), Hyp 𝓛 b ι K Y μ ρ B π →
  ∀ (t : ℕ) (L : Fld) [NumberField L] (π₁ : Cusp L (Fin n)) (f : ℕ → Fil L p), 0 < t →
    MatchedPairStage 𝓛 b ι K Y μ ρ B t L π₁ f →
  ∃ (L' : Fld) (_ : NumberField L') (π' : Cusp L' (Fin n)) (f' : ℕ → Fil L' p),
    MatchedPairStage 𝓛 b ι K Y μ ρ B (t + 1) L' π' f' ∧ (f' 0).m = (f 0).m

def UntensoringGivesForm : Prop := ∀ (𝓛 : LocalTheoryOverP) (b : Prop), SharedTransferHypotheses → 𝓛.Laws → W0.GaloisRepOfForms b → W0.Untensoring →
  ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (ρ B : Rep n (Ol p))
    (π : Cusp K (Fin n)), Hyp 𝓛 b ι K Y μ ρ B π →
  ∀ (t : ℕ) (L : Fld) [NumberField L] (π₁ : Cusp L (Fin n)) (f : ℕ → Fil L p),
    MatchedPairStage 𝓛 b ι K Y μ ρ B t L π₁ f → (f 0).m ^ 2 * (n * (f 0).m ^ 2) ^ 2 + 1 < t →
  ∃ (L : Fld) (s : W0.C L), Ext K L Y ∧ AutW 𝓛 b L ι (AutomorphyLifting.E.hf n) μ ρ s

theorem stages (hB : FirstFillerExists) (hS : NextFillerExists) (𝓛 : LocalTheoryOverP) (b : Prop) (T : SharedTransferHypotheses) (hl : 𝓛.Laws) (hg : W0.GaloisRepOfForms b)
    (hp : PT 𝓛 b) (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
    (ρ B : Rep n (Ol p)) (π : Cusp K (Fin n)) (h : Hyp 𝓛 b ι K Y μ ρ B π) :
    ∃ m₀ : ℕ, ∀ k : ℕ, ∃ (L : Fld) (_ : NumberField L) (π' : Cusp L (Fin n)) (f : ℕ → Fil L p),
      MatchedPairStage 𝓛 b ι K Y μ ρ B (k + 1) L π' f ∧ (f 0).m = m₀ := by
  obtain ⟨L, _, π', f, hs⟩ := hB 𝓛 b T hl hg hp p n ι K Y μ ρ B π h
  refine ⟨(f 0).m, fun k => ?_⟩
  induction k with
  | zero => exact ⟨L, inferInstance, π', f, hs, rfl⟩
  | succ k ih =>
    obtain ⟨L₁, i₁, π₁, f₁, hs₁, e₁⟩ := ih
    obtain ⟨L₂, i₂, π₂, f₂, hs₂, e₂⟩ := hS 𝓛 b T hl hg hp p n ι K Y μ ρ B π h (k + 1) L₁ π₁ f₁ (Nat.succ_pos k) hs₁
    exact ⟨L₂, i₂, π₂, f₂, hs₂, e₂.trans e₁⟩

theorem first_untensoring_of_filler_induction (hB : FirstFillerExists) (hS : NextFillerExists) (hE : UntensoringGivesForm) : UntensoringTransfer := by
  intro 𝓛 b T hl hg hu hp p n _ ι K Y _ μ ρ B π h1 hK hM hY hm hb
  have h : Hyp 𝓛 b ι K Y μ ρ B π := ⟨h1, hK, hM, hY, hm, hb⟩
  obtain ⟨m₀, hk⟩ := stages hB hS 𝓛 b T hl hg hp p n ι K Y μ ρ B π h
  obtain ⟨L, _, π', f, hs, e⟩ := hk (m₀ ^ 2 * (n * m₀ ^ 2) ^ 2 + 1)
  exact hE 𝓛 b T hl hg hu p n ι K Y μ ρ B π h _ L π' f hs (by rw [e]; omega)

end FillerStages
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
namespace FirstFillerConstruction
open FillerStages
variable {p n : ℕ} [Fact p.Prime]

theorem nice_of (T : SharedTransferHypotheses) (q : ℕ) [Fact q.Prime] (L : Fld) [NumberField L] (h : Fd L) : RegularReciprocity.Nice L ∧ RegularReciprocity.IsConstantSignCharacter L 1 := by
  obtain ⟨⟨i, hc⟩, hs, -⟩ := (T.brG q 0 L inferInstance).2.2.1 h
  exact ⟨⟨i, Or.inr hc⟩, hs⟩

theorem fillerProperties_of_cuspForm (T : SharedTransferHypotheses) (𝓛 : LocalTheoryOverP) (b : Prop) (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (ρ : Rep n (Ol p)) (L : Fld)
    [NumberField L] (hL : Fd L) (m : ℕ) (hn : 0 < n) (hm : 0 < m) (α : Cusp L (Fin m)) (A : Rep m (Ol p)) (ν : HodgeTateWeightFamily p)
    (Ψ : Cusp L (Fin (n * m))) (hsd : IsInitialAutomorphicRep False L ι (AutomorphyLifting.E.hf (n * m) - AutomorphyLifting.E.hf n) ν A α)
    (hΨ : IsAttachedToUnitaryCuspForm b L ι (AutomorphyLifting.E.hf (n * m)) (fun j => multisetSumset (μ j) (ν j)) (tn ρ A) Ψ) (hsΨ : 𝓛.sph → IsSphericalOverP p Ψ) :
    FillerProperties 𝓛 b L ι μ ρ ⟨m, A, ν, α, RegularReciprocity.ofUnitaryCuspForm Ψ (Nat.mul_pos hn hm) hΨ.uni⟩ := by
  obtain ⟨hnice, hsg⟩ := nice_of T p L hL
  obtain ⟨-, hsph, hinf, hcsd, hatt⟩ := (T.brA T.win.laws p (n * m) ι L hnice).2 Ψ (Nat.mul_pos hn hm) hΨ.uni
  refine ⟨hsd, hΨ.reg, ((hatt _ _).1 hΨ.att).2.2, fun j => ?_, fun hb => ⟨1, hsg, (hcsd hL).1 (hΨ.conjSelfDual₂ hb)⟩,
    fun hs P hP hpP => (hsph P).1 (hsΨ hs P hP hpP)⟩
  simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind]
  rw [← hinf, hΨ.inf j]

theorem grow (T : SharedTransferHypotheses) (𝓛 : LocalTheoryOverP) (b : Prop) (hl : 𝓛.Laws) (hp : PT 𝓛 b) (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p)
    (ρ B : Rep n (Ol p)) (L Y₀ : Fld) [NumberField L] (π : Cusp L (Fin n)) (m₀ : ℕ) (κ : ℤ) (h1 : 1 < n) (hL : Fd L)
    (hM : ContainsTwoPRootsOfUnity p L) (hY : IsAvoidField L Y₀) (hm : MatchG 𝓛 L ι (AutomorphyLifting.E.hf n) μ ρ B π) (hb : b → IsSymmetricallyPolarised L (AutomorphyLifting.E.hf n) ρ) :
    ∃ (L' : Fld) (_ : NumberField L') (π' : Cusp L' (Fin n)) (f : Fil L' p), Ext L L' Y₀ ∧ L ≤ L' ∧
      MatchG 𝓛 L' ι (AutomorphyLifting.E.hf n) μ ρ B π' ∧ (b → IsSymmetricallyPolarised L' (AutomorphyLifting.E.hf n) ρ) ∧ ContainsTwoPRootsOfUnity p L' ∧ FillerProperties 𝓛 b L' ι μ ρ f ∧
      m₀ < f.m ∧ Gap κ f.ν := by
  have hn : 0 < n := by omega
  obtain ⟨Y₁, hY₁, hup⟩ := (T.upL T.frattiniAvoidField₂ T.bc T.jd0 T.jd1 T.spanT T.relT p n ι L (AutomorphyLifting.E.hf n) μ B π hn hL).1 𝓛 ρ hl hm
  have hfin : FiniteDimensional ℚ (Y₀ ⊔ Y₁ : Fld) := by
    have := hY.fin; have := hY₁.fin; infer_instance
  obtain ⟨Y₂, hY₂, hle⟩ := T.avoidFieldsTransfer.1 L _ hL hfin
  obtain ⟨m, L', i', α, A, ν, Ψ, hm₀, hext, hsd, hgap, hΨ, hsΨ⟩ :=
    hp p n ι L Y₂ μ ρ B π m₀ κ h1 hL hM hY₂ hm hb
  have hLL : L ≤ L' := T.avoidFieldsTransfer.2.2.2.1 L L' Y₂ hext
  obtain ⟨π', hπ'⟩ := hup L' hext.fd hLL (T.avoidFieldsTransfer.2.2.2.2.1 L L' Y₁ Y₂ hext.disj (le_sup_right.trans hle))
  have hmpos : 0 < m := by have := hsd.big.1; omega
  exact ⟨L', i', π', ⟨m, A, ν, α, _⟩, ⟨hext.fd, hext.chain, T.avoidFieldsTransfer.2.2.2.2.1 L L' Y₀ Y₂ hext.disj (le_sup_left.trans hle)⟩,
    hLL, hπ', fun h => RestrictionToExtension.pol_up (hb h) hLL, fun z hz => hLL (hM z hz),
    fillerProperties_of_cuspForm T 𝓛 b ι μ ρ L' hext.fd m hn hmpos α A ν Ψ hsd hΨ hsΨ, hm₀, hgap⟩

theorem firstFillerExists_holds : FirstFillerExists := by
  intro 𝓛 b T hl hg hp p n _ ι K Y _ μ ρ B π h
  obtain ⟨h1, hK, hM, hY, hm, hb⟩ := h
  obtain ⟨L', i', π', f, hext, -, hπ', polarization_condition, hmu, hf, hm₀, -⟩ :=
    grow T 𝓛 b hl hp ι μ ρ B K Y π (n + 1) 0 h1 hK hM hY hm hb
  exact ⟨L', i', π', fun _ => f, ⟨hext, hπ', polarization_condition, hmu, fun _ _ => hf, fun _ => hm₀,
    fun j hj h0 => (by omega : False).elim, fun i hi j hj h => (by omega : False).elim,
    fun j hj h0 => (by omega : False).elim, fun i hi j hj h => (by omega : False).elim⟩⟩

end FirstFillerConstruction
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
namespace PolarisedTraceIdentity
variable {p n : ℕ} [Fact p.Prime]

theorem eps_ne (g : G) : eps p g ≠ 0 := by
  unfold eps
  intro h
  have h1 := (algebraMap ℚ_[p] (Ql p)).injective (h.trans (map_zero _).symm)
  exact (Units.ne_zero (PadicInt.Coe.ringHom.isUnit_map (Units.isUnit
    (cyclotomicCharacter Qb p g.toRingEquiv))).unit) (by
      simp only [IsUnit.unit_spec]; exact_mod_cast h1)

theorem trace_of_pair {J C : Matrix (Fin n) (Fin n) (Ql p)} (U : GL (Fin n) (Ql p)) (a : Ql p) (ha : a ≠ 0)
    (hJ : IsUnit J.det) (hE : a • (U.valᵀ * J * C) = J) : C.trace = a⁻¹ * (U⁻¹).val.trace := by
  have h1 : U.valᵀ * J * C = a⁻¹ • J := by
    calc U.valᵀ * J * C = a⁻¹ • (a • (U.valᵀ * J * C)) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = a⁻¹ • J := by rw [hE]
  have hB : (U⁻¹).valᵀ * U.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  have h2 : J * C = a⁻¹ • ((U⁻¹).valᵀ * J) := by
    calc J * C = (U⁻¹).valᵀ * U.valᵀ * J * C := by rw [hB, Matrix.one_mul]
      _ = (U⁻¹).valᵀ * (U.valᵀ * J * C) := by simp only [Matrix.mul_assoc]
      _ = a⁻¹ • ((U⁻¹).valᵀ * J) := by rw [h1, Matrix.mul_smul]
  have h3 : C = a⁻¹ • (J⁻¹ * ((U⁻¹).valᵀ * J)) := by
    calc C = J⁻¹ * (J * C) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul J hJ, Matrix.one_mul]
      _ = _ := by rw [h2, Matrix.mul_smul]
  rw [h3, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJ,
    Matrix.mul_one, Matrix.trace_transpose]

theorem polarisedTraces_of_isSymmetricallyPolarised (ι : Ql p ≃+* ℂ) (K : Fld) (e : ℤ) (r : Rep n (Ol p)) (hr : IsHom (Gal K) r)
    (h : IsSymmetricallyPolarised K e r) : RegularReciprocity.PolTr K ι e 1 (gen r) := by
  intro c hc g hg
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨J, -, hdet, hJ⟩ := h c ⟨φ, fun z => by rw [hφ z]; rfl⟩
  have hE := hJ g hg
  have ex : (n : ℤ) - 1 - ((n : ℤ) - 1 - e) = e := by ring
  rw [ex] at hE
  have ht := trace_of_pair (gen r g) (eps p g ^ e) (zpow_ne_zero _ (eps_ne g)) (isUnit_iff_ne_zero.2 hdet) hE
  show (gen r (c * g * c)).val.trace = _
  rw [ht, ← GramTraceValuation.gen_inv hr hg]
  simp [zpow_neg, RegularReciprocity.trc]
  exact Or.inl rfl

end PolarisedTraceIdentity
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
namespace AlgebraicRegularBaseChange
open FillerStages FirstFillerConstruction PolarisedTraceIdentity
variable {p : ℕ} [Fact p.Prime]

theorem emb_eq (ι : Ql p ≃+* ℂ) (j : Qb →+* ℂ) : j = ι.toRingHom.comp (ι.symm.toRingHom.comp j) := by
  ext x; simp

theorem alg_of {L : Fld} (ι : Ql p ≃+* ℂ) (A : W0.I L) (w : ℤ) (ν : HodgeTateWeightFamily p)
    (h : RegularReciprocity.World.WtI (W := W0) ι A w ν) : RegularReciprocity.World.Alg A w := by
  intro j z hz
  rw [emb_eq ι j, h] at hz
  obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨m, rfl⟩

theorem reg_of {L : Fld} (ι : Ql p ≃+* ℂ) (A : W0.I L) (w : ℤ) (N : ℕ) (ν : HodgeTateWeightFamily p)
    (h : RegularReciprocity.World.WtI (W := W0) ι A w ν) (hr : DworkFamily.IsRegularHodgeTate N ν) : RegularReciprocity.World.Reg A := by
  intro j
  rw [emb_eq ι j, h]
  exact (hr _).1.map fun a b hab => by simpa using hab

theorem moveB (T : SharedTransferHypotheses) (b : Prop) (hg : W0.GaloisRepOfForms b) (ι : Ql p ≃+* ℂ) (L L' : Fld) [NumberField L] [NumberField L']
    (hL : Fd L) (hL' : Fd L') (le : L ≤ L') (N : ℕ) (hN : 0 < N) (R : Rep N (Ol p)) (w : ℤ) (ν : HodgeTateWeightFamily p) (β : W0.C L)
    (hrep : IsRep (Gal L) R) (hunr : AutomorphyLifting.UnrAe L R) (hirr : Irr (Gal L') (gen R))
    (hmt : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {β} w (gen R)) (hwt : RegularReciprocity.World.WtI (W := W0) ι {β} w ν) (hreg : DworkFamily.IsRegularHodgeTate N ν)
    (polarization_condition : b → IsSymmetricallyPolarised L' w R) :
    ∃ β' : W0.C L', RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {β'} w (gen R) ∧ RegularReciprocity.World.WtI (W := W0) ι {β'} w ν ∧
      RegularReciprocity.World.IsPolarisedIf (W := W0) b {β'} ∧ ∀ P : Ideal Zb, P.IsMaximal → W0.sph β P → W0.sph β' P := by
  obtain ⟨nL, -⟩ := nice_of T p L hL
  obtain ⟨nL', sg'⟩ := nice_of T p L' hL'
  have hrep' : IsRep (Gal L') R := RestrictionToExtension.rep_up hrep le
  have hunr' : AutomorphyLifting.UnrAe L' R := RestrictionToExtension.unramifiedAlmostEverywhere_of_le hunr le
  have gL := (T.brG p N L inferInstance).1 R
  have gL' := (T.brG p N L' inferInstance).1 R
  obtain ⟨A', hA'⟩ := T.win.laws.bc L L' nL nL' le {β}
  have hm := (T.win.calc'.m L nL p ι N {β} w (gen R) (gL.1.1 hrep) (gL.2.1.1 hunr)).2 hmt
  have hmt' : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι A' w (gen R) := (hm.2.2.2.1 L' A' nL' le).1 hA'
  have hi := T.win.laws.baseChangeInput L L' nL nL' le {β} A' hA'
  have hwt' : RegularReciprocity.World.WtI (W := W0) ι A' w ν := fun j => by rw [hi]; exact hwt j
  have halg := alg_of ι A' w ν hwt'
  have hreg' := reg_of ι A' w N ν hwt' hreg
  have hm' := (T.win.calc'.m L' nL' p ι N A' w (gen R) (gL'.1.1 hrep') (gL'.2.1.1 hunr')).2 hmt'
  have htempered := ((T.win.calc'.a L' nL').1 A').2.2.2.2.2.1 w halg |>.1
  have hpA : RegularReciprocity.World.IsPolarisedIf (W := W0) b A' := fun hb =>
    ⟨1, sg', (hm'.2.2.2.2.2.2.2.2.2 w 1 sg' hN htempered (polarisedTraces_of_isSymmetricallyPolarised ι L' w R hrep'.1 (polarization_condition hb))).2⟩
  obtain ⟨β', rfl⟩ := (T.win.cusp p ι b hg L' A' w nL' halg hreg' hpA).2 N (gen R) hN (gL'.1.1 hrep')
    (gL'.2.1.1 hunr') (gL'.2.2.1.1 hirr) hmt'
  refine ⟨β', hmt', hwt', hpA, fun P hP hs => ?_⟩
  have := (T.win.laws.bcx L L' nL nL' le {β} {β'} hA' P hP (by simpa [RegularReciprocity.World.isobaricSpherical] using hs)).1
  simpa [RegularReciprocity.World.isobaricSpherical] using this

end AlgebraicRegularBaseChange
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
namespace WeightSumMultiset
open FillerStages FirstFillerConstruction PolarisedTraceIdentity AlgebraicRegularBaseChange

theorem exists_add_of_mem_sumset₂ {s t : Multiset ℤ} {z : ℤ} (h : z ∈ multisetSumset s t) : ∃ a ∈ s, ∃ y ∈ t, z = a + y := by
  simp only [multisetSumset, Multiset.mem_bind, Multiset.mem_map] at h
  obtain ⟨a, ha, y, hy, rfl⟩ := h
  exact ⟨a, ha, y, hy, rfl⟩

theorem nodup_sumset₃ (s t : Multiset ℤ) (c : ℤ) (hs : s.Nodup) (ht : t.Nodup)
    (hsc : ∀ x ∈ s, ∀ y ∈ s, |x - y| ≤ c) (hg : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → c < |x - y|) : (multisetSumset s t).Nodup := by
  simp only [multisetSumset]
  refine Multiset.nodup_bind.2 ⟨fun a _ => ht.map (add_right_injective a), hs.pairwise fun a ha b hb hab => ?_⟩
  show Disjoint _ _
  rw [Multiset.disjoint_left]
  intro z hz hz'
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨y', hy', e⟩ := Multiset.mem_map.1 hz'
  have hyy : y ≠ y' := fun h => hab (by subst h; omega)
  have h1 := hg y hy y' hy' hyy
  have h2 := hsc b hb a ha
  have : y - y' = b - a := by omega
  rw [this] at h1
  omega

theorem abs_sub_le_add_of_mem_sumset (s t : Multiset ℤ) (c d : ℤ) (hs : ∀ x ∈ s, ∀ y ∈ s, |x - y| ≤ c)
    (ht : ∀ x ∈ t, ∀ y ∈ t, |x - y| ≤ d) : ∀ x ∈ multisetSumset s t, ∀ y ∈ multisetSumset s t, |x - y| ≤ c + d := by
  intro x hx y hy
  obtain ⟨a, ha, u, hu, rfl⟩ := exists_add_of_mem_sumset₂ hx
  obtain ⟨a', ha', u', hu', rfl⟩ := exists_add_of_mem_sumset₂ hy
  have h1 := hs a ha a' ha'
  have h2 := ht u hu u' hu'
  have h3 := abs_add_le (a - a') (u - u')
  have : a + u - (a' + u') = (a - a') + (u - u') := by ring
  rw [this]
  linarith

end WeightSumMultiset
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
namespace FillerTensorIrreducible
open FillerStages FirstFillerConstruction PolarisedTraceIdentity AlgebraicRegularBaseChange
variable {p n : ℕ} [Fact p.Prime]

theorem rep_of_aut (T : SharedTransferHypotheses) (ι : Ql p ≃+* ℂ) (L : Fld) [NumberField L] (hL : Fd L) (m : ℕ) (hm : 0 < m) (e : ℤ)
    (μ : HodgeTateWeightFamily p) (r : Rep m (Ol p)) (π : Cusp L (Fin m)) (h : Aut L ι e μ r π) : IsRep (Gal L) r ∧ AutomorphyLifting.UnrAe L r := by
  obtain ⟨nL, -⟩ := nice_of T p L hL
  have := (((T.brA T.win.laws p m ι L nL).2 π hm h.conjSelfDual₂.1).2.2.2.2 e r).1 h.att
  exact ⟨this.1, this.2.1⟩

theorem irreducible_tensorRep (T : SharedTransferHypotheses) (L : Fld) [NumberField L] (hL : Fd L) (m : ℕ) (ρ B : Rep n (Ol p)) (A : Rep m (Ol p))
    (hm : n + 1 < m) (hρ : IsRep (Gal L) ρ) (hB : IsRep (Gal L) B) (hA : IsRep (Gal L) A) (norms_le_uniformBound : HasBigAdjointImage L A)
    (hspan : RegularElementsSpan₂ L ρ B) : Irr (Gal L) (gen (tn ρ A)) := by
  have fin : FiniteDimensional ℚ L := inferInstance
  have hd := (T.jd1 T.jd0 p m n L A ρ fin hA hρ norms_le_uniformBound).1 hm
  have hiρ : IsIrreducibleOnCyclotomicTower L ρ := RestrictionToExtension.spans_up (fun g hg => ⟨g, hg.1, rfl⟩) hspan.1
  have hT := (T.spanT p m n L A ρ B (by omega) fin hA hρ hB).1 hd hiρ
  have hrT : IsRep (Gal L) (tn ρ A) := (T.auxiliaryHypothesis₃ p n m L ρ B A hL hρ hB hA).1
  exact (T.spanT p m (n * m) L A (tn ρ A) (tn ρ A) (by omega) fin hA hrT hrT).2.2.2 hT

theorem exists_filler_over_extension (T : SharedTransferHypotheses) (𝓛 : LocalTheoryOverP) (b : Prop) (hg : W0.GaloisRepOfForms b) (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (ρ B : Rep n (Ol p))
    (L L' : Fld) [NumberField L] [NumberField L'] (hL : Fd L) (hL' : Fd L') (le : L ≤ L') (π : Cusp L (Fin n))
    (π' : Cusp L' (Fin n)) (hm : MatchG 𝓛 L ι (AutomorphyLifting.E.hf n) μ ρ B π) (hm' : MatchG 𝓛 L' ι (AutomorphyLifting.E.hf n) μ ρ B π')
    (hpol' : b → IsSymmetricallyPolarised L' (AutomorphyLifting.E.hf n) ρ) (n1 : 0 < n) (f : Fil L p) (hf : FillerProperties 𝓛 b L ι μ ρ f) (norms_le_uniformBound : n + 1 < f.m) :
    ∃ g : Fil L' p, g.m = f.m ∧ g.ν = f.ν ∧ FillerProperties 𝓛 b L' ι μ ρ g := by
  have hm0 : 0 < f.m := by omega
  obtain ⟨α', hsd'⟩ := (T.upL T.frattiniAvoidField₂ T.bc T.jd0 T.jd1 T.spanT T.relT p f.m ι L _ f.ν f.A f.α hm0 hL).2 False hf.sd
    L' hL' le
  obtain ⟨hrA, huA⟩ := rep_of_aut T ι L hL f.m hm0 _ _ _ _ hf.sd.aut
  obtain ⟨hB, -⟩ := rep_of_aut T ι L hL n n1 _ _ _ _ hm.aut
  have hrA' : IsRep (Gal L') f.A := RestrictionToExtension.rep_up hrA le
  have hB' : IsRep (Gal L') B := RestrictionToExtension.rep_up hB le
  have hirr := irreducible_tensorRep T L' hL' f.m ρ B f.A norms_le_uniformBound hm'.rep hB' hrA' hsd'.big hm'.span
  have tl := T.auxiliaryHypothesis₃ p n f.m L ρ B f.A hL hm.rep hB hrA
  have polarization_condition : b → IsSymmetricallyPolarised L' (AutomorphyLifting.E.hf (n * f.m)) (tn ρ f.A) := fun hb => by
    have := (T.auxiliaryHypothesis₃ p n f.m L' ρ B f.A hL' hm'.rep hB' hrA').2.1 _ _ (hpol' hb) hsd'.pol
    have e : AutomorphyLifting.E.hf n + (AutomorphyLifting.E.hf (n * f.m) - AutomorphyLifting.E.hf n) = AutomorphyLifting.E.hf (n * f.m) := by ring
    rwa [e] at this
  obtain ⟨β', h1, h2, h3, h4⟩ := moveB T b hg ι L L' hL hL' le (n * f.m) (Nat.mul_pos n1 hm0) (tn ρ f.A) _ _ f.β
    tl.1 (tl.2.2.2.1 hm.unr huA) hirr hf.mt hf.wt hf.reg polarization_condition
  exact ⟨⟨f.m, f.A, f.ν, α', β'⟩, rfl, rfl, ⟨hsd', hf.reg, h1, h2, h3, fun hs P hP hpP => h4 P hP (hf.sph hs P hP hpP)⟩⟩

end FillerTensorIrreducible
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
namespace NextFillerConstruction
open FillerStages FirstFillerConstruction WeightSumMultiset FillerTensorIrreducible

theorem nextFillerExists_holds : NextFillerExists := by
  intro 𝓛 b T hl hg hp p n _ ι K Y _ μ ρ B π h t L _ π₁ f ht hs
  obtain ⟨h1, hK, hM, hY, hm, hb⟩ := h
  have hL : Fd L := hs.ext.fd
  obtain ⟨Y₀, hY₀, hYY⟩ := T.avoidFieldsTransfer.1 L Y hL hY.fin
  have kl := T.avoidFieldsTransfer.2.2.2.2.2.2.2.2.2
  obtain ⟨Cμ, hCμ⟩ := kl p n L ι _ μ B π₁ hs.mat.aut
  have hC : ∀ i, ∃ C : ℤ, i < t → ∀ e, ∀ x ∈ (f i).ν e, ∀ y ∈ (f i).ν e, |x - y| ≤ C := fun i => by
    by_cases hi : i < t
    · obtain ⟨C, hC⟩ := kl p (f i).m L ι _ (f i).ν (f i).A (f i).α (hs.fil i hi).sd.aut
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose C hC using hC
  have hCi : ∀ i < t, |C i| ≤ ∑ k ∈ Finset.range t, |C k| := fun i hi =>
    Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_range.2 hi)
  have hmi : ∀ i < t, (f i).m ≤ ∑ k ∈ Finset.range t, (f k).m := fun i hi =>
    Finset.single_le_sum (f := fun k => (f k).m) (fun k _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  obtain ⟨L', i', π', g, hext, hLL, hπ', hpol', hmu', hg', hgm, hgap⟩ :=
    grow T 𝓛 b hl hp ι μ ρ B L Y₀ π₁ (n * (f 0).m + 2 + ∑ k ∈ Finset.range t, (f k).m)
      (|Cμ| + ∑ k ∈ Finset.range t, |C k|) h1 hL hs.mu hY₀ hs.mat hs.pol
  have hL' : Fd L' := hext.fd
  have hb0 := hs.big0 ht
  have bigj : ∀ j < t, n + 1 < (f j).m := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact hb0
    · have := hs.big j hj h0
      have : n ≤ n * (f 0).m := Nat.le_mul_of_pos_right n (by omega)
      omega
  have hmv : ∀ j, ∃ g' : Fil L' p, j < t → g'.m = (f j).m ∧ g'.ν = (f j).ν ∧ FillerProperties 𝓛 b L' ι μ ρ g' := fun j => by
    by_cases hj : j < t
    · obtain ⟨g', a, c, d⟩ := exists_filler_over_extension T 𝓛 b hg ι μ ρ B L L' hL hL' hLL π₁ π' hs.mat hπ' hpol' (by omega) (f j)
        (hs.fil j hj) (bigj j hj)
      exact ⟨g', fun _ => ⟨a, c, d⟩⟩
    · exact ⟨g, fun h => absurd h hj⟩
  choose F hF using hmv
  refine ⟨L', i', π', fun j => if j < t then F j else g, ⟨T.avoidFieldsTransfer.2.1 K L L' Y Y₀ hs.ext hext hYY, hπ', hpol', hmu',
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    by_cases h : j < t
    · rw [if_pos h]; exact (hF j h).2.2
    · rw [if_neg h]; exact hg'
  · intro _
    rw [if_pos ht, (hF 0 ht).1]; exact hb0
  · intro j hj h0
    rw [if_pos ht, (hF 0 ht).1]
    by_cases h : j < t
    · rw [if_pos h, (hF j h).1]; exact hs.big j h h0
    · rw [if_neg h]; omega
  · intro i hi j hj hij
    have hi' : i < t := by omega
    rw [if_pos hi', (hF i hi').1]
    by_cases h : j < t
    · rw [if_pos h, (hF j h).1]; exact hs.inc i hi' j h hij
    · rw [if_neg h]; have := hmi i hi'; omega
  · intro j hj h0 e
    rw [if_pos ht, (hF 0 ht).2.1]
    by_cases h : j < t
    · rw [if_pos h, (hF j h).2.1]; exact hs.nd0 j h h0 e
    · rw [if_neg h]
      refine nodup_sumset₃ _ _ (|Cμ| + |C 0|) ((hs.fil 0 ht).reg e).1 (hg'.sd.aut.reg e).1
        (abs_sub_le_add_of_mem_sumset _ _ _ _ (fun x hx y hy => (hCμ e x hx y hy).trans (le_abs_self _))
          (fun x hx y hy => (hC 0 ht e x hx y hy).trans (le_abs_self _))) fun x hx y hy hxy => ?_
      have := hCi 0 ht
      exact lt_of_le_of_lt (by linarith) (hgap e x hx y hy hxy)
  · intro i hi j hj hij e
    have hi' : i < t := by omega
    rw [if_pos hi', (hF i hi').2.1]
    by_cases h : j < t
    · rw [if_pos h, (hF j h).2.1]; exact hs.nd i hi' j h hij e
    · rw [if_neg h]
      refine nodup_sumset₃ _ _ |C i| ((hs.fil i hi').sd.aut.reg e).1 (hg'.sd.aut.reg e).1
        (fun x hx y hy => (hC i hi' e x hx y hy).trans (le_abs_self _)) fun x hx y hy hxy => ?_
      have := hCi i hi'
      exact lt_of_le_of_lt (by linarith [abs_nonneg Cμ]) (hgap e x hx y hy hxy)
  · show (if 0 < t then F 0 else g).m = _
    rw [if_pos ht]; exact (hF 0 ht).1

end NextFillerConstruction
end DeRhamReciprocity
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity
namespace FieldChainAgreement
open DworkFamily.St

theorem chain_le {K L : Fld} (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact ih.trans h2.1

open DworkFamily.St in
theorem pAg : PAg := by
  intro k 𝒞 𝓛 b T fdUp up hsph filC ut2 p n _ F ι μ ρ Fav hF hz hn hreg hirr hcl hfin hle hst
  have B := T.win.basic
  have fF : FiniteDimensional ℚ F := by
    obtain ⟨_, _⟩ := hF
    infer_instance
  obtain ⟨Fr, fFr, hFFr, stFr, hFr⟩ := B.frattiniAvoid p n F fF ρ hreg.rep
  have gal := B.gal
  have fFF : FiniteDimensional ℚ (Fav ⊔ Fr : Fld) := (gal.1 Fav Fr).2.2.1 hfin fFr
  obtain ⟨M, fM, hM, stM⟩ := ((gal.1 ⊥ (Fav ⊔ Fr)).2.2.2 fFF bot_le).2.2.2
  have bot_all : ∀ s : AbsGaloisRat, s ∈ Gal (⊥ : Fld) := fun s => by
    show s ∈ (⊥ : Fld).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]; trivial
  have hFM : F ≤ M := hle.trans (le_sup_left.trans hM)
  have brF := T.brG p n F fF
  have gM : CharactersWithLocalConditions.GalOver F M := ((brF.2.2.2.1 M).1).2 ⟨hFM, fun s _ x hx => stM s (bot_all s) x hx⟩
  obtain ⟨K, fdK, chK, dK⟩ := fdUp F M hF fM gM
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have hFK := FieldChainAgreement.chain_le chK
  have brK := T.brG p n K fK
  have gMFr : Gal M ≤ Gal Fr := (gal.1 Fr M).1.2 (le_sup_right.trans hM)
  have hKFr : K ⊓ Fr = F := (gal.2.2.2 F Fr K fFr fK hFFr hFK stFr).2 fun g hg => by
    obtain ⟨h, hh, h'⟩ := dK g hg
    exact ⟨h, hh, gMFr h'⟩
  have lift := hFr K fK hFK hKFr
  have irrK : RegularReciprocity.St.IrrInf K ρ := fun V hV => hirr V fun g hg he v hv => by
    obtain ⟨h, hh, e1, e2⟩ := lift g hg
    rw [← e1]
    exact hV h hh (e2.trans he) v hv
  have ops := B.ops p n F ρ fF hreg.rep
  have repK : DworkFamily.St.IsRep K ρ := (ops.2.2.2.2.2 K fK hFK).1
  have unrK : RegularReciprocity.St.IsUnramifiedAlmostEverywhere K ρ := (ops.2.2.2.2.2 K fK hFK).2.2.2.mp hreg.unr
  have geoK : RegularReciprocity.St.RegGeom k K μ ρ := RegularReciprocity.regGeom_iff.2
    ⟨T.win.hodge.res p n k F K μ ρ fK hFK (RegularReciprocity.regGeom_iff.1 hreg).1, (RegularReciprocity.regGeom_iff.1 hreg).2⟩
  have niceF : RegularReciprocity.Nice F := ((B.cm.2.2.2.2 F fF).2.2.1.mp hF).1
  have niceK : RegularReciprocity.Nice K := ((B.cm.2.2.2.2 K fK).2.2.1.mp (brK.2.2.1 fdK).1).1
  have cK : 𝒞 p n ι μ K ρ := up p n ι μ F K ρ niceF niceK hFK hcl
  obtain ⟨r, rr, iso⟩ := brK.2.1 ρ repK
  have hMu : ContainsTwoPRootsOfUnity p K := fun z hz' => hFK (hz z hz')
  obtain ⟨e, pol, fil⟩ := filC p n ι μ K ρ r (by omega) fdK hMu geoK irrK cK rr iso
  have fKM : FiniteDimensional ℚ (K ⊔ M : Fld) := (gal.1 K M).2.2.1 fK fM
  obtain ⟨Y, fY, hY, stY⟩ := ((gal.1 ⊥ (K ⊔ M)).2.2.2 fKM bot_le).2.2.2
  have fkp : FiniteDimensional ℚ (PolarisedDeformation.kp K) := fdK.1.tr.1
  have hkpK : PolarisedDeformation.kp K ≤ K := inf_le_left
  have hKY : K ≤ Y := le_sup_left.trans hY
  have avY : IsAvoidField K Y := ⟨fY, hKY,
    (((T.brG p n _ fkp).2.2.2.1 Y).1).2 ⟨hkpK.trans hKY, fun s _ x hx => stY s (bot_all s) x hx⟩⟩
  have isoK := (B.ops p n K ρ fK repK).2.2.2.2.1 (AutomorphyLiftingStatement.gen r) iso
  have brr := brK.1 r
  have unrr : AutomorphyLifting.UnrAe K r := brr.2.1.mpr (isoK.2.2.2.2.2.1 unrK)
  have irrH : IsIrreducibleOnCyclotomicTower K r := (brr.2.2.2.2.1 (by omega) rr).mpr (isoK.2.2.2.1 irrK)
  obtain ⟨L, s, ext, aw⟩ := ut2 p n ι K Y e μ r (by omega) fdK hMu avY rr unrr irrH hreg.reg pol fil
  have fL : FiniteDimensional ℚ L := ext.fd.1.fd
  have hKL := FieldChainAgreement.chain_le ext.chain
  have gLK : Gal L ≤ Gal K := (gal.1 K L).1.2 hKL
  have gYFav : Gal Y ≤ Gal Fav := (gal.1 Fav Y).1.2 (le_sup_left.trans (hM.trans (le_sup_right.trans hY)))
  have gMFav : Gal M ≤ Gal Fav := (gal.1 Fav M).1.2 (le_sup_left.trans hM)
  refine ⟨L, ((T.brG p n L fL).2.2.1 ext.fd).1, ((brF.2.2.2.1 L).2).mp (chK.trans ext.chain), ?_, s, e, ?_, aw.wt,
    fun hk => aw.sph (hsph hk)⟩
  · refine (gal.2.2.2 F Fav L hfin fL hle (hFK.trans hKL) hst).2 fun g hg => ?_
    obtain ⟨h, hh, h1⟩ := dK g hg
    obtain ⟨h', hh', h2⟩ := ext.disj h hh
    refine ⟨h', hh', ?_⟩
    have := (Gal Fav).mul_mem (gYFav h2) (gMFav h1)
    simpa [mul_assoc] using this
  · obtain ⟨Bs, hB⟩ := aw.mt
    refine ⟨Bs, fun P hP hO f hf => ?_⟩
    rw [← (isoK.2.2.2.2.2.2 f⁻¹ (gLK ((Gal L).inv_mem hf.1))).2]
    exact hB P hP hO f hf

end FieldChainAgreement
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
namespace InducedTensorStatements

def CompositeFieldAdmissible : Prop := ∀ L M L' : Fld, Fd L → Fd M → Fd L' → L ≤ L' → FieldTower₃ L M → GalOver (kp L) M → LinearlyDisjointFromGalois L L' M →
  Fd (L' ⊔ M)

def RemoveInducedFiller (𝓛 : LocalTheoryOverP) (b : Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (c : ℕ) (L M L' : Fld) (_ : NumberField L) (_ : NumberField M) (σ : Fin c → G) (θ : G → (Ol p)ˣ)
  (a : (Qb →+* Ql p) → ℤ) (χ : Cusp M (Fin 1)) (W : Rep c (Ol p)) (ν : HodgeTateWeightFamily p) (s : W0.C L'),
  SharedTransferHypotheses → W0.GaloisRepOfForms b → W0.UninducingProperty → 1 < n → 0 < c → Fd K → K ≤ L → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → DworkFamily.IsRegularHodgeTate n μ →
  InducedCrystallineCharacterData L M ι (AutomorphyLifting.E.hf (n * c) - e) σ θ a χ W ν → DworkFamily.IsRegularHodgeTate (n * c) (fun j => multisetSumset (μ j) (ν j)) → IsRep (Gal L) (tn r W) → AutomorphyLifting.UnrAe L (tn r W) → Fd L' → L ≤ L' → LinearlyDisjointFromGalois L L' M → Fd (L' ⊔ M) → IsIrreducibleOnCyclotomicTower (L' ⊔ M) r →
  AutW 𝓛 b L' ι (AutomorphyLifting.E.hf (n * c)) (fun j => multisetSumset (μ j) (ν j)) (tn r W) s →
  ∃ s₀ : W0.C (L' ⊔ M), AutW 𝓛 False (L' ⊔ M) ι e μ r s₀

def TensorInducedRestriction : Prop := ∀ (p n c : ℕ) [Fact p.Prime] (L M L' : Fld) (σ y : Fin c → G) (θ : G → (Ol p)ˣ) (W : Rep c (Ol p))
  (r : Rep n (Ol p)), L ≤ L' → (∀ i, σ i ∈ Gal L) → (∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal M) → TensorProductLifting.IsInd L M σ θ W →
  IsRep (Gal L) W → IsHom (Gal L) r → (∀ i, y i ∈ Gal L') → (∀ i, (σ i)⁻¹ * y i ∈ Gal M) →
  RegularReciprocity.IsInd L' (L' ⊔ M) y (gen (TensorProductLifting.tw r θ)) (gen (tn r W))

def RemoveFillerGivenInduction (𝓛 : LocalTheoryOverP) (b : Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (c : ℕ) (L M L' : Fld) (_ : NumberField L) (_ : NumberField M) (σ y : Fin c → G) (θ : G → (Ol p)ˣ)
  (a : (Qb →+* Ql p) → ℤ) (χ : Cusp M (Fin 1)) (W : Rep c (Ol p)) (ν : HodgeTateWeightFamily p) (s : W0.C L'),
  SharedTransferHypotheses → W0.GaloisRepOfForms b → W0.UninducingProperty → 1 < n → 0 < c → Fd K → K ≤ L → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → DworkFamily.IsRegularHodgeTate n μ →
  InducedCrystallineCharacterData L M ι (AutomorphyLifting.E.hf (n * c) - e) σ θ a χ W ν → DworkFamily.IsRegularHodgeTate (n * c) (fun j => multisetSumset (μ j) (ν j)) → IsRep (Gal L) (tn r W) → AutomorphyLifting.UnrAe L (tn r W) → Fd L' → L ≤ L' → LinearlyDisjointFromGalois L L' M → Fd (L' ⊔ M) → IsIrreducibleOnCyclotomicTower (L' ⊔ M) r →
  AutW 𝓛 b L' ι (AutomorphyLifting.E.hf (n * c)) (fun j => multisetSumset (μ j) (ν j)) (tn r W) s →
  (∀ i, y i ∈ Gal L') → (∀ i, (σ i)⁻¹ * y i ∈ Gal M) → RegularReciprocity.IsInd L' (L' ⊔ M) y (gen (TensorProductLifting.tw r θ)) (gen (tn r W)) →
  ∃ s₀ : W0.C (L' ⊔ M), AutW 𝓛 False (L' ⊔ M) ι e μ r s₀

end InducedTensorStatements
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
namespace InducedFillerUntensoring

theorem chain_le {K L : Fld} (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact ih.trans h2.1

theorem le_of_tower₈ {K L : Fld} (h : FieldTower₃ K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => obtain ⟨d, hd⟩ := h2; exact ih.trans hd.2.2.2.1

theorem bot_all (s : G) : s ∈ Gal (⊥ : Fld) := by
  show s ∈ (⊥ : Fld).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_bot]; trivial

theorem exists_isAvoidField_ge (T : SharedTransferHypotheses) (p : ℕ) [Fact p.Prime] {K N : Fld} (fdK : Fd K) (fN : FiniteDimensional ℚ N) (hKN : K ≤ N) :
    ∃ Y : Fld, IsAvoidField K Y ∧ N ≤ Y := by
  have gal := T.win.basic.gal
  obtain ⟨Y, fY, hY, stY⟩ := ((gal.1 ⊥ N).2.2.2 fN bot_le).2.2.2
  have fkp : FiniteDimensional ℚ (kp K) := fdK.1.tr.1
  refine ⟨Y, ⟨fY, hKN.trans hY, (((T.brG p 1 _ fkp).2.2.2.1 Y).1).2
    ⟨(inf_le_left : kp K ≤ K).trans (hKN.trans hY), fun s _ x hx => stY s (bot_all s) x hx⟩⟩, hY⟩

theorem second_untensoring_of_removeInducedFiller (hF : InducedTensorStatements.CompositeFieldAdmissible) (hC : ∀ 𝓛 b, InducedTensorStatements.RemoveInducedFiller 𝓛 b) : UninducingTransfer := by
  intro 𝓛 b T gm un ut1 p n _ ι K Y e μ r hn fdK mu avY rr unr irrH reg pol fil
  have gal := T.win.basic.gal
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  obtain ⟨Y0, avY0, hYY0, lift⟩ := T.frattiniAvoidField₂ p K Unit (fun _ => n) (fun _ => r) Y fdK (fun _ => rr) avY.fin
  obtain ⟨c, L, M, iL, iM, σ, θ, a, χ, W, ν, B, π, c0, extL, extM, fd, mg, polL⟩ := fil Y0 avY0
  have fdL := extL.fd
  have fL : FiniteDimensional ℚ L := fdL.1.fd
  have fM : FiniteDimensional ℚ M := fd.fd.1.fd
  have hKL := chain_le extL.chain
  have hLM := le_of_tower₈ fd.twr
  have f1 : FiniteDimensional ℚ (M ⊔ Y0 : Fld) := (gal.1 M Y0).2.2.1 fM avY0.fin
  obtain ⟨Y2, avY2, hY2⟩ := exists_isAvoidField_ge T p fdL f1 (hLM.trans le_sup_left)
  have muL : ContainsTwoPRootsOfUnity p L := fun z hz => hKL (mu z hz)
  obtain ⟨L', s, extL', aw⟩ := ut1 p (n * c) ι L Y2 (fun j => multisetSumset (μ j) (ν j)) (tn r W) B π
    (one_lt_mul_of_lt_of_le hn c0) fdL muL avY2 mg polL
  have hLL' := chain_le extL'.chain
  have gY2M : Gal Y2 ≤ Gal M := (gal.1 M Y2).1.2 (le_sup_left.trans hY2)
  have gY2Y0 : Gal Y2 ≤ Gal Y0 := (gal.1 Y0 Y2).1.2 (le_sup_right.trans hY2)
  have gML : Gal M ≤ Gal L := (gal.1 L M).1.2 hLM
  have disj : LinearlyDisjointFromGalois L L' M := fun g hg => by
    obtain ⟨h, hh, h1⟩ := extL'.disj g hg
    exact ⟨h, hh, gY2M h1⟩
  have fdM' := hF L M L' fdL fd.fd extL'.fd hLL' fd.twr fd.gal disj
  have gsup : Gal (L' ⊔ M) = Gal L' ⊓ Gal M := (gal.1 L' M).2.1
  have dM' : ∀ Z : Fld, Gal Y0 ≤ Gal Z → LinearlyDisjointFromGalois K (L' ⊔ M) Z := fun Z hZ g hg => by
    obtain ⟨h, hh, h1⟩ := extM.disj g hg
    obtain ⟨h', hh', h2⟩ := extL'.disj h (gML hh)
    have hM' : h' ∈ Gal M := by
      have := (Gal M).mul_mem hh ((Gal M).inv_mem (gY2M h2))
      simpa using this
    refine ⟨h', by rw [gsup]; exact ⟨hh', hM'⟩, hZ ?_⟩
    have := (Gal Y0).mul_mem (gY2Y0 h2) h1
    simpa [mul_assoc] using this
  have fM' : FiniteDimensional ℚ (L' ⊔ M : Fld) := fdM'.1.fd
  have hKM' : K ≤ L' ⊔ M := hKL.trans (hLL'.trans le_sup_left)
  have lf := lift (L' ⊔ M) hKM' fM' (dM' Y0 le_rfl)
  have irrM' : IsIrreducibleOnCyclotomicTower (L' ⊔ M) r := by
    unfold IsIrreducibleOnCyclotomicTower Spans at irrH ⊢
    refine top_le_iff.mp (irrH ▸ Submodule.span_mono ?_)
    rintro _ ⟨g, ⟨hg, he⟩, rfl⟩
    obtain ⟨h, hh, e1, -, e2⟩ := lf g hg
    exact ⟨h, ⟨hh, e1.trans he⟩, by simp only [AutomorphyLiftingStatement.gen, e2 ()]⟩
  obtain ⟨s₀, aw₀⟩ := hC 𝓛 b p n ι K e μ r c L M L' iL iM σ θ a χ W ν s T gm un hn c0 fdK hKL rr unr reg fd
    mg.aut.reg mg.rep mg.unr extL'.fd hLL' disj fdM' irrM' aw
  have gM' : GalOver L' (L' ⊔ M) := ⟨le_sup_left, fun g hg h hh => by
    rw [gsup] at hh ⊢
    have gkp : g ∈ Gal (kp L) := (gal.1 (kp L) L').1.2 ((inf_le_left : kp L ≤ L).trans hLL') hg
    exact ⟨(Gal L').mul_mem ((Gal L').mul_mem hg hh.1) ((Gal L').inv_mem hg), fd.gal.2 g gkp h hh.2⟩⟩
  exact ⟨L' ⊔ M, s₀, ⟨fdM', (extL.chain.trans extL'.chain).tail gM', dM' Y
    ((gal.1 Y Y0).1.2 hYY0)⟩, aw₀⟩

end InducedFillerUntensoring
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
namespace InducedFillerRemoval

theorem removeInducedFiller_of (hI : InducedTensorStatements.TensorInducedRestriction) (hA : ∀ 𝓛 b, InducedTensorStatements.RemoveFillerGivenInduction 𝓛 b) (𝓛 : LocalTheoryOverP) (b : Prop) :
    InducedTensorStatements.RemoveInducedFiller 𝓛 b := by
  intro p n _ ι K e μ r c L M L' iL iM σ θ a χ W ν s T gm un hn c0 fdK hKL rr unr reg fd rg rW uW fdL' hLL' disj fdM' irr aw
  have ex : ∀ i, ∃ h ∈ Gal L', h⁻¹ * σ i ∈ Gal M := fun i => disj (σ i) (fd.mem i)
  choose y hy hyM using ex
  have hyM' : ∀ i, (σ i)⁻¹ * y i ∈ Gal M := fun i => by
    have := (Gal M).inv_mem (hyM i)
    simpa using this
  have gLK : Gal L ≤ Gal K := (T.win.basic.gal.1 K L).1.2 hKL
  have rL : IsHom (Gal L) r := fun x hx z hz => rr.1 x (gLK hx) z (gLK hz)
  exact hA 𝓛 b p n ι K e μ r c L M L' iL iM σ y θ a χ W ν s T gm un hn c0 fdK hKL rr unr reg fd rg rW uW fdL' hLL' disj fdM' irr
    aw hy hyM' (hI p n c L M L' σ y θ W r hLL' fd.mem fd.reps fd.ind fd.rep rL hy hyM')

end InducedFillerRemoval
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
namespace CharacterWeightRegularity
variable {p : ℕ} [Fact p.Prime]

def characterToFractionField (θ : G → (Ol p)ˣ) : G → (Ql p)ˣ := fun g => Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (θ g)

theorem map_diagonalChar_eq_scalar (θ : G → (Ol p)ˣ) (m : ℕ) (g : G) :
    Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) (TensorProductLifting.dg (fun _ : Fin m => θ) g) =
      Matrix.GeneralLinearGroup.scalar (Fin m) (characterToFractionField θ g) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [TensorProductLifting.dg, characterToFractionField, Matrix.GeneralLinearGroup.scalar]
  · simp [TensorProductLifting.dg, characterToFractionField, Matrix.GeneralLinearGroup.scalar, h]

theorem gen_tw {n : ℕ} (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) : gen (TensorProductLifting.tw r θ) = RegularReciprocity.twRep (characterToFractionField θ) (gen r) := by
  funext g
  show Matrix.GeneralLinearGroup.map _ (TensorProductLifting.dg _ g * r g) = _
  rw [map_mul, map_diagonalChar_eq_scalar]
  rfl

theorem gen_c1 (θ : G → (Ol p)ˣ) : gen (c1 θ) = RegularReciprocity.chRep (characterToFractionField θ) := by
  funext g
  exact map_diagonalChar_eq_scalar θ 1 g

theorem tw_inv {n : ℕ} (χ : G → (Ql p)ˣ) (ρ : DworkFamily.St.Rep p n) : RegularReciprocity.twRep χ⁻¹ (RegularReciprocity.twRep χ ρ) = ρ := by
  funext g
  simp only [RegularReciprocity.twRep, ← mul_assoc, Pi.inv_apply]
  rw [← map_mul, inv_mul_cancel, map_one, one_mul]

omit [Fact p.Prime] in
theorem nice_of_fd (T : SharedTransferHypotheses) {K : Fld} (h : Fd K) : RegularReciprocity.Nice K := by
  have fK : FiniteDimensional ℚ K := h.1.fd
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ((T.win.basic.cm.2.2.2.2 K fK).2.2.1.mp ((T.brG 2 1 K fK).2.2.1 h).1).1

theorem alg_of_wt {k : Fld} {ι : Ql p ≃+* ℂ} {s : W0.C k} {w : ℤ} {μ : HodgeTateWeightFamily p} (h : RegularReciprocity.World.WtI ι {s} w μ) :
    RegularReciprocity.World.Alg (W := W0) {s} w := by
  intro j z hz
  have e : j = ι.toRingHom.comp ((ι.symm.toRingHom).comp j) := by ext x; simp
  rw [e, h] at hz
  obtain ⟨m, -, rfl⟩ := Multiset.mem_map.mp hz
  exact ⟨m, rfl⟩

theorem reg_of_wt {k : Fld} {ι : Ql p ≃+* ℂ} {s : W0.C k} {w : ℤ} {μ : HodgeTateWeightFamily p} {N : ℕ} (h : RegularReciprocity.World.WtI ι {s} w μ)
    (hr : DworkFamily.IsRegularHodgeTate N μ) : RegularReciprocity.World.Reg (W := W0) {s} := by
  intro j
  have e : j = ι.toRingHom.comp ((ι.symm.toRingHom).comp j) := by ext x; simp
  rw [e, h]
  refine (hr _).1.map ?_
  intro a b hab
  simpa using hab

end CharacterWeightRegularity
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
namespace IrreducibleDescentStep
variable {p : ℕ} [Fact p.Prime]

theorem irr_of_irrInf {n : ℕ} {K : Fld} {ρ : DworkFamily.St.Rep p n} (h : RegularReciprocity.St.IrrInf K ρ) : RegularReciprocity.St.Irr K ρ :=
  fun V hV => h V fun g hg _ v hv => hV g hg v hv

theorem step (T : SharedTransferHypotheses) {b : Prop} (gm : W0.GaloisRepOfForms b) (un : W0.UninducingProperty) {n c : ℕ} (ι : Ql p ≃+* ℂ) {L' M : Fld}
    (y : Fin c → G) (θ : G → (Ol p)ˣ) (W : Rep c (Ol p)) (r : Rep n (Ol p)) (s : W0.C L') (μ' : HodgeTateWeightFamily p) (w : ℤ)
    (fdL' : Fd L') (fdM' : Fd (L' ⊔ M)) (gM' : GalOver L' (L' ⊔ M))
    (repM' : DworkFamily.St.IsRep (L' ⊔ M) (gen (TensorProductLifting.tw r θ))) (irrM' : RegularReciprocity.St.Irr (L' ⊔ M) (gen (TensorProductLifting.tw r θ)))
    (repL' : DworkFamily.St.IsRep L' (gen (tn r W))) (unrL' : RegularReciprocity.St.IsUnramifiedAlmostEverywhere L' (gen (tn r W)))
    (ind : RegularReciprocity.IsInd L' (L' ⊔ M) y (gen (TensorProductLifting.tw r θ)) (gen (tn r W)))
    (mt : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {s} w (gen (tn r W))) (wt : RegularReciprocity.World.WtI (W := W0) ι {s} w μ')
    (reg : DworkFamily.IsRegularHodgeTate (n * c) μ') (pol : RegularReciprocity.World.IsPolarisedIf (W := W0) b {s}) :
    ∃ s₁ : W0.C (L' ⊔ M), RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {s₁} w (gen (TensorProductLifting.tw r θ)) ∧ RegularReciprocity.World.IsPolarisedIf (W := W0) b {s₁} ∧
      (∀ j : Qb →+* ℂ, ∑ i, W0.inf s₁ (j.comp (y i : Qb →+* Qb)) = W0.inf s j) ∧
      ∀ P : Ideal Zb, P.IsMaximal → W0.sph s P → W0.sph s₁ P := by
  have fL' : FiniteDimensional ℚ L' := fdL'.1.fd
  have st : RegularReciprocity.Stable (Gal L') (L' ⊔ M) := (((T.brG p 1 L' fL').2.2.2.1 (L' ⊔ M)).1.1 gM').2
  exact un p ι b gm L' (L' ⊔ M) (n * c) n c y (gen (TensorProductLifting.tw r θ)) (gen (tn r W)) s w (CharacterWeightRegularity.nice_of_fd T fdL')
    (CharacterWeightRegularity.nice_of_fd T fdM') le_sup_left st repM' irrM' repL' unrL' ind mt (CharacterWeightRegularity.alg_of_wt wt)
    (CharacterWeightRegularity.reg_of_wt wt reg) pol

end IrreducibleDescentStep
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
namespace SatakeTwistDescent
variable {p : ℕ} [Fact p.Prime]

theorem mulM_twist (S : Multiset ℂ) (u : ℂ) (hu : u ≠ 0) :
    RegularReciprocity.mulM (RegularReciprocity.mulM S {u}) ((RegularReciprocity.mulM S {u}).map (·⁻¹)) =
      RegularReciprocity.mulM S (S.map (·⁻¹)) := by
  have h1 : RegularReciprocity.mulM S {u} = S.map (· * u) := by
    simp [RegularReciprocity.mulM]
  rw [h1]
  simp only [RegularReciprocity.mulM, Multiset.bind_map, Multiset.map_map]
  congr 1
  funext x
  congr 1
  funext y
  simp only [Function.comp]
  calc x * u * (y * u)⁻¹ = x * y⁻¹ * (u * u⁻¹) := by rw [mul_inv]; ring
    _ = x * y⁻¹ := by rw [mul_inv_cancel₀ hu, mul_one]

theorem single_of_rank {k : Fld} (A : W0.I k) (hpos : ∀ π ∈ A, 0 < W0.rk π)
    (h : RegularReciprocity.World.rank (W := W0) A = 1) : ∃ π, A = {π} := by
  rcases Multiset.empty_or_exists_mem A with h0 | ⟨π, hπ⟩
  · subst h0; simp [RegularReciprocity.World.rank] at h
  · obtain ⟨A0, rfl⟩ := Multiset.exists_cons_of_mem hπ
    refine ⟨π, ?_⟩
    have hA0 : A0 = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have h1 := hpos π (Multiset.mem_cons_self _ _)
      have h2 := hpos x (Multiset.mem_cons_of_mem hx)
      have h3 : W0.rk x ≤ (A0.map W0.rk).sum := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hx)
      simp [RegularReciprocity.World.rank] at h
      omega
    simp [hA0]

theorem almostEverywhere_and {q q' : Ideal Zb → Prop} (h : RegularReciprocity.AEv q) (h' : RegularReciprocity.AEv q') : RegularReciprocity.AEv fun P => q P ∧ q' P := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', hB'⟩ := h'
  refine ⟨B ∪ B', fun P hP hO => ⟨hB P hP fun l hl => hO l (Finset.mem_union_left _ hl),
    hB' P hP fun l hl => hO l (Finset.mem_union_right _ hl)⟩⟩

theorem step (T : SharedTransferHypotheses) {M N : Fld} [iM : NumberField M] (ι : Ql p ≃+* ℂ) {n : ℕ} (hn : 0 < n) (r : Rep n (Ol p))
    (θ : G → (Ol p)ˣ) (a : (Qb →+* Ql p) → ℤ) (e₁ w : ℤ) (χ : Cusp M (Fin 1))
    (aut : Aut M ι e₁ (fun j => {a j}) (c1 θ) χ) (sph : IsSphericalOverP p χ) (fdM : Fd M) (fdN : Fd N) (hMN : M ≤ N)
    (s₁ : W0.C N) (mt₁ : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {s₁} w (gen (TensorProductLifting.tw r θ))) (repN : DworkFamily.St.IsRep N (gen r))
    (unrN : RegularReciprocity.St.IsUnramifiedAlmostEverywhere N (gen r)) :
    ∃ s₀ : W0.C N, RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {s₀} (w - e₁) (gen r) ∧
      (∀ j : Qb →+* ℂ, W0.inf s₀ j = RegularReciprocity.pairwiseSums (W0.inf s₁ j) ((W0.inf (RegularReciprocity.ofUnitaryCuspForm χ one_pos aut.conjSelfDual₂.1) j).map (- ·))) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W0.sph s₁ P → W0.sph s₀ P := by
  have B := T.win.basic
  have laws := T.win.laws
  have cal := T.win.calc'
  have niceM := CharacterWeightRegularity.nice_of_fd T fdM
  have niceN := CharacterWeightRegularity.nice_of_fd T fdN
  have fM : FiniteDimensional ℚ M := fdM.1.fd
  have fN : FiniteDimensional ℚ N := fdN.1.fd
  obtain ⟨-, bA⟩ := T.brA laws p 1 ι M niceM
  obtain ⟨rkχ, hsphχ, hinfχ, -, hatt⟩ := bA χ one_pos aut.conjSelfDual₂.1
  set χW := RegularReciprocity.ofUnitaryCuspForm χ one_pos aut.conjSelfDual₂.1 with hχW
  have att := (hatt e₁ (c1 θ)).mp aut.att
  set χq := CharacterWeightRegularity.characterToFractionField θ with hχq
  have brM := T.brG p 1 M fM
  have repχM : DworkFamily.St.IsRep M (RegularReciprocity.chRep χq) := CharacterWeightRegularity.gen_c1 θ ▸ (brM.1 (c1 θ)).1.mp att.1
  have unrχM : RegularReciprocity.St.IsUnramifiedAlmostEverywhere M (RegularReciprocity.chRep χq) := CharacterWeightRegularity.gen_c1 θ ▸ (brM.1 (c1 θ)).2.1.mp att.2.1
  have mtχ : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {χW} e₁ (RegularReciprocity.chRep χq) := CharacterWeightRegularity.gen_c1 θ ▸ att.2.2
  obtain ⟨A', hBC⟩ := laws.bc M N niceM niceN hMN {χW}
  have cmM := cal.m M niceM p ι 1 {χW} e₁ (RegularReciprocity.chRep χq) repχM unrχM
  have resχ := (B.ops p 1 M (RegularReciprocity.chRep χq) fM repχM).2.2.2.2.2 N fN hMN
  have repχN : DworkFamily.St.IsRep N (RegularReciprocity.chRep χq) := resχ.1
  have unrχN : RegularReciprocity.St.IsUnramifiedAlmostEverywhere N (RegularReciprocity.chRep χq) := resχ.2.2.2.mp unrχM
  have mtA' : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι A' e₁ (RegularReciprocity.chRep χq) := ((cmM.2 mtχ).2.2.2.1 N A' niceN hMN).mp hBC
  have rkA' := (((cal.a M niceM).2.2 N niceN hMN).1 {χW} A' hBC).1
  obtain ⟨φ, rfl⟩ : ∃ φ, A' = {φ} := single_of_rank A' (fun π _ => (laws.bas N niceN π).1)
    (by rw [rkA']; simp [RegularReciprocity.World.rank, rkχ])
  obtain ⟨φ', rk', hsph', hinf'⟩ := laws.du N niceN φ
  have bφ := laws.bas N niceN φ
  have bφ' := laws.bas N niceN φ'
  have du : RegularReciprocity.World.IsSatakeDual (W := W0) {φ} {φ'} := by
    obtain ⟨Bs, hB⟩ := bφ.2.1
    exact ⟨Bs, fun P hP hO => by
      simp only [RegularReciprocity.World.satI, Multiset.singleton_bind]
      exact (hsph' P hP).2 (hB P hP hO)⟩
  have opsχ := B.ops p 1 N (RegularReciprocity.chRep χq) fN repχN
  have isd : RegularReciprocity.IsDual (Gal N) (RegularReciprocity.chRep χq) (RegularReciprocity.chRep χq⁻¹) := by
    intro g _
    ext i j
    fin_cases i; fin_cases j
    simp [RegularReciprocity.chRep, Matrix.GeneralLinearGroup.scalar]
  have dinv := opsχ.2.1.2 (RegularReciprocity.chRep χq⁻¹) isd
  have unrχM' := unrχN
  have cmN := cal.m N niceN p ι 1 {φ} e₁ (RegularReciprocity.chRep χq) repχN unrχN
  have mtφ' : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {φ'} (-e₁) (RegularReciprocity.chRep χq⁻¹) :=
    ((cmN.2 mtA').2.2.2.2.2.2.1 {φ'} (RegularReciprocity.chRep χq⁻¹) isd).mp du
  have infφ : ∀ j, W0.inf φ j = W0.inf χW j := fun j => by
    have := laws.baseChangeInput M N niceM niceN hMN {χW} {φ} hBC j
    simpa [RegularReciprocity.World.isobaricInfinityType] using this
  have alg : RegularReciprocity.World.Alg (W := W0) {φ'} (-e₁) := by
    intro j z hz
    have e : j = ι.toRingHom.comp ((ι.symm.toRingHom).comp j) := by ext x; simp
    simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind] at hz
    rw [hinf', infφ, ← hinfχ, e, aut.inf] at hz
    simp only [Multiset.map_singleton, Multiset.mem_singleton] at hz
    refine ⟨-a ((ι.symm.toRingHom).comp j), ?_⟩
    rw [hz]; push_cast; ring
  have tmp := (((cal.a N niceN).1 {φ'}).2.2.2.2.2.1 (-e₁) alg).1
  obtain ⟨T', hT⟩ := laws.ten N niceN {φ'} {s₁} tmp
  have tc := ((cal.a N niceN).2.1 {φ'} {s₁} T' {φ'} hT)
  have hT' : RegularReciprocity.World.IsSatakeTensor₂ (W := W0) {s₁} {φ'} T' := tc.2.1
  have tw := (B.ops p n N (gen r) fN repN).2.2.1 χq repχN
  have rep1 : DworkFamily.St.IsRep N (gen (TensorProductLifting.tw r θ)) := CharacterWeightRegularity.gen_tw r θ ▸ tw.1
  have unr1 : RegularReciprocity.St.IsUnramifiedAlmostEverywhere N (gen (TensorProductLifting.tw r θ)) := CharacterWeightRegularity.gen_tw r θ ▸ tw.2.2.2.2.2.2 unrN unrχN
  have cmS := cal.m N niceN p ι n {s₁} w (gen (TensorProductLifting.tw r θ)) rep1 unr1
  have mtT : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι T' (w - e₁) (gen r) := by
    have := ((cmS.2 mt₁).2.2.2.2.2.1 {φ'} T' (-e₁) χq⁻¹ dinv.1 (dinv.2.2.2 unrχM') mtφ').mp hT'
    rwa [CharacterWeightRegularity.gen_tw, CharacterWeightRegularity.tw_inv, ← sub_eq_add_neg] at this
  have rs₁ := (laws.bas N niceN s₁).1
  have rφ' := bφ'.1
  have hT0 : T' ≠ 0 := by
    intro h
    have := tc.1
    rw [h] at this
    simp [RegularReciprocity.World.rank] at this
    omega
  have aev : RegularReciprocity.AEv fun P => RegularReciprocity.mulM (RegularReciprocity.World.satI (W := W0) T' P) ((RegularReciprocity.World.satI (W := W0) T' P).map (·⁻¹)) =
      RegularReciprocity.mulM (RegularReciprocity.World.satI (W := W0) {s₁} P) ((RegularReciprocity.World.satI (W := W0) {s₁} P).map (·⁻¹)) := by
    obtain ⟨Bs, hB⟩ := almostEverywhere_and hT' bφ'.2.1
    refine ⟨Bs, fun P hP hO => ?_⟩
    obtain ⟨h1, h2⟩ := hB P hP hO
    obtain ⟨c1', c2', -⟩ := bφ'.2.2.1 P hP h2
    have hrk : W0.rk φ' = 1 := by
      rw [rk']
      have := rkA'
      simp [RegularReciprocity.World.rank, rkχ] at this
      exact this
    rw [hrk] at c1'
    obtain ⟨u, hu⟩ := Multiset.card_eq_one.mp c1'
    have u0 : u ≠ 0 := fun h => c2' (by rw [hu, h]; exact Multiset.mem_singleton_self _)
    rw [h1]
    have : RegularReciprocity.World.satI (W := W0) {φ'} P = {u} := by simp [RegularReciprocity.World.satI, hu]
    rw [this, mulM_twist _ u u0]
  have ip1 := laws.px1 N niceN T' T' {s₁} {s₁} aev
  have ipS : RegularReciprocity.World.ip (W := W0) ({s₁} : W0.I N) {s₁} = 1 := by simp [RegularReciprocity.World.ip]
  obtain ⟨s₀, rfl⟩ := ((cal.a N niceN).1 T').2.2.1 hT0 (ip1.trans ipS)
  refine ⟨s₀, mtT, fun j => ?_, fun P hP hp hs => ?_⟩
  · have := laws.tensorInfinityType₂ N niceN {s₁} {φ'} {s₀} hT' j
    simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind] at this
    rw [this, hinf', infφ]
  · have sχ : RegularReciprocity.World.isobaricSpherical (W := W0) {χW} P := by
      intro π hπ
      rw [Multiset.mem_singleton.mp hπ]
      exact (hsphχ P).mp (sph P hP hp)
    have sφ := (laws.bcx M N niceM niceN hMN {χW} {φ} hBC P hP sχ).1
    have sφ' : RegularReciprocity.World.isobaricSpherical (W := W0) {φ'} P := by
      intro π hπ
      rw [Multiset.mem_singleton.mp hπ]
      exact (hsph' P hP).1.mpr (sφ φ (Multiset.mem_singleton_self _))
    have sS : RegularReciprocity.World.isobaricSpherical (W := W0) {s₁} P := by
      intro π hπ
      rw [Multiset.mem_singleton.mp hπ]
      exact hs
    exact (laws.tensorExactSpherical₂ N niceN {φ'} {s₁} {s₀} tmp hT P hP sφ' sS).1 s₀ (Multiset.mem_singleton_self _)
end SatakeTwistDescent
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
namespace AttachedFormConjugationInvariance
variable {p : ℕ} [Fact p.Prime]

theorem gen_hom {n : ℕ} {K : Fld} {r : Rep n (Ol p)} (rr : IsRep (Gal K) r) :
    ∀ a ∈ Gal K, ∀ b ∈ Gal K, gen r (a * b) = gen r a * gen r b := fun a ha b hb => by
  simp [AutomorphyLiftingStatement.gen, rr.1 a ha b hb, map_mul]

theorem gen_inv {n : ℕ} {K : Fld} {r : Rep n (Ol p)} (rr : IsRep (Gal K) r) {y : G} (hy : y ∈ Gal K) :
    gen r y⁻¹ = (gen r y)⁻¹ := by
  have h1 : r 1 = 1 := by
    have := rr.1 1 (Gal K).one_mem 1 (Gal K).one_mem
    rw [mul_one] at this
    exact mul_eq_left.mp this.symm
  have h2 : gen r y⁻¹ * gen r y = 1 := by
    rw [← gen_hom rr _ ((Gal K).inv_mem hy) _ hy, inv_mul_cancel]
    simp [AutomorphyLiftingStatement.gen, h1]
  exact eq_inv_of_mul_eq_one_left h2

theorem conj_inv (T : SharedTransferHypotheses) {K N L' : Fld} (ι : Ql p ≃+* ℂ) {n : ℕ} (r : Rep n (Ol p)) (e : ℤ) (s₀ : W0.C N)
    (fdN : Fd N) (gN : GalOver L' N) (hKL' : K ≤ L') (rr : IsRep (Gal K) r) (repN : DworkFamily.St.IsRep N (gen r))
    (unrN : RegularReciprocity.St.IsUnramifiedAlmostEverywhere N (gen r)) (mt : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {s₀} e (gen r)) (y : G) (hy : y ∈ Gal L') :
    ∀ x : Qb →+* ℂ, W0.inf s₀ (x.comp (y : Qb →+* Qb)) = W0.inf s₀ x := by
  have B := T.win.basic
  have cal := T.win.calc'
  have niceN := CharacterWeightRegularity.nice_of_fd T fdN
  have fN : FiniteDimensional ℚ N := fdN.1.fd
  have gLK : Gal L' ≤ Gal K := (B.gal.1 K L').1.2 hKL'
  have gNK : Gal N ≤ Gal K := (B.gal.1 K N).1.2 (hKL'.trans gN.1)
  have hyK := gLK hy
  have moves : RegularReciprocity.Moves y N N := fun g => ⟨fun hg => by
      have h := gN.2 y⁻¹ ((Gal L').inv_mem hy) g hg
      rw [inv_inv] at h
      exact h,
    fun hg => by
      have h := gN.2 y hy _ hg
      have e : y * (y⁻¹ * g * y) * y⁻¹ = g := by group
      rw [e] at h
      exact h⟩
  obtain ⟨Bc, hcj, -, -, hinfB⟩ := ((cal.a N niceN).1 {s₀}).2.2.2.2.2.2.2.2 N y niceN moves
  have cmt := (cal.m N niceN p ι n {s₀} e (gen r) repN unrN).2 mt
  have mtB := (cmt.2.2.2.2.2.2.2.1 N y Bc niceN moves).mp hcj
  have cj := (B.ops p n N (gen r) fN repN).2.2.2.1 y N moves
  have tr : ∀ g ∈ Gal N, RegularReciprocity.trc (RegularReciprocity.conjugateRep y (gen r)) g = RegularReciprocity.trc (gen r) g := fun g hg => by
    show ((gen r (y⁻¹ * g * y)).val).trace = ((gen r g).val).trace
    rw [gen_hom rr _ ((Gal K).mul_mem ((Gal K).inv_mem hyK) (gNK hg)) _ hyK,
      gen_hom rr _ ((Gal K).inv_mem hyK) _ (gNK hg), gen_inv rr hyK]
    simp only [Units.val_mul]
    rw [Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have mt0 := (cmt.2.1 n (RegularReciprocity.conjugateRep y (gen r)) cj.1 (cj.2.2.2.2 unrN)).mpr tr
  have cm2 := (cal.m N niceN p ι n Bc e (RegularReciprocity.conjugateRep y (gen r)) cj.1 (cj.2.2.2.2 unrN)).2 mtB
  have hB : Bc = {s₀} := (cm2.2.2.1 {s₀} e mt0).1 rfl
  intro x
  have := hinfB x
  rw [hB] at this
  simpa [RegularReciprocity.World.isobaricInfinityType] using this.symm

theorem sum_single {c : ℕ} (f : Fin c → ℂ) : ∑ i, ({f i} : Multiset ℂ) = Finset.univ.val.map f := by
  have h : (fun i => ({f i} : Multiset ℂ)) = (fun z => ({z} : Multiset ℂ)) ∘ f := rfl
  rw [Finset.sum_eq_multiset_sum, h, ← Multiset.map_map, Multiset.sum_map_singleton]

theorem sum_map_add {c : ℕ} (A : Multiset ℂ) (u : Fin c → ℂ) :
    ∑ i, A.map (· + u i) = RegularReciprocity.pairwiseSums A (Finset.univ.val.map u) := by
  unfold RegularReciprocity.pairwiseSums
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [Multiset.cons_bind, ← ih, Multiset.map_map, ← sum_single, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Multiset.map_cons, ← Multiset.singleton_add]
    rfl

end AttachedFormConjugationInvariance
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
namespace InducedAutomorphyRemoval

theorem sumset_singleton (S : Multiset ℂ) (z : ℂ) : RegularReciprocity.pairwiseSums S {z} = S.map (· + z) := by
  simp [RegularReciprocity.pairwiseSums]

theorem removeFillerGivenInduction_holds (𝓛 : LocalTheoryOverP) (b : Prop) : InducedTensorStatements.RemoveFillerGivenInduction 𝓛 b := by
  intro p n _ ι K e μ r c L M L' iL iM σ y θ a χ W ν s T gm un hn c0 fdK hKL rr unr reg fd rg rW uW fdL' hLL' disj
    fdM' irr aw hy hyM ind
  have B := T.win.basic
  have gal := B.gal
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have fL : FiniteDimensional ℚ L := inferInstance
  have fL' : FiniteDimensional ℚ L' := fdL'.1.fd
  have fN : FiniteDimensional ℚ (L' ⊔ M : Fld) := fdM'.1.fd
  have fM : FiniteDimensional ℚ M := fd.fd.1.fd
  have gsup : Gal (L' ⊔ M) = Gal L' ⊓ Gal M := (gal.1 L' M).2.1
  have gM' : GalOver L' (L' ⊔ M) := ⟨le_sup_left, fun g hg h hh => by
    rw [gsup] at hh ⊢
    have gkp : g ∈ Gal (kp L) := (gal.1 (kp L) L').1.2 ((inf_le_left : kp L ≤ L).trans hLL') hg
    exact ⟨(Gal L').mul_mem ((Gal L').mul_mem hg hh.1) ((Gal L').inv_mem hg), fd.gal.2 g gkp h hh.2⟩⟩
  have hKL' : K ≤ L' := hKL.trans hLL'
  have hKN : K ≤ L' ⊔ M := hKL'.trans le_sup_left
  have brK := T.brG p n K fK
  have repK : DworkFamily.St.IsRep K (gen r) := (brK.1 r).1.mp rr
  have unrK : RegularReciprocity.St.IsUnramifiedAlmostEverywhere K (gen r) := (brK.1 r).2.1.mp unr
  have resN := (B.ops p n K (gen r) fK repK).2.2.2.2.2 (L' ⊔ M) fN hKN
  have repN := resN.1
  have unrN := resN.2.2.2.mp unrK
  have brN := T.brG p n (L' ⊔ M) fN
  have rrN : IsRep (Gal (L' ⊔ M)) r := (brN.1 r).1.mpr repN
  have irrN : RegularReciprocity.St.Irr (L' ⊔ M) (gen r) :=
    IrreducibleDescentStep.irr_of_irrInf (((brN.1 r).2.2.2.2.1 (by omega) rrN).mp irr)
  have niceM := CharacterWeightRegularity.nice_of_fd T fd.fd
  obtain ⟨-, bA⟩ := T.brA T.win.laws p 1 ι M niceM
  obtain ⟨-, -, hinfχ, -, hatt⟩ := bA χ one_pos fd.aut.conjSelfDual₂.1
  have att := (hatt _ (c1 θ)).mp fd.aut.att
  have repχM : DworkFamily.St.IsRep M (RegularReciprocity.chRep (CharacterWeightRegularity.characterToFractionField θ)) :=
    CharacterWeightRegularity.gen_c1 θ ▸ ((T.brG p 1 M fM).1 (c1 θ)).1.mp att.1
  have repχN := ((B.ops p 1 M _ fM repχM).2.2.2.2.2 (L' ⊔ M) fN le_sup_right).1
  have tw := (B.ops p n (L' ⊔ M) (gen r) fN repN).2.2.1 (CharacterWeightRegularity.characterToFractionField θ) repχN
  have repM' : DworkFamily.St.IsRep (L' ⊔ M) (gen (TensorProductLifting.tw r θ)) := CharacterWeightRegularity.gen_tw r θ ▸ tw.1
  have irrM' : RegularReciprocity.St.Irr (L' ⊔ M) (gen (TensorProductLifting.tw r θ)) := CharacterWeightRegularity.gen_tw r θ ▸ tw.2.2.2.1 irrN
  have brL := T.brG p (n * c) L fL
  have repWL := (brL.1 (tn r W)).1.mp rW
  have unrWL := (brL.1 (tn r W)).2.1.mp uW
  have resW := (B.ops p (n * c) L _ fL repWL).2.2.2.2.2 L' fL' hLL'
  obtain ⟨s₁, mt₁, -, hsum, hsph₁⟩ := IrreducibleDescentStep.step T gm un ι y θ W r s _ _ fdL' fdM' gM' repM' irrM' resW.1
    (resW.2.2.2.mp unrWL) ind aw.mt aw.wt rg aw.pol
  obtain ⟨s₀, mt₀, hinf₀, hsph₀⟩ := SatakeTwistDescent.step T ι (by omega) r θ a (AutomorphyLifting.E.hf (n * c) - e) (AutomorphyLifting.E.hf (n * c)) χ
    fd.aut fd.sph fd.fd fdM' le_sup_right s₁ mt₁ repN unrN
  have e0 : AutomorphyLifting.E.hf (n * c) - (AutomorphyLifting.E.hf (n * c) - e) = e := by ring
  rw [e0] at mt₀
  refine ⟨s₀, ⟨mt₀, ?_, fun h => h.elim, fun hs P hP hp => hsph₀ P hP hp (hsph₁ P hP (aw.sph hs P hP hp))⟩⟩
  set E : ℂ := ((AutomorphyLifting.E.hf (n * c) - e : ℤ) : ℂ) with hE
  set χW := RegularReciprocity.ofUnitaryCuspForm χ one_pos fd.aut.conjSelfDual₂.1
  have hχ : ∀ j0 : Qb →+* Ql p, W0.inf χW (ι.toRingHom.comp j0) = {E / 2 - a j0} := fun j0 => by
    rw [← hinfχ, fd.aut.inf]
    simp [hE]
  have conj := fun i => AttachedFormConjugationInvariance.conj_inv T ι r e s₀ fdM' gM' hKL' rr repN unrN mt₀ (y i) (hy i)
  have bχ := (T.win.laws.bas M niceM χW).2.2.2.2
  have ha : ∀ (j : Qb →+* Ql p) i, a (j.comp (y i : Qb →+* Qb)) = a (j.comp (σ i : Qb →+* Qb)) := fun j i => by
    have agree : ∀ z ∈ M, (ι.toRingHom.comp (j.comp (y i : Qb →+* Qb))) z =
        (ι.toRingHom.comp (j.comp (σ i : Qb →+* Qb))) z := fun z hz => by
      have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp (hyM i) z hz
      have h' : (y i) z = (σ i) z := by
        rw [AlgEquiv.mul_apply] at h
        have := congrArg (σ i) h
        simpa using this
      simp [h']
    have := (bχ (ι.toRingHom.comp (j.comp (y i : Qb →+* Qb)))).2 _ agree
    rw [hχ, hχ] at this
    have := Multiset.singleton_inj.mp this
    exact_mod_cast sub_right_injective this
  intro j
  simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind]
  set x := ι.toRingHom.comp j with hx
  have h1 : ∀ i, W0.inf s₁ (x.comp (y i : Qb →+* Qb)) = (W0.inf s₀ x).map (· + (E / 2 - a (j.comp (y i : Qb →+* Qb)))) :=
    fun i => by
    have h := hinf₀ (x.comp (y i : Qb →+* Qb))
    have hc : W0.inf χW (x.comp (y i : Qb →+* Qb)) = {E / 2 - a (j.comp (y i : Qb →+* Qb))} :=
      hχ (j.comp (y i : Qb →+* Qb))
    rw [conj i x, hc, Multiset.map_singleton, sumset_singleton] at h
    rw [h, Multiset.map_map]
    symm
    refine (Multiset.map_congr rfl fun z _ => ?_).trans (Multiset.map_id _)
    simp only [Function.comp_apply, id]
    ring
  have hs := hsum x
  simp only [h1] at hs
  rw [AttachedFormConjugationInvariance.sum_map_add] at hs
  have ws := aw.wt j
  simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind] at ws
  rw [← hx, ← hs] at ws
  refine B.ms.2.1 _ _ _ ?_ (ws.trans ?_)
  · simp only [ne_eq, Multiset.map_eq_zero, Finset.val_eq_zero, Finset.univ_eq_empty_iff, not_isEmpty_iff]
    exact ⟨⟨0, c0⟩⟩
  · simp only [PolarisedDeformation.multisetSumset, RegularReciprocity.pairwiseSums, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, fd.wt j]
    refine Multiset.bind_congr fun m _ => ?_
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp, ha j i, hE]
    push_cast
    ring

end InducedAutomorphyRemoval
end DeRhamReciprocity
end
end
