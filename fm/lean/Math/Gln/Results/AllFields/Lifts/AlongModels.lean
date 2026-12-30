import Gln.Results.AllFields.Lifts.Families
import Gln.Results.AllFields.Descent.GaloisConjugation

set_option autoImplicit false

open NumberField Filter Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.LiftsAlongModels
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)
open ArchimedeanWeilGroup (Cls)
open ArchimedeanWeilGroup.ArchTensorSymmetricDictionary (cl)

theorem sum_bind {ι α β : Type} [Fintype ι] (B : ι → Multiset α) (f : α → Multiset β) : (∑ i, B i).bind f = ∑ i, (B i).bind f :=
  map_sum (⟨⟨fun A => A.bind f, Multiset.zero_bind f⟩, fun _ _ => Multiset.add_bind _ _ _⟩ : Multiset α →+ Multiset β) _ _

variable {F : Type} [Field F] [NumberField F] {n m : ℕ} {k : Fld} [NumberField k] {σ : k ≃+* F} {ψ : Fam F n} {A : Isob k}

omit [NumberField F] in
theorem inf_iff {τ : F →+* ℂ} {t : k →+* ℂ} {V : Type} [AddCommMonoid V] [Module ℂ V] {ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) V} {φ : TotallyRealAndCMFunctoriality.Fam k} (h : Cls ρ (cl t φ))
    (b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin m → ℂ)) : Nonempty (b.Equiv ρ) ↔ AutomorphicRepComparison.InfPar t b φ :=
  .trans ⟨fun ⟨e⟩ => ((ArchimedeanWeilGroup.w4a F τ _ _ _ h).2.2.2.2 _ b).1 ⟨e.symm⟩, fun p => ArchimedeanWeilGroup.w2 F τ _ b _ _ _ p h⟩ (ArchimedeanWeilGroup.ArchTensorSymmetricDictionary.inf_iff _ _).symm

theorem cl_sum {ι : Type} [Fintype ι] (B : ι → Isob k) (t : k →+* ℂ) : cl t (family (∑ i, B i)) = ∑ i, cl t (family (B i)) := by
  by_cases h : (InfinitePlace.mk t).IsReal
  · simp only [cl, dif_pos h]
    exact (congrArg ArchimedeanWeilGroup.trR (sum_bind B _)).trans (ArchimedeanWeilGroup.ArchTensorSymmetricDictionary.realTrace_fintype_sum ArchimedeanWeilGroup.w5 _)
  · simp only [cl, dif_neg h, atEm_family inputs.transfers.2.1]
    exact (congrArg ArchimedeanWeilGroup.trC (sum_bind B _)).trans (ArchimedeanWeilGroup.ArchTensorSymmetricDictionary.complexTrace_fintype_sum ArchimedeanWeilGroup.w5 _)

theorem sum_iff {ι : Type} [Fintype ι] {d : ι → ℕ} {φ : ∀ i, Fam F (d i)} {B : ι → Isob k} (h : ∀ i, Has σ (φ i) (B i)) (χ : Fam F m) : IsSum φ χ ↔ Has σ χ (∑ i, B i) := by
  refine and_congr (forall_congr' fun v => ?_) (forall_congr' fun τ => inf_iff ?_ _)
  · have := (inputs.auxiliaryHypotheses₂.df.lc k F σ v).1 ι d (fun i => (φ i).fin v) (fun _ => 0) (fun i => (family (B i)).fin (AutomorphicRepresentationsGL.plE σ v)) m (χ.fin v) fun i => (h i).1 v
    simp only [SymmetricPowerDeduction.Loc.shift_zero] at this
    have e : (family (∑ i, B i)).fin (AutomorphicRepresentationsGL.plE σ v) = ∑ i, (family (B i)).fin (AutomorphicRepresentationsGL.plE σ v) := sum_bind B _
    rw [e]
    exact this.symm
  · rw [cl_sum]
    exact ArchimedeanWeilGroup.w4s F τ ι _ _ _ fun i => (ArchimedeanWeilGroup.ArchTensorSymmetricDictionary.inf_iff _ _).1 ((h i).2 τ)

theorem twist_iff (h : Has σ ψ A) (x : ℝ) (χ : Fam F n) : IsTwist x ψ χ ↔ Has σ χ (A.map (normTwist x)) := by
  have S := Grand.shift_twist A x
  refine and_congr (forall_congr' fun v => ?_) (forall_congr' fun τ => inf_iff ?_ _)
  · have := (inputs.auxiliaryHypotheses₂.df.lc k F σ v).1 Unit (fun _ => n) (fun _ => ψ.fin v) (fun _ => x) (fun _ => (family A).fin (AutomorphicRepresentationsGL.plE σ v)) n (χ.fin v) fun _ => h.1 v
    rw [Fintype.sum_unique] at this
    have e : (family (A.map (normTwist x))).fin (AutomorphicRepresentationsGL.plE σ v) = SymmetricPowerDeduction.Loc.shift x ((family A).fin (AutomorphicRepresentationsGL.plE σ v)) := S.1 _
    rw [e]
    exact this.symm
  · refine (ArchimedeanWeilGroup.w4a F τ _ _ _ ((ArchimedeanWeilGroup.w4a F τ _ _ _ ((ArchimedeanWeilGroup.ArchTensorSymmetricDictionary.inf_iff _ _).1 (h.2 τ))).2.2.1 x)).1 _ fun y hy => ?_
    by_cases r : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal
    · simp only [cl, dif_pos r]
      exact (ArchimedeanWeilGroup.w5.2.2.2.2.2.2.2.2.1 x _ y).symm.trans (congrArg (ArchimedeanWeilGroup.trR · y) (S.2.1 _).symm)
    · simp only [cl, dif_neg r, atEm_family inputs.transfers.2.1, Transfer.pE_map_normTwist]
      exact (ArchimedeanWeilGroup.w5.2.2.2.2.2.2.2.2.2.1 x _ y (ArchimedeanWeilGroup.WeilGroupStructure.inC_of_not_isRealEmbedding (mt (ArchimedeanWeilGroup.ArchTensorSymmetricDictionary.re_iff τ σ).2 r) ⟨y, hy⟩)).symm

theorem frob_iff (h : Has σ ψ A) (b) : CompletedLFunctionResults.HasFrobeniusEigenvalues ψ b ↔ ∀ᶠ v in cofinite, b v = AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v) := by
  have u := (eventually_equiv (AutomorphicRepresentationsGL.plE σ) _).2 (Transfer.Finite.unr_ae A)
  refine ⟨fun f => ?_, fun e => CompletedLFunctionTheory.FrobeniusEigenvalues.frob_sat σ h.1 ((u.and e).mono fun v p => ⟨p.1.1, p.1.2.trans p.2.symm⟩)⟩
  filter_upwards [u, CompletedLFunctionTheory.FrobeniusEigenvalues.sat_frob σ h.1 f] with v a c using c.2.symm.trans a.2

theorem eq_zero (r : AutomorphicTensorProduct.rank A = 0) : A = 0 := Multiset.eq_zero_of_forall_notMem fun π j =>
  ((π.2.trans_le (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem AutomorphicTensorProduct.CF.rk j))).trans_eq r).false

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : Has σ ψ A)
include L h

theorem moved_iff (θ : k ≃+* k) (χ : Fam F n) : IsMoved (σ.symm.trans (θ.symm.trans σ)) ψ χ ↔ Has σ χ (BaseChangeAndInduction.cjI θ A) := by
  have T := transfers_holds.2.2.1 k k le_rfl (BaseChangeAndInduction.cjI θ A)
  have r := (T.2 _).1.2 (AutomorphicTensorProduct.isWeakBaseChange_refl _)
  have p := (DescentOverNumberFields.has_conjugate L (θ.trans σ) σ ψ A).1 h
  rw [show (θ.trans σ).trans σ.symm = θ from RingEquiv.ext fun y => σ.symm_apply_apply _] at p
  letI : Algebra F F := (σ.symm.trans (θ.symm.trans σ)).toRingHom.toAlgebra
  refine (res_iff L (K := F) (le := le_rfl) (σ' := σ) (fun y => ?_) p χ).trans ⟨fun ⟨_, q, s⟩ => T.1.unique s r ▸ q, fun q => ⟨_, q, r⟩⟩
  exact congrArg σ ((θ.symm_apply_apply y).symm.trans (congrArg θ.symm (σ.symm_apply_apply _).symm))

theorem poles_iff (u : AutomorphicTensorProduct.Unit A) (T) : HasPoles ε ψ T ↔ T = MainClauses.ArithmeticGeometry.poles A := by
  have g := globals L h
  rw [HasPoles]
  split_ifs with z
  · rw [eq_zero ((has_rank L h).trans z)]
    rfl
  · have p := Nat.pos_of_ne_zero z
    exact ⟨fun R => ((g.1 u).2.2 p T).1 R.1, fun e => e ▸ g.2 u p⟩

theorem corresponds_iff {ℓ : ℕ} [Fact ℓ.Prime] (ι) (ρ : AdicRepresentation F ℓ n) {θ} (i) (t : IsTransport σ θ) : Corresponds rec ι ρ ψ ↔ FunctorialOperations.Corresponds i ι (ρ.comp θ.toMonoidHom) A := by
  obtain ⟨g, -, m, -⟩ := ((adic inputs (s_forms inputs) L F ℓ n ι).models k σ).2.2 θ ρ ψ A t h
  have s := (semisimple_iff θ ρ).1
  exact ⟨fun c => (((exactOperations.2.2.1 k i ℓ ι).2 n _ (g.1 c.1) (s.2 c.2.1)).2 A).2 (m.1 c.2.2.2),
    fun c => ⟨g.2 c.geometric, s.1 c.semisimple, isobaric_univ L h, m.2 c.weak⟩⟩

end SectionsAndComplements.Close.FunctorialLifts.LiftsAlongModels

open SectionsAndComplements.Close.FunctorialLifts LiftsAlongModels in
theorem SectionsAndComplements.Close.FunctorialLifts.a_models : St_lift → A_models := fun l _ _ _ L F _ _ k _ σ n ψ A h =>
  ⟨fun _ _ _ _ _ p => ⟨(sum_iff p ψ).trans ⟨has_unique h, fun e => e ▸ h⟩, fun _ χ => (sum_iff p χ).1⟩, twist_iff h, moved_iff L h, frob_iff h,
    fun T u => poles_iff L h u T, l k F σ n ψ A h, fun _ _ ι ρ _ i t => corresponds_iff L h ι ρ i t⟩
