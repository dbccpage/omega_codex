import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
section
open scoped NumberField Classical
open NumberField Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace PrimeDegreeCyclicDescent
open CharactersWithLocalConditions (Fld)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem isobaricSatake_add₃ (A B : AutomorphicTensorProduct.Isob K) (w : AutomorphicTensorProduct.Pl K) : AutomorphicTensorProduct.satI (A + B) w = AutomorphicTensorProduct.satI A w + AutomorphicTensorProduct.satI B w := by
  simp [AutomorphicTensorProduct.satI, Multiset.add_bind]
theorem weakBaseChange_add₂ (h : k ≤ K) {A₁ A₂ : AutomorphicTensorProduct.Isob k} {B₁ B₂ : AutomorphicTensorProduct.Isob K} (h₁ : AutomorphicTensorProduct.WBC h A₁ B₁) (h₂ : AutomorphicTensorProduct.WBC h A₂ B₂) :
    AutomorphicTensorProduct.WBC h (A₁ + A₂) (B₁ + B₂) := by
  filter_upwards [h₁, h₂] with w e₁ e₂
  rw [isobaricSatake_add₃, isobaricSatake_add₃, e₁, e₂, Multiset.map_add]
theorem weakBaseChange_zero₂ (h : k ≤ K) : AutomorphicTensorProduct.WBC h (0 : AutomorphicTensorProduct.Isob k) (0 : AutomorphicTensorProduct.Isob K) :=
  Filter.Eventually.of_forall fun w => by simp [AutomorphicTensorProduct.satI]
theorem weakBaseChange_bind (h : k ≤ K) (A : AutomorphicTensorProduct.Isob k) (F : AutomorphicTensorProduct.CF k → AutomorphicTensorProduct.Isob K) (hF : ∀ a ∈ A, AutomorphicTensorProduct.WBC h {a} (F a)) :
    AutomorphicTensorProduct.WBC h A (A.bind F) := by
  induction A using Multiset.induction_on with
  | empty => simpa using weakBaseChange_zero₂ h
  | cons a A ih =>
    rw [Multiset.cons_bind, ← Multiset.singleton_add]
    exact weakBaseChange_add₂ h (hF a (Multiset.mem_cons_self _ _)) (ih fun x hx => hF x (Multiset.mem_cons_of_mem hx))
theorem unit_single {F : Fld} [NumberField F] {a : AutomorphicTensorProduct.CF F} (u : a.f.Unitary) : AutomorphicTensorProduct.Unit ({a} : AutomorphicTensorProduct.Isob F) := fun x m => by
  rw [Multiset.mem_singleton] at m; subst m; exact u
theorem exists_cuspidal_descent_prime_degree (hAC : SolubleTowers.CyclicInductionAndBaseChange) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (ad : SolubleTowers.Adm k) {d : ℕ} {s : CharactersWithLocalConditions.G} {σ : K ≃+* K} {η : AutomorphicRepresentationsGL.Hecke k}
    (C : AutomorphicRepresentationsGL.CycExt k K d s σ η) (hd : d.Prime) (b : AutomorphicTensorProduct.CF K) (u : b.f.Unitary) (hf : BaseChangeAndInduction.cjI σ {b} = {b}) :
    ∃ a : AutomorphicTensorProduct.CF k, a.f.Unitary ∧ AutomorphicTensorProduct.WBC C.le {a} {b} := by
  have ac := hAC k K d s σ η C hd ad
  obtain ⟨A, uA, wA⟩ := ac.2.2.2.2.1 {b} (unit_single u) hf
  have key : ∀ a ∈ A, ∃ A' : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit A' ∧ AutomorphicTensorProduct.WBC C.le {a} A' ∧ A' ≠ 0 := by
    intro a ha
    obtain ⟨A', uA', wA', -⟩ := ac.2.1 a (uA a ha)
    refine ⟨A', uA', wA', fun h0 => ?_⟩
    have f1 := ac.2.2.1 a A' (unit_single (uA a ha)) uA' wA'
    by_cases ht : AutomorphicTensorProduct.twI η {a} = {a}
    · obtain ⟨b', -, e, -, -⟩ := f1.2 ht
      have := congrArg Multiset.card e
      rw [h0] at this
      simp [BaseChangeAndInduction.orb, BaseChangeAndInduction.cjI, Multiset.card_sum] at this
      exact hd.ne_zero this.symm
    · have := f1.1 ht
      rw [h0] at this; simp at this
  choose! F uF wF nF using key
  have wb := weakBaseChange_bind C.le A F wF
  have uB : AutomorphicTensorProduct.Unit (A.bind F) := fun x hx => by
    obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.1 hx; exact uF a ha x hx
  have e : A.bind F = {b} := smo K _ _ uB (unit_single u) (by
    filter_upwards [wb, wA] with w e1 e2; rw [e1, e2])
  have cF : ∀ a ∈ A, 1 ≤ Multiset.card (F a) := fun a ha => Multiset.card_pos.2 (nF a ha)
  have c1 : Multiset.card A ≤ 1 := by
    have h1 := congrArg Multiset.card e
    rw [Multiset.card_bind, Multiset.card_singleton] at h1
    calc Multiset.card A = (A.map fun _ => 1).sum := by simp
      _ ≤ (A.map fun a => Multiset.card (F a)).sum := Multiset.sum_map_le_sum_map _ _ cF
      _ = 1 := h1
  have c0 : A ≠ 0 := by rintro rfl; simp at e
  obtain ⟨a, rfl⟩ : ∃ a, A = {a} := Multiset.card_eq_one.1 (le_antisymm c1 (Multiset.card_pos.2 c0))
  exact ⟨a, uA a (Multiset.mem_singleton_self a), wA⟩
end PrimeDegreeCyclicDescent
end RegularReciprocity
end
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace InductionInfinityType
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction InfinitePlace
variable {k K : Fld} [NumberField k] [NumberField K]
theorem infinityType_of_isReal (A : Isob k) (φ : k →+* ℂ) (hr : (InfinitePlace.mk φ).IsReal) :
    isobaricInfinitesimalCharacter A φ = pz (restrictRealParameterToComplex (TotallyRealFunctoriality.realParameterOfSum A ⟨_, hr⟩)) := by
  simp only [isobaricInfinitesimalCharacter, TotallyRealFunctoriality.realParameterOfSum, Cusp.inf, dif_pos hr, pz, restrictRealParameterToComplex, Multiset.bind_assoc, Multiset.map_bind]
theorem infinityType_of_not_isReal (A : Isob k) (φ : k →+* ℂ) (hr : ¬ (InfinitePlace.mk φ).IsReal) (w : CP k) (hw : InfinitePlace.mk φ = w.1) :
    isobaricInfinitesimalCharacter A φ = if φ = w.1.embedding then pz (TotallyRealFunctoriality.coI A w) else antiholomorphicExponents (TotallyRealFunctoriality.coI A w) := by
  obtain ⟨w0, hw0⟩ := w
  simp only at hw
  subst hw
  simp only [isobaricInfinitesimalCharacter, TotallyRealFunctoriality.coI, Cusp.inf, dif_neg hr]
  split_ifs <;> simp only [pz, antiholomorphicExponents, Multiset.map_bind]
theorem pz_resRC_finset_sum₂ {ι : Type} (T : Finset ι) (f : ι → Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    pz (restrictRealParameterToComplex (∑ i ∈ T, f i)) = ∑ i ∈ T, pz (restrictRealParameterToComplex (f i)) := by
  induction T using Finset.induction_on with
  | empty => simp [pz, restrictRealParameterToComplex]
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, RamanujanSelberg.Ba.restrictRealComplex_add, RamanujanSelberg.Ba.firstExponents_add, ih]
def infinitePlaceContribution (B : Isob K) (w : InfinitePlace K) : Multiset ℂ :=
  if hw : w.IsReal then pz (restrictRealParameterToComplex (TotallyRealFunctoriality.realParameterOfSum B ⟨w, hw⟩))
  else pz (restrictRealParameterToComplex (weilInductionComplexReal (TotallyRealFunctoriality.coI B ⟨w, not_isReal_iff_isComplex.1 hw⟩)))
theorem sub_sum (p q : InfinitePlace K → Prop) (F : InfinitePlace K → Multiset ℂ) :
    ∑ w : {w // p w} with q w.1, F w.1 = ∑ w ∈ Finset.univ.filter (fun w => q w ∧ p w), F w := by
  refine (Finset.sum_map _ (Function.Embedding.subtype p) F).symm.trans ?_
  congr 1; ext w; simp
theorem split_places (h : k ≤ K) (v : InfinitePlace k) (F : InfinitePlace K → Multiset ℂ) :
    ∑ w : RP K with w.1.comap (incl h) = v, F w.1 + ∑ w : CP K with w.1.comap (incl h) = v, F w.1 =
      ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K => w.comap (incl h) = v), F w := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun w : InfinitePlace K => w.IsReal), Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  · convert sub_sum (fun w => w.IsReal) (fun w => w.comap (incl h) = v) F using 2
    all_goals (ext w; simp)
  · convert sub_sum (fun w => w.IsComplex) (fun w => w.comap (incl h) = v) F using 2
    all_goals (ext w; simp [not_isReal_iff_isComplex])
theorem fiber [IsTotallyReal k] (h : k ≤ K) (B : Isob K) (φ : k →+* ℂ) (w : InfinitePlace K)
    (hw : w.comap (incl h) = InfinitePlace.mk φ) :
    ∑ ψ ∈ (Finset.univ.filter fun ψ : K →+* ℂ => ψ.comp (incl h) = φ).filter (fun ψ => InfinitePlace.mk ψ = w), isobaricInfinitesimalCharacter B ψ =
      infinitePlaceContribution B w := by
  have hφ : ComplexEmbedding.conjugate φ = φ :=
    ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _))
  have inS : ∀ ψ : K →+* ℂ, InfinitePlace.mk ψ = w → ψ.comp (incl h) = φ := fun ψ e => by
    have : InfinitePlace.mk (ψ.comp (incl h)) = InfinitePlace.mk φ := by rw [← InfinitePlace.comap_mk, e, hw]
    rcases InfinitePlace.mk_eq_iff.1 this with e' | e'
    · exact e'
    · rw [← hφ, ← e']; exact (ComplexEmbedding.involutive_conjugate _ _).symm
  have hS : (Finset.univ.filter fun ψ : K →+* ℂ => ψ.comp (incl h) = φ).filter (fun ψ => InfinitePlace.mk ψ = w) =
      Finset.univ.filter (fun ψ => InfinitePlace.mk ψ = w) := by
    ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun a => a.2, fun a => ⟨inS ψ a, a⟩⟩
  rw [hS, infinitePlaceContribution]
  split_ifs with hr
  · have hR : ComplexEmbedding.conjugate w.embedding = w.embedding :=
      ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hr)
    have e : Finset.univ.filter (fun ψ : K →+* ℂ => InfinitePlace.mk ψ = w) = {w.embedding} := by
      ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro a
        rcases InfinitePlace.mk_eq_iff.1 (a.trans (InfinitePlace.mk_embedding w).symm) with e | e
        · exact e
        · rw [← hR, ← e]; exact (ComplexEmbedding.involutive_conjugate _ _).symm
      · rintro rfl; exact InfinitePlace.mk_embedding w
    have hr' : (InfinitePlace.mk w.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact hr
    rw [e, Finset.sum_singleton, infinityType_of_isReal B _ hr']
    have : (⟨InfinitePlace.mk w.embedding, hr'⟩ : RP K) = ⟨w, hr⟩ := Subtype.ext (InfinitePlace.mk_embedding w)
    rw [this]
  · let w' : CP K := ⟨w, not_isReal_iff_isComplex.1 hr⟩
    have hne : ComplexEmbedding.conjugate w.embedding ≠ w.embedding := fun e =>
      hr (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e))
    have e : Finset.univ.filter (fun ψ : K →+* ℂ => InfinitePlace.mk ψ = w) =
        {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
      ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro a
        rcases InfinitePlace.mk_eq_iff.1 (a.trans (InfinitePlace.mk_embedding w).symm) with e | e
        · exact Or.inl e
        · exact Or.inr (by rw [← e]; exact (ComplexEmbedding.involutive_conjugate _ _).symm)
      · rintro (rfl | rfl)
        · exact InfinitePlace.mk_embedding w
        · rw [InfinitePlace.mk_conjugate_eq]; exact InfinitePlace.mk_embedding w
    have h1 : InfinitePlace.mk w.embedding = w'.1 := InfinitePlace.mk_embedding w
    have h2 : InfinitePlace.mk (ComplexEmbedding.conjugate w.embedding) = w'.1 := by
      rw [InfinitePlace.mk_conjugate_eq]; exact InfinitePlace.mk_embedding w
    rw [e, Finset.sum_pair hne.symm, infinityType_of_not_isReal B _ (by rw [h1]; exact hr) w' h1,
      infinityType_of_not_isReal B _ (by rw [h2]; exact hr) w' h2, if_pos rfl, if_neg hne, RamanujanSelberg.Ba.pz_resRC_weilInductionComplexReal]
theorem inf_ind_tr (ri : TotallyRealFunctoriality.ReInd) [IsTotallyReal k] (h : k ≤ K) {B : Isob K} {A : Isob k} (uB : AutomorphicTensorProduct.Unit B)
    (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction h B A) (φ : k →+* ℂ) :
    isobaricInfinitesimalCharacter A φ = ∑ ψ ∈ Finset.univ.filter (fun ψ : K →+* ℂ => ψ.comp (incl h) = φ), isobaricInfinitesimalCharacter B ψ := by
  have hr : (InfinitePlace.mk φ).IsReal := IsTotallyReal.isReal _
  rw [infinityType_of_isReal A φ hr, ri k K h B A uB uA W ⟨_, hr⟩, RamanujanSelberg.Ba.restrictRealComplex_add, RamanujanSelberg.Ba.firstExponents_add, pz_resRC_finset_sum₂, pz_resRC_finset_sum₂]
  have e1 : ∀ w : RP K, pz (restrictRealParameterToComplex (TotallyRealFunctoriality.realParameterOfSum B w)) = infinitePlaceContribution B w.1 := fun w => by rw [infinitePlaceContribution, dif_pos w.2]
  have e2 : ∀ w : CP K, pz (restrictRealParameterToComplex (weilInductionComplexReal (TotallyRealFunctoriality.coI B w))) = infinitePlaceContribution B w.1 := fun w => by
    rw [infinitePlaceContribution, dif_neg (not_isReal_iff_isComplex.2 w.2)]
  simp only [e1, e2]
  rw [split_places h]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ψ : K →+* ℂ => InfinitePlace.mk ψ)
    (t := Finset.univ.filter (fun w : InfinitePlace K => w.comap (incl h) = InfinitePlace.mk φ))]
  · exact Finset.sum_congr rfl fun w hw => (fiber h B φ w (Finset.mem_filter.1 hw).2).symm
  · intro ψ hψ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [InfinitePlace.comap_mk, (Finset.mem_filter.1 hψ).2]
end InductionInfinityType
end RegularReciprocity
end
end
