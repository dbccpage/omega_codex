import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.GoodModel
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.StableLattice

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Model

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{0}}

theorem pull_comp (g : X ⟶ Y) (g' : Y ⟶ Z) (i : ℕ) : (EtaleCohomologyTheory.W ℓ).pull (g ≫ g') i = (EtaleCohomologyTheory.W ℓ).pull g i ∘ₗ (EtaleCohomologyTheory.W ℓ).pull g' i :=
  (congrArg (LinearMap.baseChange ℚ_[ℓ]) (integralCohomologyPullback_comp g g' i)).trans (LinearMap.baseChange_comp (integralCohomologyPullback ℓ g' i) (integralCohomologyPullback ℓ g i))

theorem pull_id (i : ℕ) : (EtaleCohomologyTheory.W ℓ).pull (𝟙 X) i = LinearMap.id :=
  (congrArg (LinearMap.baseChange ℚ_[ℓ]) (integralCohomologyPullback_id (ℓ := ℓ) (X := X) i)).trans LinearMap.baseChange_id

theorem pull_surjective (t : X ≅ Y) (i : ℕ) : Function.Surjective ((EtaleCohomologyTheory.W ℓ).pull t.hom i) := fun y =>
  ⟨(EtaleCohomologyTheory.W ℓ).pull t.inv i y, by rw [← LinearMap.comp_apply, ← pull_comp, t.hom_inv_id, pull_id, LinearMap.id_apply]⟩

theorem exists_fibre_iso {A A₀ B Ω : Type} [CommRing A] [CommRing A₀] [CommRing B] [CommRing Ω] {f : X ⟶ Spec (.of A)}
    {f₀ : Y ⟶ Spec (.of A₀)} {f' : Z ⟶ Spec (.of B)} {g : Z ⟶ X} {g₀ : Z ⟶ Y} {a : A →+* B} {a₀ : A₀ →+* B}
    (square : IsPullback g f' f (spectrumMap₂ a)) (square₀ : IsPullback g₀ f' f₀ (spectrumMap₂ a₀)) {φ : B →+* Ω} {c : A →+* Ω} {c₀ : A₀ →+* Ω}
    (comp : φ.comp a = c) (comp₀ : φ.comp a₀ = c₀) :
    ∃ t : bc f c ≅ bc f₀ c₀, ∀ σ : Ω →+* Ω, σ.comp φ = φ → t.hom ≫ galMap f₀ c₀ σ = galMap f c σ ≫ t.hom := by
  obtain ⟨e, he⟩ := exists_iso square comp
  obtain ⟨e₀, he₀⟩ := exists_iso square₀ comp₀
  refine ⟨e.symm ≪≫ e₀, fun σ fix => ?_⟩
  have h : σ.comp c = c := by rw [← comp, ← RingHom.comp_assoc, fix]
  have h₀ : σ.comp c₀ = c₀ := by rw [← comp₀, ← RingHom.comp_assoc, fix]
  rw [galMap_eq_along h, galMap_eq_along h₀, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← he₀ σ fix h₀, Iso.inv_comp_eq,
    ← Category.assoc, ← he σ fix h, Category.assoc, Iso.hom_inv_id_assoc]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Model

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem IsCohomology.exists_crys {ℓ r d i : ℕ} [Fact ℓ.Prime] (cris : (EtaleCohomologyTheory.W ℓ).Cris) {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of k)} (hf : SP d f) {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} (h : IsCohomology f i ρ)
    {P : Ideal CharactersWithLocalConditions.Zb} (good : HasGoodModel d f P) {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} (along : PadicHodge.Ind e P) :
    ∃ (H : Subgroup (PadicHodge.Γ ℓ)) (R : PadicHodge.LRep ℓ r) (Q : GL (Fin r) (PadicAlgCl ℓ)), PadicHodge.Crys H R ∧
      ∀ g ∈ H, ∃ σ : Gal(CharactersWithLocalConditions.Qb/k), (∀ z, e (σ z) = g (e z)) ∧ ρ σ = Q * R g * Q⁻¹ := by
  obtain ⟨k', _, le, w, u, X', Y, f', f₀, g, g₀, rfl, model, square, square₀⟩ := good
  obtain ⟨Q, ρ₀, hom, cont, eq⟩ := Model.exists_integral ρ (h.continuous hf)
  obtain ⟨b, hb⟩ := h
  obtain ⟨t, ht⟩ := Model.exists_fibre_iso square square₀ (φ := algebraMap k' CharactersWithLocalConditions.Qb) (c := algebraMap k CharactersWithLocalConditions.Qb) (c₀ := LocalizedIntegers.toQ w)
    (RingHom.ext fun _ => rfl) rfl
  obtain ⟨π, onto, hπ⟩ := Model.exists_coordinates (Model.pull_surjective (ℓ := ℓ) t i) b Q
  have fix : ∀ s ∈ AutomorphyLiftingStatement.loc k' u.P, ∀ x ∈ k', s x = x := fun s hs => (IntermediateField.mem_fixingSubgroup_iff k' s).1 hs.2
  have sub : ∀ s ∈ AutomorphyLiftingStatement.loc k' u.P, s ∈ k.fixingSubgroup := fun s hs =>
    (IntermediateField.mem_fixingSubgroup_iff k s).2 fun x hx => fix s hs x (le hx)
  have mem : (ℓ : CharactersWithLocalConditions.Zb) ∈ u.P := (along _).2 (by simpa using Model.norm_prime_lt_one (ℓ := ℓ))
  have rep : AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k' u.P) ρ₀ := ⟨fun x hx y hy => hom x (sub x hx) y (sub y hy), cont.mono sub⟩
  have subQ : SubQ (AutomorphyLiftingStatement.loc k' u.P) ((EtaleCohomologyTheory.W ℓ).gal f₀ (LocalizedIntegers.toQ w) i) (AutomorphyLiftingStatement.gen ρ₀) := by
    refine ⟨⊤, π ∘ₗ Submodule.subtype ⊤, fun y => ?_, fun s hs x => ⟨trivial, ?_⟩⟩
    · obtain ⟨x, hx⟩ := onto y
      exact ⟨⟨x, trivial⟩, hx⟩
    · have comm := congrArg (fun m => (EtaleCohomologyTheory.W ℓ).pull m i) (ht (s : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) (RingHom.ext fun x => fix s hs x.1 x.2))
      simp only [Model.pull_comp] at comm
      have := hπ _ _ _ comm (hb (k.fixingSubgroupEquiv ⟨s, sub s hs⟩)) x.1
      rw [← eq s (sub s hs)] at this
      exact this
  refine ⟨_, _, Q, (cris k' w u f₀ d i r ρ₀ model mem rep subQ).1.2 e along, fun γ hγ => ?_⟩
  refine ⟨k.fixingSubgroupEquiv ⟨PadicHodge.res e γ, sub _ hγ⟩, fun z => PadicHodge.res_spec e γ z, ?_⟩
  have : PadicHodge.localPullbackRep e ρ₀ γ = Q⁻¹ * ρ (k.fixingSubgroupEquiv ⟨PadicHodge.res e γ, sub _ hγ⟩) * Q := eq _ (sub _ hγ)
  rw [this]
  group

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
