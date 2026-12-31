import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.ContinuousMatrices
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {A B B' B'' : Type} [CommRing A] [CommRing B] [CommRing B'] [CommRing B''] {X Y Z : Scheme.{0}}
  {f : X ⟶ Spec (.of A)} {d : ℕ}


variable {L Ω : Type} [Field L] [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra L Ω]

theorem allFin (hf : SP d f) (a : A →+* Ω) : EtaleCohomologyTheory.AllFin ℓ (bc f a) := by
  have hl : (ℓ : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  intro n i
  cases n with
  | zero =>
    have := EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) (X := bc f a) i
    exact _root_.Finite.of_subsingleton
  | succ n =>
    have hg := EtaleCohomologyTheory.good_of_smoothProper (l := ℓ) (R := Ω) hl.isUnit (EtaleCohomologyTheory.sp_pullback_snd_spm hf a) n
    have := hg.finite hl (i : ℤ)
    exact _root_.Finite.of_equiv _ (EtaleCohomologyTheory.levelCohomologyEquiv (l := ℓ) (bc f a) (n + 1) i).symm.toEquiv

namespace Finite

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem fix (g : Gal(Ω/L)) : (g : Ω →+* Ω).comp (algebraMap L Ω) = algebraMap L Ω := RingHom.ext fun x => g.commutes x

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem exists_fixed_field [Algebra.IsAlgebraic L Ω] {f : X ⟶ Spec (.of L)} (hf : SP d f) (M : ModuleCat.{0} ℤ_[ℓ]) (i : ℕ)
    (x : EtaleCohomologyTheory.ConstantSheafCohomology (bc f (algebraMap L Ω)) M i) :
    ∃ S : Finset Ω, ∀ γ : Gal(Ω/L), (∀ s ∈ S, γ s = s) → EtaleCohomologyTheory.ConstantSheafCohomology.pull (along f (γ : Ω →+* Ω) (fix γ)) M i x = x := by
  have := EtaleCohomologyTheory.qs_of_sp_structureMap hf
  obtain ⟨E, T, π, y, rfl, hπ⟩ := EtaleCohomologyTheory.ConstantSheafCohomology.descend (K := Ω) f M i x
  have := E.2
  obtain ⟨S, hS⟩ := exists_finset E.1
  refine ⟨S, fun γ hγ => ?_⟩
  have key : (γ : Ω →+* Ω).comp (algebraMap E.1 Ω) = algebraMap E.1 Ω := RingHom.ext fun z => hS γ hγ z
  have e := hπ (galMap f (algebraMap L Ω) (γ : Ω →+* Ω)) (𝟙 _)
    ((EtaleCohomologyTheory.galMap_fst _ _ _ (fix γ)).trans (Category.id_comp _).symm) (by
      rw [← Category.assoc, EtaleCohomologyTheory.galMap_snd _ _ _ (fix γ), Category.assoc, EtaleCohomologyTheory.spm_comp_spm_eq_spm_comp, key, Category.id_comp])
  rw [Category.id_comp, galMap_eq_along (fix γ)] at e
  exact (LinearMap.congr_fun (EtaleCohomologyTheory.ConstantSheafCohomology.pull_comp _ π i) y).symm.trans (congrArg (fun c => EtaleCohomologyTheory.ConstantSheafCohomology.pull c M i y) e)

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem exists_fixed [Algebra.IsAlgebraic L Ω] (hf : SP d f) (a : A →+* Ω) (mem : ∀ x, a x ∈ Set.range (algebraMap L Ω))
    (M : ModuleCat.{0} ℤ_[ℓ]) (i : ℕ) (x : EtaleCohomologyTheory.ConstantSheafCohomology (bc f a) M i) :
    ∃ S : Finset Ω, ∀ γ : Gal(Ω/L), (∀ s ∈ S, γ s = s) → ∀ h : (γ : Ω →+* Ω).comp a = a,
      EtaleCohomologyTheory.ConstantSheafCohomology.pull (along f (γ : Ω →+* Ω) h) M i x = x := by
  obtain ⟨a₀, comp⟩ := exists_factor a mem
  obtain ⟨e, he⟩ := exists_iso (IsPullback.of_hasPullback f (spectrumMap₂ a₀)) comp
  obtain ⟨S, hS⟩ := exists_fixed_field (Ω := Ω) (EtaleCohomologyTheory.sp_pullback_snd_spm hf a₀) M i (EtaleCohomologyTheory.ConstantSheafCohomology.pull e.hom M i x)
  refine ⟨S, fun γ hγ h => ?_⟩
  have conj : along f (γ : Ω →+* Ω) h = e.inv ≫ along _ (γ : Ω →+* Ω) (fix γ) ≫ e.hom := by
    rw [he _ (fix γ) h, e.inv_hom_id_assoc]
  have back : EtaleCohomologyTheory.ConstantSheafCohomology.pull e.inv M i (EtaleCohomologyTheory.ConstantSheafCohomology.pull e.hom M i x) = x := by
    have := LinearMap.congr_fun (EtaleCohomologyTheory.ConstantSheafCohomology.pull_comp (M := M) e.inv e.hom i) x
    rw [e.inv_hom_id, EtaleCohomologyTheory.ConstantSheafCohomology.pull_id] at this
    exact this.symm
  rw [conj, EtaleCohomologyTheory.ConstantSheafCohomology.pull_comp, EtaleCohomologyTheory.ConstantSheafCohomology.pull_comp, LinearMap.comp_apply, LinearMap.comp_apply, hS γ hγ, back]

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem exists_of_basis {f : X ⟶ Spec (.of L)} {i r : ℕ} (b : Module.Basis (Fin r) ℚ_[ℓ] ((EtaleCohomologyTheory.W ℓ).H (bc f (algebraMap L Ω)) i)) :
    ∃ ρ : Gal(Ω/L) →* GL (Fin r) (PadicAlgCl ℓ), ∀ g : Gal(Ω/L), (ρ g).val =
      (LinearMap.toMatrix b b ((EtaleCohomologyTheory.W ℓ).pull (galMap f (algebraMap L Ω) (g : Ω →+* Ω)) i)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
  refine exists_matrices b (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
    (fun g : Gal(Ω/L) => (EtaleCohomologyTheory.W ℓ).pull (galMap f (algebraMap L Ω) (g : Ω →+* Ω)) i) ?_ fun g h => ?_
  · have e : galMap f (algebraMap L Ω) ((1 : Gal(Ω/L)) : Ω →+* Ω) = 𝟙 _ :=
      (galMap_eq_along (fix 1)).trans (along_id (RingHom.id_comp _))
    refine (congrArg (fun c => (EtaleCohomologyTheory.W ℓ).pull c i) e).trans ((pull_eq _ i).trans ?_)
    rw [integralCohomologyPullback_id]
    exact LinearMap.baseChange_id
  · have e : galMap f (algebraMap L Ω) ((g * h : Gal(Ω/L)) : Ω →+* Ω) =
        galMap f (algebraMap L Ω) (g : Ω →+* Ω) ≫ galMap f (algebraMap L Ω) (h : Ω →+* Ω) := by
      rw [galMap_eq_along (fix g), galMap_eq_along (fix h), galMap_eq_along (fix (g * h))]
      exact along_comp (fix h) (fix g) (fix (g * h))
    refine (congrArg (fun c => (EtaleCohomologyTheory.W ℓ).pull c i) e).trans ((pull_eq _ i).trans ?_)
    rw [integralCohomologyPullback_comp]
    exact LinearMap.baseChange_comp _ _

end Finite

theorem exists_level [Algebra.IsAlgebraic L Ω] (hf : SP d f) (a : A →+* Ω) (mem : ∀ x, a x ∈ Set.range (algebraMap L Ω)) (i n : ℕ) :
    ∃ S : Finset Ω, ∀ γ : Gal(Ω/L), (∀ s ∈ S, γ s = s) → ∀ (h : (γ : Ω →+* Ω).comp a = a) (t : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (bc f a) i),
      ∃ s, integralCohomologyPullback ℓ (along f (γ : Ω →+* Ω) h) i t - t = (ℓ : ℤ_[ℓ]) ^ n • s := by
  classical
  have fin : EtaleCohomologyTheory.AllFin ℓ (bc f a) := allFin hf a
  have := fin n i
  have := Fintype.ofFinite (EtaleCohomologyTheory.TorsionEtaleCohomology ℓ (bc f a) n i)
  choose S hS using fun x : EtaleCohomologyTheory.TorsionEtaleCohomology ℓ (bc f a) n i => Finite.exists_fixed (L := L) hf a mem (EtaleCohomologyTheory.Zn ℓ n) i x
  refine ⟨Finset.univ.biUnion S, fun γ hγ h t => fin.ker i n _ ?_⟩
  have e := hS (t.1 n) γ (fun s hs => hγ s (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hs⟩)) h
  exact sub_eq_zero.2 ((EtaleCohomologyTheory.IntegralAdicCohomology.pull_apply _ i n t).trans e)

variable (ℓ Ω) in
theorem exists_isCohomology {f : X ⟶ Spec (.of L)} (hf : SP d f) (i : ℕ) :
    ∃ (r : ℕ) (ρ : Gal(Ω/L) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ := by
  have := (allFin (ℓ := ℓ) hf (algebraMap L Ω)).fg i
  have : Module.Finite ℚ_[ℓ] ((EtaleCohomologyTheory.W ℓ).H (bc f (algebraMap L Ω)) i) :=
    inferInstanceAs (Module.Finite ℚ_[ℓ] (EtaleCohomologyTheory.RationalAdicCohomology ℓ (bc f (algebraMap L Ω)) i))
  obtain ⟨ρ, hρ⟩ := Finite.exists_of_basis (Module.finBasis ℚ_[ℓ] ((EtaleCohomologyTheory.W ℓ).H (bc f (algebraMap L Ω)) i))
  exact ⟨_, ρ, _, hρ⟩

theorem IsCohomology.continuous {k : CharactersWithLocalConditions.Fld} [NumberField k] {f : X ⟶ Spec (.of k)} (hf : SP d f) {i r : ℕ}
    {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} (h : IsCohomology f i ρ) : Continuous ρ := by
  obtain ⟨b, hb⟩ := h
  refine Finite.continuous_of_entries ρ fun p q => ?_
  have c := (EtaleCohomologyTheory.W_cont (l := ℓ) k f d i hf (b q) (b.coord p)).comp_continuous
    (Finite.continuous_restrictScalars (F := ℚ) (L := k) (Ω := CharactersWithLocalConditions.Qb))
    fun γ => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => γ.commutes ⟨x, hx⟩
  refine ((continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp c).congr fun g => ?_
  rw [hb, Matrix.map_apply, LinearMap.toMatrix_apply]
  rfl

theorem exists_isCohomology_of_basis {f : X ⟶ Spec (.of L)} {i r : ℕ} (b : Module.Basis (Fin r) ℚ_[ℓ] ((EtaleCohomologyTheory.W ℓ).H (bc f (algebraMap L Ω)) i)) :
    ∃ ρ : Gal(Ω/L) →* GL (Fin r) (PadicAlgCl ℓ), ∀ g : Gal(Ω/L), (ρ g).val =
      (LinearMap.toMatrix b b ((EtaleCohomologyTheory.W ℓ).pull (galMap f (algebraMap L Ω) (g : Ω →+* Ω)) i)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) :=
  Finite.exists_of_basis b

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
