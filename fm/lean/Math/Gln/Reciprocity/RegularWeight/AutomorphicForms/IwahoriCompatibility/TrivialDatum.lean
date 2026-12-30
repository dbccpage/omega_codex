import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugationConditions
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.MapAdditivity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.PowerSums
section

open Filter
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace NonPolarizableAndCovers
namespace TrivialAuxiliaryDatum

def bound (n₀ n₁ : ℕ → ℕ) (k : ℕ) : ℕ := k + ∑ i ∈ Finset.range (k + 1), (n₀ i + n₁ i)

theorem bound_monotone (n₀ n₁ : ℕ → ℕ) : Monotone (bound n₀ n₁) := by
  intro a b h
  exact Nat.add_le_add h (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))

theorem le_bound₂ (n₀ n₁ : ℕ → ℕ) (k : ℕ) : k ≤ bound n₀ n₁ k ∧ n₀ k ≤ bound n₀ n₁ k ∧ n₁ k ≤ bound n₀ n₁ k := by
  have h := Finset.single_le_sum (f := fun i => n₀ i + n₁ i) (fun i _ => Nat.zero_le _) (Finset.self_mem_range_succ k)
  simp only [bound] at h ⊢
  omega

def slowLevel₂ (n₀ n₁ : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun k => bound n₀ n₁ k ≤ n) n

theorem slowLevel_le (n₀ n₁ : ℕ → ℕ) (n : ℕ) : slowLevel₂ n₀ n₁ n ≤ n := Nat.findGreatest_le n

theorem slowLevel_eq_zero_or_le (n₀ n₁ : ℕ → ℕ) (n : ℕ) :
    slowLevel₂ n₀ n₁ n = 0 ∨ (n₀ (slowLevel₂ n₀ n₁ n) ≤ n ∧ n₁ (slowLevel₂ n₀ n₁ n) ≤ n) := by
  by_cases h : slowLevel₂ n₀ n₁ n = 0
  · exact Or.inl h
  · have hs : bound n₀ n₁ (slowLevel₂ n₀ n₁ n) ≤ n := Nat.findGreatest_of_ne_zero (P := fun k => bound n₀ n₁ k ≤ n) rfl h
    have := le_bound₂ n₀ n₁ (slowLevel₂ n₀ n₁ n)
    exact Or.inr ⟨by omega, by omega⟩

theorem tendsto_slowLevel_atTop (n₀ n₁ : ℕ → ℕ) : Tendsto (slowLevel₂ n₀ n₁) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun K => ⟨bound n₀ n₁ K, fun n hn => ?_⟩
  exact Nat.le_findGreatest (le_trans (le_bound₂ n₀ n₁ K).1 hn) hn

abbrev freeUltrafilter : Ultrafilter ℕ := Filter.hyperfilter ℕ

theorem freeUltrafilter_le : ((freeUltrafilter : Ultrafilter ℕ) : Filter ℕ) ≤ cofinite := Filter.hyperfilter_le_cofinite

theorem lim_freeUltrafilter {κ : ℕ → ℕ} (h : Tendsto κ atTop atTop) : Tendsto κ ((freeUltrafilter : Ultrafilter ℕ) : Filter ℕ) atTop :=
  h.mono_left (le_trans freeUltrafilter_le Nat.cofinite_eq_atTop.le)

def emptyAuxiliaryPlaces (F : Type) [Field F] [NumberField F] (l : ℕ) (κ : ℕ → ℕ) (h : Tendsto κ atTop atTop) :
    Classicality.AuxiliaryLocalData F l 0 freeUltrafilter where
  κ := κ
  lim := lim_freeUltrafilter h
  w _ := Fin.elim0
  π _ i := Fin.elim0 i
  u _ i := Fin.elim0 i
  tw _ i := Fin.elim0 i

theorem mem_of_small {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hϖ : Irreducible ϖ)
    {A : Type} [CommRing A] [Algebra (OE E) A] {I : Ideal A} (hI : algebraMap (OE E) A ϖ ∈ I) (o : OE E)
    (ho : ‖(o : Ql l)‖ < 1) : algebraMap (OE E) A o ∈ I := by
  have hn : o ∈ maximalIdeal (OE E) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, rfl⟩
    rw [NonPolarizableAndCovers.PadicUnitGap.norm_unit] at ho
    exact lt_irrefl _ ho
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton'] at hn
  obtain ⟨c, rfl⟩ := hn
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ hI

end TrivialAuxiliaryDatum
end NonPolarizableAndCovers
end
end
section
open CategoryTheory
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace InducedScalarInjectivity
variable {T T' Γ : Type} [CommRing T] [CommRing T'] [Group Γ]
theorem smul_ind (M : _root_.Rep.{0} T Γ) (n : ℕ) (t : T) :
    ArithmeticGroupCohomology.Induces (MonoidHom.id Γ) M M (DistribSMul.toAddMonoidHom M.V t) n
      (DistribSMul.toAddMonoidHom (groupCohomology M n) t) := by
  intro z
  refine ⟨t • z, fun γ => ?_, ?_⟩
  · show ((groupCohomology.iCocycles M n).hom (t • z)) γ = t • ((groupCohomology.iCocycles M n).hom z) _
    rw [map_smul]; rfl
  · show _ = (groupCohomology.π M n).hom (t • z)
    rw [map_smul]; rfl
theorem inj_inv (hSM : ArithmeticGroupCohomology.SemiMap) (M' : _root_.Rep.{0} T' Γ) (M : _root_.Rep.{0} T Γ) (b : M'.V →+ M.V) (b' : M.V →+ M'.V)
    (n : ℕ) (hb' : ∀ γ x, b' (M.ρ γ x) = M'.ρ γ (b' x)) (hbb : ∀ x, b' (b x) = x)
    (β : groupCohomology M' n →+ groupCohomology M n) (hI : ArithmeticGroupCohomology.Induces (MonoidHom.id Γ) M' M b n β) :
    Function.Injective β := by
  obtain ⟨β', hI', -, -⟩ := hSM T' T Γ Γ (MonoidHom.id Γ) M M' b' n hb'
  refine Function.LeftInverse.injective (g := β') fun x => ?_
  refine groupCohomology_induction_on (C := fun x => β' (β x) = x) x fun z => ?_
  obtain ⟨z', e1, e2⟩ := hI z
  obtain ⟨z'', e3, e4⟩ := hI' z'
  rw [e2, e4]
  congr 1
  have hi : Function.Injective (groupCohomology.iCocycles M' n) := (ModuleCat.mono_iff_injective _).1 inferInstance
  refine hi (funext fun γ => ?_)
  rw [e3 γ]
  have := e1 γ
  simp only [MonoidHom.id_apply] at this
  simp only [MonoidHom.id_apply]
  erw [this]
  exact hbb _
end InducedScalarInjectivity
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Pointwise
open NumberField DworkFamily.St RegularReciprocity
noncomputable section
namespace NonPolarizableAndCovers.ResidueDegreeDivisibility

theorem resDeg_dvd {F K : Fld} (hK : IsFiniteOverRat K) {P : Ideal Zb} (hP : P.IsMaximal) {f : AbsGaloisRat} (hf : IsFrob F P f)
    (hF : qN F P = qN ⊥ P ^ resDeg F P) (hfK : f ∈ Gal K) : resDeg K P ∣ resDeg F P := by
  have : NumberField K := CharactersWithLocalConditions.nf K
  have := CharactersWithLocalConditions.under_max K P
  obtain ⟨e, -⟩ := RegularReciprocity.PowerSumMultiset.rdeg hK hP
  refine (ArtinSatoTate.EmbeddingsAndPrimes.pow_mem_iff (P.under (𝓞 K)) (CharactersWithLocalConditions.under_ne_bot K P) (RegularReciprocity.PowerSumMultiset.one_lt_residue_card_bot P hP) ?_ _).1 fun a => ?_
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact e
  · have fix : f • (algebraMap (𝓞 K) Zb a) = algebraMap (𝓞 K) Zb a :=
      RingOfIntegers.ext (CharactersWithLocalConditions.mem_Gal.1 hfK _ (a : K).2)
    have h1 := RegularReciprocity.PowerSumMultiset.frob_mk hf 1 (algebraMap (𝓞 K) Zb a)
    rw [pow_one, pow_one, fix, hF] at h1
    show algebraMap (𝓞 K) Zb (a ^ qN ⊥ P ^ resDeg F P - a) ∈ P
    rw [map_sub, map_pow, ← Ideal.Quotient.eq, map_pow, ← h1]

theorem residueCard_eq_of_loc_le_gal (B : RegularReciprocity.Basic) {F K : Fld} (hF : IsFiniteOverRat F) (hK : IsFiniteOverRat K) (hFK : F ≤ K) {P : Ideal Zb} (hP : P.IsMaximal)
    (hloc : AutomorphyLiftingStatement.loc F P ≤ CharactersWithLocalConditions.Gal K) : qN K P = qN F P := by
  obtain ⟨-, e1, -, ⟨f, hf⟩, htow, -⟩ := (B.frob F hF).1 P hP
  obtain ⟨-, e2, -⟩ := (B.frob K hK).1 P hP
  have : NumberField F := CharactersWithLocalConditions.nf F
  have hD : f ∈ CharactersWithLocalConditions.Dec P := CharactersWithLocalConditions.frob_Dec (k := F) hf
  have hfK : f ∈ Gal K := hloc ⟨hD, hf.1⟩
  have d1 := resDeg_dvd hK hP hf e1 hfK
  have d2 := (htow K hK hFK).1
  rw [e1, e2, Nat.dvd_antisymm d1 d2]

end NonPolarizableAndCovers.ResidueDegreeDivisibility
end
end
