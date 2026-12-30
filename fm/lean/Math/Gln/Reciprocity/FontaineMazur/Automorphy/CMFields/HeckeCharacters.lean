import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.BadPrimes
import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Global
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs

noncomputable section

open NumberField IsDedekindDomain Filter Topology Polynomial

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois Equations

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {η : AutomorphicRepresentationsGL.Hecke E} {v : Place E} {n : ℕ}

def heckeValue (η : AutomorphicRepresentationsGL.Hecke E) (v : Place E) : ℂ := η.loc v (SymplecticTransfer.unif v)

def heckeSystem (η : AutomorphicRepresentationsGL.Hecke E) : System E := fun v => {heckeValue η v}

theorem product_heckeSystem (Z : System E) : product Z (heckeSystem η) v = (Z v).map (· * heckeValue η v) := (Z v).bind_singleton _

theorem Equations.HasSatake.twist {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {Z : System E} (h : HasSatake v π (Z v)) (hn : 0 < n) (unr : η.Unr v) :
    HasSatake v (π.tw η) (product Z (heckeSystem η) v) := by
  have sph := SolubleTowers.S1.sph_tw η unr h.sph
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex (LocalCoefficients.locF_holds _ _ (π.tw η) v).1.1 sph
  exact ⟨α, hα, by rw [← HasSatake.eq ⟨α, hα, rfl⟩, BaseChangeAndInduction.SupportCharacterSeparation.sat_tw BaseChangeAndInduction.Main.glob π hn η h.sph sph, h.eq, product_heckeSystem]; rfl⟩

theorem unitary_twist {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (h : π.Unitary) (finite : IsOfFinOrder η.χ) : (π.tw η).Unitary :=
  let ⟨_, level, art⟩ := (SolubleTowers.art E).2.1 η finite
  BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary π η (SolubleTowers.InductionMatching.unitary_hecke_of_artin_reciprocity SolubleTowers.art level art) h

theorem exists_heckeValue_pow (finite : IsOfFinOrder η.χ) : ∃ N > 0, ∀ v, heckeValue η v ^ N = 1 := by
  obtain ⟨N, pos, one⟩ := finite.exists_pow_eq_one
  exact ⟨N, pos, fun v => by rw [heckeValue, η.loc_apply, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, one]; rfl⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) {χ : CharactersWithLocalConditions.Gal E →* ℂˣ} {bad : Finset ℕ} {S : Finset (Place E)}

variable (E) in
def toFixing : Gal(CharactersWithLocalConditions.Qb/E) →* CharactersWithLocalConditions.Gal E := (inclusion CharactersWithLocalConditions.Qb E).codRestrict _ fun g x => g.commutes x

def lineOf (χ : CharactersWithLocalConditions.Gal E →* ℂˣ) : Gal(CharactersWithLocalConditions.Qb/E) →* GL (Fin 1) (PadicAlgCl ℓ) :=
  (Units.map ((Matrix.scalar (Fin 1)).comp σ.symm.toRingHom).toMonoidHom).comp (χ.comp (toFixing E))

theorem lineOf_apply (g) : (lineOf σ χ g).val = Matrix.diagonal fun _ => σ.symm (χ (toFixing E g)) := rfl

theorem lineOf_eq_one {g} (h : χ (toFixing E g) = 1) : lineOf σ χ g = 1 := by simp [lineOf, h]

theorem eventually_lineOf (level : SolubleTowers.HasFiniteLevel₅ χ) : ∀ᶠ g in 𝓝 1, lineOf σ χ g = 1 := by
  obtain ⟨N, finite, one⟩ := level
  filter_upwards [(N.fixingSubgroup_isOpen.preimage (isOpenEmbedding_inclusion CharactersWithLocalConditions.Qb E).continuous).mem_nhds (x := 1) fun _ => rfl] with g hg
  exact lineOf_eq_one σ (one _ hg)

theorem continuous_lineOf (level : SolubleTowers.HasFiniteLevel₅ χ) : Continuous (lineOf σ χ) :=
  continuous_of_continuousAt_one _ (EventuallyEq.continuousAt (eventually_lineOf σ level))

theorem hasPolynomials_lineOf (level : SolubleTowers.HasFiniteLevel₅ χ) (art : AutomorphicRepresentationsGL.IsArt χ η) (unr : ∀ v ∉ S, η.Unr v) :
    HasPolynomials S (lineOf σ χ) fun v => X - C (σ.symm (heckeValue η v)) := by
  intro v good P max lies
  obtain rfl : v = (PolarisedDeformation.pt E P max).v := HeightOneSpectrum.ext lies.over
  have value (g : CharactersWithLocalConditions.Gal E) (hg : g.1 ∈ (PolarisedDeformation.pt E P max).W) : χ g = heckeValue η (PolarisedDeformation.pt E P max).v ^ (-WeilDeligneTheory.deg E P g) := by
    have eq := LocalLanglandsCorrespondence.ml.chQ_unramified (PolarisedDeformation.pt E P max) (η.loc _) (unr _ good) hg
    rw [((SolubleTowers.art E).2.2 χ η level art).2 P max g ⟨g, hg⟩ rfl]
    exact (eq.symm.trans (WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hg)).symm
  refine ⟨fun g hg => lineOf_eq_one σ (Units.ext ?_), fun g hg => ?_⟩
  · have inertia : (toFixing E g).1 ∈ WeilDeligneTheory.LocalInertiaGroup E P := ⟨hg, (toFixing E g).2⟩
    have mem := (WeilDeligneTheory.weil.le (PolarisedDeformation.pt E P max)).1 inertia
    simp [value _ mem, show WeilDeligneTheory.deg E P (toFixing E g) = 0 from (WeilDeligneTheory.weil.ker _ _ mem).1.2 inertia]
  · have frobenius : CharactersWithLocalConditions.IsFrob E P (toFixing E g) := ⟨(toFixing E g).2, hg⟩
    have mem : (toFixing E g).1 ∈ (PolarisedDeformation.pt E P max).W := Subgroup.subset_closure frobenius
    rw [lineOf_apply, Matrix.charpoly_diagonal]
    simp [value _ mem, show WeilDeligneTheory.deg E P (toFixing E g) = 1 from (WeilDeligneTheory.weil.ker _ _ mem).2.2 frobenius]

section

variable {Ω F : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Field F] [NumberField F] [Algebra F Ω]

theorem matchesOutside_of_rootsOfUnity {S : Finset (Place F)} (covers : HasseWeil.Covers bad ℓ S) {ρ : Gal(Ω/F) →* GL (Fin 1) (PadicAlgCl ℓ)}
    (cont : Continuous ρ) {z : Place F → ℂ} (poly : HasPolynomials S ρ fun v => X - C (σ.symm (z v))) (finite : ∃ N > 0, ∀ v, z v ^ N = 1) :
    MatchesOutside σ.toRingHom bad 0 (extendedTrace ρ) fun v => {z v} := by
  obtain ⟨N, pos, one⟩ := finite
  obtain ⟨K, _, _, j, y, hy⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ) (y : Place F → K), ∀ v, j (y v) = z v := by
    have : Finite (Set.range z) := (nthRootsFinset N (1 : ℂ)).finite_toSet.subset (Set.range_subset_iff.2 fun v => (mem_nthRootsFinset pos _).2 (one v))
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range z)) :=
      IntermediateField.finiteDimensional_adjoin (Set.forall_mem_range.2 fun v => .of_pow pos (one v ▸ isIntegral_one))
    exact ⟨IntermediateField.adjoin ℚ (Set.range z), _, {}, algebraMap _ _, fun v => ⟨z v, IntermediateField.subset_adjoin _ _ ⟨v, rfl⟩⟩, fun _ => rfl⟩
  have root (v) : y v ^ N = 1 := j.injective (by simp [hy, one])
  refine ⟨covers.isArithmetic (j := σ.symm.toRingHom.comp j) (P := fun v => X - C (y v)) (by simpa [hy] using poly) cont (fun v _ k => ?_)
    fun v _ e α hα => ?_, fun v good ψ hψ i => ?_⟩
  · have : _root_.IsIntegral ℤ (y v) := .of_pow pos (root v ▸ isIntegral_one)
    rw [coeff_sub, coeff_X, coeff_C]
    refine .sub ?_ ?_ <;> split_ifs <;> simp [isIntegral_one, isIntegral_zero, this]
  · obtain rfl : α = e (y v) := by simpa using hα
    simpa using Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, root v, map_one] : e (y v) ^ N = 1) pos.ne'
  · rw [(covers.trace_pow poly good hψ).2]
    simp [powerSum, apply_ite σ]

end

theorem matchesOutside_lineOf (level : SolubleTowers.HasFiniteLevel₅ χ) (art : AutomorphicRepresentationsGL.IsArt χ η) (covers : HasseWeil.Covers bad ℓ S) (unr : ∀ v ∉ S, η.Unr v) :
    MatchesOutside σ.toRingHom bad 0 (extendedTrace (lineOf σ χ)) (heckeSystem η) :=
  matchesOutside_of_rootsOfUnity σ covers (continuous_lineOf σ level) (hasPolynomials_lineOf σ level art unr)
    (exists_heckeValue_pow (SolubleTowers.PrescribedCharacters.isOfFinOrder_of_isArt level art))

theorem exists_ramified (η : AutomorphicRepresentationsGL.Hecke E) : ∃ S : Finset (Place E), ∀ v, v ∉ S ↔ η.Unr v :=
  ⟨(eventually_cofinite.1 (LocalCoefficients.BaseChangeRankOne.unr_ae η)).toFinset, fun _ => (Set.Finite.mem_toFinset _).not.trans not_not⟩

theorem matches_lineOf (level : SolubleTowers.HasFiniteLevel₅ χ) (art : AutomorphicRepresentationsGL.IsArt χ η) : Matches σ.toRingHom 0 (extendedTrace (lineOf σ χ)) (heckeSystem η) := by
  obtain ⟨S, hS⟩ := exists_ramified η
  exact (matchesOutside_lineOf σ level art (bad := insert ℓ ((discr E).natAbs.primeFactors ∪ S.image (·.residueChar)))
    ⟨by simp, fun hp good dvd => good (by simp [hp, Int.natCast_dvd.1 dvd, discr_ne_zero]),
      fun good mem => good (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem)))⟩ fun v => (hS v).1).matches

theorem exists_matchesOutside_heckeSystem (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Algebra E Ω] (finite : IsOfFinOrder η.χ)
    (covers : HasseWeil.Covers bad ℓ S) (unr : ∀ v ∉ S, η.Unr v) :
    ∃ T : Gal(Ω/ℚ) → PadicAlgCl ℓ, MatchesOutside σ.toRingHom bad 0 T (heckeSystem η) := by
  obtain ⟨χ, level, art⟩ := (SolubleTowers.art E).2.1 η finite
  have : IsAlgClosure E Ω := ⟨‹_›, .tower_top (K := ℚ) E⟩
  have : IsAlgClosure E CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) E⟩
  have e := IsAlgClosure.equiv E Ω CharactersWithLocalConditions.Qb
  exact ⟨_, matchesOutside_of_rootsOfUnity σ covers (ρ := (lineOf σ χ).comp e.autCongr.toMonoidHom)
    ((continuous_lineOf σ level).comp (Euler.continuous_autCongr e)) ((hasPolynomials_lineOf σ level art unr).comp e) (exists_heckeValue_pow finite)⟩

end FontaineMazurTheory.Automorphy.Completion
