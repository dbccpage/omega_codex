import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedDescent
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Conjugacy
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.WeilGroup

open PeriodRingTheory Topology Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem exists_generates (x : WeilDeligneTheory.Pt) (mem_iff : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1) : ∃ f Φ,
    Descent.Generates ((CharactersWithLocalConditions.Gal x.k).comap (Periods.restrict e)) {g | Periods.restrict e g ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P} f Φ := by
  have := x.max
  have mem : (ℓ : CharactersWithLocalConditions.Zb) ∈ x.P := (mem_iff _).2 (by simpa using Character.Adic.norm_prime_lt ℓ)
  let 𝔓 : Parameters.PrimeAbove CharactersWithLocalConditions.Qb ⟨ℓ, Fact.out⟩ := ⟨x.P, x.max, mem⟩
  let E : Embedding ℓ 𝔓 := ⟨e, rfl, mem_iff⟩
  have lift {φ} (h : φ ∈ x.W) : ∃ g, Periods.restrict e g = φ := E.exists_restrict_eq ⟨φ, (WeilDeligneTheory.weilGroup_le_loc h).1⟩
  have weil {j g} (h : IsFrobeniusPow x.P ℓ j (Periods.restrict e g)) : IsWeil j g := by
    have := E.isWeil (φ := ⟨_, E.restrict_mem g⟩) h
    rwa [restrict_injective e (E.restrict_lift ⟨_, E.restrict_mem g⟩)] at this
  obtain ⟨f, pos, eq⟩ := WeilGroup.exists_q_eq_pow x mem
  obtain ⟨φ, frob⟩ := WeilDeligneTheory.ex_frob x.k x.P
  obtain ⟨Φ, rfl⟩ := lift (WeilDeligneTheory.mem_weilGroup_of_isFrob frob)
  refine ⟨f, Φ⁻¹, pos, inv_mem frob.1, weil fun z => by rw [map_inv, inv_inv, ← eq]; exact frob.2 z,
    fun g h => ⟨h.2, weil (isFrobeniusPow_zero.2 h.1), ?_⟩, fun K near one inertia g h => ?_⟩
  · rw [Set.mem_setOf_eq, map_mul, map_mul, inv_inv, map_inv]
    exact WeilDeligneTheory.conj_II' (WeilDeligneTheory.frob_loc frob) h
  rw [((continuous_restrict e).isClosedEmbedding (restrict_injective e)).isInducing.nhds_eq_comap, map_one, eventually_comap] at near
  obtain ⟨L, finite, le⟩ := (krullTopology_mem_nhds_one_iff ..).1 near
  obtain ⟨w, hw, close⟩ := WeilDeligneTheory.exists_mem_weilGroup_inv_mul_mem_gal (k := x.k) (P := x.P) L (g := Periods.restrict e g) ⟨E.restrict_mem g, h⟩
  obtain ⟨w, rfl⟩ := lift hw
  have a : w⁻¹ * g ∈ K := le close _ (by rw [map_mul, map_inv])
  have b : (Φ ^ WeilDeligneTheory.deg x.k x.P (Periods.restrict e w))⁻¹ * w ∈ K := inertia _ (by
    rw [Set.mem_setOf_eq, map_mul, map_inv, map_zpow]; exact WeilDeligneTheory.frob_dec frob hw)
  exact (mul_mem_cancel_left (inv_mem ((mul_mem_cancel_left (inv_mem (zpow_mem (inv_mem_iff.1 one) _))).1 b))).1 a

set_option maxHeartbeats 400000 in
theorem exists_generates_top {P : Ideal CharactersWithLocalConditions.Zb} (max : P.IsMaximal) (mem_iff : ∀ z : CharactersWithLocalConditions.Zb, z ∈ P ↔ ‖e z‖ < 1) :
    ∃ I f Φ, Descent.Generates (ℓ := ℓ) ⊤ I f Φ := by
  obtain ⟨x, hk, hP⟩ : ∃ x : WeilDeligneTheory.Pt, x.k = ⊥ ∧ x.P = P := ⟨WeilDeligneTheory.ptP ⊥ inferInstance P max, rfl, rfl⟩
  subst hP
  obtain ⟨f, Φ, G⟩ := exists_generates x mem_iff
  have all : CharactersWithLocalConditions.Gal x.k = ⊤ := by rw [hk]; exact IntermediateField.fixingSubgroup_bot
  rw [all, Subgroup.comap_top] at G
  exact ⟨_, f, Φ, G⟩

end ReciprocityAllWeights.LocalGlobalCompatibility
