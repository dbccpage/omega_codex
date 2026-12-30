import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory.Automorphy.CMFields

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

omit [NumberField F] in
theorem exists_restrict {s : CharactersWithLocalConditions.G} (h : s ∈ CharactersWithLocalConditions.Gal F) : ∃ g : Gal(CharactersWithLocalConditions.Qb/F), g.restrictScalars ℚ = s :=
  ⟨AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun a => h a, rfl⟩

omit [NumberField F] in
theorem restrict_mem (g : Gal(CharactersWithLocalConditions.Qb/F)) : g.restrictScalars ℚ ∈ CharactersWithLocalConditions.Gal F := fun a => g.commutes a

omit [NumberField F] in
theorem matrixOf_restrict (g : Gal(CharactersWithLocalConditions.Qb/F)) : matrixOf R (g.restrictScalars ℚ) = (R g).val :=
  (AlgEquiv.restrictScalars_injective ℚ).extend_apply _ _ g

theorem exists_move {𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb)} (max : 𝔓.IsMaximal) (lies : 𝔓.LiesOver v.asIdeal) :
    ∃ γ : Gal(CharactersWithLocalConditions.Qb/F), ∀ x : 𝓞 CharactersWithLocalConditions.Qb, γ • x ∈ 𝔓 ↔ x ∈ (WeilDeligneTheory.ptV F v).P := by
  obtain ⟨mem, eq⟩ := WeilDeligneTheory.weil.mv (WeilDeligneTheory.ptV F v) ⟨F, inferInstance, v, 𝔓, max, lies.over.symm⟩ le_rfl lies.over.symm
  obtain ⟨γ, hγ⟩ := exists_restrict mem
  rw [← hγ] at eq
  refine ⟨γ, fun x => ?_⟩
  rw [show 𝔓 = _ from eq]
  exact Ideal.smul_mem_pointwise_smul_iff (a := γ.restrictScalars ℚ)

theorem isUnramifiedWeilDeligne_iff_chosen (hV : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V) :
    IsUnramifiedWeilDeligne V ↔ ∀ g : Gal(CharactersWithLocalConditions.Qb/F), (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ∈ (WeilDeligneTheory.ptV F v).P) → R g = 1 := by
  have a := WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV F v) hV
  refine ⟨fun u g hg => ?_, fun h => ?_⟩
  · have mem : g.restrictScalars ℚ ∈ WeilDeligneTheory.LocalInertiaGroup F (WeilDeligneTheory.ptV F v).P := ⟨hg, restrict_mem g⟩
    exact Units.ext ((matrixOf_restrict g).symm.trans ((AutomorphicRepresentationsGL.Wf.eq_N0 a u.1 ⟨_, (WeilDeligneTheory.weil.le (WeilDeligneTheory.ptV F v)).1 mem⟩).trans (u.2 _ mem)))
  have one (s) (mem : s ∈ WeilDeligneTheory.LocalInertiaGroup F (WeilDeligneTheory.ptV F v).P) : matrixOf R s = 1 := by
    obtain ⟨g, rfl⟩ := exists_restrict mem.2
    rw [matrixOf_restrict, h g mem.1, Units.val_one]
  have zero := AutomorphicRepresentationsGL.Wf.N0_of a one_ne_zero fun s mem => (pow_one _).trans (one s mem)
  exact ⟨zero, fun g mem => (AutomorphicRepresentationsGL.Wf.eq_N0 a zero g).symm.trans (one _ mem)⟩

theorem isUnramifiedWeilDeligne_iff (_away : (ℓ : 𝓞 F) ∉ v.asIdeal) (hV : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V) {𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb)}
    (max : 𝔓.IsMaximal) (lies : 𝔓.LiesOver v.asIdeal) : IsUnramifiedWeilDeligne V ↔ ∀ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F), R g = 1 := by
  obtain ⟨γ, hγ⟩ := exists_move max lies
  rw [isUnramifiedWeilDeligne_iff_chosen hV]
  refine ⟨fun h g hg => ?_, fun h g hg => ?_⟩
  · have := h (γ⁻¹ * g * γ) fun x => (hγ _).1 (by rw [smul_sub, mul_smul, mul_smul, smul_inv_smul]; exact hg (γ • x))
    rwa [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at this
  · have := h (γ * g * γ⁻¹) fun x => by
      have k := (hγ _).2 (hg (γ⁻¹ • x))
      rw [smul_sub, smul_inv_smul, ← mul_smul, ← mul_smul] at k
      exact k
    rwa [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at this

theorem exists_charpoly_eq (hV : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V) (u : IsUnramifiedWeilDeligne V) {𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb)}
    (max : 𝔓.IsMaximal) (lies : 𝔓.LiesOver v.asIdeal) {g : Gal(CharactersWithLocalConditions.Qb/F)} (frob : ∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) :
    ∃ Φ : (WeilDeligneTheory.ptV F v).W, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 ∧ (R g⁻¹).val.charpoly = (V.ρ Φ).charpoly := by
  obtain ⟨γ, hγ⟩ := exists_move max lies
  have moved (x : 𝓞 CharactersWithLocalConditions.Qb) : (γ⁻¹ * g * γ) • x - x ^ Ideal.absNorm v.asIdeal ∈ (WeilDeligneTheory.ptV F v).P :=
    (hγ _).1 (by rw [smul_sub, mul_smul, mul_smul, smul_inv_smul, smul_pow']; exact frob (γ • x))
  have isFrob : CharactersWithLocalConditions.IsFrob F (WeilDeligneTheory.ptV F v).P ((γ⁻¹ * g * γ).restrictScalars ℚ) := ⟨restrict_mem _, fun x => by
    rw [show (WeilDeligneTheory.ptV F v).P.under (𝓞 F) = v.asIdeal from (WeilDeligneTheory.ptV F v).ov]
    exact moved x⟩
  have := (WeilDeligneTheory.ptV F v).max
  refine ⟨⟨_, inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob isFrob)⟩, (WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob isFrob)).trans (congrArg _ (WeilDeligneTheory.deg_frob isFrob)), ?_⟩
  rw [← AutomorphicRepresentationsGL.Wf.eq_N0 (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV F v) hV) u.1]
  refine .trans ?_ (congrArg Matrix.charpoly (matrixOf_restrict (γ⁻¹ * g * γ)⁻¹).symm)
  rw [show (γ⁻¹ * g * γ)⁻¹ = γ⁻¹ * (g⁻¹ * γ) by group, map_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, ← map_mul,
    mul_inv_cancel_right]

end ReciprocityAllWeights.LocalGlobalCompatibility
