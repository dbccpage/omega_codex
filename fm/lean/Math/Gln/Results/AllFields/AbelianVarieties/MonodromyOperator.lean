import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll
import Gln.Reciprocity.FontaineMazur.Traces.Galois.BaseField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Topology NumberField IsDedekindDomain ReciprocityAllWeights.LocalGlobalCompatibility FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.AbelGeometry.Local

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {v : HeightOneSpectrum (𝓞 F)}
  {V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r}

theorem eventually_conj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {p : G → Prop} (h : ∀ᶠ g in 𝓝 1, p g) :
    ∀ᶠ g in 𝓝 1, ∀ γ, p (γ⁻¹ * g * γ) := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun g γ : G => p (γ⁻¹ * g * γ)) fun γ _ =>
    (((continuous_snd.inv.mul continuous_fst).mul continuous_snd).tendsto' ((1 : G), γ) 1 (by simp)).eventually h
  exact this.mono fun g k γ => k γ trivial

theorem monodromy_chosen (hV : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V) :
    V.N = 0 ↔ ∀ᶠ g : Gal(CharactersWithLocalConditions.Qb/F) in 𝓝 1, (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ∈ (WeilDeligneTheory.ptV F v).P) → R g = 1 := by
  have a := WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV F v) hV
  have emb : IsOpenEmbedding fun g : Gal(CharactersWithLocalConditions.Qb/F) => (g.restrictScalars ℚ : CharactersWithLocalConditions.G) := FontaineMazurTheory.Traces.Galois.isOpenEmbedding_inclusion CharactersWithLocalConditions.Qb F
  have nhds : map (fun g : Gal(CharactersWithLocalConditions.Qb/F) => (g.restrictScalars ℚ : CharactersWithLocalConditions.G)) (𝓝 1) = 𝓝 1 := emb.map_nhds_eq 1
  refine ⟨fun zero => ?_, fun h => ?_⟩
  · obtain ⟨N, fin, small⟩ := V.smooth
    have near : ∀ᶠ s in 𝓝 (1 : CharactersWithLocalConditions.G), s ∈ CharactersWithLocalConditions.Gal N := N.fixingSubgroup_isOpen.mem_nhds (one_mem _)
    rw [← nhds, eventually_map] at near
    refine near.mono fun g m hg => ?_
    have mem : g.restrictScalars ℚ ∈ WeilDeligneTheory.LocalInertiaGroup F (WeilDeligneTheory.ptV F v).P := ⟨hg, restrict_mem g⟩
    exact Units.ext ((matrixOf_restrict g).symm.trans ((AutomorphicRepresentationsGL.Wf.eq_N0 a zero ⟨_, (WeilDeligneTheory.weil.le (WeilDeligneTheory.ptV F v)).1 mem⟩).trans (small _ mem m)))
  have near : ∀ᶠ s in 𝓝 (1 : CharactersWithLocalConditions.G), s ∈ WeilDeligneTheory.LocalInertiaGroup F (WeilDeligneTheory.ptV F v).P → matrixOf R s = 1 := by
    rw [← nhds, eventually_map]
    exact h.mono fun g k mem => by rw [matrixOf_restrict, k mem.1, Units.val_one]
  obtain ⟨E, _, sub⟩ := (krullTopology_mem_nhds_one_iff ℚ CharactersWithLocalConditions.Qb _).1 near
  obtain ⟨t, N, _, exp, ne⟩ := a.t
  obtain ⟨s, mem, fix, z⟩ := ne (E ⊔ N) inferInstance
  have e := (exp s mem (IntermediateField.fixingSubgroup_le le_sup_right fix)).symm.trans (sub (IntermediateField.fixingSubgroup_le le_sup_left fix) mem)
  exact (smul_eq_zero_iff_right z).1 (WeilDeligneTheory.exp_inj (V.nil.smul _) .zero (e.trans IsNilpotent.exp_zero.symm))

theorem monodromy_iff (hV : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V) : V.N = 0 ↔ ∀ᶠ g : Gal(CharactersWithLocalConditions.Qb/F) in 𝓝 1,
    ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F) → R g = 1 := by
  have : IsGalois F CharactersWithLocalConditions.Qb := .tower_top_of_isGalois ℚ F CharactersWithLocalConditions.Qb
  rw [monodromy_chosen hV]
  refine ⟨fun h => (eventually_conj h).mono fun g k 𝔓 max lies hg => ?_, fun h => h.mono fun g k hg => k _ (WeilDeligneTheory.ptV F v).max ⟨(WeilDeligneTheory.ptV F v).ov.symm⟩ hg⟩
  obtain ⟨γ, hγ⟩ := exists_move max lies
  have := k γ fun x => (hγ _).1 (by rw [smul_sub, mul_smul, mul_smul, smul_inv_smul]; exact hg (γ • x))
  rwa [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at this

end MainClauses.ArithmeticGeometry.AbelGeometry.Local
