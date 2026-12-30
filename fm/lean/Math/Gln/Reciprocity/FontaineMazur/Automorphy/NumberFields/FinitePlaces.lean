import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Tempered
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.AwayFromEll
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Main

open Filter Topology
open NumberField hiding Place
open scoped Pointwise

open private exists_weight_le from Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.AwayFromEll

namespace FontaineMazurTheory.InducesExactly

open Character Character.Euler Traces.Galois Automorphy Automorphy.Completion Automorphy.Parameters Automorphy.CMFields Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F} [Correspondence]
  (hF : InducesExactly F)

include hF

theorem parameterTrace_eq_of_twists (h : IsAttached σ.toRingHom w τ π) {p : Nat.Primes} {j : ℕ}
    {t : CharactersWithLocalConditions.G ⧸ galois F → (chosen p).group → PadicAlgCl ℓ} (cont : ∀ y, ContinuousOn (t y) {φ | HasDegree j φ})
    (twists : ∀ χ, IsFiniteCharacter (galois F) χ → (∃ bad, IsArithmetic bad (galois F) w (χ * τ)) →
      ∀ P, Belongs σ.toRingHom cuspidal w (ind (galois F) (χ * τ)) P → ∀ φ, HasDegree j φ →
      P.trace p j φ = σ (∑ᶠ y : CharactersWithLocalConditions.G ⧸ galois F, χ (y.out⁻¹ * φ * y.out) * t y φ) / (√(p : ℕ) : ℝ) ^ (j * w))
    {x : CharactersWithLocalConditions.G} {v : Place F} (carries : Carries p x v) {φ : (chosen p).group} (deg : HasDegree j φ) (mem : x⁻¹ * φ * x ∈ galois F) :
    WeilDeligneTheory.chP _ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) (x⁻¹ * φ * x) = σ (t x φ) / (√(p : ℕ) : ℝ) ^ (j * w) := by
  obtain ⟨bad, ar⟩ := h.choose_spec.1.1
  have := ar.finiteIndex
  let _ := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ galois F)
  have lift (y : CharactersWithLocalConditions.G ⧸ galois F) : ∃ (s : CharactersWithLocalConditions.G) (u : Place F), s = y ∧ Carries p s u ∧ (x = y → s = x ∧ u = v) := by
    by_cases e : x = y
    · exact ⟨x, v, e, carries, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨s, u, k, c⟩ := exists_carries p y
      exact ⟨s, u, k, c, fun k => (e k).elim⟩
  choose s u lifts moves own using lift
  have scale : ((√(p : ℕ) : ℝ) : ℂ) ^ (j * w) ≠ 0 := by simp [p.2.ne_zero]
  have key := Independence.mul_eq_zero_of_separates (X := {φ : (chosen p).group // HasDegree j φ}) (z := (x : CharactersWithLocalConditions.G ⧸ galois F))
    (C := (fun (χ : CharactersWithLocalConditions.G → PadicAlgCl ℓ) y φ => χ ((s y)⁻¹ * φ.1 * s y)) '' {χ | IsFiniteCharacter (galois F) χ})
    (δ := fun y φ => σ.symm (WeilDeligneTheory.chP _ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin (u y)) ((s y)⁻¹ * φ.1 * s y) * (√(p : ℕ) : ℝ) ^ (j * w)) - t y φ.1)
    ?_ ?_ ?_ ?_ ?_ _ ⟨_, Independence.trivial ar.isOpen, rfl⟩ ⟨φ, deg⟩
  · dsimp only at key
    rw [(own x rfl).1, (own x rfl).2, Set.indicator_of_mem mem, Pi.one_apply, one_mul, sub_eq_zero, σ.symm_apply_eq] at key
    exact eq_div_of_mul_eq scale key
  · rintro _ ⟨χ, hχ, rfl⟩ _ ⟨χ', hχ', rfl⟩
    exact ⟨_, Independence.product hχ hχ', rfl⟩
  · rintro _ ⟨χ, hχ, rfl⟩ y
    exact (Independence.isLocallyConstant hχ).continuous.comp (by fun_prop)
  · rintro y ne _ ⟨χ, hχ, rfl⟩ ψ nonzero
    rw [nhds_induced Subtype.val ψ, nhds_induced Subtype.val ψ.1, comap_comap, frequently_comap, frequently_iff]
    intro V hV
    obtain ⟨ψ', deg, near, χ, hχ, differ⟩ := exists_near_character_ne ar.isOpen (y := s y) (moves x)
      (by rw [← QuotientGroup.eq, lifts, lifts]; exact ne.symm) ψ.2 ((Independence.ne_zero_iff hχ).1 nonzero) hV
    exact ⟨_, near, ⟨ψ', deg⟩, rfl, _, ⟨_, Independence.map hχ σ.symm.toRingHom, rfl⟩, σ.symm.injective.ne differ⟩
  · refine ((IsLocallyConstant.iff_eventually_eq _).2 fun ψ => ?_).continuous.sub (cont x).restrict
    exact (continuousAt_subtype_val.eventually ((moves x).eventually_parameterTrace_eq ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin (u x)) ψ.2)).mono fun ψ' e => by rw [e ψ'.2]
  rintro _ ⟨χ, hχ, rfl⟩ ψ
  obtain ⟨π', h', twist⟩ := h.exists_twist hχ
  obtain ⟨family, P, induced, writes, belongs⟩ := hF.exists_induction h'
  have e := twists χ hχ h'.choose_spec.1.1 P belongs ψ.1 ψ.2
  rw [writes.trace_eq ψ.2, induced.1, parameterTrace_induced_eq_finsum_mackey _ lifts moves ψ.2, eq_div_iff scale, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_mul, map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
  refine σ.injective ((map_sum ..).trans (.trans (Finset.sum_congr rfl fun y _ => ?_) (e.trans σ.map_zero.symm)))
  rw [twist.finite, Independence.conj_eq hχ (y.out_eq.trans (lifts y).symm), map_mul, map_sub, σ.apply_symm_apply, map_mul, Pi.mul_apply,
    Function.comp_apply]
  ring

variable [Borrowed] [Inputs.EllipticCurves] [Modularity] {v : Place F} {ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem parameterTrace_eq_away_from_ell (h : IsAttached σ.toRingHom w τ π) (ne : v.residueChar ≠ ℓ) {g : CharactersWithLocalConditions.G}
    (mem : g ∈ (WeilDeligneTheory.ptV F v).W) (neg : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g < 0) :
    WeilDeligneTheory.chP _ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) g = σ (τ g) * WeilDeligneTheory.nrm F (WeilDeligneTheory.ptV F v).P (w / 2) g := by
  obtain ⟨bad, ar⟩ := h.choose_spec.1.1
  obtain ⟨x, carries⟩ := exists_carries_place v
  obtain ⟨j, φ, pos, deg, rfl, -, norm⟩ := carries.exists_degree mem neg
  obtain ⟨k, out⟩ := QuotientGroup.mk_out_eq_mul (galois F) x
  rw [norm, hF.parameterTrace_eq_of_twists h (t := fun y φ => τ (y.out⁻¹ * φ.val * y.out)) (fun y => (ar.continuous.comp (by fun_prop)).continuousOn)
    (fun χ _ ⟨_, ar⟩ P belongs φ deg => trace_eq_of_belongs (isComplete _) ar.induce belongs ne pos deg) carries deg
    ((galois_eq F).ge ((WeilDeligneTheory.weil.le _).2 mem).2), out, ← ar.isTrace.conj _ k.2 (x⁻¹ * φ * x)]
  simp only [mul_inv_rev, mul_assoc, div_eq_mul_inv]

theorem matchesAway (h : IsAttached σ.toRingHom w (extendedTrace ρ) π)
    (cont : Continuous ρ) (ne : v.residueChar ≠ ℓ) : MatchesAway σ.toRingHom ρ w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) := by
  obtain ⟨bad, ar⟩ := h.choose_spec.1.1
  refine ⟨exists_isWeilDeligne_of_ne_residueChar cont ne, fun V hV => isParameterOf_of_bound σ V ((hF.tempered h).1 v) w (fun g neg => ?_) (exists_weight_le ar ne hV)⟩
  obtain ⟨c, eq⟩ := hV.awd.w g
  obtain ⟨a, ha⟩ := (galois_eq F).ge ((WeilDeligneTheory.weil.le _).2 g.2).2
  have trace : extendedTrace ρ g.val = (matrixOf ρ g.val).trace := by rw [← ha, Above.matrixOf_inclusion, extendedTrace_inclusion]
  rw [hF.parameterTrace_eq_away_from_ell h ne g.2 neg, trace, eq, WeilDeligneTheory.trace_exp (V.rel g) (fun e => ?_) V.nil]
  · rfl
  exact (zpow_lt_one_of_neg₀ (a := ((WeilDeligneTheory.ptV F v).q : ℚ)) (mod_cast (WeilDeligneTheory.weil.phi _).2.2.1) neg).ne
    (Rat.cast_injective (α := PadicAlgCl ℓ) (by simpa using e))

open Above in
set_option synthInstance.maxHeartbeats 200000 in
theorem matchesAbove (h : IsAttached σ.toRingHom w (extendedTrace ρ) π) (cont : Continuous ρ)
    (deRham : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ) (eq : v.residueChar = ℓ) : MatchesAbove σ.toRingHom ρ w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) := by
  rw [extendedTrace_eq_trace] at h
  obtain ⟨bad, ar⟩ := h.choose_spec.1.1
  have := ar.finiteIndex
  have := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ galois F)
  have := Classical.decEq (CharactersWithLocalConditions.G ⧸ galois F)
  have hM := isExtended_matrixOf ρ
  have le := (galois_eq F).ge
  have a : AtEll.IsAdmissible hM.induced := fun y z => entry_mem (f := (matrixOf ρ · y.2 z.2)) cont deRham
    (fun g => congrFun₂ (matrixOf_inclusion ρ g) _ _) (fun g no => congrFun₂ (hM.zero g no) _ _) y.1.out⁻¹ z.1.out
  refine ⟨exists_isFontaine _ ?_ a (hM.onto_mul_into 1) (fun g m => hM.onto_mul_induced (le m)) fun g m => ?_, fun V hV => ?_⟩
  · exact map_natCast (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb) ℓ ▸ (WeilDeligneTheory.ptV F v).ov.ge ((Completion.natCast_mem_iff v ℓ).2 eq.dvd)
  · have := hM.induced_mul_into (x := 1) (g := g)
    rw [inv_one, one_mul, mul_one] at this
    exact this (le m)
  obtain ⟨x, carries⟩ := exists_carries_place v
  obtain ⟨E, frame, block⟩ := hM.exists_block (v := WeilDeligneTheory.ptV F v) ar.isOpen le a (hM.trace_induced ▸ ar.induce) hV carries eq
  refine isParameterOf_of_bound σ V ((hF.tempered h).1 v) w (fun g neg => ?_) ((exists_deg_neg _).imp fun g neg => ⟨neg, ?_⟩)
  all_goals obtain ⟨j, φ, pos, deg, same, size, norm⟩ := carries.exists_degree g.2 neg
  · have key := hF.parameterTrace_eq_of_twists h (t := fun y φ => partialTrace frame (projector _ (Fin r) y) j (E.lift φ))
      (fun y => ((continuous_partialTrace frame _ j).comp E.continuous_lift).continuousOn)
      (fun χ hχ ⟨_, twisted⟩ P belongs φ deg => hM.trace_twist ar.isOpen (isComplete _) E a frame hχ twisted belongs pos deg)
      carries deg (same ▸ mem_galois_of_mem_weil g.2)
    rwa [(block g j φ pos deg same).1, same, div_eq_mul_inv, ← norm] at key
  · have key := (block g j φ pos deg same).2 σ.toRingHom
    rwa [← size] at key

end FontaineMazurTheory.InducesExactly
