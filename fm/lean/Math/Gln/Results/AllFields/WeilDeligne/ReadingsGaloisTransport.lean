import Mathlib

set_option autoImplicit false

open Filter Topology

noncomputable section
namespace MainClauses.ArithmeticGeometry.Place.LocalGaloisReading

section
variable {K F Ω Ω' : Type} [Field K] [Field F] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra F Ω']

theorem conjugate (J : Ω' ≃+* Ω) (s : Gal(Ω/K)) (h : ∀ a, s (J (algebraMap F _ a)) = J (algebraMap F _ a)) : ∃ g : Gal(Ω'/F), ∀ z, J (g z) = s (J z) :=
  ⟨.ofRingEquiv (f := J.trans (s.toRingEquiv.trans J.symm)) fun a => J.symm_apply_eq.2 (h a), fun _ => J.apply_symm_apply _⟩

theorem exists_hom [Algebra.IsIntegral K Ω] (j : Ω' →+* Ω) (h : ∀ s : Gal(Ω/K), ∃ g : Gal(Ω'/F), ∀ z, j (g z) = s (j z)) :
    ∃ φ : Gal(Ω/K) →* Gal(Ω'/F), Continuous φ ∧ ∀ s z, j (φ s z) = s (j z) := by
  choose g c using h
  let φ := MonoidHom.mk' g fun a b => AlgEquiv.ext fun z => j.injective (by rw [c, AlgEquiv.mul_apply, AlgEquiv.mul_apply, c, c])
  refine ⟨φ, continuous_of_continuousAt_one φ fun U hU => ?_, c⟩
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, _, hE⟩ := hU
  let b := Module.finBasis F E
  have near : ∀ᶠ s in 𝓝 (1 : Gal(Ω/K)), ∀ i, s ∈ MulAction.stabilizer Gal(Ω/K) (j (b i)) :=
    eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine mem_map.2 (mem_of_superset near fun s hs => hE ((IntermediateField.mem_fixingSubgroup_iff ..).2 fun x hx => ?_))
  have e : (g s).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i => j.injective ((c s _).trans (hs i))
  exact LinearMap.congr_fun e ⟨x, hx⟩

theorem exists_equiv [Algebra.IsIntegral K Ω] {σ : K ≃+* F} (J : Ω ≃+* Ω') (h : ∀ a, J (algebraMap K _ a) = algebraMap F _ (σ a)) :
    ∃ θ : Gal(Ω/K) ≃* Gal(Ω'/F), ∀ g z, θ g (J z) = J (g z) := by
  obtain ⟨φ, -, c⟩ := exists_hom (K := K) (F := F) J.symm.toRingHom fun s => conjugate J.symm s
    (σ.surjective.forall.2 fun a => by rw [← h, J.symm_apply_apply, s.commutes])
  have c (g z) : φ g (J z) = J (g z) := J.symm_apply_eq.1 ((c g _).trans (congrArg g (J.symm_apply_apply z)))
  refine ⟨.ofBijective φ ⟨fun a b e => AlgEquiv.ext fun z => J.injective (by rw [← c, e, c]), fun s => ?_⟩, c⟩
  obtain ⟨g, e⟩ := conjugate (F := K) J s fun a => by rw [h, s.commutes]
  exact ⟨g, AlgEquiv.ext (J.surjective.forall.2 fun z => by rw [c, e])⟩
end

theorem norm_lt_one_iff {K L B : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedField L] [NormedAlgebra K L] [Algebra.IsIntegral K L] [NormedField B]
    (f : L →+* B) (hf : Continuous fun a : K => f (algebraMap K L a)) (w : L) : ‖f w‖ < 1 ↔ ‖w‖ < 1 := by
  have small (w : L) (h : ‖w‖ < 1) : ‖f w‖ < 1 := by
    let := (f.comp (algebraMap K L)).toAlgebra
    have : ContinuousSMul K B := ⟨(hf.comp continuous_fst).mul continuous_snd⟩
    let S := (Algebra.adjoin K {w}).toSubmodule
    have : FiniteDimensional K S := .of_fg (Algebra.IsIntegral.isIntegral w).fg_adjoin_singleton
    let φ := (⟨f, fun _ => rfl⟩ : L →ₐ[K] B).toLinearMap.domRestrict S
    have t : Tendsto (fun n : ℕ => (⟨w ^ n, pow_mem (Algebra.self_mem_adjoin_singleton K w) n⟩ : S)) atTop (𝓝 0) :=
      tendsto_subtype_rng.2 (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h)
    exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1
      (((φ.continuous_of_finiteDimensional.tendsto' 0 0 φ.map_zero).comp t).congr fun n => f.map_pow w n)
  refine ⟨fun h => not_le.1 fun big => ?_, small w⟩
  obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := K)
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).const_mul (f (algebraMap K L a))).norm.eventually_lt_const (by simp : _ < (1 : ℝ))).exists
  have one : 1 < ‖algebraMap K L a * w ^ n‖ := by
    rw [norm_mul, norm_pow, norm_algebraMap']
    exact one_lt_mul_of_lt_of_le ha (one_le_pow₀ big)
  have := small _ ((norm_inv _).trans_lt (inv_lt_one_of_one_lt₀ one))
  rw [map_inv₀, norm_inv, inv_lt_one₀ (norm_pos_iff.2 ((map_ne_zero f).2 (norm_pos_iff.1 (one_pos.trans one)))), map_mul, map_pow] at this
  exact this.not_gt hn

theorem exists_closure {K L : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedField L] (Ω : Type) [NormedField Ω] [NormedAlgebra K Ω] [IsAlgClosure K Ω]
    (j : K →+* L) (cont : Continuous j) (fin : j.Finite) : ∃ (b : AlgebraicClosure L ≃+* Ω) (E : IntermediateField K Ω),
      Continuous (fun a : L => b (algebraMap _ _ a)) ∧ ∀ y, y ∈ E ↔ ∃ a : L, b (algebraMap _ _ a) = y := by
  let := j.toAlgebra
  have : Module.Finite K L := fin
  have : ContinuousSMul K L := ⟨(cont.comp continuous_fst).mul continuous_snd⟩
  let b := IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) Ω
  let f := b.toAlgHom.comp (IsScalarTower.toAlgHom K L _)
  exact ⟨b.toRingEquiv, f.fieldRange, f.toLinearMap.continuous_of_finiteDimensional, fun _ => Iff.rfl⟩

end MainClauses.ArithmeticGeometry.Place.LocalGaloisReading
