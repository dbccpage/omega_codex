import Gln.Results.Clauses.NumberFields.ReciprocityModels.AdicDefs

set_option autoImplicit false

open NumberField Filter Topology RingOfIntegers

noncomputable section
namespace MainClauses.ArithmeticGeometry.Model
variable {K F : Type} [Field K] [Field F] {σ : K ≃+* F} {θ : Gal(AlgebraicClosure K/K) ≃* Gal(AlgebraicClosure F/F)}
  {ℓ r : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem over_symm {J : AlgebraicClosure K ≃+* AlgebraicClosure F} (h : ∀ a, J (algebraMap K _ a) = algebraMap F _ (σ a)) (a) :
    J.symm (algebraMap F _ a) = algebraMap K _ (σ.symm a) := J.injective (by rw [h, J.apply_symm_apply, σ.apply_symm_apply])

def conjugate {J : AlgebraicClosure K ≃+* AlgebraicClosure F} (h : ∀ a, J (algebraMap K _ a) = algebraMap F _ (σ a)) :
    Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F) where
  toFun g := AlgEquiv.ofRingEquiv (f := J.symm.trans (g.toRingEquiv.trans J)) fun x => show J (g (J.symm _)) = _ by
    rw [over_symm h, g.commutes, h, σ.apply_symm_apply]
  map_one' := AlgEquiv.ext fun z => J.apply_symm_apply z
  map_mul' g g' := AlgEquiv.ext fun z => show J (g (g' (J.symm z))) = J (g (J.symm (J (g' (J.symm z))))) by rw [J.symm_apply_apply]

variable (σ) in
theorem exists_transport [CharZero K] [CharZero F] : ∃ θ, IsTransport σ θ := by
  have h := IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure K) (AlgebraicClosure F) σ
  generalize IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure F) σ = J at h
  refine ⟨(conjugate h).toMulEquiv (conjugate (over_symm h)) (MonoidHom.ext fun g => AlgEquiv.ext fun z => ?_) (MonoidHom.ext fun g => AlgEquiv.ext fun z => ?_),
    J, h, fun g z => congrArg (fun y => J (g y)) (J.symm_apply_apply z)⟩
  · show J.symm (J (g (J.symm (J z)))) = g z
    rw [J.symm_apply_apply, J.symm_apply_apply]
  · show J (J.symm (g (J (J.symm z)))) = g z
    rw [J.apply_symm_apply, J.apply_symm_apply]

theorem IsTransport.symm : IsTransport σ θ → IsTransport σ.symm θ.symm := fun ⟨J, h, c⟩ =>
  ⟨J.symm, over_symm h, fun g z => J.injective (by rw [← c, θ.apply_symm_apply, J.apply_symm_apply, J.apply_symm_apply])⟩

theorem IsTransport.continuous : IsTransport σ θ → Continuous θ := fun ⟨J, _, c⟩ => by
  refine continuous_of_continuousAt_one θ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, _, hE⟩ := hs
  let b := Module.finBasis F E
  have near : ∀ᶠ g in 𝓝 (1 : Gal(AlgebraicClosure K/K)), ∀ i, g ∈ MulAction.stabilizer Gal(AlgebraicClosure K/K) (J.symm (b i)) :=
    eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine mem_map.2 (mem_of_superset near fun g hg => hE ((IntermediateField.mem_fixingSubgroup_iff ..).2 fun x hx => ?_))
  have e : (θ g).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i =>
    (congrArg (θ g) (J.apply_symm_apply _).symm).trans ((c g _).trans ((congrArg J (hg i)).trans (J.apply_symm_apply _)))
  exact LinearMap.congr_fun e ⟨x, hx⟩

theorem IsTransport.prime (t : IsTransport σ θ) (𝔮 : Ideal (𝓞 F)) (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) (m : 𝔓.IsMaximal) (o : 𝔓.LiesOver (𝔮.comap (mapRingEquiv σ))) :
    ∃ 𝔔 : Ideal (𝓞 (AlgebraicClosure F)), 𝔔.IsMaximal ∧ 𝔔.LiesOver 𝔮 ∧ ∀ g n, (∀ x, g • x - x ^ n ∈ 𝔓) → ∀ y, θ g • y - y ^ n ∈ 𝔔 := by
  obtain ⟨J, h, c⟩ := t
  refine ⟨𝔓.comap (mapRingEquiv J).symm, inferInstance, ⟨Ideal.ext fun a => ?_⟩, fun g n f y => ?_⟩
  · obtain ⟨a, rfl⟩ := (mapRingEquiv σ).surjective a
    have e : (mapRingEquiv J).symm (algebraMap _ _ (mapRingEquiv σ a)) = algebraMap _ _ a :=
      (RingEquiv.symm_apply_eq _).2 (RingOfIntegers.ext (h a).symm)
    rw [← Ideal.mem_comap, o.over, Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, e]
  · obtain ⟨y, rfl⟩ := (mapRingEquiv J).surjective y
    have e : θ g • mapRingEquiv J y = mapRingEquiv J (g • y) := RingOfIntegers.ext (c g y)
    rw [Ideal.mem_comap, e, ← map_pow, ← map_sub, RingEquiv.symm_apply_apply]
    exact f y

theorem Geometric.move (t : IsTransport σ θ) (h : Geometric ρ) : Geometric (ρ.comp θ.toMonoidHom) := by
  refine ⟨h.continuous.comp t.continuous, (h.ramified.image (Ideal.comap (mapRingEquiv σ))).subset fun 𝔭 ⟨𝔓, m, o, g, i, n⟩ => ?_, fun e => ?_⟩
  · obtain ⟨𝔮, rfl⟩ : ∃ 𝔮 : Ideal (𝓞 F), 𝔮.comap (mapRingEquiv σ) = 𝔭 := ⟨𝔭.comap (mapRingEquiv σ).symm, Ideal.ext fun a => by simp⟩
    obtain ⟨𝔔, m', o', f⟩ := t.prime 𝔮 𝔓 m o
    exact ⟨𝔮, ⟨𝔔, m', o', θ g, fun y => by simpa using f g 1 (fun x => by simpa using i x) y, n⟩, rfl⟩
  · obtain ⟨J, -, c⟩ := t
    refine top_unique ((h.deRham (e.comp J.symm.toRingHom)).ge.trans (Submodule.span_mono fun d hd g s φ a b => hd g (θ s) φ (fun x => ?_) b))
    obtain ⟨x, rfl⟩ := J.surjective x
    show e (J.symm _) = g (e (J.symm _))
    rw [c, J.symm_apply_apply, J.symm_apply_apply, a]

theorem Eigenvalues.move [NumberField K] [NumberField F] (t : IsTransport σ θ) {𝔮 : Ideal (𝓞 F)} {b} (h : Eigenvalues ι ρ 𝔮 b) :
    Eigenvalues ι (ρ.comp θ.toMonoidHom) (𝔮.comap (mapRingEquiv σ)) b := fun 𝔓 m o g f => by
  obtain ⟨𝔔, m', o', f'⟩ := t.prime 𝔮 𝔓 m o
  have q : Ideal.absNorm (𝔮.comap (mapRingEquiv σ)) = Ideal.absNorm 𝔮 :=
    Nat.card_congr (Ideal.quotientEquiv _ _ (mapRingEquiv σ) (Ideal.map_comap_of_surjective _ (mapRingEquiv σ).surjective _).symm).toEquiv
  have e := h 𝔔 m' o' (θ g) (q ▸ f' g _ f)
  rwa [← map_inv] at e

theorem comp_symm : (ρ.comp θ.toMonoidHom).comp θ.symm.toMonoidHom = ρ := MonoidHom.ext fun g => congrArg ρ (θ.apply_symm_apply g)

theorem geometric_iff (t : IsTransport σ θ) : Geometric ρ ↔ Geometric (ρ.comp θ.toMonoidHom) := ⟨.move t, fun h => comp_symm (θ := θ) (ρ := ρ) ▸ h.move t.symm⟩

theorem eigenvalues_iff [NumberField K] [NumberField F] (t : IsTransport σ θ) (𝔮 : Ideal (𝓞 F)) (b) :
    Eigenvalues ι ρ 𝔮 b ↔ Eigenvalues ι (ρ.comp θ.toMonoidHom) (𝔮.comap (mapRingEquiv σ)) b := by
  refine ⟨.move t, fun h => ?_⟩
  have e := h.move t.symm
  rwa [comp_symm, show (𝔮.comap (mapRingEquiv σ)).comap (mapRingEquiv σ.symm) = 𝔮 from
    Ideal.ext fun a => iff_of_eq (congrArg (· ∈ 𝔮) ((mapRingEquiv σ).apply_symm_apply a))] at e

end MainClauses.ArithmeticGeometry.Model
