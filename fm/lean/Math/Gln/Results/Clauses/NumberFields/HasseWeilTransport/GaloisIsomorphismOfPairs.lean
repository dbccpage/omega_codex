import Gln.Results.Clauses.LFunctions.Poles.Statement
import Gln.Results.Clauses.EtaleCohomology.Automorphy.Statement
import Gln.Reciprocity.FontaineMazur.SatoTate.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistLemmas

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Topology RingOfIntegers Polynomial FontaineMazurTheory.SatoTate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Field.Galois
open AutomorphicRepresentationsGL (plE)
variable {K F Ω Ω' : Type} [Field K] [Field F] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra F Ω']

def Along (σ : K ≃+* F) (θ : Gal(Ω/K) ≃* Gal(Ω'/F)) : Prop :=
  ∃ J : Ω ≃+* Ω', (∀ a, J (algebraMap K _ a) = algebraMap F _ (σ a)) ∧ ∀ g z, θ g (J z) = J (g z)

def Paired (θ : Gal(Ω/K) ≃* Gal(Ω'/F)) (𝔓 : Ideal (𝓞 Ω')) (𝔔 : Ideal (𝓞 Ω)) : Prop :=
  ∀ g (n : ℕ), (∀ x, θ g • x - x ^ n ∈ 𝔓) ↔ ∀ y, g • y - y ^ n ∈ 𝔔

variable {σ : K ≃+* F} {θ : Gal(Ω/K) ≃* Gal(Ω'/F)} {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(Ω'/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {𝔓 : Ideal (𝓞 Ω')} {𝔔 : Ideal (𝓞 Ω)}

theorem Along.symm : Along σ θ → Along σ.symm θ.symm := fun ⟨J, h, c⟩ =>
  ⟨J.symm, fun a => J.injective (by rw [h, J.apply_symm_apply, σ.apply_symm_apply]),
    fun g z => J.injective (by rw [← c, θ.apply_symm_apply, J.apply_symm_apply, J.apply_symm_apply])⟩

theorem Along.continuous [Algebra.IsIntegral K Ω] : Along σ θ → Continuous θ := fun ⟨J, _, c⟩ => by
  refine continuous_of_continuousAt_one θ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, _, hE⟩ := hs
  let b := Module.finBasis F E
  have near : ∀ᶠ g in 𝓝 (1 : Gal(Ω/K)), ∀ i, g ∈ MulAction.stabilizer Gal(Ω/K) (J.symm (b i)) :=
    eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine mem_map.2 (mem_of_superset near fun g hg => hE ((IntermediateField.mem_fixingSubgroup_iff ..).2 fun x hx => ?_))
  have e : (θ g).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i =>
    (congrArg (θ g) (J.apply_symm_apply _).symm).trans ((c g _).trans ((congrArg J (hg i)).trans (J.apply_symm_apply _)))
  exact LinearMap.congr_fun e ⟨x, hx⟩

theorem Along.continuous_iff [Algebra.IsIntegral K Ω] [Algebra.IsIntegral F Ω'] (t : Along σ θ) : Continuous ρ ↔ Continuous (ρ.comp θ.toMonoidHom) :=
  ⟨fun h => h.comp t.continuous, fun h => (h.comp t.symm.continuous).congr fun g => congrArg ρ (θ.apply_symm_apply g)⟩

theorem Along.cyclotomic [CharZero Ω] [CharZero Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω'] (t : Along σ θ) (g) :
    cyclotomicCharacter Ω' ℓ (θ g).toRingEquiv = cyclotomicCharacter Ω ℓ g.toRingEquiv := by
  obtain ⟨J, -, c⟩ := t
  exact (ReciprocityAllWeights.LocalGlobalCompatibility.Twist.cyclotomic_congr ℓ J.toRingHom fun x => (c g x).symm).symm

theorem Along.prime (t : Along σ θ) {𝔭 : Ideal (𝓞 F)} {𝔮 : Ideal (𝓞 K)} (e : ∀ a, a ∈ 𝔮 ↔ mapRingEquiv σ a ∈ 𝔭) (m : 𝔓.IsMaximal) (o : 𝔓.LiesOver 𝔭) :
    ∃ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal ∧ 𝔔.LiesOver 𝔮 ∧ Paired θ 𝔓 𝔔 := by
  obtain ⟨J, h, c⟩ := t
  refine ⟨𝔓.comap (mapRingEquiv J), inferInstance, ⟨Ideal.ext fun a => ?_⟩, fun g n => (mapRingEquiv J).surjective.forall.trans (forall_congr' fun y => ?_)⟩
  · have e' : mapRingEquiv J (algebraMap _ _ a) = algebraMap _ _ (mapRingEquiv σ a) := RingOfIntegers.ext (h a)
    rw [e, o.over, Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, e']
  · have e' : θ g • mapRingEquiv J y = mapRingEquiv J (g • y) := RingOfIntegers.ext (c g y)
    rw [Ideal.mem_comap, e', ← map_pow, ← map_sub]

theorem Paired.of_symm (h : Paired θ.symm 𝔔 𝔓) : Paired θ 𝔓 𝔔 := fun g n => by rw [← h (θ g) n, θ.symm_apply_apply]

theorem Paired.inertia (h : Paired θ 𝔓 𝔔) (g) : θ g ∈ 𝔓.inertia Gal(Ω'/F) ↔ g ∈ 𝔔.inertia Gal(Ω/K) := by
  simpa only [Ideal.mem_inertia, pow_one] using h g 1

theorem Paired.forall_inertia (h : Paired θ 𝔓 𝔔) (P : GL (Fin r) (PadicAlgCl ℓ) → Prop) :
    (∀ g ∈ 𝔓.inertia Gal(Ω'/F), P (ρ g)) ↔ ∀ g ∈ 𝔔.inertia Gal(Ω/K), P (ρ.comp θ.toMonoidHom g) :=
  θ.surjective.forall.trans (forall_congr' fun g => imp_congr (h.inertia g) Iff.rfl)

theorem Paired.fixedVectors (h : Paired θ 𝔓 𝔔) :
    FontaineMazurTheory.fixedVectors ρ (𝔓.inertia Gal(Ω'/F)) = FontaineMazurTheory.fixedVectors (ρ.comp θ.toMonoidHom) (𝔔.inertia Gal(Ω/K)) :=
  Submodule.ext fun x => h.forall_inertia fun M => M.val.mulVec x = x

theorem Paired.forall_frobenius (h : Paired θ 𝔓 𝔔) (n : ℕ) (P : GL (Fin r) (PadicAlgCl ℓ) → Prop) :
    (∀ g : Gal(Ω'/F), (∀ x, g • x - x ^ n ∈ 𝔓) → P (ρ g⁻¹)) ↔ ∀ g : Gal(Ω/K), (∀ y, g • y - y ^ n ∈ 𝔔) → P (ρ.comp θ.toMonoidHom g⁻¹) :=
  θ.surjective.forall.trans (forall_congr' fun g => imp_congr (h g n) (by rw [← map_inv θ]; rfl))

theorem occurs_comp {G G' E : Type} [Group G] [Group G'] [Field E] (θ : G ≃* G') (ρ : G' →* GL (Fin r) E) (χ : G' → E) (m : ℕ) :
    Occurs ρ χ m ↔ Occurs (ρ.comp θ.toMonoidHom) (χ ∘ θ) m := by
  simp only [Occurs, θ.surjective.forall]
  rfl

theorem frequently_equiv {α β : Type} (e : α ≃ β) {p : α → Prop} {q : β → Prop} (h : ∀ a, p a ↔ q (e a)) :
    (∃ᶠ a in cofinite, p a) ↔ ∃ᶠ b in cofinite, q b :=
  ⟨fun f => e.injective.tendsto_cofinite.frequently (f.mono fun a => (h a).1),
    fun f => e.symm.injective.tendsto_cofinite.frequently (f.mono fun b hb => (h _).2 (by rwa [e.apply_symm_apply]))⟩

variable [NumberField K] [NumberField F]

theorem mem_plE (σ : K ≃+* F) (v : HeightOneSpectrum (𝓞 F)) (a) : a ∈ (plE σ v).asIdeal ↔ mapRingEquiv σ a ∈ v.asIdeal := AutomorphicRepresentationsGL.over_placeTransport σ v a

theorem absNorm_plE (σ : K ≃+* F) (v : HeightOneSpectrum (𝓞 F)) : Ideal.absNorm (plE σ v).asIdeal = Ideal.absNorm v.asIdeal := by
  rw [show (plE σ v).asIdeal = v.asIdeal.comap (mapRingEquiv σ) from Ideal.ext (mem_plE σ v)]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (mapRingEquiv σ) (Ideal.map_comap_of_surjective _ (mapRingEquiv σ).surjective _).symm).toEquiv

theorem natCast_mem_plE (σ : K ≃+* F) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : (n : 𝓞 K) ∈ (plE σ v).asIdeal ↔ (n : 𝓞 F) ∈ v.asIdeal := by
  rw [mem_plE, map_natCast]

theorem Along.forall_primes (t : Along σ θ) (v : HeightOneSpectrum (𝓞 F)) {A : Ideal (𝓞 Ω') → Prop} {B : Ideal (𝓞 Ω) → Prop}
    (h : ∀ 𝔓 𝔔, Paired θ 𝔓 𝔔 → (A 𝔓 ↔ B 𝔔)) :
    (∀ 𝔓, 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → A 𝔓) ↔ ∀ 𝔔, 𝔔.IsMaximal → 𝔔.LiesOver (plE σ v).asIdeal → B 𝔔 := by
  refine ⟨fun a 𝔔 m o => ?_, fun b 𝔓 m o => ?_⟩
  · obtain ⟨𝔓, m', o', p⟩ := t.symm.prime (𝔮 := v.asIdeal)
      (fun x => by rw [mem_plE, show mapRingEquiv σ (mapRingEquiv σ.symm x) = x from RingOfIntegers.ext (σ.apply_symm_apply x)]) m o
    exact (h _ _ p.of_symm).1 (a 𝔓 m' o')
  · obtain ⟨𝔔, m', o', p⟩ := t.prime (mem_plE σ v) m o
    exact (h _ _ p).2 (b 𝔔 m' o')

theorem Along.hasPolynomial (t : Along σ θ) (v P) : Etale.HasPolynomial ρ v P ↔ Etale.HasPolynomial (ρ.comp θ.toMonoidHom) (plE σ v) P :=
  t.forall_primes v fun _ _ p => and_congr (p.forall_inertia (· = 1))
    (by rw [absNorm_plE]; exact p.forall_frobenius _ fun M => M.val.charpoly = P.map (Int.castRingHom (PadicAlgCl ℓ)))

theorem isEquidistributed_comp_plE (σ : K ≃+* F) (G : Type) [Group G] [TopologicalSpace G] (x : HeightOneSpectrum (𝓞 K) → G) :
    IsEquidistributed x → IsEquidistributed (x ∘ plE σ) := fun ⟨μ, a, b, c⟩ => by
  refine ⟨μ, a, b, fun f hf cf => Tendsto.congr (fun X => ?_) (c f hf cf)⟩
  have e : Set.BijOn (plE σ) (primesUpTo F X) (primesUpTo K X) :=
    (plE σ).bijOn fun v => show Ideal.absNorm _ ≤ X ↔ Ideal.absNorm _ ≤ X by rw [absNorm_plE]
  rw [← finsum_mem_eq_of_bijOn (f := fun v => f ((x ∘ plE σ) v)) _ e fun _ _ => rfl, ← e.image_eq, Set.ncard_image_of_injective _ (plE σ).injective]

theorem Along.law [CharZero Ω] [CharZero Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω'] (t : Along σ θ) (ι) (h : Law ι (ρ.comp θ.toMonoidHom)) : Law ι ρ := by
  have e : algebraicGroup ι ρ = algebraicGroup ι (ρ.comp θ.toMonoidHom) :=
    Set.ext fun g => forall_congr' fun f => imp_congr (θ.surjective.forall.trans (forall_congr' fun s => by
      rw [show FontaineMazurTheory.SatoTate.cyclotomic ℓ (θ s) = FontaineMazurTheory.SatoTate.cyclotomic ℓ s from
        congrArg (fun u : ℤ_[ℓ]ˣ => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u) (t.cyclotomic s)]; rfl)) Iff.rfl
  refine ⟨e ▸ h.exists_group, e ▸ h.conjugate, fun G hG => ?_⟩
  obtain ⟨x, a, b⟩ := h.equidistributed G (e ▸ hG)
  refine ⟨x ∘ plE σ, fun v n u φ ⟨𝔓, m, o, f⟩ y => ?_, isEquidistributed_comp_plE σ G x b⟩
  obtain ⟨φ, rfl⟩ := θ.surjective φ
  obtain ⟨𝔔, m', o', p⟩ := t.prime (mem_plE σ v) m o
  refine Iff.trans ?_ (a (plE σ v) (mt (natCast_mem_plE σ v ℓ).1 n) ((t.forall_primes v fun _ _ p => p.forall_inertia (· = 1)).1 u) φ
    ⟨𝔔, m', o', by rw [absNorm_plE]; exact (p _ _).1 (by rwa [map_inv])⟩ y)
  rw [Represents, Represents, e]
  rfl

end MainClauses.ArithmeticGeometry.Field.Galois
