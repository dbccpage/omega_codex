import Gln.Results.Clauses.Motives.ChowCorrespondences.DualBases
import Gln.Results.Clauses.Motives.Projectors.LefschetzTraceFormula
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.GoodReductionPurity
open UnitarySimilitudeShimura (Sp spectrumMap₂ bc bcMap galMap)
open CharactersWithLocalConditions (Qb Zb Fld G)
open EtaleCohomologyTheory.Van (gη gs)

namespace MainClauses.ArithmeticGeometry.Chow

attribute [local irreducible] EtaleCohomologyTheory.W gysin trace Cycle.trace

namespace Count

variable {d : ℕ}

theorem core_of (core : St_core) {κ : Type} [Field κ] [IsAlgClosed κ] {X Z : Scheme.{0}} {f : X ⟶ Sp κ} (h : IsVariety d f) (a b : Z ⟶ X) {z : Z ⟶ Sp κ}
    (ha : a ≫ f = z) (hb : b ≫ f = z) (C : Cycle d f) (C' : Cycle d z) : ∃ r : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 →
      ∀ (ω : H ℓ (Space κ d) (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d (ω ∘ₗ C.trace ℓ)), ω (C'.trace ℓ (D.diag a b)) = r := by
  subst hb
  exact core κ d X Z f h a b ha C C'

theorem natural_iso (natural : St_natural) (ℓ : ℕ) [Fact ℓ.Prime] {Z Z' : Scheme.{0}} {z : Z ⟶ Sp Qb} {z' : Z' ⟶ Sp Qb} (γ : Z' ≅ Z) (e : γ.hom ≫ z = z')
    (h : IsPure d z') (y : H ℓ Z (2 * d)) : trace ℓ d z' (pull γ.hom _ y) = trace ℓ d z y := by
  have one : spectrumMap₂ (RingEquiv.refl Qb).toRingHom = 𝟙 _ := Spec.map_id _
  have pure : IsPure d z := by
    have key := isPure_iso h γ.inv
    rwa [← e, γ.inv_hom_id_assoc] at key
  have key := (natural Qb ℓ EtaleCohomologyTheory.natCast_Qb_ne_zero d (RingEquiv.refl Qb)).2 (𝟙 _) (by rw [one, Category.id_comp, Category.comp_id]) Z Z' z z' γ.hom pure h
    (by rw [one, Category.comp_id, e])
  exact (LinearMap.congr_fun key y).trans (pull_id _ _)

variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)}

theorem frobenius (v : UnitarySimilitudeShimura.Over k w) {Y : Scheme.{0}} (f : Y ⟶ Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) {φ : G} (hφ : CharactersWithLocalConditions.IsFrob k v.P φ) (r : ℕ) :
    ∃ (Φ : bc f v.toO ⟶ bc f v.toO) (F : bc f v.toRes ⟶ bc f v.toRes), galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ((φ⁻¹ ^ r : G) : Qb →+* Qb) ≫ gη v f = gη v f ≫ Φ ∧
      F ≫ pullback.snd _ _ = pullback.snd _ _ ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], St_cup ℓ → ∀ i (x : H ℓ _ i), pull (gs v f ≫ Φ) i x = pull (F ≫ gs v f) i x := by
  obtain ⟨σ, Φ, fix, act, gen, spe⟩ := EtaleCohomologyTheory.Van.gal_sq v (f := f) _ (EtaleCohomologyTheory.Frob.frob_dec' v φ hφ r)
  obtain ⟨p, e, prime, char, card, -⟩ := EtaleCohomologyTheory.Frob.frob_data' v
  have : Fact p.Prime := ⟨prime⟩
  refine ⟨Φ, EtaleCohomologyTheory.Frob.geometricFrobenius f v.toRes σ p char (e * r), gen, EtaleCohomologyTheory.Frob.gFr_snd f v.toRes p char _ fix fun a => ?_, fun ℓ _ c i x => ?_⟩
  · rw [pow_mul, ← card]
    exact EtaleCohomologyTheory.Frob.frob_inv' v φ hφ r σ act a
  · rw [← spe, ← pull_pull, ← pull_pull]
    exact (pull_congr c (fun n y => EtaleCohomologyTheory.Frob.puL_geometricFrobenius f v.toRes p char _ i y) _).symm

theorem comp_mul {ℓ : ℕ} [Fact ℓ.Prime] {X Z : Scheme.{0}} {i : ℕ} (L : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i) (a : Z ⟶ X) (γ : X ⟶ X) (u u' : Module.End ℚ_[ℓ] (H ℓ X i))
    (hu : u = L ∘ₗ pull a i) (hu' : u' = pull γ i) : u * u' = L ∘ₗ pull (a ≫ γ) i := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, hu, hu', LinearMap.comp_apply, LinearMap.comp_apply, pull_pull]

theorem exists_prime {g : Gal(Qb/k)} (h : Projector.IsFrobenius w g) :
    ∃ v : UnitarySimilitudeShimura.Over k w, CharactersWithLocalConditions.IsFrob k v.P (up g) ∧ ∀ ℓ : ℕ, (ℓ : 𝓞 k) ∉ w.asIdeal → (ℓ : Zb) ∉ v.P := by
  obtain ⟨𝔓, max, lies, congruence⟩ := h
  refine ⟨⟨𝔓, max, lies.over⟩, ⟨up_mem g, fun x => ?_⟩, fun ℓ away h => away ?_⟩
  · change g • x - x ^ Nat.card (𝓞 k ⧸ 𝔓.under (𝓞 k)) ∈ 𝔓
    rw [← lies.over]
    exact congruence x
  · rw [lies.over, Ideal.mem_comap, map_natCast]
    exact h

omit [NumberField k] in
theorem act_mul {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} (c : Correspondence d f) (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ) (g : Gal(Qb/k)) :
    c.act ℓ i * Projector.galois f ℓ i g⁻¹ ^ r = gysin (X := bc f (algebraMap k Qb)) ℓ d (pullback.snd _ _) (bcMap (algebraMap k Qb) c.b c.hb) i ∘ₗ
      pull (bcMap (algebraMap k Qb) c.a c.ha ≫ galMap f (algebraMap k Qb) (((up g)⁻¹ ^ r : G) : Qb →+* Qb)) i := by
  refine comp_mul _ _ _ _ _ (by rw [Correspondence.act]) ?_
  rw [Projector.Count.galois_eq, ← FrobeniusEtaleAction.gal_power (EtaleCohomologyTheory.weilCoh ℓ) (up_fixes g⁻¹), up_inv, UnitarySimilitudeShimura.Coh.gal]

omit [NumberField k] in
theorem lefschetz (duality : St_duality) {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} (h : IsVariety d f) (c : Correspondence d f) (ℓ : ℕ) [Fact ℓ.Prime] (g : Gal(Qb/k)) :
    ∃ (ω : H ℓ (Space Qb d) (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual (X := bc f (algebraMap k Qb)) d (ω ∘ₗ trace (Z := bc f (algebraMap k Qb)) ℓ d (pullback.snd _ _))), ∀ r : ℕ,
      ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i * Projector.galois f ℓ i g⁻¹ ^ r) =
        ω (trace (Z := bc c.g (algebraMap k Qb)) ℓ d (pullback.snd _ _) (D.diag
          (bcMap (algebraMap k Qb) c.a c.ha ≫ galMap f (algebraMap k Qb) (((up g)⁻¹ ^ r : G) : Qb →+* Qb)) (bcMap (algebraMap k Qb) c.b c.hb))) := by
  obtain ⟨rank, -, -, dual⟩ := duality ℓ d (bc f (algebraMap k Qb)) (pullback.snd _ _) (h.baseChange (IsPullback.of_hasPullback f (spectrumMap₂ (algebraMap k Qb))))
  have := Module.finite_of_finrank_eq_succ rank
  obtain ⟨ω⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (rank.trans (Module.finrank_self ℚ_[ℓ]).symm)
  obtain ⟨D, hD⟩ := dual ω.toLinearMap ω.injective
  refine ⟨_, D, fun r => ?_⟩
  have key := hD _ (bcMap (algebraMap k Qb) c.a c.ha ≫ galMap f (algebraMap k Qb) (((up g)⁻¹ ^ r : G) : Qb →+* Qb)) (bcMap (algebraMap k Qb) c.b c.hb)
  rw [EtaleCohomologyTheory.Van.bcMap_snd] at key
  exact (Finset.sum_congr rfl fun i _ => by rw [act_mul]).trans key

variable (v : UnitarySimilitudeShimura.Over k w) {X Y X' Y' : Scheme.{0}} {f : X ⟶ Spec (.of k)} {f₀ : Y ⟶ Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} {p : X ⟶ Y} {f' : X' ⟶ Spec (.of k)} {f₀' : Y' ⟶ Sp (UnitarySimilitudeShimura.LocalizedIntegers w)}
  {p' : X' ⟶ Y'} (hp : IsPullback p f f₀ (spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toK w))) (hp' : IsPullback p' f' f₀' (spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toK w)))

def generic : bc f (algebraMap k Qb) ⟶ bc f₀ v.toO := (UnitarySimilitudeShimura.ShimuraTowerCohomology.isoGen hp).hom ≫ gη v f₀

theorem generic_map {a : X' ⟶ X} {a₀ : Y' ⟶ Y} (h : a ≫ f = f') (h₀ : a₀ ≫ f₀ = f₀') (s : p' ≫ a₀ = a ≫ p) :
    generic v hp' ≫ bcMap v.toO a₀ h₀ = bcMap (algebraMap k Qb) a h ≫ generic v hp := by
  rw [generic, generic, Category.assoc, (EtaleCohomologyTheory.Van.gη_sq v a₀ h₀).w, ← Category.assoc, UnitarySimilitudeShimura.ShimuraTowerCohomology.isoGen_bcMap hp hp' a₀ h₀ a h s, Category.assoc]

theorem generic_gal {g : G} (hg : g ∈ CharactersWithLocalConditions.Gal k) {Φ : bc f₀ v.toO ⟶ bc f₀ v.toO} (h : galMap f₀ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb) ≫ gη v f₀ = gη v f₀ ≫ Φ) :
    generic v hp ≫ Φ = galMap f (algebraMap k Qb) (g : Qb →+* Qb) ≫ generic v hp := by
  rw [generic, Category.assoc, ← h, ← Category.assoc, UnitarySimilitudeShimura.ShimuraTowerCohomology.isoGen_gal hp hg, Category.assoc]

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem generic_bijective (c : St_cup ℓ) (h₀ : IsVariety d f₀) (hl : (ℓ : Zb) ∉ v.P) (i : ℕ) : Function.Bijective (pull (ℓ := ℓ) (generic v hp) i) :=
  bijective_comp (bijective_iso _ i) (bijective_rat c fun _ => EtaleCohomologyTheory.Van.bij_η v h₀.sp hl i)

theorem generic_trace (natural : St_natural) (pure : IsPure d (pullback.snd f (spectrumMap₂ (algebraMap k Qb)))) (y : H ℓ (bc f₀ v.toO) (2 * d)) :
    trace (Z := bc f (algebraMap k Qb)) ℓ d (pullback.snd _ _) (pull (generic v hp) _ y) =
      trace ℓ d (pullback.snd f₀ (spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))) (pull (gη v f₀) _ y) := by
  rw [generic, ← pull_pull]
  exact natural_iso natural ℓ (UnitarySimilitudeShimura.ShimuraTowerCohomology.isoGen hp) (UnitarySimilitudeShimura.ShimuraTowerCohomology.isPullback_geometricGenericFibre hp).isoPullback_hom_snd pure _

end Count

end MainClauses.ArithmeticGeometry.Chow
