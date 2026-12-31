import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.GaloisAction
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.FrobeniusDatum
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.TensorPower
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.IntegerCoefficients
import Gln.Reciprocity.AllWeights.Schemes.Bertini.GoodModels
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter CharactersWithLocalConditions UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.GoodReductionPurity

theorem eventually_away (k : Type) [Field k] [NumberField k] {ℓ : ℕ} (ne : ℓ ≠ 0) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 k) in cofinite, (ℓ : 𝓞 k) ∉ w.asIdeal := by
  have span : Ideal.span {(ℓ : 𝓞 k)} ≠ 0 := fun h => ne (Nat.cast_eq_zero.1 (Ideal.span_singleton_eq_bot.1 h))
  refine (Ideal.finite_factors span).subset fun w hw => ?_
  exact Ideal.dvd_span_singleton.2 (not_not.1 hw)

theorem sqrt_pow (n i : ℕ) : √(n : ℝ) ^ i = (n : ℝ) ^ ((i : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]
  congr 1
  ring

def HasTheory (ℓ : ℕ) [Fact ℓ.Prime] : Prop := ∀ ι : ℚ_[ℓ] →+* ℂ, ∃ 𝓣 : Theory ℓ, ∀ {R : Type} [CommRing R] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of R)) (φ : R →+* Qb) (g : G) (i : ℕ), 𝓣.E f φ g i = eigenvalues ι ((EtaleCohomologyTheory.W ℓ).gal f φ i g⁻¹)

variable {k : Fld}

def up (σ : Gal(Qb/k)) : G := σ.restrictScalars ℚ

theorem up_fixes (σ : Gal(Qb/k)) (x : k) : up σ (algebraMap k Qb x) = algebraMap k Qb x := σ.commutes x

theorem up_inv (σ : Gal(Qb/k)) : up σ⁻¹ = (up σ)⁻¹ := rfl

theorem coe_up (σ : Gal(Qb/k)) : (σ : Qb →+* Qb) = (up σ : Qb →+* Qb) := RingHom.ext fun _ => rfl

theorem up_mem (σ : Gal(Qb/k)) : up σ ∈ Gal k := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => up_fixes σ ⟨x, hx⟩

theorem localRingToField_algebraMap (w : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k) : LocalizedIntegers.toK w (algebraMap (𝓞 k) _ a) = a := IsLocalization.lift_eq _ a

theorem toQ_algebraMap (w : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k) : LocalizedIntegers.toQ w (algebraMap (𝓞 k) _ a) = ((a : k) : Qb) :=
  congrArg (algebraMap k Qb) (localRingToField_algebraMap w a)

section

variable {w : HeightOneSpectrum (𝓞 k)} {X Y : Scheme.{0}} {f : X ⟶ Spec (.of k)} {f₀ : Y ⟶ Spec (.of (LocalizedIntegers w))} {p : X ⟶ Y}
  {d ℓ i r : ℕ} [Fact ℓ.Prime] {ρ : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} {𝔓 : Ideal (𝓞 Qb)} {σ : Gal(Qb/k)}

theorem pull_eq_gal (W : Coh ℓ) : W.pull (galMap f (algebraMap k Qb) (σ : Qb →+* Qb)) i = W.gal f (algebraMap k Qb) i (up σ) := by
  rw [coe_up]
  rfl

theorem gal_eq_id [NumberField k] {W : Coh ℓ} (hW : WeilCoh W) (h₀ : IsVariety d f₀) (square : IsPullback p f f₀ (spectrumMap₂ (LocalizedIntegers.toK w)))
    (away : (ℓ : 𝓞 k) ∉ w.asIdeal) (max : 𝔓.IsMaximal) (lies : 𝔓.LiesOver w.asIdeal) (mem : σ ∈ 𝔓.inertia Gal(Qb/k)) :
    W.gal f (algebraMap k Qb) i (up σ) = LinearMap.id := by
  obtain ⟨e, he⟩ := FrobeniusEtaleAction.exists_conj hW square (algebraMap k Qb) i
  have away' : (ℓ : 𝓞 Qb) ∉ 𝔓 := fun h => away (by
    rw [lies.over, Ideal.mem_comap, map_natCast]
    exact h)
  have one : W.gal f₀ ((algebraMap k Qb).comp (LocalizedIntegers.toK w)) i (up σ) = 1 :=
    hW.unr k w ⟨𝔓, max, lies.over⟩ f₀ d i h₀.sp away' (up σ) ⟨fun x => mem x, up_mem σ⟩
  rw [he _ (up_fixes σ), one]
  exact e.conj_id

theorem unramified [NumberField k] (hW : WeilCoh (EtaleCohomologyTheory.W ℓ)) (h₀ : IsVariety d f₀) (square : IsPullback p f f₀ (spectrumMap₂ (LocalizedIntegers.toK w)))
    (away : (ℓ : 𝓞 k) ∉ w.asIdeal) (coh : IsCohomology f i ρ) (max : 𝔓.IsMaximal) (lies : 𝔓.LiesOver w.asIdeal)
    (mem : σ ∈ 𝔓.inertia Gal(Qb/k)) : ρ σ = 1 := by
  obtain ⟨b, hb⟩ := coh
  refine Units.ext ?_
  rw [hb, pull_eq_gal, gal_eq_id hW h₀ square away max lies mem, LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _),
    Units.val_one]

omit [Fact ℓ.Prime] in
theorem datum [NumberField k] (away : (ℓ : 𝓞 k) ∉ w.asIdeal) (max : 𝔓.IsMaximal) (lies : 𝔓.LiesOver w.asIdeal)
    (frobenius : ∀ x : 𝓞 Qb, σ • x - x ^ Ideal.absNorm w.asIdeal ∈ 𝔓) :
    IsDatum ℓ (LocalizedIntegers.toQ w) (IsLocalRing.residue _) (up σ) ∧ Nat.card (IsLocalRing.ResidueField (LocalizedIntegers w)) = Ideal.absNorm w.asIdeal :=
  isDatum_of_frobenius away (toQ_algebraMap w) max lies.over (fun x hx => up_fixes σ ⟨x, hx⟩) frobenius

theorem exists_charpoly (zeta : ZetaRiemann) (theory : HasTheory ℓ) (h₀ : IsVariety d f₀) (square : IsPullback p f f₀ (spectrumMap₂ (LocalizedIntegers.toK w)))
    (coh : IsCohomology f i ρ) (δ : IsDatum ℓ (LocalizedIntegers.toQ w) (IsLocalRing.residue _) (up σ)) {A : ℕ → Multiset ℂ}
    (weil : AreWeilNumbers d f₀ (IsLocalRing.residue _) A) :
    ∃ P : Polynomial ℤ, P.Monic ∧ P.aroots ℂ = A i ∧ (ρ σ⁻¹).val.charpoly = P.map (Int.castRingHom (PadicAlgCl ℓ)) := by
  obtain ⟨b, hb⟩ := coh
  have := Module.Finite.of_basis b
  obtain ⟨P, monic, roots, eq⟩ := exists_int_polynomial (LinearMap.charpoly_monic ((EtaleCohomologyTheory.W ℓ).gal f (algebraMap k Qb) i (up σ)⁻¹)) (weil.integral i)
    fun ι => by
      obtain ⟨𝓣, is⟩ := theory ι
      rw [← eigenvalues_eq, ← is, 𝓣.base square (up_fixes σ)]
      exact 𝓣.eq_weilNumbers zeta h₀ δ weil i
  refine ⟨P, monic, roots, ?_⟩
  rw [hb, Matrix.charpoly_map, LinearMap.charpoly_toMatrix, pull_eq_gal, up_inv, ← eq, Polynomial.map_map]
  exact congrArg (P.map ·) (RingHom.ext_int _ _)

end

theorem purity (zeta : ZetaRiemann) (hW : ∀ (ℓ : ℕ) [Fact ℓ.Prime], WeilCoh (EtaleCohomologyTheory.W ℓ)) (theory : ∀ (ℓ : ℕ) [Fact ℓ.Prime], HasTheory ℓ) :
    DelignePurity := by
  intro k _ X f d h ℓ prime i r ρ coh
  filter_upwards [h.eventually_model, eventually_away k prime.out.ne_zero] with w model away
  obtain ⟨Y, f₀, p, h₀, square⟩ := model (LocalizedIntegers.toK w) (localRingToField_algebraMap w)
  by_cases some : ∃ (𝔓 : Ideal (𝓞 Qb)) (σ : Gal(Qb/k)), 𝔓.IsMaximal ∧ 𝔓.LiesOver w.asIdeal ∧
      ∀ x : 𝓞 Qb, σ • x - x ^ Ideal.absNorm w.asIdeal ∈ 𝔓
  · obtain ⟨𝔓₀, σ₀, max₀, lies₀, frobenius₀⟩ := some
    obtain ⟨δ₀, card⟩ := datum away max₀ lies₀ frobenius₀
    have : Finite (IsLocalRing.ResidueField (LocalizedIntegers w)) := δ₀.elim fun _ h => h.elim fun _ h => h.finite
    obtain ⟨A, weil⟩ := zeta.exists_weilNumbers h₀ (IsLocalRing.residue (LocalizedIntegers w))
    obtain ⟨P₀, monic₀, roots₀, -⟩ := exists_charpoly zeta (theory ℓ) h₀ square coh δ₀ weil
    refine ⟨P₀, fun α mem => ?_, fun 𝔓 max lies => ⟨fun σ => unramified (hW ℓ) h₀ square away coh max lies, fun σ frobenius => ?_⟩⟩
    · rw [weil.norm i α (roots₀ ▸ mem), card, sqrt_pow]
    · obtain ⟨P, monic, roots, eq⟩ := exists_charpoly zeta (theory ℓ) h₀ square coh (datum away max lies frobenius).1 weil
      rw [eq, eq_of_aroots_eq monic monic₀ (roots.trans roots₀.symm)]
  · exact ⟨1, by simp, fun 𝔓 max lies => ⟨fun σ => unramified (hW ℓ) h₀ square away coh max lies,
      fun σ frobenius => absurd ⟨𝔓, σ, max, lies, frobenius⟩ some⟩⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.GoodReductionPurity
