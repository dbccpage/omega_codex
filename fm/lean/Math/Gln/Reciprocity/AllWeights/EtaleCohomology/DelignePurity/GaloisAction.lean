import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.PairingEigenvalues
import Gln.Reciprocity.AllWeights.Schemes.Bertini.Hyperplane
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.WeakLefschetz
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Kunneth

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter CharactersWithLocalConditions UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.FrobeniusEtaleAction

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}} {d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {f : X ⟶ Spec (.of R)}
  {φ : R →+* Qb} {g : G}

theorem comp_eq (fixes : ∀ r, g (φ r) = φ r) : (g : Qb →+* Qb).comp φ = φ := RingHom.ext fixes

theorem fixes_inv (fixes : ∀ r, g (φ r) = φ r) (r : R) : g⁻¹ (φ r) = φ r := g.symm_apply_eq.2 (fixes r).symm

theorem fixes_pow (fixes : ∀ r, g (φ r) = φ r) (n : ℕ) (r : R) : (g ^ n) (φ r) = φ r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, fixes, ih]

theorem smooth_proper_fibre (h : IsVariety d f) (φ : R →+* Qb) : SP d (pullback.snd f (spectrumMap₂ φ)) :=
  (h.baseChange (IsPullback.of_hasPullback f (spectrumMap₂ φ))).sp

section

variable {f' : Y ⟶ Spec (.of R)} {c : Y ⟶ X} (hc : c ≫ f = f')

theorem map_fst : bcMap φ c hc ≫ pullback.fst _ _ = pullback.fst _ _ ≫ c := pullback.lift_fst _ _ _

theorem map_snd : bcMap φ c hc ≫ pullback.snd _ _ = pullback.snd _ _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem isPullback_map : IsPullback (pullback.fst f' (spectrumMap₂ φ)) (bcMap φ c hc) c (pullback.fst f (spectrumMap₂ φ)) := by
  refine IsPullback.of_bot ?_ (map_fst hc).symm (IsPullback.of_hasPullback f (spectrumMap₂ φ))
  rw [map_snd, hc]
  exact IsPullback.of_hasPullback f' (spectrumMap₂ φ)

theorem gal_map (fixes : ∀ r, g (φ r) = φ r) :
    galMap f' φ (g : Qb →+* Qb) ≫ bcMap φ c hc = bcMap φ c hc ≫ galMap f φ (g : Qb →+* Qb) := by
  rw [galMap_eq_along (comp_eq fixes), galMap_eq_along (comp_eq fixes)]
  unfold along bcMap
  rw [pullback.map_comp, pullback.map_comp]
  simp only [Category.id_comp, Category.comp_id]

end

variable (f φ) in
theorem isPullback_square :
    IsPullback (bcMap (f := pullback.fst f f ≫ f) φ (pullback.fst f f) rfl)
      (bcMap (f := pullback.fst f f ≫ f) φ (pullback.snd f f) pullback.condition.symm)
      (pullback.snd f (spectrumMap₂ φ)) (pullback.snd f (spectrumMap₂ φ)) := by
  have big := (isPullback_map (f' := pullback.fst f f ≫ f) (φ := φ) (c := pullback.snd f f) pullback.condition.symm).paste_horiz
    (IsPullback.of_hasPullback f f)
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback f (spectrumMap₂ φ))
  · rw [map_fst, ← pullback.condition (f := f) (g := spectrumMap₂ φ)]
    exact big
  · rw [map_snd, map_snd]

section

variable {W : Coh ℓ} (hW : WeilCoh W) (ι : ℚ_[ℓ] →+* ℂ)
include hW

theorem gal_one (i : ℕ) : W.gal f φ i 1 = 1 := by
  change W.pull (galMap f φ (RingHom.id Qb)) i = LinearMap.id
  rw [galMap_eq_along (RingHom.id_comp φ), along_id, hW.pull_id]

theorem gal_mul {g' : G} (fixes : ∀ r, g (φ r) = φ r) (fixes' : ∀ r, g' (φ r) = φ r) (i : ℕ) :
    W.gal f φ i (g * g') = W.gal f φ i g * W.gal f φ i g' := by
  have h : ((g : Qb →+* Qb).comp (g' : Qb →+* Qb)).comp φ = φ := by rw [RingHom.comp_assoc, comp_eq fixes', comp_eq fixes]
  change W.pull (galMap f φ ((g : Qb →+* Qb).comp (g' : Qb →+* Qb))) i =
    W.pull (galMap f φ (g : Qb →+* Qb)) i ∘ₗ W.pull (galMap f φ (g' : Qb →+* Qb)) i
  rw [galMap_eq_along h, along_comp (comp_eq fixes') (comp_eq fixes), hW.pull_comp, ← galMap_eq_along, ← galMap_eq_along]

theorem gal_power (fixes : ∀ r, g (φ r) = φ r) (n i : ℕ) : W.gal f φ i (g ^ n) = W.gal f φ i g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, gal_one hW]
  | succ n ih => rw [pow_succ, pow_succ, gal_mul hW (fixes_pow fixes n) fixes, ih]

theorem isUnit_gal (i : ℕ) : IsUnit (W.gal f φ i g) := by
  by_cases fixes : ∀ r, g (φ r) = φ r
  · refine ⟨⟨W.gal f φ i g, W.gal f φ i g⁻¹, ?_, ?_⟩, rfl⟩
    · rw [← gal_mul hW fixes (fixes_inv fixes), mul_inv_cancel, gal_one hW]
    · rw [← gal_mul hW (fixes_inv fixes) fixes, inv_mul_cancel, gal_one hW]
  · have trivial : galMap f φ (g : Qb →+* Qb) = 𝟙 _ := dif_neg fun h => fixes fun r => RingHom.congr_fun h r
    unfold Coh.gal
    rw [trivial, hW.pull_id]
    exact isUnit_one

theorem finite (h : IsVariety d f) (φ : R →+* Qb) (i : ℕ) : Module.Finite ℚ_[ℓ] (W.H (bc f φ) i) :=
  (hW.fin (pullback.snd f (spectrumMap₂ φ)) d (smooth_proper_fibre h φ)).1 i

theorem pull_gal {f' : Y ⟶ Spec (.of R)} {c : Y ⟶ X} (hc : c ≫ f = f') (fixes : ∀ r, g (φ r) = φ r) (i : ℕ) :
    W.pull (bcMap φ c hc) i ∘ₗ W.gal f φ i g = W.gal f' φ i g ∘ₗ W.pull (bcMap φ c hc) i := by
  unfold Coh.gal
  rw [← hW.pull_comp, ← hW.pull_comp, gal_map hc fixes]

theorem exists_conj {f' : Y ⟶ Spec (.of R')} {p : Y ⟶ X} {ψ : R →+* R'} (square : IsPullback p f' f (spectrumMap₂ ψ)) (φ' : R' →+* Qb) (i : ℕ) :
    ∃ e : W.H (bc f (φ'.comp ψ)) i ≃ₗ[ℚ_[ℓ]] W.H (bc f' φ') i, ∀ g : G, (∀ r, g (φ' r) = φ' r) →
      W.gal f' φ' i g = e.conj (W.gal f (φ'.comp ψ) i g) := by
  obtain ⟨e, he⟩ := exists_iso square (φ := φ') rfl
  refine ⟨LinearEquiv.ofLinearMap (W.pull e.hom i) (W.pull e.inv i)
    (by rw [← hW.pull_comp, e.hom_inv_id, hW.pull_id]) (by rw [← hW.pull_comp, e.inv_hom_id, hW.pull_id]), fun g fixes => ?_⟩
  have h := comp_eq fixes
  have h' : (g : Qb →+* Qb).comp (φ'.comp ψ) = φ'.comp ψ := by rw [← RingHom.comp_assoc, h]
  change _ = (W.pull e.hom i ∘ₗ W.gal f (φ'.comp ψ) i g) ∘ₗ W.pull e.inv i
  unfold Coh.gal
  rw [galMap_eq_along h, galMap_eq_along h', ← hW.pull_comp, ← hW.pull_comp, ← he _ h h', Category.assoc, e.hom_inv_id, Category.comp_id]

theorem power (fixes : ∀ r, g (φ r) = φ r) (n i : ℕ) :
    eigenvalues ι (W.gal f φ i (g ^ n)⁻¹) = (eigenvalues ι (W.gal f φ i g⁻¹)).map (· ^ n) := by
  rw [← inv_pow, gal_power hW (fixes_inv fixes), eigenvalues_pow]

theorem base {f' : Y ⟶ Spec (.of R')} {p : Y ⟶ X} {ψ : R →+* R'} (square : IsPullback p f' f (spectrumMap₂ ψ)) {φ' : R' →+* Qb}
    (fixes : ∀ r, g (φ' r) = φ' r) (i : ℕ) :
    eigenvalues ι (W.gal f' φ' i g) = eigenvalues ι (W.gal f (φ'.comp ψ) i g) := by
  obtain ⟨e, he⟩ := exists_conj hW square φ' i
  rw [he _ fixes, eigenvalues_conj]

theorem above (h : IsVariety d f) {i : ℕ} (lt : 2 * d < i) : eigenvalues ι (W.gal f φ i g) = 0 := by
  have := (hW.fin (pullback.snd f (spectrumMap₂ φ)) d (smooth_proper_fibre h φ)).2 i lt
  rw [← Multiset.card_eq_zero, card_eigenvalues]
  exact Module.finrank_zero_of_subsingleton

theorem lefschetz_of {c : Y ⟶ X} (h : IsVariety (d + 1) f) (h' : IsVariety d (c ≫ f)) (fixes : ∀ r, g (φ r) = φ r)
    (weak : ∀ i, (i < d + 1 → Function.Injective (W.pull (bcMap (f := c ≫ f) φ c rfl) i)) ∧
      (i + 1 < d + 1 → Function.Bijective (W.pull (bcMap (f := c ≫ f) φ c rfl) i))) :
    (∀ i < d, eigenvalues ι (W.gal f φ i g) = eigenvalues ι (W.gal (c ≫ f) φ i g)) ∧
      eigenvalues ι (W.gal f φ d g) ≤ eigenvalues ι (W.gal (c ≫ f) φ d g) := by
  have := finite hW h φ
  have := finite hW h' φ
  exact ⟨fun i lt => eigenvalues_eq_of_bijective ι ((weak i).2 (by omega)) (pull_gal hW rfl fixes i),
    eigenvalues_le ι ((weak d).1 (by omega)) (pull_gal hW rfl fixes d)⟩

theorem kunneth_of {f' : Y ⟶ Spec (.of R)} {c c' : Y ⟶ X} {hc : c ≫ f = f'} {hc' : c' ≫ f = f'} (h : IsVariety d f)
    (h' : IsVariety (2 * d) f') (fixes : ∀ r, g (φ r) = φ r) (i : ℕ)
    (box : ∃ β : W.H (bc f φ) i →ₗ[ℚ_[ℓ]] W.H (bc f φ) i →ₗ[ℚ_[ℓ]] W.H (bc f' φ) (2 * i), Function.Injective (TensorProduct.lift β) ∧
      ∀ (a : bc f φ ⟶ bc f φ) (a' : bc f' φ ⟶ bc f' φ), a' ≫ bcMap φ c hc = bcMap φ c hc ≫ a → a' ≫ bcMap φ c' hc' = bcMap φ c' hc' ≫ a →
        ∀ x y, W.pull a' (2 * i) (β x y) = β (W.pull a i x) (W.pull a i y)) :
    ∀ α ∈ eigenvalues ι (W.gal f φ i g), α ^ 2 ∈ eigenvalues ι (W.gal f' φ (2 * i) g) := by
  obtain ⟨β, inj, comm⟩ := box
  have := finite hW h φ
  have := finite hW h' φ
  exact fun α mem => sq_mem_eigenvalues ι inj (comm _ _ (gal_map _ fixes) (gal_map _ fixes)) mem

end

variable (hW : WeilCoh (EtaleCohomologyTheory.W ℓ)) (ι : ℚ_[ℓ] →+* ℂ)
include hW

theorem lefschetz {c : Y ⟶ X} (h : IsVariety (d + 1) f) (h' : IsVariety d (c ≫ f)) (hc : IsAmpleSection c) (fixes : ∀ r, g (φ r) = φ r) :
    (∀ i < d, eigenvalues ι ((EtaleCohomologyTheory.W ℓ).gal f φ i g) = eigenvalues ι ((EtaleCohomologyTheory.W ℓ).gal (c ≫ f) φ i g)) ∧
      eigenvalues ι ((EtaleCohomologyTheory.W ℓ).gal f φ d g) ≤ eigenvalues ι ((EtaleCohomologyTheory.W ℓ).gal (c ≫ f) φ d g) :=
  haveI : IsAffineHom (pullback.fst f (spectrumMap₂ φ)) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f (spectrumMap₂ φ)).flip (isAffineHom_of_isAffine _)
  lefschetz_of hW ι h h' fixes (weak_lefschetz (smooth_proper_fibre h φ) (hc.of_isPullback (isPullback_map (f := f) (φ := φ) (c := c) rfl)))

theorem kunneth (h : IsVariety d f) (h' : IsVariety (2 * d) (pullback.fst f f ≫ f)) (fixes : ∀ r, g (φ r) = φ r) (i : ℕ) :
    ∀ α ∈ eigenvalues ι ((EtaleCohomologyTheory.W ℓ).gal f φ i g), α ^ 2 ∈ eigenvalues ι ((EtaleCohomologyTheory.W ℓ).gal (pullback.fst f f ≫ f) φ (2 * i) g) :=
  kunneth_of hW ι h h' fixes i (exists_box (smooth_proper_fibre h φ) (isPullback_square f φ) i)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.FrobeniusEtaleAction
