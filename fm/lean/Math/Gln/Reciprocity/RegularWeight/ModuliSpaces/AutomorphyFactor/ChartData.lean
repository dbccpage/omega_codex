import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS)
open _root_.UnitaryShimuraModels.AbS
open _root_.IwahoriModel
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
def PhiData : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (R : Type)
  [CommRing R] (s₀ : 𝓞 c.k →+* R) (ψ : R →+* ℂ) (S : IwahoriModel.SG.Sh i s₀) (ω : UnitaryShimuraModels.Coc S.X) (o : IwahoriModel.SG.HodgeBundleLieFrames S ω) (a : ω.I)
  (y : Sp ℂ ⟶ S.X) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (ob : IwahoriModel.SG.NaiveModuliObject i ℂ),
  ⊤ ≤ y ⁻¹ᵁ ω.U a → y ≫ S.f = specMapOfRingHom₂ ψ → IwahoriModel.SG.IsImageAtLevel i p ob → IsUniformisedBy c p Z x → y ≫ S.c = S.pt ψ ob →
  ∃ (χ : Γ(S.X, ω.U a) →+* ℂ) (v : IwahoriModel.SG.NaiveModuliObject i ℂ) (e₁ : v.X.Lie) (g : v.X.A ⟶ (o.u a).X.A)
    (bs : Module.Basis (Fin c.D.g) ℂ e₁.V) (t : Hom p.X v.X) (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (e : _)
    (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (d : p.X.Lie) (ℓ : d.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
    (Dt : d.V ≃ₗ[ℂ] e₁.V),
    y = specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec ∧ χ.comp (o.str a) = ψ ∧ (o.u a).IsNaiveObjectBaseChange χ v g ∧ UnitaryShimuraModels.IsTangentBaseChange χ (o.d a) e₁ g (o.f a) bs ∧
    IwahoriModel.SG.IsLevelImageBy i p v t ∧ UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e ∧ (∀ z, jR (fun w => FrameComplexStructure₂ Z w *ᵥ z w) = -(I • jR z)) ∧
    (∀ z, jR (archimedeanEmbeddingVector z) ∈ Γ ↔ c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z) ∈ c.D.Λ) ∧ (∀ z ∈ Γ, ∃ z', jR (archimedeanEmbeddingVector z') = z) ∧
    (∀ z, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z))).1 =
      (e.symm (jR (archimedeanEmbeddingVector z) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) ∧
    UnitaryShimuraModels.IsLieDifferentialOfUniformization d Γ e ℓ ∧ Lie.IsDifferentialOf d e₁ t (Dt : d.V →ₗ[ℂ] e₁.V)
end IwahoriModel.UnitaryUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
def HolomorphicIsogenySpreading : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D)
  (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ)
  [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T] (σ₀ : T →ₐ[ℂ] ℂ) (u u' : IwahoriModel.SG.NaiveModuliObject i T)
  (φ : _root_.UnitaryShimuraModels.AbS.Hom u.X u'.X) (m : ℕ) (δ : c.D.G) (Z₀ : UnitaryCusps.InfiniteFrame F) (x₀ : GUa F) (p₀ p₀' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC)
  (v₀ v₀' : IwahoriModel.SG.NaiveModuliObject i ℂ) (g₀ : v₀.X.A ⟶ u.X.A) (g₀' : v₀'.X.A ⟶ u'.X.A) (φ₀ : _root_.UnitaryShimuraModels.AbS.Hom v₀.X v₀'.X),
  UnitaryLift.Unr F → 0 < m → UnitaryCusps.IsNeg Z₀ → IsUniformisedBy c p₀ Z₀ x₀ → IsUniformisedBy c p₀' Z₀ (x₀ * c.eG δ) → IwahoriModel.IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ₀.toRingHom u v₀ g₀ →
  IwahoriModel.IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ₀.toRingHom u' v₀' g₀' → _root_.UnitaryShimuraModels.AbS.Hom.m φ₀ ≫ g₀' = g₀ ≫ _root_.UnitaryShimuraModels.AbS.Hom.m φ →
  IwahoriModel.IsogenyCorrespondence.IsAttachedIsogeny m δ p₀ p₀' v₀ v₀' φ₀ →
  ∃ (ch : _root_.UnitaryShimuraModels.Chart T e σ₀) (w : (Fin e → ℂ) → UnitaryCusps.InfiniteFrame F), ContinuousOn w (Metric.ball 0 ch.r) ∧
    (∃ h, UnitaryCusps.placeDetProduct h ≠ 0 ∧ w 0 = UnitaryCusps.changeFrame₂ Z₀ h) ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ch.r, UnitaryCusps.IsNeg (w z) ∧
      ∀ (v v' : IwahoriModel.SG.NaiveModuliObject i ℂ) (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φ' : _root_.UnitaryShimuraModels.AbS.Hom v.X v'.X),
        IwahoriModel.IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial (ch.σ z).toRingHom u v g → IwahoriModel.IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial (ch.σ z).toRingHom u' v' g' →
        _root_.UnitaryShimuraModels.AbS.Hom.m φ' ≫ g' = g ≫ _root_.UnitaryShimuraModels.AbS.Hom.m φ →
        ∃ p p' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC, IsUniformisedBy c p (w z) x₀ ∧ IsUniformisedBy c p' (w z) (x₀ * c.eG δ) ∧ IwahoriModel.IsogenyCorrespondence.IsAttachedIsogeny m δ p p' v v' φ'
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace NumberFieldLocalDvr
abbrev AlgebraicNumbers₂ : Type := AlgebraicClosure ℚ
theorem exists_sQ {k : Type} [Field k] [NumberField k] (sC : 𝓞 k →+* ℂ) (h : Function.Injective sC) :
    ∃ (sQ : 𝓞 k →+* AlgebraicNumbers₂) (σ : AlgebraicNumbers₂ →+* ℂ), σ.comp sQ = sC := by
  let f : k →+* ℂ := IsFractionRing.lift h
  have hf : ∀ x : 𝓞 k, f (algebraMap _ k x) = sC x := IsFractionRing.lift_algebraMap h
  let e : k →ₐ[ℚ] AlgebraicNumbers₂ := IsAlgClosed.lift
  let _ : Algebra k AlgebraicNumbers₂ := e.toRingHom.toAlgebra
  let _ : Algebra k ℂ := f.toAlgebra
  have : IsScalarTower ℚ k AlgebraicNumbers₂ := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have : Algebra.IsAlgebraic k AlgebraicNumbers₂ := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let σ : AlgebraicNumbers₂ →ₐ[k] ℂ := IsAlgClosed.lift
  refine ⟨e.toRingHom.comp (algebraMap (𝓞 k) k), σ.toRingHom, RingHom.ext fun x => ?_⟩
  exact (σ.commutes _).trans (hf x)
theorem card_I {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) :
    Fintype.card c.D.I = Module.finrank ℚ F := by
  rw [c.D.cardI, ← RingOfIntegers.rank F]
  exact c.eO.toAddEquiv.toIntLinearEquiv.finrank_eq
theorem places_le {F : Type} [Field F] [NumberField F] {l : ℕ} (pl : l.Prime) (s : Finset (AdelicSymplecticBasics.Pl F))
    (hs : ∀ w ∈ s, (l : 𝓞 F) ∈ w.asIdeal) : s.card ≤ Module.finrank ℚ F := by
  have : Fact l.Prime := ⟨pl⟩
  have hne : Ideal.span {(l : ℤ)} ≠ ⊥ := by simp [pl.ne_zero]
  have hM : (Ideal.span {(l : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime l
  have mem : ∀ w : AdelicSymplecticBasics.Pl F, (l : 𝓞 F) ∈ w.asIdeal →
      w.asIdeal ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(l : ℤ)}) (𝓞 F) := fun w hw => by
    rw [IsDedekindDomain.mem_primesOverFinset_iff hne]
    refine ⟨w.isPrime, ⟨hM.eq_of_le (Ideal.comap_ne_top _ w.isPrime.ne_top) ?_⟩⟩
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    simpa using hw
  refine le_trans ?_ (Ideal.card_primesOverFinset_le_finrank (𝓞 F) ℚ F hne)
  exact Finset.card_le_card_of_injOn (fun w => w.asIdeal) (fun w hw => mem w (hs w hw))
    (fun a _ b _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
theorem cover_places {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) {l : ℕ} (pl : l.Prime)
    (u : c.D.I → AdelicSymplecticBasics.Pl F) (hi : Function.Injective u) (hu : ∀ j, (l : 𝓞 F) ∈ (u j).asIdeal)
    (w : AdelicSymplecticBasics.Pl F) (hw : (l : 𝓞 F) ∈ w.asIdeal) : ∃ j, u j = w := by
  by_contra hc
  have hn : w ∉ Finset.univ.image u := by simpa using hc
  have := places_le pl (insert w (Finset.univ.image u)) (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hw
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact hu j)
  rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ hi, Finset.card_univ, card_I] at this
  omega
theorem exists_isUniformiserDiagonal {F : Type} [Field F] [NumberField F] {l : ℕ} (w : AdelicSymplecticBasics.Pl F)
    (h : Valued.v (l : AdelicSymplecticBasics.Fv F w) = WithZero.exp (-1 : ℤ)) (i : ℕ) : ∃ δ, IsUniformiserDiagonal w i δ := by
  have h0 : (l : AdelicSymplecticBasics.Fv F w) ≠ 0 := fun e => by
    rw [e, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  have hd : (Matrix.diagonal fun r : Fin (2 * Rank.r) => if r.val < i then (l : AdelicSymplecticBasics.Fv F w) else 1).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun r _ => ?_
    split_ifs
    · exact h0
    · exact one_ne_zero
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, _, h, rfl⟩
theorem exists_nf (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (ψ : R →+* AlgebraicNumbers₂) :
    ∃ K : IntermediateField ℚ AlgebraicNumbers₂, FiniteDimensional ℚ K ∧ ∀ x, ψ x ∈ K := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ R).FG)
  refine ⟨IntermediateField.adjoin ℚ (ψ '' s), ?_, fun x => ?_⟩
  · have : Finite (ψ '' (s : Set R)) := (s.finite_toSet.image _).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  · have hx : x ∈ Algebra.adjoin ℤ (s : Set R) := hs ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ ⟨y, hy, rfl⟩
    | algebraMap z => simpa using intCast_mem _ z
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
theorem locDVR (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra.FiniteType ℤ R] (ψ : R →+* AlgebraicNumbers₂)
    (hψ : Function.Injective ψ) (𝒪 : ValuationSubring AlgebraicNumbers₂) (ρ : R →+* 𝒪) (hρ : 𝒪.subtype.comp ρ = ψ) (l : ℕ)
    (hl : l.Prime) (hm : (l : 𝒪) ∈ maximalIdeal 𝒪) :
    ∃ (O₀ : Type) (_ : CommRing O₀) (_ : IsDomain O₀) (_ : IsDiscreteValuationRing O₀) (_ : CharZero O₀)
      (_ : Algebra R O₀) (M₀ : Submonoid R) (_ : IsLocalization M₀ O₀) (r₀ : O₀ →+* 𝒪), IsLocalHom r₀ ∧
      Function.Injective r₀ ∧ r₀.comp (algebraMap R O₀) = ρ ∧ Function.Injective (algebraMap R O₀) ∧ SG.ValuedInNumberField r₀ ∧
      (∀ x : AlgebraicNumbers₂, IsAlgebraic (𝒪.subtype.comp r₀).range x) ∧ (l : O₀) ∈ maximalIdeal O₀ := by
  have hψρ : ∀ x, ((ρ x : 𝒪) : AlgebraicNumbers₂) = ψ x := fun x => by rw [← hρ]; rfl
  have hρi : Function.Injective ρ := fun x y h => hψ (by rw [← hψρ, ← hψρ, h])
  let P : Ideal R := (maximalIdeal 𝒪).comap ρ
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hlP : (l : R) ∈ P := by simpa [P, Ideal.mem_comap] using hm
  have hcz : CharZero R := ψ.charZero
  have hne : P ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hlP
    exact hl.ne_zero (Nat.cast_eq_zero.1 hlP)
  let O₀ := Localization.AtPrime P
  have hd : IsDomain O₀ := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have hv : IsDiscreteValuationRing O₀ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hne O₀
  have hinj : Function.Injective (algebraMap R O₀) := IsLocalization.injective O₀ P.primeCompl_le_nonZeroDivisors
  have hc0 : CharZero O₀ := charZero_of_injective_ringHom hinj
  have hu : ∀ y : P.primeCompl, IsUnit (ρ y) := fun y => by
    by_contra hy
    exact y.2 (show ρ y ∈ maximalIdeal 𝒪 from hy)
  let r₀ : O₀ →+* 𝒪 := IsLocalization.lift hu
  have hr : r₀.comp (algebraMap R O₀) = ρ := IsLocalization.lift_comp hu
  have hr' : ∀ a, r₀ (algebraMap R O₀ a) = ρ a := fun a => RingHom.congr_fun hr a
  have key : ∀ x : O₀, ∃ (a : R) (s : P.primeCompl), x * algebraMap R O₀ s = algebraMap R O₀ a := fun x => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj P.primeCompl x
    exact ⟨a, s, h⟩
  have hsu : ∀ s : P.primeCompl, IsUnit (algebraMap R O₀ s) := IsLocalization.map_units O₀
  refine ⟨O₀, inferInstance, hd, hv, hc0, inferInstance, P.primeCompl, inferInstance, r₀, ⟨fun x hx => ?_⟩, ?_, hr, hinj, ?_, ?_, ?_⟩
  · obtain ⟨a, s, h⟩ := key x
    have h1 : r₀ x * ρ s = ρ a := by rw [← hr' a, ← h, map_mul, hr']
    have h2 : IsUnit (ρ a) := h1 ▸ hx.mul (hu s)
    have h3 : a ∈ P.primeCompl := fun h' => (show ρ a ∈ maximalIdeal 𝒪 from h') h2
    exact isUnit_of_mul_isUnit_left (h ▸ hsu ⟨a, h3⟩)
  · refine (injective_iff_map_eq_zero r₀).2 fun x hx => ?_
    obtain ⟨a, s, h⟩ := key x
    have h1 : ρ a = 0 := by rw [← hr' a, ← h, map_mul, hx, zero_mul]
    have h2 : a = 0 := hρi (h1.trans (map_zero ρ).symm)
    rw [h2, map_zero] at h
    exact ((hsu s).mul_left_eq_zero).1 h
  · obtain ⟨K, hK, hx⟩ := exists_nf R ψ
    refine ⟨K, hK, fun x => ?_⟩
    obtain ⟨a, s, h⟩ := key x
    have h1 : ((r₀ x : 𝒪) : AlgebraicNumbers₂) * ψ s = ψ a := by
      rw [← hψρ, ← hψρ, ← hr' a, ← h, map_mul, hr']; rfl
    have h2 : ψ s ≠ 0 := fun e => (hu s).ne_zero (Subtype.ext (by rw [hψρ, e]; rfl))
    rw [eq_div_of_mul_eq h2 h1]
    exact div_mem (hx a) (hx s)
  · intro x
    have h1 : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicNumbers₂).2 (Algebra.IsAlgebraic.isAlgebraic x)
    exact h1.extendScalars (RingHom.injective_int (algebraMap ℤ (𝒪.subtype.comp r₀).range))
  · intro h
    have h1 : IsUnit (r₀ (l : O₀)) := IsUnit.map r₀ h
    rw [map_natCast] at h1
    exact hm h1
end NumberFieldLocalDvr
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait GenericallyEtaleCorrespondence CorrespondenceBaseChange₂)
namespace CorrespondenceComplexBaseChange
theorem specMap_comp_specMap₄ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    specMapOfRingHom₂ g ≫ specMapOfRingHom₂ f = specMapOfRingHom₂ (g.comp f) := by
  rw [← Spec.map_comp]; rfl
theorem top_le_pre {κ : Type} [Field κ] {Z : SmallScheme₂} (x : Sp κ ⟶ Z) (U : Z.Opens) :
    ⊤ ≤ x ⁻¹ᵁ U ↔ x (closedPoint κ) ∈ U := by
  constructor
  · intro h
    exact h (show closedPoint κ ∈ (⊤ : (Sp κ).Opens) from trivial)
  · intro h y _
    have hy : y = closedPoint κ := Subsingleton.elim _ _
    rw [hy]; exact h
theorem base_ex {𝒞 : Type*} [Category 𝒞] {E X Y Z W P : 𝒞} {g : E ⟶ X} {fe : E ⟶ Y} {f : X ⟶ Z} {m : Y ⟶ Z}
    (h : IsPullback g fe f m) {s : W ⟶ Y} {j : P ⟶ X} {q : P ⟶ W} (o : IsPullback j q f (s ≫ m)) :
    ∃ b : P ⟶ E, IsPullback b q fe s ∧ b ≫ g = j := by
  have hw : j ≫ f = (q ≫ s) ≫ m := by rw [Category.assoc]; exact o.w
  refine ⟨h.lift j (q ≫ s) hw, ?_, h.lift_fst _ _ _⟩
  exact IsPullback.of_right (by rw [h.lift_fst]; exact o) (h.lift_snd _ _ _) h
theorem isPullback_iso_comp {𝒞 : Type*} [Category 𝒞] {P P' X Y Z : 𝒞} {b : P ⟶ X} {f : P ⟶ Y} {g : X ⟶ Z} {k : Y ⟶ Z}
    (h : IsPullback b f g k) (e : P' ≅ P) {f' : P' ⟶ Y} (hf : e.hom ≫ f = f') : IsPullback (e.hom ≫ b) f' g k :=
  IsPullback.of_iso h e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [← hf]) (by simp) (by simp)
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {n : ℕ}
theorem corr_legs_comp_structureMap_eq {A : SmoothAmbientOverTrait O K n} (T : GenericallyEtaleCorrespondence A) : T.d₁ ≫ A.fe = T.d₂ ≫ A.fe := by
  have := EtaleCohomologyTheory.Trait.op (O := O) (K := K)
  rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, Category.assoc, ← A.sqe.w, reassoc_of% T.w₁, T.ov,
    reassoc_of% T.sq₂.w]
theorem correspondenceBaseChange₂_ex {A : SmoothAmbientOverTrait O K n} (T : GenericallyEtaleCorrespondence A) {X : SmallScheme₂} {L : Type} [CommRing L] (fX : X ⟶ Sp L) (σ : K →+* L)
    (b : X ⟶ A.Xe) (hb : IsPullback b fX A.fe (specMapOfRingHom₂ σ)) : ∃ cb : CorrespondenceBaseChange₂ T.d₁ T.d₂ b, cb.c₁ ≫ fX = cb.c₂ ≫ fX := by
  have hc : (pullback.fst T.d₂ b ≫ T.d₁) ≫ A.fe = (pullback.snd T.d₂ b ≫ fX) ≫ specMapOfRingHom₂ σ := by
    rw [Category.assoc, corr_legs_comp_structureMap_eq, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, hb.w]
  exact ⟨⟨_, pullback.fst _ _, hb.lift _ _ hc, pullback.snd _ _, IsPullback.of_hasPullback _ _, hb.lift_fst _ _ _⟩,
    hb.lift_snd _ _ _⟩
end
theorem bridge {k : Type} [Field k] [NumberField k] {D : SG.Dat k} {i : SG.Lev D} {R R' : Type} [CommRing R]
    [CommRing R'] {s₀ : 𝓞 k →+* R} {s₀' : 𝓞 k →+* R'} (S : SG.Sh i s₀) (S' : SG.Sh i s₀') (jM : S'.M ⟶ S.M)
    (j : S'.X ⟶ S.X) (φ : R →+* R') (hjc : j ≫ S.c = S'.c ≫ jM)
    (hpt : ∀ (T : Type) [CommRing T] (s : R' →+* T) (u : SG.NaiveModuliObject i T), S'.pt s u ≫ jM = S.pt (s.comp φ) u)
    {T : Type} [CommRing T] (s : R' →+* T) (x : Sp T ⟶ S'.X) (hx : x ≫ S'.f = specMapOfRingHom₂ s) (v : SG.NaiveModuliObject i T) :
    x ≫ S'.c = S'.pt s v ↔ x ≫ j ≫ S.c = S.pt (s.comp φ) v := by
  constructor
  · intro h
    rw [hjc, ← Category.assoc, h, hpt]
  · intro h
    obtain ⟨u, hu⟩ := S'.pt_surj s (x ≫ S'.c) (by simpa [SG.Sh.f] using hx)
    have h1 : S.pt (s.comp φ) u = S.pt (s.comp φ) v := by
      rw [← hpt, hu, Category.assoc, ← hjc, h]
    rw [← hu]
    exact (S'.pt_iff s u v).2 ((S.pt_iff _ u v).1 h1)
end CorrespondenceComplexBaseChange
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace IwahoriElementaryMatrices

section part1
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

theorem lt_one_le (z : DefiniteUnitaryGroup.Ew E u) (h : Valued.v z < 1) : Valued.v z ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : Valued.v z = 0
  · rw [h0]; exact zero_le
  rw [← WithZero.exp_log h0] at h ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  exact WithZero.exp_le_exp.2 (by omega)

theorem l_prime (hd : DegOne u l) : l.Prime := by
  have := DefiniteUnitaryGroup.res_fin u
  let _ := Fintype.ofFinite (ResidueField (u.adicCompletionIntegers E))
  have hc : Nat.card (ResidueField (u.adicCompletionIntegers E)) = l := by
    rw [AutomorphyLiftingStatement.card_res u, ← hd.1, UnitarySimilitudeShimura.qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨n, hp, hn⟩ := FiniteField.card (ResidueField (u.adicCompletionIntegers E))
    (ringChar (ResidueField (u.adicCompletionIntegers E)))
  set p := ringChar (ResidueField (u.adicCompletionIntegers E))
  have hlp : l = p ^ (n : ℕ) := by rw [← hc, Nat.card_eq_fintype_card, hn]
  have hres : residue (u.adicCompletionIntegers E) (p : u.adicCompletionIntegers E) = 0 := by
    rw [map_natCast]; exact ringChar.Nat.cast_ringChar
  have hnu : ¬ IsUnit (p : u.adicCompletionIntegers E) := by
    rw [← mem_nonunits_iff, ← mem_maximalIdeal, ← residue_eq_zero_iff]; exact hres
  have hv1 : Valued.v ((p : u.adicCompletionIntegers E) : DefiniteUnitaryGroup.Ew E u) ≠ 1 := fun h =>
    hnu ((HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).2 h)
  have hvp : Valued.v (p : DefiniteUnitaryGroup.Ew E u) < 1 := by
    have h1 := IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat (u := u) p
    refine lt_of_le_of_ne h1 ?_
    simpa using hv1
  have hl2 := hd.2
  rw [hlp, Nat.cast_pow, map_pow] at hl2
  have h0 : Valued.v (p : DefiniteUnitaryGroup.Ew E u) ≠ 0 := fun h => by
    rw [h, zero_pow n.ne_zero] at hl2; exact WithZero.exp_ne_zero hl2.symm
  rw [← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.exp_inj] at hl2
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hvp
  have hn1 : (n : ℕ) = 1 := by
    have := n.2
    simp only [nsmul_eq_mul] at hl2
    nlinarith
  rw [hlp, hn1, pow_one]; exact hp

theorem nat_small (hd : DegOne u l) {a : ℕ} (ha : a < l) (h : Valued.v (a : DefiniteUnitaryGroup.Ew E u) < 1) : a = 0 := by
  have h1 := IwahoriModel.DiagonalLatticeDivisibility.int_dvd hd (l_prime hd) 1 (a : ℤ) (by push_cast; simpa using lt_one_le _ h)
  rw [pow_one, Int.natCast_dvd_natCast] at h1
  exact Nat.eq_zero_of_dvd_of_lt h1 ha

theorem nat_eq (hd : DegOne u l) {a b : ℕ} (ha : a < l) (hb : b < l)
    (h : Valued.v ((a : DefiniteUnitaryGroup.Ew E u) - b) < 1) : a = b := by
  rcases le_total a b with hab | hab
  · have : b - a = 0 := nat_small hd (by omega) (by
      rw [Valuation.map_sub_swap] at h; rwa [Nat.cast_sub hab])
    omega
  · have : a - b = 0 := nat_small hd (by omega) (by rwa [Nat.cast_sub hab])
    omega

theorem repRes (hd : DegOne u l) (z : DefiniteUnitaryGroup.Ew E u) (hz : Valued.v z ≤ 1) :
    ∃ n : Fin l, Valued.v (z - ((n.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) < 1 := by
  have hp := l_prime hd
  obtain ⟨n, c', e⟩ := IwahoriModel.DegreeOnePlaceValuation.approx hd hp (⟨z, hz⟩ : u.adicCompletionIntegers E) 1
  have e' : z = (n : DefiniteUnitaryGroup.Ew E u) + l * (c' : DefiniteUnitaryGroup.Ew E u) := by
    have := congrArg Subtype.val e; simpa using this
  have hn : (n : DefiniteUnitaryGroup.Ew E u) = ((n % l : ℕ) : DefiniteUnitaryGroup.Ew E u) + l * ((n / l : ℕ) : DefiniteUnitaryGroup.Ew E u) := by
    exact_mod_cast (Nat.mod_add_div n l).symm
  refine ⟨⟨n % l, Nat.mod_lt _ hp.pos⟩, ?_⟩
  have : z - ((n % l : ℕ) : DefiniteUnitaryGroup.Ew E u) = (l : DefiniteUnitaryGroup.Ew E u) * (((n / l : ℕ) : DefiniteUnitaryGroup.Ew E u) + c') := by
    rw [e', hn]; ring
  simp only
  rw [this, map_mul, hd.2]
  have h2 : Valued.v (((n / l : ℕ) : DefiniteUnitaryGroup.Ew E u) + c') ≤ 1 :=
    (Valuation.map_add _ _ _).trans (max_le (IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _) c'.2)
  calc WithZero.exp (-1 : ℤ) * Valued.v (((n / l : ℕ) : DefiniteUnitaryGroup.Ew E u) + c') ≤ WithZero.exp (-1 : ℤ) * 1 :=
        by gcongr
    _ < 1 := by rw [mul_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem valued_mul_lt_one {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a ≤ 1) (hb : Valued.v b < 1) : Valued.v (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_left' ha).trans_lt hb
theorem int_mul {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb
theorem valued_sub_lt_one {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a < 1) (hb : Valued.v b < 1) : Valued.v (a - b) < 1 :=
  (Valuation.map_sub _ _ _).trans_lt (max_lt ha hb)
theorem int_sub {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a - b) ≤ 1 :=
  (Valuation.map_sub _ _ _).trans (max_le ha hb)
theorem int_add {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a + b) ≤ 1 :=
  (Valuation.map_add _ _ _).trans (max_le ha hb)
theorem int_nat (a : ℕ) : Valued.v (a : DefiniteUnitaryGroup.Ew E u) ≤ 1 := IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _

theorem inv_int_iff (hd : DegOne u l) (z : DefiniteUnitaryGroup.Ew E u) : Valued.v ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ * z) ≤ 1 ↔ Valued.v z < 1 := by
  rw [map_mul, map_inv₀, hd.2]
  constructor
  · intro h
    have : WithZero.exp (-1 : ℤ) * ((WithZero.exp (-1 : ℤ))⁻¹ * Valued.v z) ≤ WithZero.exp (-1 : ℤ) * 1 := by gcongr
    rw [← mul_assoc, mul_inv_cancel₀ (WithZero.exp_ne_zero), one_mul, mul_one] at this
    exact this.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  · intro h
    have : (WithZero.exp (-1 : ℤ))⁻¹ * Valued.v z ≤ (WithZero.exp (-1 : ℤ))⁻¹ * WithZero.exp (-1 : ℤ) := by
      gcongr; exact lt_one_le z h
    rwa [inv_mul_cancel₀ (WithZero.exp_ne_zero)] at this

theorem valued_prime_mul_lt_one (hd : DegOne u l) {z : DefiniteUnitaryGroup.Ew E u} (hz : Valued.v z ≤ 1) : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) * z) < 1 := by
  have h1 : Valued.v (l : DefiniteUnitaryGroup.Ew E u) < 1 := by rw [hd.2, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  rw [mul_comm]; exact valued_mul_lt_one hz h1

theorem doubleCosetOperator_eq_sum₂ {G A T : Type} [Group G] [AddCommGroup A] [Fintype T] (H : Subgroup G) (g : G) (t : T → G)
    (ht : ∀ N, t N ∈ H) (hinj : ∀ N N', g⁻¹ * ((t N)⁻¹ * t N') * g ∈ H → N = N')
    (hsurj : ∀ h ∈ H, ∃ N, g⁻¹ * ((t N)⁻¹ * h) * g ∈ H) (f : G → A) (hf : IsRightInvariantUnder H f) (x : G) :
    doubleCosetOperator₄ H H g f x = ∑ N, f (x * (t N * g)) := by
  have hb : Set.BijOn (fun N => ((t N * g : G) : G ⧸ H)) Set.univ (MulAction.orbit H (g : G ⧸ H)) := by
    refine ⟨fun N _ => ⟨⟨t N, ht N⟩, rfl⟩, fun N _ N' _ e => hinj N N' ?_, fun c hc => ?_⟩
    · have := QuotientGroup.eq.1 e
      convert this using 1; group
    · obtain ⟨⟨h, hh⟩, rfl⟩ := hc
      obtain ⟨N, hN⟩ := hsurj h hh
      refine ⟨N, trivial, ?_⟩
      show ((t N * g : G) : G ⧸ H) = ((h * g : G) : G ⧸ H)
      refine QuotientGroup.eq.2 ?_
      convert hN using 1; group
  unfold doubleCosetOperator₄
  rw [← finsum_mem_eq_of_bijOn _ hb (fun _ _ => rfl), finsum_mem_univ, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun N _ => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H (t N * g)
  rw [hk, ← mul_assoc, hf _ _ k.2]
end part1

section part2
variable {E : Type} [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E)

def localTransvection (a b : Ixh) (hab : a ≠ b) (c : DefiniteUnitaryGroup.Ew E u) : LocalGL₃ u :=
  ⟨1 + Matrix.single a b c, 1 - Matrix.single a b c,
    by rw [add_mul, mul_sub, mul_sub, one_mul, mul_one]; simp [hab.symm],
    by rw [sub_mul, mul_add, mul_add, one_mul, mul_one]; simp [hab.symm]⟩

theorem localTransvection_val (a b : Ixh) (hab : a ≠ b) (c : DefiniteUnitaryGroup.Ew E u) : (localTransvection u a b hab c).val = 1 + Matrix.single a b c := rfl
theorem localTransvection_inv_val (a b : Ixh) (hab : a ≠ b) (c : DefiniteUnitaryGroup.Ew E u) :
    ((localTransvection u a b hab c)⁻¹).val = 1 - Matrix.single a b c := rfl

theorem localTransvection_mul (a b : Ixh) (hab : a ≠ b) (c d : DefiniteUnitaryGroup.Ew E u) : localTransvection u a b hab c * localTransvection u a b hab d = localTransvection u a b hab (c + d) := by
  ext1
  show (1 + Matrix.single a b c) * (1 + Matrix.single a b d) = 1 + Matrix.single a b (c + d)
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, Matrix.single_add]; simp [hab.symm]; abel

theorem localTransvection_inv (a b : Ixh) (hab : a ≠ b) (c : DefiniteUnitaryGroup.Ew E u) : (localTransvection u a b hab c)⁻¹ = localTransvection u a b hab (-c) := by
  ext1
  show 1 - Matrix.single a b c = 1 + Matrix.single a b (-c)
  rw [← Matrix.single_neg]; abel

theorem permMatrix_val_apply (σ : Equiv.Perm Ixh) (x y : Ixh) :
    (localPermutationMatrix₂ u σ).val x y = if x = σ y then 1 else 0 := by
  show (σ⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u)) x y = _
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.Perm.inv_def]
  by_cases h : x = σ y
  · subst h; simp
  · rw [if_neg h, if_neg]; rintro rfl; simp at h

theorem permMatrix_inv_val_apply (σ : Equiv.Perm Ixh) (x y : Ixh) :
    ((localPermutationMatrix₂ u σ)⁻¹).val x y = if σ x = y then 1 else 0 := by
  show (σ.permMatrix (DefiniteUnitaryGroup.Ew E u)) x y = _
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp [Equiv.toPEquiv_apply]

theorem permMatrix_conj_val_apply (σ : Equiv.Perm Ixh) (M : LocalGL₃ u) (x y : Ixh) :
    ((localPermutationMatrix₂ u σ)⁻¹ * M * localPermutationMatrix₂ u σ).val x y = M.val (σ x) (σ y) := by
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
  simp only [permMatrix_val_apply, Matrix.mul_apply, permMatrix_inv_val_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem localPermutationMatrix_mul (σ τ : Equiv.Perm Ixh) : localPermutationMatrix₂ u σ * localPermutationMatrix₂ u τ = localPermutationMatrix₂ u (σ * τ) := by
  ext1
  show σ⁻¹.permMatrix _ * τ⁻¹.permMatrix _ = (σ * τ)⁻¹.permMatrix _
  rw [← Matrix.permMatrix_mul, mul_inv_rev]

theorem localPermutationMatrix_one : localPermutationMatrix₂ u 1 = 1 := by
  ext1; show (1 : Equiv.Perm Ixh)⁻¹.permMatrix _ = 1; simp
end part2

section part3
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem valued_entry_le_one_of_mem {k : LocalGL₃ u} (hk : k ∈ KLf u) (x y : Ixh) : Valued.v (k.val x y) ≤ 1 := (UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 hk).1 x y
theorem valued_inv_entry_le_one_of_mem {k : LocalGL₃ u} (hk : k ∈ KLf u) (x y : Ixh) : Valued.v ((k⁻¹).val x y) ≤ 1 := (UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 hk).2 x y

theorem memIw (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) (k : LocalGL₃ u) :
    k ∈ IwH u l hl ↔ k ∈ KLf u ∧ ∀ x y : Ixh, y.val < x.val → Valued.v (k.val x y) < 1 := by
  rw [(hc E u l hl hd sAll).1 k]
  constructor
  · rintro ⟨hk, h⟩; exact ⟨hk, fun x y hxy => h x.val ⟨by omega, x.2⟩ x y hxy le_rfl⟩
  · rintro ⟨hk, h⟩; exact ⟨hk, fun b _ x y hy hx => h x y (by omega)⟩

theorem permMatrix_mem_kLf (σ : Equiv.Perm Ixh) : localPermutationMatrix₂ u σ ∈ KLf u := by
  refine UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [permMatrix_val_apply]; split_ifs <;> simp
  · rw [permMatrix_inv_val_apply]; split_ifs <;> simp

theorem localTransvection_natCast_mem_integral (a b : Ixh) (hab : a ≠ b) (c : ℕ) : localTransvection u a b hab (c : DefiniteUnitaryGroup.Ew E u) ∈ KLf u := by
  refine UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [localTransvection_val, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    refine int_add (by split_ifs <;> simp) (by split_ifs <;> simp [int_nat])
  · rw [localTransvection_inv_val, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
    refine int_sub (by split_ifs <;> simp) (by split_ifs <;> simp [int_nat])

theorem localTransvection_mem_iwahori (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) (a b : Ixh) (hab : a.val < b.val) (c : ℕ) :
    localTransvection u a b (Fin.ne_of_lt hab) (c : DefiniteUnitaryGroup.Ew E u) ∈ IwH u l hl := by
  refine (memIw hc hd _).2 ⟨localTransvection_natCast_mem_integral a b _ c, fun x y hxy => ?_⟩
  rw [localTransvection_val, Matrix.add_apply, Matrix.one_apply_ne (fun e => by subst e; omega), Matrix.single_apply,
    if_neg (fun h => by rcases h with ⟨rfl, rfl⟩; omega)]
  simp

theorem diag_unit (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {k : LocalGL₃ u} (hk : k ∈ IwH u l hl) (b : Ixh) :
    Valued.v (k.val b b) = 1 ∧ Valued.v ((k⁻¹).val b b) = 1 := by
  have hk' : k⁻¹ ∈ IwH u l hl := inv_mem hk
  obtain ⟨hK, hlo⟩ := (memIw hc hd k).1 hk
  obtain ⟨hK', hlo'⟩ := (memIw hc hd _).1 hk'
  have e : (k.val * (k⁻¹).val) b b = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at e
  have hs : Valued.v (∑ y ∈ Finset.univ.erase b, k.val b y * (k⁻¹).val y b) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun y hy => ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hy)) with h | h
    · rw [mul_comm]; exact valued_mul_lt_one (valued_inv_entry_le_one_of_mem hK y b) (hlo b y h)
    · exact valued_mul_lt_one (valued_entry_le_one_of_mem hK b y) (hlo' y b h)
  have hp : Valued.v (k.val b b * (k⁻¹).val b b) = 1 := by
    have : k.val b b * (k⁻¹).val b b = 1 - ∑ y ∈ Finset.univ.erase b, k.val b y * (k⁻¹).val y b := by
      rw [← e]; ring
    rw [this, Valuation.map_one_sub_of_lt _ hs]
  rw [map_mul] at hp
  have h1 := valued_entry_le_one_of_mem hK b b
  have h2 := valued_inv_entry_le_one_of_mem hK b b
  constructor
  · refine le_antisymm h1 ?_
    calc (1 : WithZero (Multiplicative ℤ)) = _ := hp.symm
      _ ≤ Valued.v (k.val b b) * 1 := by gcongr
      _ = _ := mul_one _
  · refine le_antisymm h2 ?_
    calc (1 : WithZero (Multiplicative ℤ)) = _ := hp.symm
      _ ≤ 1 * Valued.v ((k⁻¹).val b b) := by gcongr
      _ = _ := one_mul _
end part3

end IwahoriElementaryMatrices
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace IwahoriRowReduction
open IwahoriElementaryMatrices
section part4
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

def lowerSwapIndex (i : ℕ) (h2 : i < 2 * Rank.r) : Ixh := ⟨i - 1, by omega⟩
def upperSwapIndex (i : ℕ) (h2 : i < 2 * Rank.r) : Ixh := ⟨i, h2⟩
theorem ab_lt {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) : (lowerSwapIndex i h2).val < (upperSwapIndex i h2).val := by
  simp only [lowerSwapIndex, upperSwapIndex]; omega

theorem adjacentTransposition_eq_swap {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) : adjacentTransposition i = Equiv.swap (lowerSwapIndex i h2) (upperSwapIndex i h2) := by
  unfold adjacentTransposition; rw [dif_pos ⟨h1, h2⟩]; rfl

theorem adjacentTransposition_lt {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (x y : Ixh) (hxy : y.val < x.val)
    (hn : ¬ (x = upperSwapIndex i h2 ∧ y = lowerSwapIndex i h2)) : (adjacentTransposition i y).val < (adjacentTransposition i x).val := by
  rw [adjacentTransposition_eq_swap h1 h2, Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.ext_iff, lowerSwapIndex, upperSwapIndex] at hn ⊢
  split_ifs <;> simp_all <;> omega

theorem single_mul_entry (a b : Ixh) (d : DefiniteUnitaryGroup.Ew E u) (K : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (p q : Ixh) :
    (Matrix.single a b d * K) p q = if p = a then d * K b q else 0 := by
  rw [Matrix.mul_apply]
  by_cases hp : p = a
  · subst hp; rw [if_pos rfl, Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  · rw [if_neg hp]; refine Finset.sum_eq_zero fun y _ => ?_; simp [Ne.symm hp]

theorem diag_near (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {k : LocalGL₃ u} (hk : k ∈ IwH u l hl) (b : Ixh) :
    Valued.v (k.val b b * (k⁻¹).val b b - 1) < 1 := by
  have hk' : k⁻¹ ∈ IwH u l hl := inv_mem hk
  obtain ⟨hK, hlo⟩ := (memIw hc hd k).1 hk
  obtain ⟨hK', hlo'⟩ := (memIw hc hd _).1 hk'
  have e : (k.val * (k⁻¹).val) b b = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at e
  have hs : Valued.v (∑ y ∈ Finset.univ.erase b, k.val b y * (k⁻¹).val y b) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun y hy => ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hy)) with h | h
    · rw [mul_comm]; exact valued_mul_lt_one (valued_inv_entry_le_one_of_mem hK y b) (hlo b y h)
    · exact valued_mul_lt_one (valued_entry_le_one_of_mem hK b y) (hlo' y b h)
  have : k.val b b * (k⁻¹).val b b - 1 = -∑ y ∈ Finset.univ.erase b, k.val b y * (k⁻¹).val y b := by
    rw [← e]; ring
  rw [this, Valuation.map_neg]; exact hs

def iwahoriCellUnipotent (i : ℕ) (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (c : Fin l) : LocalGL₃ u :=
  localTransvection u (lowerSwapIndex i h2) (upperSwapIndex i h2) (Fin.ne_of_lt (ab_lt h1 h2)) ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u)

theorem reflectionOperator_eq_sum (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) {A : Type} [AddCommGroup A]
    (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (x : LocalGL₃ u) :
    opS u l hl i f x = ∑ c : Fin l, f (x * (iwahoriCellUnipotent i h1 h2 c * localPermutationMatrix₂ u (adjacentTransposition i))) := by
  have hab := Fin.ne_of_lt (ab_lt h1 h2)
  set a := lowerSwapIndex i h2
  set b := upperSwapIndex i h2
  refine doubleCosetOperator_eq_sum₂ _ _ _ (fun c => localTransvection_mem_iwahori hc hd _ _ (ab_lt h1 h2) _) (fun c c' hm => ?_) (fun k hk => ?_) f hf x
  · simp only [localTransvection_inv, localTransvection_mul] at hm
    have := ((memIw hc hd _).1 hm).2 b a (ab_lt h1 h2)
    rw [permMatrix_conj_val_apply, adjacentTransposition_eq_swap h1 h2, Equiv.swap_apply_right, Equiv.swap_apply_left, localTransvection_val, Matrix.add_apply,
      Matrix.one_apply_ne hab, Matrix.single_apply_same, zero_add, neg_add_eq_sub] at this
    exact Fin.ext (nat_eq hd c.2 c'.2 (by rwa [Valuation.map_sub_swap]))
  · obtain ⟨hK, hlo⟩ := (memIw hc hd k).1 hk
    obtain ⟨hu1, hu2⟩ := diag_unit hc hd hk b
    have hw := diag_near hc hd hk b
    obtain ⟨c, hcv⟩ := repRes hd (k.val a b * (k⁻¹).val b b) (int_mul (valued_entry_le_one_of_mem hK a b) (valued_inv_entry_le_one_of_mem hK b b))
    refine ⟨c, (memIw hc hd _).2 ⟨?_, fun x y hxy => ?_⟩⟩
    · exact mul_mem (mul_mem (inv_mem (permMatrix_mem_kLf _)) (mul_mem (inv_mem (localTransvection_natCast_mem_integral _ _ _ _)) hK)) (permMatrix_mem_kLf _)
    rw [permMatrix_conj_val_apply, localTransvection_inv, Units.val_mul, localTransvection_val, add_mul, one_mul, Matrix.add_apply, single_mul_entry]
    by_cases hn : x = b ∧ y = a
    · obtain ⟨rfl, rfl⟩ := hn
      rw [adjacentTransposition_eq_swap h1 h2, Equiv.swap_apply_right, Equiv.swap_apply_left, if_pos rfl]
      have e : (k.val a b + -((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) * k.val b b) * (k⁻¹).val b b =
          (k.val a b * (k⁻¹).val b b - ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) -
            ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) * (k.val b b * (k⁻¹).val b b - 1) := by ring
      have hsm : Valued.v ((k.val a b + -((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) * k.val b b) * (k⁻¹).val b b) < 1 := by
        rw [e]; exact valued_sub_lt_one hcv (valued_mul_lt_one (int_nat _) hw)
      rwa [map_mul, hu2, mul_one] at hsm
    · have hl' := adjacentTransposition_lt h1 h2 x y hxy hn
      have h3 := hlo _ _ hl'
      split_ifs with hp
      · have h4 : (adjacentTransposition i y).val < b.val := by have := ab_lt h1 h2; rw [hp] at hl'; omega
        exact (Valuation.map_add _ _ _).trans_lt (max_lt h3 (valued_mul_lt_one (by rw [Valuation.map_neg]; exact int_nat _)
          (hlo _ _ h4)))
      · rwa [add_zero]
end part4

section part5
theorem out_rel {G : Type} [Group G] (H : Subgroup G) (k : G) (c : G ⧸ H) :
    (k * c.out)⁻¹ * (k • c).out ∈ H := by
  refine QuotientGroup.eq.1 ?_
  rw [QuotientGroup.out_eq']
  conv_rhs => rw [← QuotientGroup.out_eq' c]
  rfl

theorem rInv_doubleCosetOperator {G A : Type} [Group G] [AddCommGroup A] (H₁ H₂ : Subgroup G) (g : G) (f : G → A)
    (hf : IsRightInvariantUnder H₂ f) : IsRightInvariantUnder H₁ (doubleCosetOperator₄ H₁ H₂ g f) := by
  intro x k hk
  unfold doubleCosetOperator₄
  have hb : Set.BijOn (fun c : G ⧸ H₂ => k • c) (MulAction.orbit H₁ (g : G ⧸ H₂)) (MulAction.orbit H₁ (g : G ⧸ H₂)) := by
    refine ⟨fun c hc => ?_, fun c _ c' _ e => smul_left_cancel k e, fun c hc => ?_⟩
    · obtain ⟨⟨h, hh⟩, rfl⟩ := hc
      exact ⟨⟨k * h, mul_mem hk hh⟩, show ((k * h : G)) • (g : G ⧸ H₂) = k • (h • (g : G ⧸ H₂)) from mul_smul k h _⟩
    · obtain ⟨⟨h, hh⟩, rfl⟩ := hc
      refine ⟨(k⁻¹ * h) • (g : G ⧸ H₂), ⟨⟨k⁻¹ * h, mul_mem (inv_mem hk) hh⟩, rfl⟩, ?_⟩
      show k • ((k⁻¹ * h) • (g : G ⧸ H₂)) = h • (g : G ⧸ H₂)
      rw [← mul_smul, mul_inv_cancel_left]
  symm
  rw [← finsum_mem_eq_of_bijOn _ hb (fun _ _ => rfl)]
  refine finsum_mem_congr rfl fun c _ => ?_
  have := hf (x * (k * c.out)) _ (out_rel H₂ k c)
  rw [mul_assoc x, mul_inv_cancel_left] at this
  rw [this, mul_assoc]

variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem permMatrix_mul_elemA (σ : Equiv.Perm Ixh) (a b : Ixh) (hab : a ≠ b) (c : DefiniteUnitaryGroup.Ew E u) :
    localPermutationMatrix₂ u σ * localTransvection u a b hab c = localTransvection u (σ a) (σ b) (σ.injective.ne hab) c * localPermutationMatrix₂ u σ := by
  have e : (localPermutationMatrix₂ u σ)⁻¹ * localTransvection u (σ a) (σ b) (σ.injective.ne hab) c * localPermutationMatrix₂ u σ = localTransvection u a b hab c := by
    ext1
    refine Matrix.ext fun x y => ?_
    rw [permMatrix_conj_val_apply]
    simp only [localTransvection_val, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, σ.injective.eq_iff]
  rw [← e]; group
end part5

section part6
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

def transpositionProduct : ℕ → Equiv.Perm Ixh
  | 0 => 1
  | k + 1 => transpositionProduct k * adjacentTransposition (k + 1)

theorem transpositionProduct_fixed : ∀ (k : ℕ) (m : Ixh), k < m.val → transpositionProduct k m = m
  | 0, m, _ => rfl
  | k + 1, m, hm => by
    show transpositionProduct k (adjacentTransposition (k + 1) m) = m
    have : adjacentTransposition (k + 1) m = m := by
      unfold adjacentTransposition; split_ifs with h
      · rw [Equiv.swap_apply_of_ne_of_ne] <;> intro e <;> rw [Fin.ext_iff] at e <;> simp at e <;> omega
      · rfl
    rw [this, transpositionProduct_fixed k m (by omega)]

theorem transpositionProduct_apply_top : ∀ (k : ℕ) (hk : k < 2 * Rank.r), transpositionProduct k ⟨k, hk⟩ = ⟨0, by omega⟩
  | 0, _ => rfl
  | k + 1, hk => by
    show transpositionProduct k (adjacentTransposition (k + 1) ⟨k + 1, hk⟩) = _
    have : adjacentTransposition (k + 1) ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
      rw [adjacentTransposition_eq_swap (by omega) hk]; exact Equiv.swap_apply_right _ _
    rw [this, transpositionProduct_apply_top k]

def extN (k : ℕ) (N : Fin k → Fin l) (j : ℕ) : DefiniteUnitaryGroup.Ew E u := if h : j < k then (((N ⟨j, h⟩).val : ℕ) : DefiniteUnitaryGroup.Ew E u) else 0
def firstRowEntries (k : ℕ) (N : Fin k → Fin l) : PairAcrossCut 1 → DefiniteUnitaryGroup.Ew E u := fun p => extN k N (p.1.2.val - 1)
def firstRowUnipotent (k : ℕ) (N : Fin k → Fin l) : LocalGL₃ u := upU 1 (firstRowEntries (u := u) k N)

theorem extN_snoc (k : ℕ) (N : Fin k → Fin l) (c : Fin l) (j : ℕ) : extN (u := u) (k + 1) (Fin.snoc N c) j =
    if j < k then extN (u := u) k N j else if j = k then ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) else 0 := by
  unfold extN
  by_cases h : j < k
  · rw [dif_pos (by omega), if_pos h, dif_pos h]; simp [Fin.snoc, h]
  · rw [if_neg h]
    by_cases h' : j = k
    · subst h'; rw [dif_pos (by omega), if_pos rfl]; simp [Fin.snoc]
    · rw [dif_neg (by omega), if_neg h']

def zeroIndex : Ixh := ⟨0, by have := Rank.pos; omega⟩

theorem cutMatrix_mul_single (M : PairAcrossCut 1 → DefiniteUnitaryGroup.Ew E u) (b : Ixh) (d : DefiniteUnitaryGroup.Ew E u) :
    cutMatrix 1 M * Matrix.single zeroIndex b d = 0 := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z.val = 0
  · have : cutMatrix 1 M x z = 0 := by unfold cutMatrix; rw [Matrix.of_apply, dif_neg (by omega)]
    rw [this, zero_mul]
  · rw [Matrix.single_apply, if_neg (fun h => hz (by rw [← h.1]; rfl)), mul_zero]

theorem upperUnipotent_val₂ (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : (upU j M).val = 1 + cutMatrix j M := rfl


theorem firstRowUnipotent_snoc (k : ℕ) (hk : k + 1 < 2 * Rank.r) (N : Fin k → Fin l) (c : Fin l) :
    firstRowUnipotent (u := u) (k + 1) (Fin.snoc N c) =
      firstRowUnipotent k N * localTransvection u zeroIndex ⟨k + 1, hk⟩ (by rw [Ne, Fin.ext_iff]; simp [zeroIndex]) ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) := by
  ext1
  rw [Units.val_mul, firstRowUnipotent, firstRowUnipotent, upperUnipotent_val₂, upperUnipotent_val₂, localTransvection_val, mul_add, mul_one, add_mul, one_mul, cutMatrix_mul_single, add_zero]
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.add_apply, cutMatrix, Matrix.of_apply, firstRowEntries, extN_snoc, Matrix.single_apply, zeroIndex, Fin.ext_iff]
  rw [add_assoc]
  congr 1
  by_cases hx : x.val = 0
  · by_cases hy : 1 ≤ y.val
    · rw [dif_pos ⟨by omega, hy⟩, dif_pos ⟨by omega, hy⟩]
      by_cases h3 : y.val - 1 < k
      · rw [if_pos h3, if_neg (by omega), add_zero]
      · rw [if_neg h3]
        by_cases h4 : y.val - 1 = k
        · rw [if_pos h4, if_pos ⟨hx.symm, by omega⟩]; unfold extN; rw [dif_neg (by omega), zero_add]
        · rw [if_neg h4, if_neg (by omega)]; unfold extN; rw [dif_neg (by omega)]; simp
    · rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), add_zero]
  · rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), add_zero]

theorem firstRowUnipotent_zero₂ (N : Fin 0 → Fin l) : firstRowUnipotent (u := u) 0 N = 1 := by
  ext1
  rw [firstRowUnipotent, upperUnipotent_val₂]
  refine Matrix.ext fun x y => ?_
  simp [cutMatrix, firstRowEntries, extN]

def comp {A : Type} [AddCommGroup A] (hl : l ≠ 0) : ℕ → (LocalGL₃ u → A) → LocalGL₃ u → A
  | 0, f => f
  | k + 1, f => comp hl k (opS u l hl (k + 1) f)

theorem chain (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) (hl : l ≠ 0) {A : Type} [AddCommGroup A] :
    ∀ (k : ℕ) (hk : k < 2 * Rank.r) (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (x : LocalGL₃ u),
      comp hl k f x = ∑ N : Fin k → Fin l, f (x * (firstRowUnipotent k N * localPermutationMatrix₂ u (transpositionProduct k)))
  | 0, _, f, _, x => by
    simp only [comp, firstRowUnipotent_zero₂, one_mul]
    rw [Fintype.sum_unique]; show f x = f (x * localPermutationMatrix₂ u 1); rw [localPermutationMatrix_one, mul_one]
  | k + 1, hk, f, hf, x => by
    show comp hl k (opS u l hl (k + 1) f) x = _
    rw [chain hc hd hl k (by omega) _ (rInv_doubleCosetOperator _ _ _ _ hf) x]
    rw [← (Fin.snocEquiv fun _ => Fin l).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun N _ => ?_
    refine (reflectionOperator_eq_sum hc hd (by omega) hk f hf _).trans ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    show x * (firstRowUnipotent k N * localPermutationMatrix₂ u (transpositionProduct k)) * (iwahoriCellUnipotent (k + 1) (by omega) hk c * localPermutationMatrix₂ u (adjacentTransposition (k + 1))) =
      x * (firstRowUnipotent (k + 1) (Fin.snoc N c) * localPermutationMatrix₂ u (transpositionProduct k * adjacentTransposition (k + 1)))
    rw [firstRowUnipotent_snoc k hk, ← localPermutationMatrix_mul, iwahoriCellUnipotent]
    have e := permMatrix_mul_elemA (u := u) (transpositionProduct k) (lowerSwapIndex (k + 1) hk) (upperSwapIndex (k + 1) hk) (Fin.ne_of_lt (ab_lt (by omega) hk))
      ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u)
    have ha : transpositionProduct k (lowerSwapIndex (k + 1) hk) = zeroIndex := by
      have : lowerSwapIndex (k + 1) hk = ⟨k, by omega⟩ := Fin.ext (by simp [lowerSwapIndex])
      rw [this, transpositionProduct_apply_top k]; rfl
    have hb : transpositionProduct k (upperSwapIndex (k + 1) hk) = ⟨k + 1, hk⟩ := transpositionProduct_fixed k _ (by simp [upperSwapIndex])
    have e2 : ∀ (a' b' : Ixh) (h' : a' ≠ b'), a' = zeroIndex → b' = ⟨k + 1, hk⟩ →
        localTransvection u a' b' h' ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) =
          localTransvection u zeroIndex ⟨k + 1, hk⟩ (by rw [Ne, Fin.ext_iff]; simp [zeroIndex]) ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) := by
      rintro a' b' h' rfl rfl; rfl
    rw [e2 _ _ _ ha hb] at e
    simp only [mul_assoc]
    rw [← mul_assoc (localPermutationMatrix₂ u (transpositionProduct k)), e, mul_assoc]
end part6

end IwahoriRowReduction
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace FunctionStabilizerGeneration
open IwahoriElementaryMatrices IwahoriRowReduction
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

def rightStabilizer {G A : Type} [Group G] (f : G → A) : Subgroup G where
  carrier := {k | ∀ x, f (x * k) = f x}
  mul_mem' {a b} ha hb x := by
    simp only [Set.mem_ofPred_eq] at ha hb; rw [← mul_assoc, hb, ha]
  one_mem' x := by simp
  inv_mem' {k} hk x := by
    simp only [Set.mem_ofPred_eq] at hk ⊢; rw [← hk (x * k⁻¹), inv_mul_cancel_right]

theorem valued_add_lt_one {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a < 1) (hb : Valued.v b < 1) : Valued.v (a + b) < 1 :=
  (Valuation.map_add _ _ _).trans_lt (max_lt ha hb)

theorem upperSwapIndex_ne_lowerSwapIndex {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) : upperSwapIndex i h2 ≠ lowerSwapIndex i h2 := fun e => by
  have := ab_lt h1 h2; rw [e] at this; omega

theorem localTransvection_mem_integral (a b : Ixh) (hab : a ≠ b) (c : DefiniteUnitaryGroup.Ew E u) (hc : Valued.v c ≤ 1) : localTransvection u a b hab c ∈ KLf u := by
  refine UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [localTransvection_val, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    exact int_add (by split_ifs <;> simp) (by split_ifs <;> simp [hc])
  · rw [localTransvection_inv_val, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
    exact int_sub (by split_ifs <;> simp) (by split_ifs <;> simp [hc])

theorem localTransvection_mem_parahoric (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (c : DefiniteUnitaryGroup.Ew E u)
    (hcv : Valued.v c ≤ 1) : localTransvection u (upperSwapIndex i h2) (lowerSwapIndex i h2) (upperSwapIndex_ne_lowerSwapIndex h1 h2) c ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  refine ((hc E u l hl hd (indicesExcept i)).1 _).2 ⟨localTransvection_mem_integral _ _ _ c hcv, fun b hb x y hy hx => ?_⟩
  have hb' : 1 ≤ b ∧ b < 2 * Rank.r ∧ b ≠ i := hb
  rw [localTransvection_val, Matrix.add_apply, Matrix.one_apply_ne (fun e => by subst e; omega), Matrix.single_apply, if_neg]
  · simp
  · rintro ⟨rfl, rfl⟩
    simp only [lowerSwapIndex, upperSwapIndex] at hy hx
    exact hb'.2.2 (by omega)

theorem swap_mem_parahoricSubgroup (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) :
    localPermutationMatrix₂ u (adjacentTransposition i) ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  refine ((hc E u l hl hd (indicesExcept i)).1 _).2 ⟨permMatrix_mem_kLf _, fun b hb x y hy hx => ?_⟩
  have hb' : 1 ≤ b ∧ b < 2 * Rank.r ∧ b ≠ i := hb
  rw [permMatrix_val_apply, if_neg]
  · simp
  intro e
  rw [adjacentTransposition_eq_swap h1 h2, Equiv.swap_apply_def] at e
  split_ifs at e with h3 h4
  · subst e; simp only [Fin.ext_iff, lowerSwapIndex, upperSwapIndex] at h3 hy hx; omega
  · subst e; simp only [Fin.ext_iff, lowerSwapIndex, upperSwapIndex] at h4 hy hx; omega
  · subst e; omega

theorem permMatrix_mul_val_apply (σ : Equiv.Perm Ixh) (g : LocalGL₃ u) (z y : Ixh) : (localPermutationMatrix₂ u σ * g).val z y = g.val (σ⁻¹ z) y := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ z)]
  · rw [permMatrix_val_apply, if_pos (by simp), one_mul]
  · intro w _ hw; rw [permMatrix_val_apply, if_neg, zero_mul]; rintro rfl; simp at hw
  · simp

theorem elem_mul_ent (a b : Ixh) (hab : a ≠ b) (c : DefiniteUnitaryGroup.Ew E u) (g : LocalGL₃ u) (z y : Ixh) :
    (localTransvection u a b hab c * g).val z y = g.val z y + if z = a then c * g.val b y else 0 := by
  rw [Units.val_mul, localTransvection_val, add_mul, one_mul, Matrix.add_apply, single_mul_entry]

theorem exists_row_reduction_step (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (g : LocalGL₃ u) (hg : g ∈ KLf u)
    (m : Ixh) : ∃ p ∈ ParahoricSubgroup u l hl (indicesExcept i), Valued.v ((p * g).val (upperSwapIndex i h2) m) < 1 ∧
      (∀ z y, z ≠ lowerSwapIndex i h2 → z ≠ upperSwapIndex i h2 → (p * g).val z y = g.val z y) ∧
      ∀ y, Valued.v (g.val (lowerSwapIndex i h2) y) < 1 → Valued.v (g.val (upperSwapIndex i h2) y) < 1 →
        Valued.v ((p * g).val (lowerSwapIndex i h2) y) < 1 ∧ Valued.v ((p * g).val (upperSwapIndex i h2) y) < 1 := by
  by_cases hb : Valued.v (g.val (upperSwapIndex i h2) m) < 1
  · exact ⟨1, one_mem _, by simpa using hb, fun z y _ _ => by simp, fun y ha hb' => by simpa using ⟨ha, hb'⟩⟩
  by_cases ha : Valued.v (g.val (lowerSwapIndex i h2) m) < 1
  · refine ⟨localPermutationMatrix₂ u (adjacentTransposition i), swap_mem_parahoricSubgroup hc hd h1 h2, ?_, fun z y hz1 hz2 => ?_, fun y ha' hb' => ?_⟩
    · rw [permMatrix_mul_val_apply, adjacentTransposition_eq_swap h1 h2, Equiv.swap_inv, Equiv.swap_apply_right]; exact ha
    · rw [permMatrix_mul_val_apply, adjacentTransposition_eq_swap h1 h2, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hz1 hz2]
    · rw [permMatrix_mul_val_apply, permMatrix_mul_val_apply, adjacentTransposition_eq_swap h1 h2, Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨hb', ha'⟩
  · have hav : Valued.v (g.val (lowerSwapIndex i h2) m) = 1 := le_antisymm (valued_entry_le_one_of_mem hg _ _) (not_lt.1 ha)
    have hne : g.val (lowerSwapIndex i h2) m ≠ 0 := fun e => by rw [e, map_zero] at hav; exact zero_ne_one hav
    obtain ⟨c, hcdef⟩ : ∃ c, c = -(g.val (upperSwapIndex i h2) m) * (g.val (lowerSwapIndex i h2) m)⁻¹ := ⟨_, rfl⟩
    have hcv : Valued.v c ≤ 1 := by
      rw [hcdef, map_mul, map_inv₀, hav, inv_one, mul_one, Valuation.map_neg]; exact valued_entry_le_one_of_mem hg _ _
    refine ⟨localTransvection u (upperSwapIndex i h2) (lowerSwapIndex i h2) (upperSwapIndex_ne_lowerSwapIndex h1 h2) c, localTransvection_mem_parahoric hc hd h1 h2 c hcv, ?_,
      fun z y hz1 hz2 => ?_, fun y ha' hb' => ?_⟩
    · rw [elem_mul_ent, if_pos rfl, hcdef, mul_assoc, inv_mul_cancel₀ hne, mul_one, add_neg_cancel, map_zero]
      exact zero_lt_one
    · rw [elem_mul_ent, if_neg hz2, add_zero]
    · rw [elem_mul_ent, elem_mul_ent, if_neg (upperSwapIndex_ne_lowerSwapIndex h1 h2).symm, add_zero, if_pos rfl]
      exact ⟨ha', valued_add_lt_one hb' (valued_mul_lt_one hcv ha')⟩

def Red (m t : ℕ) (g : LocalGL₃ u) : Prop :=
  ∀ y z : Ixh, (y.val < m ∧ y.val < z.val) ∨ (y.val = m ∧ t ≤ z.val) → Valued.v (g.val z y) < 1

theorem col_step (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) (H : Subgroup (LocalGL₃ u))
    (hP : ∀ i, 1 ≤ i → i < 2 * Rank.r → ParahoricSubgroup u l hl (indicesExcept i) ≤ H) (m : ℕ) (hm : m < 2 * Rank.r) :
    ∀ k, ∀ g ∈ KLf u, m + 1 + k ≤ 2 * Rank.r → Red m (m + 1 + k) g →
      ∃ p ∈ H, p * g ∈ KLf u ∧ Red m (m + 1) (p * g) := by
  intro k
  induction k with
  | zero => intro g hg _ hr; exact ⟨1, one_mem _, by simpa using hg, by simpa using hr⟩
  | succ k ih =>
    intro g hg hk hr
    have hB : m + 1 + k < 2 * Rank.r := by omega
    obtain ⟨p, hp, h1, h2, h3⟩ := exists_row_reduction_step (hl := hl) hc hd (i := m + 1 + k) (by omega) hB g hg ⟨m, hm⟩
    have hpK : p * g ∈ KLf u := mul_mem (((hc E u l hl hd _).1 p).1 hp).1 hg
    have hrp : Red m (m + 1 + k) (p * g) := by
      intro y z hyz
      rcases hyz with ⟨hy, hyz⟩ | ⟨hy, hz⟩
      · have hA' := hr y (lowerSwapIndex (m + 1 + k) hB) (Or.inl ⟨hy, by simp only [lowerSwapIndex]; omega⟩)
        have hB' := hr y (upperSwapIndex (m + 1 + k) hB) (Or.inl ⟨hy, by simp only [upperSwapIndex]; omega⟩)
        by_cases hzA : z = lowerSwapIndex (m + 1 + k) hB
        · subst hzA; exact (h3 y hA' hB').1
        by_cases hzB : z = upperSwapIndex (m + 1 + k) hB
        · subst hzB; exact (h3 y hA' hB').2
        rw [h2 z y hzA hzB]; exact hr y z (Or.inl ⟨hy, hyz⟩)
      · have hy' : y = ⟨m, hm⟩ := Fin.ext hy
        by_cases hzB : z = upperSwapIndex (m + 1 + k) hB
        · subst hzB; subst hy'; exact h1
        have hzA : z ≠ lowerSwapIndex (m + 1 + k) hB := fun e => by subst e; simp only [lowerSwapIndex] at hz; omega
        have hz' : z.val ≠ m + 1 + k := fun e => hzB (Fin.ext (by simp only [upperSwapIndex]; omega))
        rw [h2 z y hzA hzB]; exact hr y z (Or.inr ⟨hy, by omega⟩)
    obtain ⟨q, hq, hqK, hqr⟩ := ih (p * g) hpK (by omega) hrp
    exact ⟨q * p, mul_mem hq (hP _ (by omega) hB hp), by rwa [mul_assoc], by rwa [mul_assoc]⟩

theorem red_mem (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) (H : Subgroup (LocalGL₃ u))
    (hP : ∀ i, 1 ≤ i → i < 2 * Rank.r → ParahoricSubgroup u l hl (indicesExcept i) ≤ H) :
    ∀ d m, m + d = 2 * Rank.r → ∀ g ∈ KLf u, Red m (2 * Rank.r) g → g ∈ H := by
  intro d
  induction d with
  | zero =>
    intro m hm g hg hr
    have hr1 : 1 < 2 * Rank.r := by have := Rank.pos; omega
    refine hP 1 le_rfl hr1 (((hc E u l hl hd _).1 g).2 ⟨hg, fun b hb x y hy hx => hr y x (Or.inl ⟨by have := y.2; omega, by omega⟩)⟩)
  | succ d ih =>
    intro m hm g hg hr
    obtain ⟨p, hp, hpK, hpr⟩ := col_step hc hd H hP m (by omega) (2 * Rank.r - m - 1) g hg (by omega)
      (by rwa [show m + 1 + (2 * Rank.r - m - 1) = 2 * Rank.r by omega])
    have : p * g ∈ H := ih (m + 1) (by omega) (p * g) hpK (fun y z hyz => hpr y z (by
      have := z.2
      rcases hyz with ⟨hy, hyz⟩ | ⟨hy, hz⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hy with h | h
        · exact Or.inl ⟨h, hyz⟩
        · exact Or.inr ⟨h, by omega⟩
      · omega))
    simpa using mul_mem (inv_mem hp) this

theorem gen_of (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : ∀ i, 1 ≤ i → i < 2 * Rank.r → IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) f) : IsRightInvariantUnder (MxH u l hl) f := by
  intro x k hk
  have hK : k ∈ KLf u := (((hc E u l hl hd ∅).1 k).1 hk).1
  have := red_mem hc hd (rightStabilizer f) (fun i h1 h2 p hp y => hf i h1 h2 y p hp) (2 * Rank.r) 0 (by omega) k hK
    (fun y z hyz => by have := z.2; rcases hyz with ⟨h, _⟩ | ⟨_, h⟩ <;> omega)
  exact this x

end FunctionStabilizerGeneration
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace IwahoriReductionIndex
open IwahoriElementaryMatrices
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

def intMat (k : LocalGL₃ u) (hk : k ∈ KLf u) : Matrix Ixh Ixh (u.adicCompletionIntegers E) :=
  Matrix.of fun x y => ⟨k.val x y, valued_entry_le_one_of_mem hk x y⟩

theorem intMat_map (k : LocalGL₃ u) (hk : k ∈ KLf u) : (intMat k hk).map (u.adicCompletionIntegers E).subtype = k.val :=
  Matrix.ext fun _ _ => rfl

theorem map_inj {M N : Matrix Ixh Ixh (u.adicCompletionIntegers E)}
    (h : M.map (u.adicCompletionIntegers E).subtype = N.map (u.adicCompletionIntegers E).subtype) : M = N :=
  Matrix.map_injective (fun _ _ e => Subtype.ext e) h

theorem intMat_mul (k k' : LocalGL₃ u) (hk : k ∈ KLf u) (hk' : k' ∈ KLf u) (hkk : k * k' ∈ KLf u) :
    intMat k hk * intMat k' hk' = intMat (k * k') hkk :=
  map_inj (by rw [Matrix.map_mul, intMat_map, intMat_map, intMat_map, Units.val_mul])

theorem intMat_one (k : LocalGL₃ u) (hk : k ∈ KLf u) (h : k = 1) : intMat k hk = 1 :=
  map_inj (by rw [intMat_map, h, Matrix.map_one _ (map_zero _) (map_one _), Units.val_one])

def toIntegralGL : (KLf u) →* GL Ixh (u.adicCompletionIntegers E) where
  toFun k := ⟨intMat k.1 k.2, intMat k.1⁻¹ (inv_mem k.2),
    (intMat_mul _ _ _ _ (mul_mem k.2 (inv_mem k.2))).trans (intMat_one _ _ (mul_inv_cancel _)),
    (intMat_mul _ _ _ _ (mul_mem (inv_mem k.2) k.2)).trans (intMat_one _ _ (inv_mul_cancel _))⟩
  map_one' := Units.ext (intMat_one _ (one_mem _) rfl)
  map_mul' a b := Units.ext (intMat_mul _ _ a.2 b.2 (mul_mem a.2 b.2)).symm

def phiRed : (KLf u) →* GL Ixh (ResidueField (u.adicCompletionIntegers E)) :=
  (Units.map (RingHom.mapMatrix (residue (u.adicCompletionIntegers E))).toMonoidHom).comp toIntegralGL

theorem phiRed_ent (k : KLf u) (x y : Ixh) : (phiRed k).val x y = residue _ ⟨k.1.val x y, valued_entry_le_one_of_mem k.2 x y⟩ := by
  rfl

theorem phiRed_surj : Function.Surjective (phiRed (u := u)) := by
  intro M
  choose N hN using fun x y => residue_surjective (M.val x y)
  have hdet : IsUnit (Matrix.det (Matrix.of N)) := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
    have : (residue _).mapMatrix (Matrix.of N) = M.val := Matrix.ext fun x y => hN x y
    rw [this]; exact (Matrix.isUnits_det_units M).ne_zero
  have hU := ((Matrix.isUnit_iff_isUnit_det _).2 hdet).unit_spec
  set U := ((Matrix.isUnit_iff_isUnit_det _).2 hdet).unit
  let g : LocalGL₃ u := Units.map (u.adicCompletionIntegers E).subtype.mapMatrix.toMonoidHom U
  have hg : g ∈ KLf u := UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun x y => (U.val x y).2, fun x y => ((U⁻¹).val x y).2⟩
  refine ⟨⟨g, hg⟩, Units.ext (Matrix.ext fun x y => ?_)⟩
  rw [phiRed_ent]
  have : (⟨g.val x y, valued_entry_le_one_of_mem hg x y⟩ : u.adicCompletionIntegers E) = N x y := by
    rw [show N x y = (U : Matrix Ixh Ixh (u.adicCompletionIntegers E)) x y by rw [hU]; rfl]; rfl
  rw [this, hN]

def borel : Subgroup (GL Ixh (ResidueField (u.adicCompletionIntegers E))) where
  carrier := {M | M.val.BlockTriangular id}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' ha hb := Matrix.BlockTriangular.mul ha hb
  inv_mem' {M} hM := by
    show (M⁻¹).val.BlockTriangular id
    let _ := M.invertible
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hM

theorem iwahori_subgroupOf_eq_comap_borel (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) :
    (IwH u l hl).subgroupOf (KLf u) = (borel (u := u)).comap phiRed := by
  ext k
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, memIw hc hd]
  show (k.1 ∈ KLf u ∧ _) ↔ ∀ ⦃x y : Ixh⦄, id y < id x → (phiRed k).val x y = 0
  constructor
  · rintro ⟨_, h⟩ x y hxy; rw [phiRed_ent]; exact (AutomorphyLiftingStatement.nonunit_iff u ⟨k.1.val x y, valued_entry_le_one_of_mem k.2 x y⟩).2 (h x y hxy)
  · intro h; exact ⟨k.2, fun x y hxy => (AutomorphyLiftingStatement.nonunit_iff u ⟨k.1.val x y, valued_entry_le_one_of_mem k.2 x y⟩).1 (by rw [← phiRed_ent]; exact h hxy)⟩

theorem idx_eq (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) :
    ((IwH u l hl).subgroupOf (KLf u)).index = (borel (u := u)).index := by
  rw [iwahori_subgroupOf_eq_comap_borel hc hd, Subgroup.index_comap_of_surjective _ phiRed_surj]

end IwahoriReductionIndex
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace BorelSubgroupIndex
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

def upperTriangularBorel (n : ℕ) (F : Type) [Field F] : Subgroup (GL (Fin n) F) where
  carrier := {M | M.val.BlockTriangular id}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' ha hb := Matrix.BlockTriangular.mul ha hb
  inv_mem' {M} hM := by
    show (M⁻¹).val.BlockTriangular id
    let _ := M.invertible
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hM

abbrev AboveDiagonalIndex (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

theorem diag_ne (M : upperTriangularBorel n F) (i : Fin n) : M.1.val i i ≠ 0 := by
  have h1 : M.1.val.det = ∏ j, M.1.val j j := Matrix.det_of_isUpperTriangular M.2
  have h2 : M.1.val.det ≠ 0 := (Matrix.isUnits_det_units M.1).ne_zero
  rw [h1] at h2
  exact (Finset.prod_ne_zero_iff.1 h2) i (Finset.mem_univ _)

def upperTriangularOf (d : Fin n → Fˣ) (e : AboveDiagonalIndex n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if i = j then (d i : F) else if h : i < j then e ⟨(i, j), h⟩ else 0

theorem upperTriangularOf_blockTriangular (d : Fin n → Fˣ) (e : AboveDiagonalIndex n → F) : (upperTriangularOf d e).BlockTriangular id := by
  intro i j h
  simp only [id] at h
  simp only [upperTriangularOf, Matrix.of_apply, if_neg (ne_of_gt h), dif_neg (not_lt.2 h.le)]

theorem isUnit_det_upperTriangularOf (d : Fin n → Fˣ) (e : AboveDiagonalIndex n → F) : IsUnit (upperTriangularOf d e).det := by
  rw [Matrix.det_of_isUpperTriangular (upperTriangularOf_blockTriangular d e)]
  refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  simp [upperTriangularOf]

def upperTriangularBorelEquiv : upperTriangularBorel n F ≃ (Fin n → Fˣ) × (AboveDiagonalIndex n → F) where
  toFun M := (fun i => Units.mk0 (M.1.val i i) (diag_ne M i), fun p => M.1.val p.1.1 p.1.2)
  invFun de := ⟨Matrix.nonsingInvUnit (upperTriangularOf de.1 de.2) (isUnit_det_upperTriangularOf _ _), upperTriangularOf_blockTriangular _ _⟩
  left_inv M := by
    refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    show upperTriangularOf _ _ i j = _
    simp only [upperTriangularOf, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [if_neg (ne_of_lt h), dif_pos h]
    · subst h; simp
    · rw [if_neg (ne_of_gt h), dif_neg (not_lt.2 h.le)]
      exact (M.2 (show id j < id i from h)).symm
  right_inv de := by
    refine Prod.ext (funext fun i => Units.ext ?_) (funext fun p => ?_)
    · show upperTriangularOf de.1 de.2 i i = _
      simp [upperTriangularOf]
    · show upperTriangularOf de.1 de.2 p.1.1 p.1.2 = _
      simp only [upperTriangularOf, Matrix.of_apply, if_neg (ne_of_lt p.2), dif_pos p.2]

theorem card_aboveDiagonalIndex (n : ℕ) : Fintype.card (AboveDiagonalIndex n) = ∑ i ∈ Finset.range n, i := by
  let e : AboveDiagonalIndex n ≃ Σ j : Fin n, Fin j.val :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1.val, p.2⟩⟩
      invFun := fun s => ⟨(⟨s.2.val, s.2.2.trans s.1.2⟩, s.1), s.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun s => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => i) n

theorem card_upperTriangularBorel : Nat.card (upperTriangularBorel n F) =
    (Fintype.card F - 1) ^ n * Fintype.card F ^ (∑ i ∈ Finset.range n, i) := by
  rw [Nat.card_congr upperTriangularBorelEquiv, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_units, Fintype.card_fin, card_aboveDiagonalIndex]

theorem geom_nat (p m : ℕ) : p * (∑ k ∈ Finset.range m, (p + 1) ^ k) + 1 = (p + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ]; ring

theorem prod_GL (q n : ℕ) (hq : 1 ≤ q) :
    ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) = (q - 1) ^ n * q ^ (∑ i ∈ Finset.range n, i) * fullFlagCount q n := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [Fin.prod_univ_eq_prod_range (fun i => (p + 1) ^ n - (p + 1) ^ i) n]
  have h1 : ∀ i ∈ Finset.range n, (p + 1) ^ n - (p + 1) ^ i = (p + 1) ^ i * ((p + 1) ^ (n - i) - 1) := by
    intro i hi
    rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' (Finset.mem_range.1 hi).le]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h2 : ∏ i ∈ Finset.range n, ((p + 1) ^ (n - i) - 1) = ∏ i ∈ Finset.range n, ((p + 1) ^ (i + 1) - 1) := by
    rw [← Finset.prod_range_reflect (fun i => (p + 1) ^ (i + 1) - 1) n]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    congr 2; omega
  have h3 : ∀ i, (p + 1) ^ (i + 1) - 1 = p * ∑ k ∈ Finset.range (i + 1), (p + 1) ^ k := by
    intro i; have := geom_nat p (i + 1); omega
  rw [h2, Finset.prod_congr rfl (fun i _ => h3 i), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, fullFlagCount]
  simp only [Nat.add_sub_cancel]
  ring

theorem index_upperTriangularBorel (hq : 2 ≤ Fintype.card F) : (upperTriangularBorel n F).index = fullFlagCount (Fintype.card F) n := by
  have h := (upperTriangularBorel n F).card_mul_index
  rw [card_upperTriangularBorel, Matrix.card_GL_field, prod_GL _ _ (by omega)] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)) h

end BorelSubgroupIndex
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace MaximalCompactIwahoriStabilizer
open IwahoriElementaryMatrices IwahoriRowReduction IwahoriReductionIndex BorelSubgroupIndex
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem maximal_eq_integral_of_degOne (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) : MxH u l hl = KLf u := by
  ext k; rw [(hc E u l hl hd ∅).1 k]; simp

theorem iwahori_le_maximal (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) : IwH u l hl ≤ MxH u l hl := by
  intro k hk; rw [maximal_eq_integral_of_degOne hc hd]; exact ((memIw hc hd k).1 hk).1

theorem card_residueField_of_degOne (hd : DegOne u l) : Nat.card (ResidueField (u.adicCompletionIntegers E)) = l := by
  rw [AutomorphyLiftingStatement.card_res u, ← hd.1, UnitarySimilitudeShimura.qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem index_iwahori_eq_flagCount (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) :
    ((IwH u l hl).subgroupOf (MxH u l hl)).index = fullFlagCount l (2 * Rank.r) := by
  classical
  have := DefiniteUnitaryGroup.res_fin u
  let _ : Fintype (ResidueField (u.adicCompletionIntegers E)) := Fintype.ofFinite _
  have hq : Fintype.card (ResidueField (u.adicCompletionIntegers E)) = l := by
    rw [← Nat.card_eq_fintype_card, card_residueField_of_degOne hd]
  have e : (borel (u := u)) = upperTriangularBorel (2 * Rank.r) _ := Subgroup.ext fun _ => Iff.rfl
  rw [maximal_eq_integral_of_degOne hc hd, idx_eq hc hd, e, index_upperTriangularBorel (by rw [hq]; exact (l_prime hd).two_le), hq]

theorem stab_eq {G : Type} [Group G] (H K : Subgroup G) :
    MulAction.stabilizer K ((1 : G) : G ⧸ H) = H.subgroupOf K := by
  ext k
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
  show ((k : G) • ((1 : G) : G ⧸ H)) = _ ↔ _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]

theorem idx_of (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : IsRightInvariantUnder (MxH u l hl) f) : opP u l hl f = fullFlagCount l (2 * Rank.r) • f := by
  funext x
  have hfin := (hc E u l hl hd ∅).2.1 sAll 1
  have h1 : ∀ c ∈ MulAction.orbit (MxH u l hl) ((1 : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl), f (x * c.out) = f x := by
    rintro c ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul (IwH u l hl) ((k : LocalGL₃ u) * 1)
    have : (k • ((1 : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl)) = (((k : LocalGL₃ u) * 1 : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl) := rfl
    beta_reduce
    rw [this, hi]
    exact hf x _ (mul_mem (by simp) (iwahori_le_maximal hc hd i.2))
  have hidx := index_iwahori_eq_flagCount (hl := hl) hc hd
  rw [Subgroup.index] at hidx
  show ∑ᶠ c ∈ MulAction.orbit (MxH u l hl) ((1 : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl), f (x * c.out) = _
  rw [finsum_mem_congr rfl h1, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ _), stab_eq, hidx, Pi.smul_apply]

end MaximalCompactIwahoriStabilizer

namespace IwahoriGenerationIndex
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem gen_of (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : ∀ i, 1 ≤ i → i < 2 * Rank.r → IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) f) : IsRightInvariantUnder (MxH u l hl) f :=
  FunctionStabilizerGeneration.gen_of hc hd f hf

theorem idx_of (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : IsRightInvariantUnder (MxH u l hl) f) : opP u l hl f = fullFlagCount l (2 * Rank.r) • f :=
  MaximalCompactIwahoriStabilizer.idx_of hc hd f hf

end IwahoriGenerationIndex
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace FirstHeckeCosetBijection
open IwahoriElementaryMatrices IwahoriRowReduction
section part7
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem transpositionProduct_apply_of_lt : ∀ (k : ℕ) (b : ℕ) (hb : b < k) (hk : k < 2 * Rank.r), transpositionProduct k ⟨b, by omega⟩ = ⟨b + 1, by omega⟩
  | 0, _, hb, _ => absurd hb (by omega)
  | k + 1, b, hb, hk => by
    show transpositionProduct k (adjacentTransposition (k + 1) ⟨b, by omega⟩) = _
    rw [adjacentTransposition_eq_swap (by omega) hk]
    by_cases h : b = k
    · subst h
      have : (Equiv.swap (lowerSwapIndex (b + 1) hk) (upperSwapIndex (b + 1) hk)) ⟨b, by omega⟩ = ⟨b + 1, hk⟩ := by
        have e : (⟨b, by omega⟩ : Ixh) = lowerSwapIndex (b + 1) hk := Fin.ext (by simp [lowerSwapIndex])
        rw [e, Equiv.swap_apply_left]; rfl
      rw [this]; exact transpositionProduct_fixed b _ (by simp)
    · rw [Equiv.swap_apply_of_ne_of_ne (fun e => by rw [Fin.ext_iff] at e; simp [lowerSwapIndex] at e; omega)
        (fun e => by rw [Fin.ext_iff] at e; simp [upperSwapIndex] at e; omega)]
      exact transpositionProduct_apply_of_lt k b (by omega) (by omega)

def omegaR (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) : LocalGL₃ u := (localPermutationMatrix₂ u (transpositionProduct (2 * Rank.r - 1)))⁻¹ * lam u l hl 1

theorem transpositionProduct_val (x : Ixh) : (transpositionProduct (2 * Rank.r - 1) x).val = if x.val = 2 * Rank.r - 1 then 0 else x.val + 1 := by
  have := Rank.pos
  split_ifs with h
  · have e : x = ⟨2 * Rank.r - 1, by omega⟩ := Fin.ext h
    rw [e, transpositionProduct_apply_top]
  · have e : x = ⟨x.val, by omega⟩ := rfl
    rw [e, transpositionProduct_apply_of_lt _ x.val (by have := x.2; omega) (by omega)]

theorem tau_val (x : Ixh) : ((transpositionProduct (2 * Rank.r - 1))⁻¹ x).val = if x.val = 0 then 2 * Rank.r - 1 else x.val - 1 := by
  have := Rank.pos
  set y := (transpositionProduct (2 * Rank.r - 1))⁻¹ x
  have hy : transpositionProduct (2 * Rank.r - 1) y = x := by simp [y]
  have h := transpositionProduct_val y
  rw [hy] at h
  split_ifs at h ⊢ with h1 h2 h2 <;> omega

theorem localPermutationMatrix_inv (σ : Equiv.Perm Ixh) : (localPermutationMatrix₂ u σ)⁻¹ = localPermutationMatrix₂ u σ⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, localPermutationMatrix_mul, mul_inv_cancel, localPermutationMatrix_one]

theorem l_ne (hd : DegOne u l) : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := fun h => by
  have := hd.2; rw [h, map_zero] at this; exact WithZero.exp_ne_zero this.symm

theorem lam_conj (M : LocalGL₃ u) (x y : Ixh) : ((lam u l hl 1)⁻¹ * M * lam u l hl 1).val x y =
    (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if x.val < 1 then (1 : ℤ) else 0)) * M.val x y * (l : DefiniteUnitaryGroup.Ew E u) ^ (if y.val < 1 then (1 : ℤ) else 0) := by
  show ((Matrix.diagonal (fun i : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if i.val < 1 then (1 : ℤ) else 0))) * M.val *
    Matrix.diagonal (fun i : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (if i.val < 1 then (1 : ℤ) else 0))) : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) x y = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem lam_conj' (M : LocalGL₃ u) (x y : Ixh) : (lam u l hl 1 * M * (lam u l hl 1)⁻¹).val x y =
    (l : DefiniteUnitaryGroup.Ew E u) ^ (if x.val < 1 then (1 : ℤ) else 0) * M.val x y * (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if y.val < 1 then (1 : ℤ) else 0)) := by
  show ((Matrix.diagonal (fun i : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (if i.val < 1 then (1 : ℤ) else 0)) * M.val *
    Matrix.diagonal (fun i : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if i.val < 1 then (1 : ℤ) else 0)))) : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) x y = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem omegaR_ent (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {k : LocalGL₃ u} (hk : k ∈ IwH u l hl) (x y : Ixh) :
    Valued.v (((omegaR u l hl)⁻¹ * k * omegaR u l hl).val x y) ≤ 1 ∧
      (y.val < x.val → Valued.v (((omegaR u l hl)⁻¹ * k * omegaR u l hl).val x y) < 1) := by
  obtain ⟨hK, hlo⟩ := (memIw hc hd k).1 hk
  have e : (omegaR u l hl)⁻¹ * k * omegaR u l hl =
      (lam u l hl 1)⁻¹ * ((localPermutationMatrix₂ u (transpositionProduct (2 * Rank.r - 1))⁻¹)⁻¹ * k * localPermutationMatrix₂ u (transpositionProduct (2 * Rank.r - 1))⁻¹) * lam u l hl 1 := by
    rw [omegaR, ← localPermutationMatrix_inv, inv_inv]; group
  rw [e, lam_conj, permMatrix_conj_val_apply]
  have hx := tau_val x
  have hy := tau_val y
  have h0 := l_ne hd
  have hl1 : Valued.v (l : DefiniteUnitaryGroup.Ew E u) < 1 := by rw [hd.2, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  set a := (transpositionProduct (2 * Rank.r - 1))⁻¹ x
  set b := (transpositionProduct (2 * Rank.r - 1))⁻¹ y
  by_cases x0 : x.val = 0 <;> by_cases y0 : y.val = 0
  · rw [if_pos (by omega), if_pos (by omega)]
    simp only [zpow_neg, zpow_one]
    rw [mul_comm _ (l : DefiniteUnitaryGroup.Ew E u), ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    exact ⟨valued_entry_le_one_of_mem hK a b, fun h => by omega⟩
  · rw [if_pos (by omega), if_neg (by omega)]
    simp only [zpow_neg, zpow_one, zpow_zero, mul_one]
    rw [if_pos x0] at hx; rw [if_neg y0] at hy
    exact ⟨(inv_int_iff hd _).2 (hlo a b (by omega)), fun h => by omega⟩
  · rw [if_neg (by omega), if_pos (by omega)]
    simp only [neg_zero, zpow_neg, zpow_one, zpow_zero, one_mul]
    have h3 := valued_prime_mul_lt_one hd (valued_entry_le_one_of_mem hK a b)
    rw [mul_comm] at h3
    exact ⟨h3.le, fun _ => h3⟩
  · rw [if_neg (by omega), if_neg (by omega)]
    simp only [neg_zero, zpow_zero, one_mul, mul_one]
    rw [if_neg x0] at hx; rw [if_neg y0] at hy
    exact ⟨valued_entry_le_one_of_mem hK a b, fun h => hlo a b (by omega)⟩

theorem omegaR_ent' (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {k : LocalGL₃ u} (hk : k ∈ IwH u l hl) (x y : Ixh) :
    Valued.v ((omegaR u l hl * k * (omegaR u l hl)⁻¹).val x y) ≤ 1 ∧
      (y.val < x.val → Valued.v ((omegaR u l hl * k * (omegaR u l hl)⁻¹).val x y) < 1) := by
  obtain ⟨hK, hlo⟩ := (memIw hc hd k).1 hk
  have e : omegaR u l hl * k * (omegaR u l hl)⁻¹ =
      (localPermutationMatrix₂ u (transpositionProduct (2 * Rank.r - 1)))⁻¹ * (lam u l hl 1 * k * (lam u l hl 1)⁻¹) * localPermutationMatrix₂ u (transpositionProduct (2 * Rank.r - 1)) := by
    rw [omegaR]; group
  rw [e, permMatrix_conj_val_apply, lam_conj']
  have hx := transpositionProduct_val x
  have hy := transpositionProduct_val y
  have h0 := l_ne hd
  have := Rank.pos
  set a := transpositionProduct (2 * Rank.r - 1) x
  set b := transpositionProduct (2 * Rank.r - 1) y
  by_cases x0 : x.val = 2 * Rank.r - 1 <;> by_cases y0 : y.val = 2 * Rank.r - 1
  · rw [if_pos x0] at hx; rw [if_pos y0] at hy
    rw [if_pos (by omega), if_pos (by omega)]
    simp only [zpow_neg, zpow_one]
    rw [mul_comm _ (l : DefiniteUnitaryGroup.Ew E u)⁻¹, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    exact ⟨valued_entry_le_one_of_mem hK a b, fun h => by omega⟩
  · rw [if_pos x0] at hx; rw [if_neg y0] at hy
    rw [if_pos (by omega), if_neg (by omega)]
    simp only [neg_zero, zpow_neg, zpow_one, zpow_zero, mul_one]
    have h3 := valued_prime_mul_lt_one hd (valued_entry_le_one_of_mem hK a b)
    exact ⟨h3.le, fun _ => h3⟩
  · rw [if_neg x0] at hx; rw [if_pos y0] at hy
    rw [if_neg (by omega), if_pos (by omega)]
    simp only [zpow_neg, zpow_one, zpow_zero, one_mul]
    rw [mul_comm]
    exact ⟨(inv_int_iff hd _).2 (hlo a b (by omega)), fun h => by omega⟩
  · rw [if_neg x0] at hx; rw [if_neg y0] at hy
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [neg_zero, zpow_zero, one_mul, mul_one]
    exact ⟨valued_entry_le_one_of_mem hK a b, fun h => hlo a b (by omega)⟩

theorem omegaR_conj (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {k : LocalGL₃ u} (hk : k ∈ IwH u l hl) :
    (omegaR u l hl)⁻¹ * k * omegaR u l hl ∈ IwH u l hl := by
  have hk' : k⁻¹ ∈ IwH u l hl := inv_mem hk
  have e : ((omegaR u l hl)⁻¹ * k * omegaR u l hl)⁻¹ = (omegaR u l hl)⁻¹ * k⁻¹ * omegaR u l hl := by group
  refine (memIw hc hd _).2 ⟨UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun x y => (omegaR_ent hc hd hk x y).1, fun x y => ?_⟩,
    fun x y h => (omegaR_ent hc hd hk x y).2 h⟩
  rw [e]; exact (omegaR_ent hc hd hk' x y).1

theorem omegaR_conj' (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {k : LocalGL₃ u} (hk : k ∈ IwH u l hl) :
    omegaR u l hl * k * (omegaR u l hl)⁻¹ ∈ IwH u l hl := by
  have hk' : k⁻¹ ∈ IwH u l hl := inv_mem hk
  have e : (omegaR u l hl * k * (omegaR u l hl)⁻¹)⁻¹ = omegaR u l hl * k⁻¹ * (omegaR u l hl)⁻¹ := by group
  refine (memIw hc hd _).2 ⟨UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun x y => (omegaR_ent' hc hd hk x y).1, fun x y => ?_⟩,
    fun x y h => (omegaR_ent' hc hd hk x y).2 h⟩
  rw [e]; exact (omegaR_ent' hc hd hk' x y).1
end part7

section part8
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

def cutEq : PairAcrossCut 1 ≃ Fin (2 * Rank.r - 1) where
  toFun p := ⟨p.1.2.val - 1, by have := p.1.2.2; omega⟩
  invFun j := ⟨(zeroIndex, ⟨j.val + 1, by have := j.2; omega⟩), by simp [zeroIndex]⟩
  left_inv p := by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := p
    simp only at h1 h2
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp [zeroIndex]; omega
    · simp; omega
  right_inv j := Fin.ext (by simp)

theorem U1_eq (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : IsRightInvariantUnder (IwH u l hl) f) (x : LocalGL₃ u) :
    opU u l hl 1 f x = comp hl (2 * Rank.r - 1) (fun y => f (y * omegaR u l hl)) x := by
  have hR : IsRightInvariantUnder (IwH u l hl) (fun y => f (y * omegaR u l hl)) := fun y k hk => by
    show f (y * k * omegaR u l hl) = f (y * omegaR u l hl)
    have := hf (y * omegaR u l hl) _ (omegaR_conj hc hd hk)
    rw [← this]; congr 1; group
  have hV : IsLevelVertex sAll 1 := Or.inr (Or.inr ⟨⟨le_rfl, by have := Rank.pos; omega⟩, by have := Rank.pos; omega⟩)
  rw [chain hc hd hl _ (by have := Rank.pos; omega) _ hR x]
  refine Eq.trans ((hc E u l hl hd sAll).2.2 A f 1 hV hf x).1 ?_
  refine Fintype.sum_equiv (cutEq.arrowCongr (Equiv.refl _)) _ _ fun N => ?_
  have hP : firstRowUnipotent (u := u) (2 * Rank.r - 1) ((cutEq.arrowCongr (Equiv.refl _)) N) =
      upU 1 (fun p => (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u)) := by
    unfold firstRowUnipotent
    congr 1
    funext p
    unfold firstRowEntries extN
    rw [dif_pos (by have := p.1.2.2; omega)]
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    have : cutEq.symm ⟨p.1.2.val - 1, by have := p.1.2.2; omega⟩ = p := cutEq.symm_apply_apply p
    rw [this]
  have hm : x * (firstRowUnipotent (2 * Rank.r - 1) ((cutEq.arrowCongr (Equiv.refl _)) N) * localPermutationMatrix₂ u (transpositionProduct (2 * Rank.r - 1))) *
      omegaR u l hl = x * upR u l hl 1 N := by
    rw [hP]; simp only [omegaR, upR, mul_assoc, mul_inv_cancel_left]
  show f (x * upR u l hl 1 N) = f (x * (firstRowUnipotent (2 * Rank.r - 1) ((cutEq.arrowCongr (Equiv.refl _)) N) *
    localPermutationMatrix₂ u (transpositionProduct (2 * Rank.r - 1))) * omegaR u l hl)
  rw [hm]
end part8

section part9
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem rightInvariant_smul_add_sub {G A : Type} [Group G] [AddCommGroup A] [Module ℚ A] (H : Subgroup G) (c d : ℚ) {F F' F'' : G → A}
    (h1 : IsRightInvariantUnder H F) (h2 : IsRightInvariantUnder H F') (h3 : IsRightInvariantUnder H F'') : IsRightInvariantUnder H (c • (F + F' - d • F'')) := fun x k hk => by
  simp [h1 x k hk, h2 x k hk, h3 x k hk]

def repSum (i : ℕ) (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A) (x : LocalGL₃ u) : A :=
  ∑ c : Fin l, f (x * (iwahoriCellUnipotent i h1 h2 c * localPermutationMatrix₂ u (adjacentTransposition i)))

theorem repSum_lin (i : ℕ) (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) {A : Type} [AddCommGroup A] [Module ℚ A] (c d : ℚ)
    (F F' F'' : LocalGL₃ u → A) : repSum (l := l) i h1 h2 (c • (F + F' - d • F'')) =
      c • (repSum (l := l) i h1 h2 F + repSum (l := l) i h1 h2 F' - d • repSum (l := l) i h1 h2 F'') := by
  funext x
  simp only [repSum, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

theorem reflectionOperator_bijOn (hc : LevelDoubleCosetDecomposition) (hr : IwahoriHeckeRelations) (hd : DegOne u l) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)
    {A : Type} [AddCommGroup A] [Module ℚ A] :
    Set.BijOn (opS u l hl i (A := A)) {f | IsRightInvariantUnder (IwH u l hl) f} {f | IsRightInvariantUnder (IwH u l hl) f} := by
  have hT : ∀ f : LocalGL₃ u → A, IsRightInvariantUnder (IwH u l hl) f → opS u l hl i f = repSum (l := l) i h1 h2 f :=
    fun f hf => funext (reflectionOperator_eq_sum hc hd h1 h2 f hf)
  have hrel := fun (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) => hr E u l hl hd A f hf i h1 h2
  have key : ∀ f : LocalGL₃ u → A, IsRightInvariantUnder (IwH u l hl) f →
      opS u l hl i (opS u l hl i f) + opS u l hl i f - (l : ℚ) • opS u l hl i f = (l : ℚ) • f := by
    intro f hf
    have e := (hrel f hf).2.1
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, e]; abel
  have hl' : (l : ℚ) ≠ 0 := by exact_mod_cast hl
  refine Set.InvOn.bijOn (f' := fun g => (l : ℚ)⁻¹ • (opS u l hl i g + g - (l : ℚ) • g)) ⟨fun f hf => ?_, fun g hg => ?_⟩
    (fun f hf => (hrel f hf).1) (fun g hg => ?_)
  · show (l : ℚ)⁻¹ • (_ + _ - _) = f
    rw [key f hf, smul_smul, inv_mul_cancel₀ hl', one_smul]
  · have hSg := (hrel g hg).1
    show opS u l hl i ((l : ℚ)⁻¹ • (opS u l hl i g + g - (l : ℚ) • g)) = g
    rw [hT _ (rightInvariant_smul_add_sub _ _ _ hSg hg hg), repSum_lin, ← hT _ hSg, ← hT _ hg, key g hg, smul_smul, inv_mul_cancel₀ hl',
      one_smul]
  · exact rightInvariant_smul_add_sub _ _ _ (hrel g hg).1 hg hg

theorem omegaR_bij (hc : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] :
    Set.BijOn (fun (f : LocalGL₃ u → A) y => f (y * omegaR u l hl)) {f | IsRightInvariantUnder (IwH u l hl) f} {f | IsRightInvariantUnder (IwH u l hl) f} := by
  refine Set.InvOn.bijOn (f' := fun g y => g (y * (omegaR u l hl)⁻¹)) ⟨fun f _ => ?_, fun g _ => ?_⟩
    (fun f hf y k hk => ?_) (fun g hg y k hk => ?_)
  · funext y; simp [mul_assoc]
  · funext y; simp [mul_assoc]
  · show f (y * k * omegaR u l hl) = f (y * omegaR u l hl)
    have := hf (y * omegaR u l hl) _ (omegaR_conj hc hd hk)
    rw [← this]; congr 1; group
  · show g (y * k * (omegaR u l hl)⁻¹) = g (y * (omegaR u l hl)⁻¹)
    have := hg (y * (omegaR u l hl)⁻¹) _ (omegaR_conj' hc hd hk)
    rw [← this]; congr 1; group

theorem comp_bij (hc : LevelDoubleCosetDecomposition) (hr : IwahoriHeckeRelations) (hd : DegOne u l) {A : Type} [AddCommGroup A] [Module ℚ A] :
    ∀ k, k < 2 * Rank.r →
      Set.BijOn (comp (u := u) (A := A) hl k) {f | IsRightInvariantUnder (IwH u l hl) f} {f | IsRightInvariantUnder (IwH u l hl) f}
  | 0, _ => Set.bijOn_id _
  | k + 1, hk => (comp_bij hc hr hd k (by omega)).comp (reflectionOperator_bijOn hc hr hd (by omega) hk)

theorem uOperator_one_factorisation_of_relations (hc : LevelDoubleCosetDecomposition) (hr : IwahoriHeckeRelations) : UOneEqReflectionsMulRotation := by
  intro E _ _ u l hl hd A _ _
  have h := (comp_bij (hl := hl) hc hr hd (A := A) (2 * Rank.r - 1) (by have := Rank.pos; omega)).comp
    (omegaR_bij (hl := hl) hc hd (A := A))
  refine h.congr fun f hf => funext fun x => ?_
  exact (U1_eq hc hd f hf x).symm
end part9

end FirstHeckeCosetBijection
end UnitaryVanishing
end
end
