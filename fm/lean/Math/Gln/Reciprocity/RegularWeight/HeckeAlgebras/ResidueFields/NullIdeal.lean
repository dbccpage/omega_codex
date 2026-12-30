import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LimitRepresentation
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TransportToStratum
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.RegularSequences
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MonomialModuleNilpotent
open T UnitTorsionStatements BlockScalarStatements

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}
theorem weightSpaceMap_eq (Φ : PowerSeriesCellFamily Z o) (h1 : IsExt Z.Pkt.𝒟 Φ.𝒳t Φ.et) (h2 : IsExt Z.Pk₂.𝒟 Φ.𝒳₂ Φ.e₂) :
    weightSpaceMap Φ = Φ.𝒳₂.al (IxU Rank.r) := by
  refine RingHom.ext fun x => funext fun n => ?_
  show MvPolynomial.map _ (MvPolynomial.C (Φ.𝒳t.s n x)) = MvPolynomial.C (Φ.𝒳₂.s n x)
  refine (MvPolynomial.map_C _ _).trans (congrArg MvPolynomial.C ?_)
  rw [h1.s₁, h2.s₁]
  show Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2)) ((1 : F.𝒬t.WeylInvariantLevelRing F.I n) ⊗ₜ[OE E] x) =
    (1 : F.𝒬₂.WeylInvariantLevelRing F.I n) ⊗ₜ[OE E] x
  rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
end

theorem nilpotent_maximalIdeal_of_isMono {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ}
    {C : ℕ} {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ} (h : IsMono 𝔞 f Set.univ M) :
    IsTopologicallyNilpotentOn (maximalIdeal B) M := by
  obtain ⟨e, hF, -⟩ := h
  intro i
  refine ⟨i, Submodule.smul_le.2 fun a ha v _ => (hF i _).2 fun j => ?_⟩
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) ha)

def ultrafilterNullIdeal₄ (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] : Ideal (∀ n, R n) where
  carrier := {x | ∀ᶠ n in (U : Filter ℕ), x n = 0}
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb] with n h1 h2
    simp only [Pi.add_apply, h1, h2, add_zero]
  smul_mem' c x hx := by
    filter_upwards [hx] with n h
    simp only [smul_eq_mul, Pi.mul_apply, h, mul_zero]

theorem mem_ultrafilterNullIdeal₂ {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (x : ∀ n, R n) :
    x ∈ ultrafilterNullIdeal₄ U R ↔ ∀ᶠ n in (U : Filter ℕ), x n = 0 := Iff.rfl

theorem psi_eq_eval_scaleRoots {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {p : ℕ}
    [Fact p.Prime] [Algebra ℤ_[p] A] (𝒳 : PrimeToPFunctor A Γ U R) (σ : Type) (c : ∀ n, R n) (Ψ : Polynomial ℤ_[p]) (e : A) :
    homogenizedCentralPolynomial 𝒳 σ c Ψ e = ((Ψ.map (algebraMap ℤ_[p] A)).scaleRoots e).eval₂ (𝒳.al σ) (cR σ c) := by
  funext n
  show MvPolynomial.C _ = (Pi.evalRingHom (fun n => MvPolynomial σ (R n)) n) (Polynomial.eval₂ (𝒳.al σ) (cR σ c) _)
  rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
  rfl

theorem fac_map {p : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [CommRing B] [Nontrivial B] [Algebra ℤ_[p] O]
    [Algebra ℤ_[p] B] (f : PowerSeries O →ₐ[ℤ_[p]] B) (Ψ : Polynomial ℤ_[p]) (hΨ : Ψ.Monic) (ζ : O) (κ : PowerSeries O) :
    f (fac Ψ ζ κ) = ((Ψ.map (algebraMap ℤ_[p] B)).scaleRoots (f κ)).eval (f (PowerSeries.C ζ)) := by
  have h1 : (f : PowerSeries O →+* B).comp (algebraMap ℤ_[p] (PowerSeries O)) = algebraMap ℤ_[p] B :=
    f.comp_algebraMap
  have hl : (f : PowerSeries O →+* B) (Ψ.map (algebraMap ℤ_[p] (PowerSeries O))).leadingCoeff ≠ 0 := by
    rw [(hΨ.map _).leadingCoeff, map_one]; exact one_ne_zero
  show (f : PowerSeries O →+* B) (Polynomial.eval _ _) = _
  rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, Polynomial.map_scaleRoots _ _ _ hl,
    Polynomial.map_map, h1]
  rfl

theorem key {A S ι κ : Type} [CommRing A] [CommRing S] (φ : A →+* S) (K : Ideal S) {x y : S} (hxy : x - y ∈ K)
    (s : Finset ι) (t : Finset κ) (P : ι → κ → Polynomial A) (a : S) :
    a * ∏ i ∈ s, ∏ e ∈ t, (P i e).eval₂ φ x - a * ∏ i ∈ s, ∏ e ∈ t, (P i e).eval₂ φ y ∈ K := by
  rw [← Ideal.Quotient.eq]
  have h := Ideal.Quotient.eq.2 hxy
  simp only [map_mul, map_prod, Polynomial.hom_eval₂, h]

theorem z_tor {O Emb V : Type} [CommRing O] [Fintype Emb] {N : ℕ} (pl : Emb → V) (v₀ : V) (u : Emb × Bool → Oˣ)
    (hinv : ∀ e, u (e, true) = (u (e, false))⁻¹) (η : Emb → Fin N → ℤ) (M : ℤ) (s : Fin N → ℤ)
    (hoff : ∀ τ, pl τ ≠ v₀ → η τ = 0) (hon : ∀ τ, pl τ = v₀ → η τ = fun i => M * s i) (I : V → Finset (Fin N))
    (hD : M * (∑ x ∈ I v₀, s x - ∑ x ∈ (I v₀)ᶜ, s x) ≠ 0)
    (htor : ∀ k > 0, (∏ e ∈ Finset.univ.filter (pl · = v₀), u (e, false)) ^ k ≠ 1) :
    ∀ n : ℕ, 0 < n → (∏ τ, u (τ, false) ^ (∑ x ∈ I (pl τ), η τ x) * u (τ, true) ^ (∑ x ∈ (I (pl τ))ᶜ, η τ x)) ^ n ≠ 1 := by
  intro n hn hz
  set D := M * (∑ x ∈ I v₀, s x - ∑ x ∈ (I v₀)ᶜ, s x) with hDdef
  have hfac : ∀ τ, u (τ, false) ^ (∑ x ∈ I (pl τ), η τ x) * u (τ, true) ^ (∑ x ∈ (I (pl τ))ᶜ, η τ x) =
      if pl τ = v₀ then u (τ, false) ^ D else 1 := by
    intro τ
    split_ifs with h
    · rw [hon τ h, hinv, h, inv_zpow', ← zpow_add, hDdef]
      congr 1
      simp only [← Finset.mul_sum]
      ring
    · rw [hoff τ h]; simp
  rw [Finset.prod_congr rfl (fun τ _ => hfac τ), ← Finset.prod_filter, Finset.prod_zpow, ← zpow_natCast, ← zpow_mul] at hz
  have hk : D * n ≠ 0 := mul_ne_zero hD (by exact_mod_cast hn.ne')
  rcases Int.natAbs_eq (D * n) with h | h
  · rw [h, zpow_natCast] at hz; exact htor _ (Int.natAbs_pos.2 hk) hz
  · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at hz; exact htor _ (Int.natAbs_pos.2 hk) hz
theorem fin_step (hTw : TwLaw) {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) (T₀ : ComplexTower₂ R) (j : ℕ)
    (J : Ideal (∀ n, R n)) (b t : ∀ n, R n) (h : b - t ∈ J ⊔ ultrafilterNullIdeal₄ U R) :
    ∃ y ∈ J, ∀ w : T₀.L U j, (b - t - y) • w = 0 := by
  obtain ⟨y, hy, δ, hδ, hs⟩ := Submodule.mem_sup.1 h
  refine ⟨y, hy, fun w => ?_⟩
  have h1 : b - t - y = δ := by rw [← hs]; ring
  rw [h1]
  exact (hTw R U).2.2.2.1 T₀ j δ (fun i => hδ.mono fun n hn x => by rw [hn, zero_smul]) w
end MonomialModuleNilpotent
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FamilyValuesNeZero
open T

theorem aug_inr_eq {O A R : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing R] [Algebra O R]
    (ε : A →ₐ[O] O) (x : A) : TensorExtensionRing.aug R ε (TensorExtensionRing.inr O A R x) = algebraMap O R (ε x) := by
  show (Algebra.TensorProduct.lift (AlgHom.id O R) ((Algebra.ofId O R).comp ε) fun _ _ => Commute.all _ _) ((1 : R) ⊗ₜ[O] x) = _
  rw [Algebra.TensorProduct.lift_tmul]; simp

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {o : F.Lc.V → Bool}

theorem zU_al_eq_aug (Φ : PowerSeriesCellFamily Z o) (hZ : Z.Ok) (hΦ : Φ.Ok) (x : PS E 2) :
    Φ.pointOnThirdRing (Φ.𝒳t.al (IxU Rank.r) x) = ((Φ.aug x : OE E) : Ql l) := by
  have h1 := hΦ.ext.1.s₁
  have h2 := hΦ.ex₂.1.s₀
  unfold PowerSeriesCellFamily.pointOnThirdRing PowerSeriesCellFamily.pointOnSecondRing PowerSeriesCellFamily.pointOnFirstRing
  simp only [RingHom.comp_apply]
  rw [← hZ.con (Φ.aug x)]
  congr 1
  funext n
  simp only [piPolynomialAugmentation, PowerSeriesCellFamily.ρ₀, piMvPolynomialMap, PrimeToPFunctor.al, RingHom.comp_apply, RingHom.pi_apply, Pi.evalRingHom_apply, h1, h2]
  have e1 := MvPolynomial.map_C (σ := IxU Rank.r) (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2))).toRingHom (TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n) x)
  erw [e1]
  have e2 : (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2))).toRingHom (TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n) x) =
      TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) x := by
    show (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id _ _)) ((1 : F.𝒬t.WeylInvariantLevelRing F.I n) ⊗ₜ[OE E] x) = (1 : F.𝒬₂.WeylInvariantLevelRing F.I n) ⊗ₜ[OE E] x
    rw [Algebra.TensorProduct.map_tmul, map_one]; rfl
  erw [e2]
  have e3 : Φ.ρw n (MvPolynomial.C (TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) x)) =
      MvPolynomial.C (TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) x) := MvPolynomial.eval₂Hom_C _ _ _
  erw [e3]
  have e4 := MvPolynomial.map_C (σ := IxG F.Lc.V Rank.r) (TensorExtensionRing.aug (F.𝒬₂.WeylInvariantLevelRing F.I n) Φ.aug) (TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) x)
  erw [e4, aug_inr_eq]

theorem zU_X_ne_zero (Φ : PowerSeriesCellFamily Z o) (hZ : Z.Ok) (hΦ : Φ.Ok) (hu : ∀ b, Z.ζ (fun _ => MvPolynomial.X b) ≠ 0) (a : IxU Rank.r) :
    Φ.pointOnThirdRing (fun _ => MvPolynomial.X a) ≠ 0 := by
  have h1 := hΦ.ex₂.1.s₁
  have h2 := hΦ.ex₂.1.s₀
  set d : OE E := Φ.aug (algebraMap ℤ_[l] (PS E 2) (Φ.ε a)) with hd
  have hdu : IsUnit d := ((Φ.ε a).isUnit.map (algebraMap ℤ_[l] (PS E 2))).map Φ.aug
  rw [show Φ.pointOnThirdRing (fun _ => MvPolynomial.X a) = Z.ζ (Z.Pk₂.𝒟.al _ d *
      ∏ b ∈ (monomialImages F.v₀ o a).support, (fun _ => MvPolynomial.X b) ^ (monomialImages F.v₀ o a b)) from ?_]
  · rw [map_mul, map_prod, hZ.con]
    refine mul_ne_zero (hdu.map (OE E).subtype).ne_zero ?_
    rw [Finset.prod_ne_zero_iff]
    intro b _
    rw [map_pow]
    exact pow_ne_zero _ (hu b)
  unfold PowerSeriesCellFamily.pointOnThirdRing PowerSeriesCellFamily.pointOnSecondRing PowerSeriesCellFamily.pointOnFirstRing
  simp only [RingHom.comp_apply]
  congr 1
  funext n
  simp only [piPolynomialAugmentation, PowerSeriesCellFamily.ρ₀, piMvPolynomialMap, PrimeToPFunctor.al, RingHom.comp_apply, RingHom.pi_apply, Pi.evalRingHom_apply, Pi.mul_apply,
    Finset.prod_apply, Pi.pow_apply, h2]
  have e1 := MvPolynomial.map_X (σ := IxU Rank.r) (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2))).toRingHom a
  erw [e1]
  have e3 : Φ.ρw n (MvPolynomial.X a) = MvPolynomial.monomial (monomialImages F.v₀ o a)
      (TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) (algebraMap ℤ_[l] (PS E 2) (Φ.ε a))) := by
    rw [← h1 n]; exact MvPolynomial.eval₂Hom_X' _ _ _
  erw [e3]
  have e4 := MvPolynomial.map_monomial (TensorExtensionRing.aug (F.𝒬₂.WeylInvariantLevelRing F.I n) Φ.aug) (monomialImages F.v₀ o a)
    (TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) (algebraMap ℤ_[l] (PS E 2) (Φ.ε a)))
  erw [e4, aug_inr_eq, MvPolynomial.monomial_eq]
  rfl

theorem cellCoordinate_ne_zero (Φ : PowerSeriesCellFamily Z o) (hZ : Z.Ok) (hΦ : Φ.Ok) (hu : ∀ b, Z.ζ (fun _ => MvPolynomial.X b) ≠ 0) (i : ℕ) :
    F.yU Φ.pointOnThirdRing i ≠ 0 := by
  unfold UnitaryHeckeFrame.yU
  split_ifs with h
  · exact zU_X_ne_zero Φ hZ hΦ hu _
  · exact one_ne_zero

end
end FamilyValuesNeZero

theorem ApZ_holds : RefinedPointStatements.ApZ := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  refine ⟨⟨fun c => ?_, ⟨E, hF.fd, fun t => hZ.val _⟩⟩, ?_, fun i => FamilyValuesNeZero.cellCoordinate_ne_zero Φ hZ hΦ h𝒢.uu i⟩
  · rw [RingHom.comp_apply, FamilyValuesNeZero.zU_al_eq_aug Φ hZ hΦ, hΦ.aug, MvPowerSeries.constantCoeff_C]
  · rw [FamilyValuesNeZero.zU_al_eq_aug Φ hZ hΦ, hΦ.aug, MvPowerSeries.constantCoeff_X]
    rfl

end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality

theorem placesOverPrimeInLevel_holds : RefinedPointStatements.PlacesOverPrimeInLevel := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢
  refine ⟨fun n w hw => ?_, (hF.loc.mem _).2 ⟨F.v₀, Or.inl rfl⟩⟩
  have hS : w ∈ F.S := hF.lev.good.ell w hw
  show w ∈ F.PlacesWithAuxiliary n
  simp only [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union]
  exact Or.inl (Or.inl hS)

end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LogNormIntegerBound

theorem int_eq_zero_of {d : ℤ} (t B : ℝ) (hB : B < |t|) (h : |t| * |(d : ℝ)| ≤ B) : d = 0 := by
  by_contra hd
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd
  have : |t| ≤ |t| * |(d : ℝ)| := le_mul_of_one_le_right (abs_nonneg _) h1
  linarith

def fixedPartBound {N : ℕ} (x : Fin N → ℝ) : ℝ := (2 * N + 2) * ∑ i, |x i|

theorem abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have := abs_sub_le a 0 b
  simp only [sub_zero, zero_sub, abs_neg] at this
  exact this

theorem inj_core {N : ℕ} (x : Fin N → ℝ) (s : Fin N → ℤ) (hs : Function.Injective s) (t : ℝ) (ht : fixedPartBound x < |t|)
    {i j : Fin N} (h : x i + t * s i = x j + t * s j) : i = j := by
  by_contra hij
  have hd : s i - s j ≠ 0 := sub_ne_zero.mpr fun e => hij (hs e)
  apply hd
  refine int_eq_zero_of t (fixedPartBound x) ht ?_
  have e1 : t * ((s i - s j : ℤ) : ℝ) = x j - x i := by push_cast; linarith
  have hxi : |x i| ≤ ∑ k, |x k| := Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ i)
  have hxj : |x j| ≤ ∑ k, |x k| := Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ j)
  have h0 : 0 ≤ ∑ k, |x k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  rw [← abs_mul, e1]
  have h4 := abs_sub_le' (x j) (x i)
  unfold fixedPartBound
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) h0]

theorem sidon_relation_of_logNorm {N : ℕ} (x : Fin N → ℝ) (s : Fin N → ℤ) (t : ℝ) (ht : fixedPartBound x < |t|) (n : Fin N → ℕ)
    (hn : ∑ i, n i = N) (h : ∑ i, (n i : ℝ) * (x i + t * s i) = ∑ i, (x i + t * s i)) :
    ∑ i, (n i : ℤ) * s i = ∑ i, s i := by
  rw [← sub_eq_zero]
  refine int_eq_zero_of t (fixedPartBound x) ht ?_
  have e1 : t * ((∑ i, (n i : ℤ) * s i - ∑ i, s i : ℤ) : ℝ) = ∑ i, x i - ∑ i, (n i : ℝ) * x i := by
    push_cast
    simp only [mul_add, Finset.sum_add_distrib] at h
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    have e2 : ∑ i, (n i : ℝ) * (t * s i) = ∑ i, t * ((n i : ℝ) * s i) := Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [← abs_mul, e1]
  have hni : ∀ i, (n i : ℝ) ≤ N := fun i => by
    have := Finset.single_le_sum (f := n) (fun k _ => Nat.zero_le (n k)) (Finset.mem_univ i)
    rw [hn] at this; exact_mod_cast this
  have h0 : 0 ≤ ∑ k, |x k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have h2 : |∑ i, (n i : ℝ) * x i| ≤ N * ∑ i, |x i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (hni i) (abs_nonneg _)
  have h3 : |∑ i, x i| ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
  have h4 := abs_sub_le' (∑ i, x i) (∑ i, (n i : ℝ) * x i)
  unfold fixedPartBound
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) h0]

theorem norm_eq_of {l : ℕ} [Fact l.Prime] {a b : Ql l} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by simpa using IsUltrametricDist.norm_add_le_max (a - b) b
  have h2 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by simpa using IsUltrametricDist.norm_add_le_max (b - a) a
  rw [norm_sub_rev] at h2
  refine le_antisymm (h1.trans (max_le h.le le_rfl)) ?_
  by_contra hc
  exact absurd h2 (not_le.mpr (max_lt h (not_le.mp hc)))

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (Lc : LocalDataAtPrime l (OE E) E) (v₀ : Lc.V)

theorem log_rat (q : ℕ) (hq : q ≠ 0) {m : ℕ} (wb μ : Lc.Emb → Fin m → ℤ) (c : ℤ) (s : Fin m → ℤ)
    (hμ : ∀ e, Lc.pl e = v₀ → μ e = fun j => wb e j + c * s j) (Y Y0 : ℕ → Ql l)
    (hY : ∀ i, ‖Y i‖ = ‖Y0 i‖) (h0 : ∀ i, Y0 i ≠ 0) (a : Fin m) :
    Real.log ‖normalisedUpEigenvalue v₀ q μ Y (a.val + 1) / normalisedUpEigenvalue v₀ q μ Y a.val‖ =
      (Real.log (FramedDeformation.UniformiserNormProduct.constantNormFactor Lc v₀ q wb Y0 (a.val + 1)) - Real.log (FramedDeformation.UniformiserNormProduct.constantNormFactor Lc v₀ q wb Y0 a.val)) +
        (c * Real.log (FramedDeformation.UniformiserNormProduct.uniformizerNormProd Lc v₀)) * s a := by
  have hP := (FramedDeformation.UniformiserNormProduct.uniformizerNormProd_pos Lc v₀).ne'
  have hC1 := FramedDeformation.UniformiserNormProduct.constantNormFactor_ne_zero Lc v₀ q hq wb Y0 (a.val + 1) (h0 _)
  have hC0 := FramedDeformation.UniformiserNormProduct.constantNormFactor_ne_zero Lc v₀ q hq wb Y0 a.val (h0 _)
  rw [norm_div, FramedDeformation.UniformiserNormProduct.norm_prdA_eq_cstC_mul_pow Lc v₀ q wb μ c s hμ Y Y0 _ (hY _), FramedDeformation.UniformiserNormProduct.norm_prdA_eq_cstC_mul_pow Lc v₀ q wb μ c s hμ Y Y0 _ (hY _),
    Real.log_div (mul_ne_zero hC1 (zpow_ne_zero _ hP)) (mul_ne_zero hC0 (zpow_ne_zero _ hP)),
    Real.log_mul hC1 (zpow_ne_zero _ hP), Real.log_mul hC0 (zpow_ne_zero _ hP), Real.log_zpow, Real.log_zpow]
  have e : ((c * PeriodModule.partialWeightSum s (a.val + 1) : ℤ) : ℝ) - ((c * PeriodModule.partialWeightSum s a.val : ℤ) : ℝ) = c * s a := by
    rw [← FramedDeformation.EntrySumsAndNorms.partialSum_succ_sub s a]; push_cast; ring
  linear_combination (Real.log (FramedDeformation.UniformiserNormProduct.uniformizerNormProd Lc v₀)) * e
end

end LogNormIntegerBound

theorem ApVal_holds (hA : RefinedPointStatements.ApZ) : RefinedPointStatements.ApVal := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ M s hΦ hD
  have hY0 : ∀ i, F.yU Φ.pointOnThirdRing i ≠ 0 := (hA l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ).2.2
  have hl : ‖(l : Ql l)‖ < 1 := LocalLiftingRing.norm_l
  have hev : ∀ᶠ N₁ in atTop, ∀ i : Fin (2 * Rank.r + 1), ‖(l : Ql l)‖ ^ N₁ < ‖F.yU Φ.pointOnThirdRing i.val‖ := by
    rw [Filter.eventually_all]
    intro i
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hl).eventually
      (gt_mem_nhds (norm_pos_iff.mpr (hY0 i.val)))
  obtain ⟨N₁, hN₁⟩ := hev.exists
  refine ⟨N₁, ?_⟩
  have hYn : ∀ y : F.UnitaryPolynomialRing →+* Ql l, (∀ t, ‖y t - Φ.pointOnThirdRing t‖ ≤ ‖(l : Ql l)‖ ^ N₁) → ∀ i, ‖F.yU y i‖ = ‖F.yU Φ.pointOnThirdRing i‖ := by
    intro y hy i
    by_cases hi : i < 2 * Rank.r + 1
    · have h1 := hN₁ ⟨i, hi⟩
      simp only [UnitaryHeckeFrame.yU, dif_pos hi] at h1 ⊢
      exact LogNormIntegerBound.norm_eq_of ((hy _).trans_lt h1)
    · simp only [UnitaryHeckeFrame.yU, dif_neg hi]
  set P := FramedDeformation.UniformiserNormProduct.uniformizerNormProd F.Lc F.v₀ with hPd
  have hP0 : 0 < P := FramedDeformation.UniformiserNormProduct.uniformizerNormProd_pos F.Lc F.v₀
  have hP1 : P < 1 := FramedDeformation.UniformiserNormProduct.uniformizerNormProd_lt F.Lc F.v₀
  have hlP : 0 < -Real.log P := neg_pos.mpr (Real.log_neg hP0 hP1)
  have hq : l ^ 𝒢.f ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  set x : Fin (2 * Rank.r) → ℝ := fun a =>
    Real.log (FramedDeformation.UniformiserNormProduct.constantNormFactor F.Lc F.v₀ (l ^ 𝒢.f) (wtU F.Lc.pl o Z.β Rank.r) (F.yU Φ.pointOnThirdRing) (a.val + 1)) -
      Real.log (FramedDeformation.UniformiserNormProduct.constantNormFactor F.Lc F.v₀ (l ^ 𝒢.f) (wtU F.Lc.pl o Z.β Rank.r) (F.yU Φ.pointOnThirdRing) a.val) with hxd
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (LogNormIntegerBound.fixedPartBound x / -Real.log P)
  filter_upwards [eventually_ge_atTop k₀] with k hk y hy
  intro μ u
  set c : ℤ := (l : ℤ) ^ k * M with hcd
  have hμ : ∀ e, F.Lc.pl e = F.v₀ → μ e = fun j => wtU F.Lc.pl o Z.β Rank.r e j + c * s j := by
    intro e he
    funext j
    show _ + _ * wtU F.Lc.pl o Z.η 0 e j = _
    rw [hD.2.1 e he, hcd]
    push_cast
    ring
  have hlr : ∀ a : Fin (2 * Rank.r), Real.log ‖u (a.val + 1) / u a.val‖ = x a + (c * Real.log P) * s a :=
    fun a => LogNormIntegerBound.log_rat F.Lc F.v₀ (l ^ 𝒢.f) hq (wtU F.Lc.pl o Z.β Rank.r) μ c s hμ (F.yU y) (F.yU Φ.pointOnThirdRing)
      (hYn y hy) hY0 a
  have hkc : (k₀ : ℝ) ≤ c := by
    have h1 : k < l ^ k := Nat.lt_pow_self (Fact.out : l.Prime).one_lt
    have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hD.1
    have h3 : (k₀ : ℝ) ≤ (l : ℝ) ^ k := by
      have : k₀ ≤ l ^ k := hk.trans h1.le
      exact_mod_cast this
    rw [hcd]; push_cast
    nlinarith [pow_pos (Nat.cast_pos.mpr (Fact.out : l.Prime).pos : (0 : ℝ) < l) k]
  have ht : LogNormIntegerBound.fixedPartBound x < |(c : ℝ) * Real.log P| := by
    rw [abs_mul, abs_of_neg (Real.log_neg hP0 hP1), abs_of_nonneg (le_trans (Nat.cast_nonneg _) hkc)]
    rw [div_lt_iff₀ hlP] at hk₀
    nlinarith
  have hr : ∀ a : Fin (2 * Rank.r), ‖u (a.val + 1) / u a.val‖ ≠ 0 := by
    intro a
    have hy' : ∀ i, F.yU y i ≠ 0 := fun i => norm_ne_zero_iff.mp (by rw [hYn y hy i]; exact norm_ne_zero_iff.mpr (hY0 i))
    exact norm_ne_zero_iff.mpr (div_ne_zero (FramedDeformation.UniformiserNormProduct.normalisedProduct_ne_zero F.Lc F.v₀ _ hq μ _ _ (hy' _))
      (FramedDeformation.UniformiserNormProduct.normalisedProduct_ne_zero F.Lc F.v₀ _ hq μ _ _ (hy' _)))
  refine ⟨fun a b hab => ?_, fun n hn hprod => ?_⟩
  · have h1 := congrArg (fun z => Real.log ‖z‖) hab
    simp only at h1
    rw [hlr a, hlr b] at h1
    exact LogNormIntegerBound.inj_core x s hD.2.2.1.injective _ ht h1
  · refine hD.2.2.2.1 n hn (LogNormIntegerBound.sidon_relation_of_logNorm x s _ ht n hn ?_)
    have h1 := congrArg (fun z => Real.log ‖z‖) hprod
    simp only [norm_prod, norm_pow] at h1
    rw [Real.log_prod (fun a _ => pow_ne_zero _ (hr a)), Real.log_prod (fun a _ => hr a)] at h1
    simp only [Real.log_pow, hlr] at h1
    exact h1

end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MonomialModuleFiniteStep
open T UnitTorsionStatements BlockScalarStatements InflationLemmas

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}
theorem weightSpaceMap_eq₂ (Φ : PowerSeriesCellFamily Z o) (h1 : IsExt Z.Pkt.𝒟 Φ.𝒳t Φ.et) (h2 : IsExt Z.Pk₂.𝒟 Φ.𝒳₂ Φ.e₂) :
    weightSpaceMap Φ = Φ.𝒳₂.al (IxU Rank.r) := by
  refine RingHom.ext fun x => funext fun n => ?_
  show MvPolynomial.map _ (MvPolynomial.C (Φ.𝒳t.s n x)) = MvPolynomial.C (Φ.𝒳₂.s n x)
  refine (MvPolynomial.map_C _ _).trans (congrArg MvPolynomial.C ?_)
  rw [h1.s₁, h2.s₁]
  show Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2)) ((1 : F.𝒬t.WeylInvariantLevelRing F.I n) ⊗ₜ[OE E] x) =
    (1 : F.𝒬₂.WeylInvariantLevelRing F.I n) ⊗ₜ[OE E] x
  rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
end

theorem nilpotent_maximalIdeal_of_isMono₂ {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ}
    {C : ℕ} {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ} (h : IsMono 𝔞 f Set.univ M) :
    IsTopologicallyNilpotentOn (maximalIdeal B) M := by
  obtain ⟨e, hF, -⟩ := h
  intro i
  refine ⟨i, Submodule.smul_le.2 fun a ha v _ => (hF i _).2 fun j => ?_⟩
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) ha)

def ultrafilterNullIdeal₅ (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] : Ideal (∀ n, R n) where
  carrier := {x | ∀ᶠ n in (U : Filter ℕ), x n = 0}
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb] with n h1 h2
    simp only [Pi.add_apply, h1, h2, add_zero]
  smul_mem' c x hx := by
    filter_upwards [hx] with n h
    simp only [smul_eq_mul, Pi.mul_apply, h, mul_zero]

theorem mem_ultrafilterNullIdeal₃ {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (x : ∀ n, R n) :
    x ∈ ultrafilterNullIdeal₅ U R ↔ ∀ᶠ n in (U : Filter ℕ), x n = 0 := Iff.rfl

theorem psi_eq_eval_scaleRoots₂ {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {p : ℕ}
    [Fact p.Prime] [Algebra ℤ_[p] A] (𝒳 : PrimeToPFunctor A Γ U R) (σ : Type) (c : ∀ n, R n) (Ψ : Polynomial ℤ_[p]) (e : A) :
    homogenizedCentralPolynomial 𝒳 σ c Ψ e = ((Ψ.map (algebraMap ℤ_[p] A)).scaleRoots e).eval₂ (𝒳.al σ) (cR σ c) := by
  funext n
  show MvPolynomial.C _ = (Pi.evalRingHom (fun n => MvPolynomial σ (R n)) n) (Polynomial.eval₂ (𝒳.al σ) (cR σ c) _)
  rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
  rfl

theorem fac_map {p : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [CommRing B] [Nontrivial B] [Algebra ℤ_[p] O]
    [Algebra ℤ_[p] B] (f : PowerSeries O →ₐ[ℤ_[p]] B) (Ψ : Polynomial ℤ_[p]) (hΨ : Ψ.Monic) (ζ : O) (κ : PowerSeries O) :
    f (fac Ψ ζ κ) = ((Ψ.map (algebraMap ℤ_[p] B)).scaleRoots (f κ)).eval (f (PowerSeries.C ζ)) := by
  have h1 : (f : PowerSeries O →+* B).comp (algebraMap ℤ_[p] (PowerSeries O)) = algebraMap ℤ_[p] B :=
    f.comp_algebraMap
  have hl : (f : PowerSeries O →+* B) (Ψ.map (algebraMap ℤ_[p] (PowerSeries O))).leadingCoeff ≠ 0 := by
    rw [(hΨ.map _).leadingCoeff, map_one]; exact one_ne_zero
  show (f : PowerSeries O →+* B) (Polynomial.eval _ _) = _
  rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, Polynomial.map_scaleRoots _ _ _ hl,
    Polynomial.map_map, h1]
  rfl

theorem cong_prod {A S ι κ : Type} [CommRing A] [CommRing S] (φ : A →+* S) (K : Ideal S) {x y : S} (hxy : x - y ∈ K)
    (s : Finset ι) (t : Finset κ) (P : ι → κ → Polynomial A) (a : S) :
    a * ∏ i ∈ s, ∏ e ∈ t, (P i e).eval₂ φ x - a * ∏ i ∈ s, ∏ e ∈ t, (P i e).eval₂ φ y ∈ K := by
  rw [← Ideal.Quotient.eq]
  have h := Ideal.Quotient.eq.2 hxy
  simp only [map_mul, map_prod, Polynomial.hom_eval₂, h]

theorem z_tor {O Emb V : Type} [CommRing O] [Fintype Emb] {N : ℕ} (pl : Emb → V) (v₀ : V) (u : Emb × Bool → Oˣ)
    (hinv : ∀ e, u (e, true) = (u (e, false))⁻¹) (η : Emb → Fin N → ℤ) (M : ℤ) (s : Fin N → ℤ)
    (hoff : ∀ τ, pl τ ≠ v₀ → η τ = 0) (hon : ∀ τ, pl τ = v₀ → η τ = fun i => M * s i) (I : V → Finset (Fin N))
    (hD : M * (∑ x ∈ I v₀, s x - ∑ x ∈ (I v₀)ᶜ, s x) ≠ 0)
    (htor : ∀ k > 0, (∏ e ∈ Finset.univ.filter (pl · = v₀), u (e, false)) ^ k ≠ 1) :
    ∀ n : ℕ, 0 < n → (∏ τ, u (τ, false) ^ (∑ x ∈ I (pl τ), η τ x) * u (τ, true) ^ (∑ x ∈ (I (pl τ))ᶜ, η τ x)) ^ n ≠ 1 := by
  intro n hn hz
  set D := M * (∑ x ∈ I v₀, s x - ∑ x ∈ (I v₀)ᶜ, s x) with hDdef
  have hfac : ∀ τ, u (τ, false) ^ (∑ x ∈ I (pl τ), η τ x) * u (τ, true) ^ (∑ x ∈ (I (pl τ))ᶜ, η τ x) =
      if pl τ = v₀ then u (τ, false) ^ D else 1 := by
    intro τ
    split_ifs with h
    · rw [hon τ h, hinv, h, inv_zpow', ← zpow_add, hDdef]
      congr 1
      simp only [← Finset.mul_sum]
      ring
    · rw [hoff τ h]; simp
  rw [Finset.prod_congr rfl (fun τ _ => hfac τ), ← Finset.prod_filter, Finset.prod_zpow, ← zpow_natCast, ← zpow_mul] at hz
  have hk : D * n ≠ 0 := mul_ne_zero hD (by exact_mod_cast hn.ne')
  rcases Int.natAbs_eq (D * n) with h | h
  · rw [h, zpow_natCast] at hz; exact htor _ (Int.natAbs_pos.2 hk) hz
  · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at hz; exact htor _ (Int.natAbs_pos.2 hk) hz
theorem fin_step (hTw : TwLaw) {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) (T₀ : ComplexTower₂ R) (j : ℕ)
    (J : Ideal (∀ n, R n)) (b t : ∀ n, R n) (h : b - t ∈ J ⊔ ultrafilterNullIdeal₅ U R) :
    ∃ y ∈ J, ∀ w : T₀.L U j, (b - t - y) • w = 0 := by
  obtain ⟨y, hy, δ, hδ, hs⟩ := Submodule.mem_sup.1 h
  refine ⟨y, hy, fun w => ?_⟩
  have h1 : b - t - y = δ := by rw [← hs]; ring
  rw [h1]
  exact (hTw R U).2.2.2.1 T₀ j δ (fun i => hδ.mono fun n hn x => by rw [hn, zero_smul]) w

set_option maxHeartbeats 4000000 in
theorem blockScalarFormula_holds : BlockScalarFormula := by
  intro hCEA hConcreteClassicalityData hSieg hBC hTw hPts hCen Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 M s hDir o Φ hΦ j
  have cellCondition := hB.cellCondition o hΦ.cl
  obtain ⟨r, d, I, pc, hdm, hIinj, hIcard, hI0, hsign, exists_place_above₆, hI₀, hchi, hlim⟩ :=
    hConcreteClassicalityData l (OE E) E F.ϖ F.Lc hF.coefficientConditions Rank.r (AutomorphicCohomology.middleDegree L) _ _ _ _ F.Gl.π F.Gl.s F.Gl.ιP
    (F.Pt.comapGlobalGroup (siegel L).subtype) F.PG (exU F.v₀) (.inl ()) o (monomialImages F.v₀ o) Z.C (wtU F.Lc.pl o Z.β Rank.r) (wtU F.Lc.pl o Z.η 0)
    Φ.𝔞 Z.𝔟 cellCondition hΦ.pts (by rw [generalLinearWeight_unitaryWeight, generalLinearWeight_unitaryWeight]; exact hZ.pts)
  obtain ⟨γ, c, ζ, z, u, r₀, g, hgG, hϖg, hcz, hsc, hu, huinv, hutor, hcong⟩ := hCen l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  obtain ⟨gg, ε, hg, hWt, hItp, hZm, -⟩ := hlim U (fun _ => γ) z u hcz.mem hsc hu
  obtain ⟨-, -, -, -, -, ⟨ee, w, hlw, hee⟩, halg, hϖm, -, -, -, hu1, -, hG, -⟩ := uFacts_holds l E F.ϖ hF.fd hF.coefficientConditions.irr
  have hf : Φ.f (PowerSeries.C F.ϖ) = MvPowerSeries.C F.ϖ := x0_C hΦ.x0 _
  rw [← hf] at hG
  obtain ⟨uu, huu⟩ := DegreeGapShift.exists_familyScalar_eq_pow_mul_unit hΦ hu1
  have hpB : ((l : ℕ) : PS E 2) ∈ Φ.𝒳₂.I := by
    rw [hΦ.ex₂.2.2, ← map_natCast (MvPowerSeries.C (σ := Fin 2) (R := OE E)) l, hlw, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hϖm _ hee)
  have nM : IsTopologicallyNilpotentOn Φ.𝒳₂.I Φ.M := by rw [hΦ.ex₂.2.2]; exact nilpotent_maximalIdeal_of_isMono₂ hΦ.mg
  obtain ⟨D, g₂, -⟩ := hB.gc
  have hFA := (hBC hTw (OE E) _ _ _ (GLLines L Rank.r) U _ Z.Pk₂.𝒟 F.PG _ _ (PS E 2) Φ.𝒳₂ Φ.e₂ Φ.M hΦ.ex₂.1 hΦ.ex₂.2.1 nM).1 _ g₂
  obtain ⟨-, -, hmain⟩ := hCEA l _ (PS E 2) (siegel L) (GLq L Rank.r) _ _ _ (IxU Rank.r) (IxG F.Lc.V Rank.r) _ _ F.Lc.Emb
    (GLLines L Rank.r) (SiegelLinesAndSubspaces F.Gl.π) F.Gl.π F.Gl.s (F.Pt.comapGlobalGroup (siegel L).subtype) F.PG _ _ _ Z.C Φ.𝔞 Z.𝔟 (.inl ()) r (AutomorphicCohomology.middleDegree L) d Φ.f U _
    Φ.𝒳₂ IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π) IntegralDuality.InvariantDownwardFamily.all (bdG L Rank.r) D (Z.h + 1) Z.h uu Φ.Mt Φ.M hG hΦ.ex₂.2.2 hpB (infl₂ _ _ cellCondition.sec) hFA
    (Nat.lt_succ_self _) hΦ.mt hΦ.mg
  obtain ⟨Zm, hZm⟩ := hZm
  obtain ⟨Ψ, hΨm, -, hneg⟩ := (hmain (fun _ => γ) c gg ε hcz hg hWt).1 Zm hZm
  rw [← huu] at hneg
  obtain ⟨e, he⟩ := hneg j
  obtain ⟨hM0, hon, -, -, hbal⟩ := hDir o hΦ.cl
  have hoff : ∀ τ, F.Lc.pl τ ≠ F.v₀ → wtU F.Lc.pl o Z.η 0 τ = 0 := by
    intro τ h
    funext x
    have h1 := hZ.off (τ, true) h
    have h2 := hZ.off (τ, false) h
    simp [wtU, h1, h2]
  let φ := Φ.𝒳₂.al (IxU Rank.r)
  have hal : weightSpaceMap Φ = φ := weightSpaceMap_eq₂ Φ hΦ.ext.1 hΦ.ex₂.1
  let xx : Fin r → (F.Lc.Emb → ℤ) → (OE E)ˣ := fun i ee =>
    ∏ τ, u (τ, false) ^ (∑ x ∈ I i (F.Lc.pl τ), wtU F.Lc.pl o Z.β Rank.r τ x - ee τ) *
      u (τ, true) ^ (∑ x ∈ (I i (F.Lc.pl τ))ᶜ, wtU F.Lc.pl o Z.β Rank.r τ x + ee τ)
  let zz : Fin r → (OE E)ˣ := fun i =>
    ∏ τ, u (τ, false) ^ (∑ x ∈ I i (F.Lc.pl τ), wtU F.Lc.pl o Z.η 0 τ x) *
      u (τ, true) ^ (∑ x ∈ (I i (F.Lc.pl τ))ᶜ, wtU F.Lc.pl o Z.η 0 τ x)
  let bb : ConePolynomialRing F := Φ.𝒳₂.cA (IxU Rank.r) (Φ.f (PowerSeries.C F.ϖ)) *
    ∏ i, ∏ ee ∈ weightBox F.Lc.Emb (Z.h + 1), homogenizedCentralPolynomial Φ.𝒳₂ (IxU Rank.r) c Ψ (Φ.f (ε i ee))
  refine ⟨r₀, r, e, Z.h + 1, g, bb, Ψ, ζ, ε, xx, zz, hgG, hΨm, ?_, ?_, ?_, ?_⟩
  · exact fun i => z_tor F.Lc.pl F.v₀ u huinv (wtU F.Lc.pl o Z.η 0) (M : ℤ) s hoff hon (I i)
      (mul_ne_zero (by exact_mod_cast hM0.ne') (sub_ne_zero.2 (hbal (I i F.v₀) (hIcard i F.v₀)))) hutor
  · exact hItp
  · have hθ : (uX (fun n => TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) (Sum.inl () : IxU Rank.r) -
        Φ.𝒳₂.cA (IxU Rank.r) Φ.uB) = Φ.θP := funext fun n => rfl
    rw [hθ] at he
    with_reducible_and_instances exact he
  intro i
  obtain ⟨y, hy, hev⟩ := hcong i
  let K := Ideal.span (Set.range g) ^ i ⊔ ultrafilterNullIdeal₅ U (fun n => MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)))
  have hxy : cR (IxU Rank.r) c - φ (MvPowerSeries.C (ζ : OE E)) ∈ K := by
    have h1 : cR (IxU Rank.r) c - φ (MvPowerSeries.C (ζ : OE E)) = y + (cR (IxU Rank.r) c - weightSpaceMap Φ (MvPowerSeries.C (ζ : OE E)) - y) := by
      rw [hal]; ring
    rw [h1]
    exact Submodule.add_mem_sup hy hev
  have hk := cong_prod φ K hxy Finset.univ (weightBox F.Lc.Emb (Z.h + 1))
    (fun a ee => (Ψ.map (algebraMap ℤ_[l] (PS E 2))).scaleRoots (Φ.f (ε a ee))) (φ (Φ.f (PowerSeries.C F.ϖ)))
  have hb : bb = φ (Φ.f (PowerSeries.C F.ϖ)) * ∏ a, ∏ ee ∈ weightBox F.Lc.Emb (Z.h + 1),
      ((Ψ.map (algebraMap ℤ_[l] (PS E 2))).scaleRoots (Φ.f (ε a ee))).eval₂ φ (cR (IxU Rank.r) c) := by
    simp only [bb, psi_eq_eval_scaleRoots₂]
    rfl
  have htg : weightSpaceMap Φ (Φ.f (PowerSeries.C F.ϖ * ∏ a, ∏ ee ∈ weightBox F.Lc.Emb (Z.h + 1), fac Ψ (ζ : OE E) (ε a ee))) =
      φ (Φ.f (PowerSeries.C F.ϖ)) * ∏ a, ∏ ee ∈ weightBox F.Lc.Emb (Z.h + 1),
      ((Ψ.map (algebraMap ℤ_[l] (PS E 2))).scaleRoots (Φ.f (ε a ee))).eval₂ φ (φ (MvPowerSeries.C (ζ : OE E))) := by
    rw [hal, map_mul, map_mul, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun ee _ => ?_
    have hfz : Φ.f (PowerSeries.C (ζ : OE E)) = MvPowerSeries.C (ζ : OE E) := x0_C hΦ.x0 _
    rw [fac_map Φ.f Ψ hΨm, hfz, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
  obtain ⟨y', hy', hw⟩ := fin_step hTw U ((Φ.SiegelParabolicTower.cy IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π)).cone Φ.θP) j _ bb
    (weightSpaceMap Φ (Φ.f (PowerSeries.C F.ϖ * ∏ a, ∏ ee ∈ weightBox F.Lc.Emb (Z.h + 1), fac Ψ (ζ : OE E) (ε a ee)))) (by rw [hb, htg]; with_reducible_and_instances exact hk)
  with_reducible_and_instances exact ⟨y', hy', hw⟩
end MonomialModuleFiniteStep

theorem blockScalarFormula_holds₂ : BlockScalarStatements.BlockScalarFormula := MonomialModuleFiniteStep.blockScalarFormula_holds
end Classicality
end
end
