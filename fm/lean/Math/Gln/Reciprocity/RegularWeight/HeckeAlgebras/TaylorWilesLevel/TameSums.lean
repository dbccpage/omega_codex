import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorProducts
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Reciprocity.RegularWeight.Algebra.Patching.TruncatedPowerSeries
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.InvariantsModuloIdeals
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.TriangularModMaximalIdeal
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.DimensionShifting
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
section

open scoped Classical

noncomputable section
namespace NormFunctor.TameQuotientSums
open NormFunctor.FixedSubmoduleDiagonalResidue NormFunctor.CharacterTraceInvariance

variable {𝒢 : Type} [Group 𝒢] {Δ : Type} [AddCommGroup Δ] {I K1 : Subgroup 𝒢} {χ : 𝒢 → Δ}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)

theorem rho_inv {w : N} (hw : w ∈ fixedVectors₂ ρ K1) : ∀ g ∈ I, ∀ h ∈ K1, ρ (g * h) w = ρ g w := by
  intro g _ h hh; rw [map_mul, Module.End.mul_apply, (mem_fixedSubmodule_iff₂ ρ).1 hw h hh]

variable (hχ : IsSurjectiveHomWithKernel I K1 χ)
include hχ

theorem f_sec {B : Type} (Fn : 𝒢 → B) (hF : ∀ g ∈ I, ∀ h ∈ K1, Fn (g * h) = Fn g) {g : 𝒢} (hg : g ∈ I) :
    Fn g = Fn (quotientHomSection hχ (χ g)) := by
  have hk : (quotientHomSection hχ (χ g))⁻¹ * g ∈ K1 := by
    rw [hχ.kerH _ (I.mul_mem (I.inv_mem (sec_mem hχ _)) hg), hχ.addH _ (I.inv_mem (sec_mem hχ _)) _ hg,
      chi_inv hχ (sec_mem hχ _), sec_chi hχ, neg_add_cancel]
  have := hF _ (sec_mem hχ (χ g)) _ hk
  rwa [mul_inv_cancel_left] at this

theorem sum_sec [Fintype Δ] [Fintype (I ⧸ TameTaylorWilesSystems.cap I K1 1)] {B : Type} [AddCommMonoid B] (Fn : 𝒢 → B)
    (hF : ∀ g ∈ I, ∀ h ∈ K1, Fn (g * h) = Fn g) :
    ∑ c : I ⧸ TameTaylorWilesSystems.cap I K1 1, Fn (c.out : 𝒢) = ∑ δ, Fn (quotientHomSection hχ δ) := by
  rw [← sum_quot hχ (fun δ => Fn (quotientHomSection hχ δ))]
  exact Finset.sum_congr rfl fun c _ => f_sec hχ Fn hF c.out.2

theorem sum_inv [Fintype Δ] {B : Type} [AddCommMonoid B] (Fn : 𝒢 → B)
    (hF : ∀ g ∈ I, ∀ h ∈ K1, Fn (g * h) = Fn g) : ∑ δ, Fn (quotientHomSection hχ δ)⁻¹ = ∑ δ, Fn (quotientHomSection hχ δ) := by
  have : ∀ δ, Fn (quotientHomSection hχ δ)⁻¹ = Fn (quotientHomSection hχ (-δ)) := fun δ => by
    rw [f_sec hχ Fn hF (I.inv_mem (sec_mem hχ δ)), chi_inv hχ (sec_mem hχ δ), sec_chi hχ]
  rw [Finset.sum_congr rfl fun δ _ => this δ]
  exact Fintype.sum_equiv (Equiv.neg Δ) _ _ fun δ => rfl

theorem sum_section_mul_right [Fintype Δ] {B : Type} [AddCommMonoid B] (Fn : 𝒢 → B)
    (hF : ∀ g ∈ I, ∀ h ∈ K1, Fn (g * h) = Fn g) {g : 𝒢} (hg : g ∈ I) :
    ∑ δ, Fn (quotientHomSection hχ δ * g) = ∑ δ, Fn (quotientHomSection hχ δ) := by
  have : ∀ δ, Fn (quotientHomSection hχ δ * g) = Fn (quotientHomSection hχ (δ + χ g)) := fun δ => by
    rw [f_sec hχ Fn hF (I.mul_mem (sec_mem hχ δ) hg), hχ.addH _ (sec_mem hχ δ) _ hg, sec_chi hχ]
  rw [Finset.sum_congr rfl fun δ _ => this δ]
  exact Fintype.sum_equiv (Equiv.addRight (χ g)) _ _ fun δ => rfl

theorem fix_conj {h : 𝒢} (hh : h ∈ I) {w : N} (hw : w ∈ fixedVectors₂ ρ K1) : ρ h w ∈ fixedVectors₂ ρ K1 := by
  rw [mem_fixedSubmodule_iff₂] at hw ⊢
  intro u hu
  have e : u * h = h * (h⁻¹ * u * h) := by group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hw _ (conj_mem hχ hh hu)]

theorem tr_sum [Fintype Δ] [Fintype (I ⧸ TameTaylorWilesSystems.cap I K1 1)] {w : N} (hw : w ∈ fixedVectors₂ ρ K1) :
    hkG ρ I K1 1 w = ∑ δ, ρ (quotientHomSection hχ δ) w := by
  rw [heckeOperator_eq_sum_quotient]
  simp only [mul_one]
  exact sum_sec hχ (fun g => ρ g w) (rho_inv ρ hw)

theorem tr_inv [Fintype Δ] [Fintype (I ⧸ TameTaylorWilesSystems.cap I K1 1)] {g : 𝒢} (hg : g ∈ I) {w : N} (hw : w ∈ fixedVectors₂ ρ K1) :
    hkG ρ I K1 1 (ρ g w) = hkG ρ I K1 1 w := by
  rw [tr_sum ρ hχ (fix_conj ρ hχ hg hw), tr_sum ρ hχ hw]
  have : ∀ δ, ρ (quotientHomSection hχ δ) (ρ g w) = ρ (quotientHomSection hχ δ * g) w := fun δ => by rw [map_mul, Module.End.mul_apply]
  rw [Finset.sum_congr rfl fun δ _ => this δ]
  exact sum_section_mul_right hχ (fun g' => ρ g' w) (rho_inv ρ hw) hg

theorem all_I {ι : Type} {d : ι → 𝒢} (hd : ∀ z, d z ∈ I)
    (hgen : ∀ δ, δ ∈ AddSubmonoid.closure (Set.range fun z => χ (d z))) {h : 𝒢} (hh : h ∈ I) {w : N}
    (hw : w ∈ fixedVectors₂ ρ K1) : ρ h w - w ∈ ⨆ z, (fixedVectors₂ ρ K1).map (ρ (d z) - 1) := by
  set S := ⨆ z, (fixedVectors₂ ρ K1).map (ρ (d z) - 1)
  have key : ∀ δ, ∃ g ∈ I, χ g = δ ∧ ∀ w ∈ fixedVectors₂ ρ K1, ρ g w - w ∈ S := by
    intro δ
    induction hgen δ using AddSubmonoid.closure_induction with
    | mem δ hδ =>
      obtain ⟨z, rfl⟩ := hδ
      refine ⟨d z, hd z, rfl, fun w hw => ?_⟩
      have : ρ (d z) w - w = (ρ (d z) - 1) w := by simp
      rw [this]
      exact Submodule.mem_iSup_of_mem z (Submodule.mem_map_of_mem hw)
    | zero => exact ⟨1, I.one_mem, chi_one hχ, fun w _ => by simp⟩
    | add δ δ' _ _ h1 h2 =>
      obtain ⟨g, hg, hgc, hgS⟩ := h1
      obtain ⟨g', hg', hgc', hgS'⟩ := h2
      refine ⟨g * g', I.mul_mem hg hg', by rw [hχ.addH _ hg _ hg', hgc, hgc'], fun w hw => ?_⟩
      have : ρ (g * g') w - w = (ρ g (ρ g' w) - ρ g' w) + (ρ g' w - w) := by
        rw [map_mul, Module.End.mul_apply]; abel
      rw [this]
      exact S.add_mem (hgS _ (fix_conj ρ hχ hg' hw)) (hgS' w hw)
  obtain ⟨g, hg, hgc, hgS⟩ := key (χ h)
  have hk : g⁻¹ * h ∈ K1 := by
    rw [hχ.kerH _ (I.mul_mem (I.inv_mem hg) hh), hχ.addH _ (I.inv_mem hg) _ hh, chi_inv hχ hg, hgc]; abel
  have e1 : ρ h w = ρ g w := by
    have : h = g * (g⁻¹ * h) := by group
    rw [this, map_mul, Module.End.mul_apply, (mem_fixedSubmodule_iff₂ ρ).1 hw _ hk]
  rw [e1]; exact hgS w hw

end NormFunctor.TameQuotientSums

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace NormFunctor.PolynomialAlgebraKernel
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} {A : Type} [CommRing A] [Algebra (OE E) A] (J : Ideal A)
  (η : Fin h → A) (k : ℕ)

def mvPolynomialToQuotientPow : MvPolynomial (Fin h) (OE E) →+* A ⧸ J ^ k :=
  MvPolynomial.eval₂Hom ((Ideal.Quotient.mk (J ^ k)).comp (algebraMap (OE E) A)) fun a => Ideal.Quotient.mk _ (η a)

variable {J η k}

theorem mvPolynomialToQuotientPow_eq_zero (hη : ∀ a, η a ∈ J) : ∀ p ∈ MvPolynomial.idealOfVars (Fin h) (OE E) ^ k, mvPolynomialToQuotientPow J η k p = 0 := by
  intro p hp
  have h1 : (MvPolynomial.idealOfVars (Fin h) (OE E)).map (mvPolynomialToQuotientPow J η k) ≤ J.map (Ideal.Quotient.mk (J ^ k)) := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simpa [mvPolynomialToQuotientPow] using Ideal.mem_map_of_mem (Ideal.Quotient.mk (J ^ k)) (hη i)
  have h2 := Ideal.mem_map_of_mem (mvPolynomialToQuotientPow J η k) hp
  rw [Ideal.map_pow] at h2
  have h3 := Ideal.pow_right_mono h1 k h2
  rw [← Ideal.map_pow, Ideal.map_quotient_self] at h3
  exact (Submodule.mem_bot _).1 h3

def psAm (hη : ∀ a, η a ∈ J) : PS E h →+* A ⧸ J ^ k :=
  (Ideal.Quotient.lift _ (mvPolynomialToQuotientPow J η k) (mvPolynomialToQuotientPow_eq_zero hη)).comp (MvPowerSeries.truncTotalAlgHom (Fin h) (OE E) k).toRingHom

theorem psAm_coe (hη : ∀ a, η a ∈ J) (p : MvPolynomial (Fin h) (OE E)) : psAm hη (p : PS E h) = mvPolynomialToQuotientPow J η k p := by
  have := (MvPowerSeries.truncTotalAlgHom (Fin h) (OE E) k).commutes p
  simp only [psAm, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  erw [this]
  exact Ideal.Quotient.lift_mk _ _ _

theorem psAm_X (hη : ∀ a, η a ∈ J) (a : Fin h) : psAm (k := k) hη (MvPowerSeries.X a : PS E h) = Ideal.Quotient.mk _ (η a) := by
  rw [← MvPolynomial.coe_X, psAm_coe]; simp [mvPolynomialToQuotientPow]

theorem psAm_C (hη : ∀ a, η a ∈ J) (o : OE E) :
    psAm (k := k) hη (MvPowerSeries.C o : PS E h) = Ideal.Quotient.mk _ (algebraMap (OE E) A o) := by
  rw [← MvPolynomial.coe_C, psAm_coe]; simp [mvPolynomialToQuotientPow]

theorem lev_ker {ϖ : OE E} {B : ℕ} (hη : ∀ a, η a ∈ J) (hϖ : algebraMap (OE E) A ϖ ∈ J) (hk : k ≤ B) :
    uniformizerVariablesPowIdeal ϖ h B k ≤ RingHom.ker (psAm (k := k) hη) := by
  refine sup_le ?_ ?_
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_pow, psAm_C, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hϖ B)
  · intro x hx
    rw [RingHom.mem_ker]
    have h2 := Ideal.mem_map_of_mem (psAm (k := k) hη) hx
    rw [Ideal.map_pow, Ideal.map_span] at h2
    have h1 : Ideal.span (psAm (k := k) hη '' Set.range (MvPowerSeries.X : Fin h → PS E h)) ≤ J.map (Ideal.Quotient.mk (J ^ k)) := by
      rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [psAm_X]; exact Ideal.mem_map_of_mem (Ideal.Quotient.mk (J ^ k)) (hη i)
    have h3 := Ideal.pow_right_mono h1 k h2
    rw [← Ideal.map_pow, Ideal.map_quotient_self] at h3
    exact (Submodule.mem_bot _).1 h3

def thAm {ϖ : OE E} {B : ℕ} (hη : ∀ a, η a ∈ J) (hϖ : algebraMap (OE E) A ϖ ∈ J) (hk : k ≤ B) :
    PS E h ⧸ uniformizerVariablesPowIdeal ϖ h B k →+* A ⧸ J ^ k :=
  Ideal.Quotient.lift _ (psAm hη) fun _ hx => RingHom.mem_ker.1 (lev_ker hη hϖ hk hx)

theorem thAm_X {ϖ : OE E} {B : ℕ} (hη : ∀ a, η a ∈ J) (hϖ : algebraMap (OE E) A ϖ ∈ J) (hk : k ≤ B) (a : Fin h) :
    thAm hη hϖ hk (Ideal.Quotient.mk _ (MvPowerSeries.X a)) = Ideal.Quotient.mk _ (η a) := by
  rw [thAm, Ideal.Quotient.lift_mk, psAm_X]

theorem thAm_C {ϖ : OE E} {B : ℕ} (hη : ∀ a, η a ∈ J) (hϖ : algebraMap (OE E) A ϖ ∈ J) (hk : k ≤ B) (o : OE E) :
    thAm hη hϖ hk (algebraMap (OE E) _ o) = Ideal.Quotient.mk _ (algebraMap (OE E) A o) := by
  show thAm hη hϖ hk (Ideal.Quotient.mk _ (MvPowerSeries.C o)) = _
  rw [thAm, Ideal.Quotient.lift_mk]; exact psAm_C hη o

end NormFunctor.PolynomialAlgebraKernel

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace NormFunctor.UniformizerDividesEll
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem exists_uniformizer_two_eq_pow_mul_unit (fd : FiniteDimensional ℚ_[l] E) : ∃ ϖ : OE E, (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) ∧
    ϖ ≠ 0 ∧ ∃ (v : ℕ) (u : OE E), IsUnit u ∧ (2 : OE E) = ϖ ^ v * u := by
  obtain ⟨ϖ, ⟨h1, h2⟩, -⟩ := NormFunctor.UniformizerQuotient.exists_uniformizer_span_prime_eq_span_pow fd
  have hϖ : ϖ ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := h2 (l : OE E) norm_natCast_coefficientRing_lt_one
    rw [zero_mul] at hc
    exact l_ne (l := l) (by simpa using congrArg Subtype.val hc)
  have h20 : (2 : OE E) ≠ 0 := fun h => two_ne_zero (α := Ql l) (by simpa using congrArg Subtype.val h)
  have h21 : (0 : ℝ) < ‖((2 : OE E) : Ql l)‖ := norm_pos_iff.2 fun h => h20 (Subtype.ext h)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h21 h1
  obtain ⟨v, u, hu, h2v⟩ := NormFunctor.FiniteLevelQuotient.val_aux h2 n 2 hn
  exact ⟨ϖ, ⟨h1, h2⟩, hϖ, v, u, hu, h2v⟩

theorem dvd_l {ϖ u : OE E} {v : ℕ} (h1 : ‖(ϖ : Ql l)‖ < 1) (h2 : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o)
    (h2v : (2 : OE E) = ϖ ^ v * u) (κ r : ℕ) : ϖ ^ (κ + r * v) ∣ (l : OE E) ^ (κ + r) := by
  have hl : ϖ ∣ (l : OE E) := h2 _ norm_natCast_coefficientRing_lt_one
  have hv : v = 0 ∨ ϖ ^ v ∣ (l : OE E) := by
    by_cases h0 : v = 0
    · exact Or.inl h0
    right
    have h2m : (2 : OE E) ∈ maximalIdeal (OE E) := by
      rw [h2v]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (mem_lam.2 h1) v (Nat.pos_of_ne_zero h0))
    have hlm : (l : OE E) ∈ maximalIdeal (OE E) := mem_lam.2 norm_natCast_coefficientRing_lt_one
    by_cases hl2 : l = 2
    · subst hl2; rw [Nat.cast_ofNat, h2v]; exact Dvd.intro u rfl
    · exfalso
      have hc : Nat.Coprime 2 l := (Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hl2)
      obtain ⟨a, b, hab⟩ : IsCoprime ((2 : ℕ) : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 hc
      have h1m : (1 : OE E) ∈ maximalIdeal (OE E) := by
        have := congrArg (Int.cast : ℤ → OE E) hab
        push_cast at this
        rw [← this]
        exact add_mem (Ideal.mul_mem_left _ _ h2m) (Ideal.mul_mem_left _ _ hlm)
      exact (maximalIdeal.isMaximal (OE E)).ne_top ((Ideal.eq_top_iff_one _).2 h1m)
  rcases hv with h0 | hd
  · subst h0; rw [mul_zero, add_zero, pow_add]; exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hl κ) _
  · rw [pow_add, pow_add, mul_comm r v, pow_mul]; exact mul_dvd_mul (pow_dvd_pow_of_dvd hl κ) (pow_dvd_pow_of_dvd hd r)

theorem l_zero {h : ℕ} {ϖ : OE E} {b K N : ℕ} (hd : ϖ ^ b ∣ (l : OE E) ^ N) : ((l : PS E h ⧸ uniformizerVariablesPowIdeal ϖ h b K)) ^ N = 0 := by
  obtain ⟨c, hc⟩ := hd
  have : ((l : PS E h)) ^ N = MvPowerSeries.C ϖ ^ b * MvPowerSeries.C c := by
    rw [← map_pow, ← map_mul, ← hc, map_pow, map_natCast]
  rw [← map_natCast (Ideal.Quotient.mk (uniformizerVariablesPowIdeal ϖ h b K)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem, this]
  exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

end NormFunctor.UniformizerDividesEll

end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi)
open TameTaylorWilesSystems (Fv)

noncomputable section
namespace NormFunctor.TameTraceKernel
open NormFunctor.IwahoriPowerInvariants NormFunctor.DeepLevelModule NormFunctor.DiamondLaurentRing NormFunctor.UnitOperatorAction

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ}

structure TameCoinduction (ρ : Representation T (GQ w m) N) (M : ℕ) (u : ∀ i, (Fv (w i))ˣ) : Prop where
  surjOnIwahori : ∀ y ∈ fixedVectors₂ ρ (IwQ w m), ∃ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x = y
  onKl : ∀ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), ∃ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1 x = y
  kerT : ∀ (𝔠 : Ideal T), ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x ∈ 𝔠 • fixedVectors₂ ρ (IwQ w m) ↔
    x ∈ 𝔠 • fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) ⊔ ⨆ z, (fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M)).map (ρ (diamondElementPi u z) - 1)
  satK : ∀ (𝔠 : Ideal T), ∀ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), y ∈ 𝔠 • fixedVectors₂ ρ (IwQ w m) → y ∈ 𝔠 • fixedVectors₂ ρ (MaximalCompactAtQ w m)

variable (H : IwahoriLevelHypotheses ρ M ϖ u) (hC : TameCoinduction ρ M u)
include H hC

theorem kerIff (x : IwahoriPowerModule H) : x ∈ dSub H ↔ traceToIwahori (iwahoriPowerModuleEquiv H x) = 0 := by
  have h0 : ∀ v : IwahoriPowerFixed ρ M, traceToIwahori v = 0 ↔ (v : N) ∈ kerS ρ M u := by
    intro v
    have := hC.kerT ⊥ v v.2
    rw [Submodule.bot_smul, Submodule.bot_smul, bot_sup_eq, Submodule.mem_bot] at this
    exact this
  rw [h0]
  constructor
  · intro hx
    let KS : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H) :=
      { carrier := {x | (iwahoriPowerModuleEquiv H x : N) ∈ kerS ρ M u}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add, Submodule.coe_add] at ha hb ⊢
          exact Submodule.add_mem _ ha hb
        zero_mem' := by simp
        smul_mem' := fun r x hx => kerS_phi H r _ hx }
    have hle : dSub H ≤ KS := by
      refine Submodule.smul_le.2 fun r hr n _ => ?_
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨z, rfl⟩ := hr
        show (iwahoriPowerModuleEquiv H (_ • n) : N) ∈ kerS ρ M u
        rw [iwahoriPowerModuleEquiv_smul, map_sub, phi_del, map_one, LinearMap.sub_apply, Module.End.one_apply]
        exact gen_mem H z _
      | zero => rw [zero_smul]; exact KS.zero_mem
      | add r s _ _ hr hs => rw [add_smul]; exact KS.add_mem hr hs
      | smul c r _ hr => rw [smul_eq_mul, mul_smul]; exact KS.smul_mem c hr
    exact hle hx
  · intro hx
    have key : ∀ y ∈ kerS ρ M u, ∃ h : y ∈ IwahoriPowerFixed ρ M, (iwahoriPowerModuleEquiv H).symm ⟨y, h⟩ ∈ dSub H := by
      intro y hy
      refine Submodule.iSup_induction _ (motive := fun y => ∃ h : y ∈ IwahoriPowerFixed ρ M, (iwahoriPowerModuleEquiv H).symm ⟨y, h⟩ ∈ dSub H) hy ?_
        ⟨Submodule.zero_mem _, by rw [show (⟨0, Submodule.zero_mem _⟩ : IwahoriPowerFixed ρ M) = 0 from rfl, map_zero]; exact (dSub H).zero_mem⟩ ?_
      · rintro z _ ⟨v', hv', rfl⟩
        refine ⟨kerS_le H (gen_mem' H z ⟨v', hv'⟩), ?_⟩
        have := diamondOperator_sub_mem_dSub H z ⟨v', hv'⟩
        convert this using 2
        apply Subtype.ext
        rw [Submodule.coe_sub, diamondOperator_apply]; rfl
      · rintro y1 y2 ⟨h1, e1⟩ ⟨h2, e2⟩
        refine ⟨Submodule.add_mem _ h1 h2, ?_⟩
        have := (dSub H).add_mem e1 e2
        rw [← map_add] at this
        exact this
    obtain ⟨h, e⟩ := key _ hx
    have : x = (iwahoriPowerModuleEquiv H).symm ⟨_, h⟩ := by
      apply (iwahoriPowerModuleEquiv H).injective; rw [AddEquiv.apply_symm_apply]
    rw [this]; exact e

theorem quotient_mk_eq_iff_trace_eq (x x' : IwahoriPowerModule H) :
    (Submodule.Quotient.mk x : NormFunctor.SphericalLevelModule.IwahoriLevelQuotient H) = Submodule.Quotient.mk x' ↔ traceToIwahori (iwahoriPowerModuleEquiv H x) = traceToIwahori (iwahoriPowerModuleEquiv H x') := by
  rw [Submodule.Quotient.eq, kerIff H hC, map_sub, map_sub, sub_eq_zero]

omit hC in
theorem fixed_maximalCompact_mem_fixed_iwahori (y : fixedVectors₂ ρ (MaximalCompactAtQ w m)) : (y : N) ∈ fixedVectors₂ ρ (IwQ w m) := by
  have := y.2
  simp only [fixedVectors₂, Submodule.mem_iInf] at this ⊢
  exact fun g hg => this g (NormFunctor.DiagonalPermutationIdentities.iwahori_le_maximalCompactAtQ hg)

theorem exPre (y : fixedVectors₂ ρ (MaximalCompactAtQ w m)) : ∃ x : IwahoriPowerModule H, traceToIwahori (iwahoriPowerModuleEquiv H x) = (y : N) := by
  obtain ⟨x, hx, e⟩ := hC.surjOnIwahori _ (fixed_maximalCompact_mem_fixed_iwahori H y)
  exact ⟨(iwahoriPowerModuleEquiv H).symm ⟨x, hx⟩, e⟩

def sphericalToIwahoriFun (y : fixedVectors₂ ρ (MaximalCompactAtQ w m)) : NormFunctor.SphericalLevelModule.IwahoriLevelQuotient H := Submodule.Quotient.mk (exPre H hC y).choose

theorem inc_spec (y : fixedVectors₂ ρ (MaximalCompactAtQ w m)) (x : IwahoriPowerModule H) :
    sphericalToIwahoriFun H hC y = Submodule.Quotient.mk x ↔ traceToIwahori (iwahoriPowerModuleEquiv H x) = (y : N) := by
  rw [sphericalToIwahoriFun, quotient_mk_eq_iff_trace_eq H hC, (exPre H hC y).choose_spec, eq_comm]

def sphericalToIwahoriHom : fixedVectors₂ ρ (MaximalCompactAtQ w m) →+ NormFunctor.SphericalLevelModule.IwahoriLevelQuotient H where
  toFun := sphericalToIwahoriFun H hC
  map_zero' := by
    rw [← Submodule.Quotient.mk_zero, inc_spec]
    simp
  map_add' y y' := by
    obtain ⟨x, hx⟩ := exPre H hC y
    obtain ⟨x', hx'⟩ := exPre H hC y'
    rw [(inc_spec H hC y x).2 hx, (inc_spec H hC y' x').2 hx', ← Submodule.Quotient.mk_add, inc_spec, map_add,
      map_add, hx, hx', Submodule.coe_add]

theorem inc_mk (y : fixedVectors₂ ρ (MaximalCompactAtQ w m)) (x : IwahoriPowerModule H) (h : traceToIwahori (iwahoriPowerModuleEquiv H x) = (y : N)) :
    sphericalToIwahoriHom H hC y = Submodule.Quotient.mk x := (inc_spec H hC y x).2 h

omit hC in
def prM : IwahoriPowerModule H →+ fixedVectors₂ ρ (MaximalCompactAtQ w m) where
  toFun x := ⟨hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1 (iwahoriPowerModuleEquiv H x), hk_mem H _ _ (by simp) (by simp) 1 _ (iwahoriPowerModuleEquiv H x).2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x x' := Subtype.ext (by simp)

omit hC in
theorem iwahoriProjection_val (x : IwahoriPowerModule H) : (prM H x : N) = hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1 (iwahoriPowerModuleEquiv H x) := rfl

theorem iwahoriProjection_surjective : Function.Surjective (prM H) := by
  intro y
  obtain ⟨x, hx, e⟩ := hC.onKl _ y.2
  exact ⟨(iwahoriPowerModuleEquiv H).symm ⟨x, hx⟩, Subtype.ext e⟩

theorem sphericalToIwahoriHom_projection (x : IwahoriPowerModule H) :
    sphericalToIwahoriHom H hC (prM H x) = Submodule.Quotient.mk (∑ σ : NormFunctor.WQ q m, NormFunctor.SphericalLevelModule.sMap H σ x) := by
  apply inc_mk
  rw [map_sum, map_sum, iwahoriProjection_val]
  have : ∀ σ : NormFunctor.WQ q m, traceToIwahori (iwahoriPowerModuleEquiv H (NormFunctor.SphericalLevelModule.sMap H σ x)) =
      hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (traceToIwahori (iwahoriPowerModuleEquiv H x)) :=
    fun σ => NormFunctor.TraceToIwahoriLevel.tr_op H _ (NormFunctor.DiagonalPermutationIdentities.mon_permElementPi σ) _
  simp only [this]
  exact ((H.level.1 _ (iwahoriPowerModuleEquiv H x).2).2).symm

omit hC in
theorem iwahoriProjection_algebraMap_smul (c : T) (x : IwahoriPowerModule H) : prM H (algebraMap T (DiamondLaurentAlgebra T (Fin q × Fin m) M) c • x) = c • prM H x := by
  apply Subtype.ext
  rw [iwahoriProjection_val, iwahoriPowerModuleEquiv_smul, phi_alg, Module.algebraMap_end_apply]
  exact map_smul (hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1) c _

omit hC in
theorem mk_top (I : Ideal (DiamondLaurentAlgebra T (Fin q × Fin m) M)) :
    (I • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (NormFunctor.SphericalLevelModule.IwahoriLevelQuotient H)) =
      (I • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H)).map (dSub H).mkQ := by
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]

omit H hC in
theorem cRid_eq (𝔠 : Ideal T) :
    NormFunctor.LevelModuleComparison.cRid (M := M) (q := q) (m := m) (a := RingHom.id T) 𝔠 = 𝔠.map (algebraMap T (DiamondLaurentAlgebra T (Fin q × Fin m) M)) := by
  unfold NormFunctor.LevelModuleComparison.cRid
  congr 1
  exact RingHom.ext fun c => alpha_C q m c

theorem incInj (𝔠 : Ideal T) (y : fixedVectors₂ ρ (MaximalCompactAtQ w m))
    (hy : sphericalToIwahoriHom H hC y ∈ (𝔠.map (algebraMap T (DiamondLaurentAlgebra T (Fin q × Fin m) M)) • ⊤ :
      Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (NormFunctor.SphericalLevelModule.IwahoriLevelQuotient H))) :
    y ∈ (𝔠 • ⊤ : Submodule T (fixedVectors₂ ρ (MaximalCompactAtQ w m))) := by
  rw [mk_top H] at hy
  obtain ⟨x₀, hx₀, e0⟩ := hy
  obtain ⟨x, hx⟩ := exPre H hC y
  rw [inc_mk H hC y x hx] at e0
  have e1 := (quotient_mk_eq_iff_trace_eq H hC x₀ x).1 e0
  rw [← cRid_eq (T := T) (M := M) (q := q) (m := m)] at hx₀
  have h1 := NormFunctor.LevelModuleComparison.traceToSpherical_mem_of_mem_extendedIdeal_smul H 𝔠 x₀ hx₀
  rw [Ideal.map_id, e1, hx] at h1
  exact NormFunctor.LevelModuleComparison.mem_sub (S := fixedVectors₂ ρ (MaximalCompactAtQ w m)) 𝔠 y (hC.satK 𝔠 _ y.2 h1)
end NormFunctor.TameTraceKernel
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical

set_option linter.style.haveILetI false
noncomputable section
namespace NormFunctor
namespace RationalBaseGalois
variable {l : ℕ} [Fact l.Prime]

abbrev ptB (P : Ideal Zb) (hP : P.IsMaximal) : WeilDeligneTheory.Pt := WeilDeligneTheory.ptP ⊥ inferInstance P hP

theorem gal_bot : Gal (⊥ : Fld) = ⊤ :=
  eq_top_iff.2 fun g _ => mem_Gal.2 fun x hx => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact g.commutes q

omit [Fact l.Prime] in
theorem l_mem_P {L : Fld} [NumberField L] {w : AdelicSymplecticBasics.Pl L} (h : (l : 𝓞 L) ∈ w.asIdeal) {P : Ideal Zb}
    (hu : P.under (𝓞 L) = w.asIdeal) : (l : Zb) ∈ P := by
  rw [← hu, Ideal.under, Ideal.mem_comap, map_natCast] at h
  exact h

omit [Fact l.Prime] in
theorem l_mem_bot {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : (l : 𝓞 (⊥ : Fld)) ∈ (ptB P hP).v.asIdeal := by
  show (l : 𝓞 (⊥ : Fld)) ∈ P.under (𝓞 (⊥ : Fld))
  rw [Ideal.under, Ideal.mem_comap, map_natCast]
  exact hl

theorem rank_bot {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    (letI := PhiModuleTheory.PadicCompletionRank.completionPadicAlgebra (l_mem_bot hP hl); Module.finrank ℚ_[l] (ptB P hP).K) = 1 := by
  letI : NumberField (⊥ : Fld) := inferInstanceAs (NumberField (ptB P hP).k)
  have hs := PhiModuleTheory.LocalDegreeSum.sum_rank (l := l) (L := (⊥ : Fld))
  rw [IntermediateField.finrank_bot] at hs
  have hmem : (ptB P hP).v ∈ WeilDeligneTheory.F.PlacesOverHom (algebraMap ℚ (⊥ : Fld)) (PhiModuleTheory.PadicCompletionRank.ratPlaceAt l) :=
    PhiModuleTheory.LocalDegreeSum.mem_T.2 (l_mem_bot hP hl)
  have hle := Finset.single_le_sum (f := fun u : WeilDeligneTheory.F.PlacesOverHom (algebraMap ℚ (⊥ : Fld)) (PhiModuleTheory.PadicCompletionRank.ratPlaceAt l) =>
    (letI := PhiModuleTheory.PadicCompletionRank.completionPadicAlgebra (PhiModuleTheory.LocalDegreeSum.mem_T.1 u.2); Module.finrank ℚ_[l] (WeilDeligneTheory.F.FinitePlaceCompletion u.1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨_, hmem⟩)
  letI := PhiModuleTheory.PadicCompletionRank.completionPadicAlgebra (l_mem_bot hP hl)
  haveI := (PhiModuleTheory.PadicCompletionRank.fin_rank (l_mem_bot hP hl)).1
  have hp : 0 < Module.finrank ℚ_[l] (ptB P hP).K := Module.finrank_pos
  have : Module.finrank ℚ_[l] (ptB P hP).K ≤ 1 := hle.trans hs.le
  omega

theorem degree_eq₂ {L : Fld} [NumberField L] {w : AdelicSymplecticBasics.Pl L} (h : (l : 𝓞 L) ∈ w.asIdeal) {P : Ideal Zb}
    (hP : P.IsMaximal) (hu : P.under (𝓞 L) = w.asIdeal) :
    (letI := PhiModuleTheory.PadicCompletionRank.completionPadicAlgebra h; Module.finrank ℚ_[l] (WeilDeligneTheory.F.FinitePlaceCompletion w)) = (Dec P ⊓ Gal L).relIndex (Dec P) := by
  let y : WeilDeligneTheory.Pt := ⟨L, inferInstance, w, P, hP, hu⟩
  let x := ptB P hP
  have hle : x.IsLocalExtension y := ⟨bot_le, rfl⟩
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.liesOver_inclusion_of_le hle).ex
  have hd := WeilDeligneTheory.locDeg hle ((WeilDeligneTheory.F.isExt_iff hle.1).2 hf)
  have hxD : x.D = Dec P := by
    show Dec P ⊓ Gal ⊥ = Dec P
    rw [gal_bot, inf_top_eq]
  have hl := l_mem_P h hu
  have h0 := l_mem_bot hP hl
  letI := PhiModuleTheory.PadicCompletionRank.completionPadicAlgebra h0
  letI := f.toAlgebra
  letI : Algebra ℚ_[l] (WeilDeligneTheory.F.FinitePlaceCompletion w) := PhiModuleTheory.PadicCompletionRank.completionPadicAlgebra h
  have e : f.comp (PhiModuleTheory.PadicCompletionRank.padicToCompletion₂ h0) = PhiModuleTheory.PadicCompletionRank.padicToCompletion₂ h :=
    PhiModuleTheory.LocalDegreeSum.phi_uniq h _ (hf.1.comp (PhiModuleTheory.PadicCompletionRank.phi_cont h0))
  haveI : IsScalarTower ℚ_[l] x.K (WeilDeligneTheory.F.FinitePlaceCompletion w) := IsScalarTower.of_algebraMap_eq fun a => (DFunLike.congr_fun e a).symm
  haveI := (PhiModuleTheory.PadicCompletionRank.fin_rank h0).1
  rw [← Module.finrank_mul_finrank ℚ_[l] x.K (WeilDeligneTheory.F.FinitePlaceCompletion w), rank_bot hP hl, one_mul]
  exact hd.trans (by rw [hxD]; rfl)

end RationalBaseGalois
end NormFunctor
end
end
section

open CategoryTheory groupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps ArithmeticGroupCohomology.LevelDescentCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NormFunctor.CochainDifferentials
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
  {L L' : ArithmeticGroupCohomology.Level S 𝒢} {N : Type} [AddCommGroup N] [Module S N]
  {a : L.Act T} {a' : L'.Act T} [hn : (L'.K.subgroupOf L.K).Normal]

theorem rhoD_rhoW_comm (D : Datum a a') (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (y : Delta L L') (γ : Γ)
    (f : ArithmeticGroupCohomology.Fn a' N) : levelQuotientRep₃ N D y (AutomorphicCohomology.coefficientRepresentation a' ρ ι γ f) = AutomorphicCohomology.coefficientRepresentation a' ρ ι γ (levelQuotientRep₃ N D y f) := by
  induction y using QuotientGroup.induction_on with
  | H k =>
    refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
    show twistedRightTranslate N k (fun g => ρ γ (f.val ((ι γ)⁻¹ * g))) g = ρ γ (twistedRightTranslate N k f.val ((ι γ)⁻¹ * g))
    simp [twistedRightTranslate, mul_assoc]

variable [Fintype (Delta L L')] (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (D : Datum a a')

abbrev twistedCochains (_D : Datum a a') (n : ℕ) : Rep T Γ := ptRep (Fin n → Delta L L') (AutomorphicCohomology.coefficientModule a' ρ ι)

def twistedDifferential (n : ℕ) : EquivariantRepMap (MonoidHom.id Γ) (twistedCochains ρ ι D n) (twistedCochains ρ ι D (n + 1)) :=
  ⟨(inhomogeneousCochains.d (repD N D) n).hom, fun γ f => by
    funext g
    show (inhomogeneousCochains.d (repD N D) n).hom (fun x => AutomorphicCohomology.coefficientRepresentation a' ρ ι γ (f x)) g =
      AutomorphicCohomology.coefficientRepresentation a' ρ ι γ ((inhomogeneousCochains.d (repD N D) n).hom f g)
    simp only [inhomogeneousCochains.d_hom_apply, map_add, map_sum, map_smul]
    show levelQuotientRep₃ N D (g 0) (AutomorphicCohomology.coefficientRepresentation a' ρ ι γ _) + _ = AutomorphicCohomology.coefficientRepresentation a' ρ ι γ (levelQuotientRep₃ N D (g 0) _) + _
    rw [rhoD_rhoW_comm]⟩

theorem twistedDifferential_comp_self (n : ℕ) (f : (Fin n → Delta L L') → ArithmeticGroupCohomology.Fn a' N) :
    (twistedDifferential ρ ι D (n + 1)).l ((twistedDifferential ρ ι D n).l f) = 0 := by
  have := inhomogeneousCochains.d_comp_d (A := repD N D) n
  exact congr($(this).hom f)

abbrev cocycleRep (n : ℕ) : Rep T Γ :=
  subRep (twistedCochains ρ ι D n) (LinearMap.ker (twistedDifferential ρ ι D n).l) fun γ x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    exact ((twistedDifferential ρ ι D n).h γ x).trans (by rw [hx, map_zero])

theorem twistedDifferential_homotopy_of_cocycle (n : ℕ) (z : (Fin (n + 1) → Delta L L') → ArithmeticGroupCohomology.Fn a' N) (hz : (twistedDifferential ρ ι D (n + 1)).l z = 0) :
    (twistedDifferential ρ ι D n).l (hmap D n z) = z := by
  have := d_homotopy_add_homotopy_d D n z
  have hz' : (inhomogeneousCochains.d (repD N D) (n + 1)).hom z = 0 := hz
  rw [hz', cochainMap_zero, add_zero] at this
  exact this

def diffToCocycles (n : ℕ) : EquivariantRepMap (MonoidHom.id Γ) (twistedCochains ρ ι D n) (cocycleRep ρ ι D (n + 1)) :=
  ⟨LinearMap.codRestrict _ (twistedDifferential ρ ι D n).l fun f => twistedDifferential_comp_self ρ ι D n f,
    fun γ f => Subtype.ext ((twistedDifferential ρ ι D n).h γ f)⟩

def cocycleIncl (n : ℕ) : EquivariantRepMap (MonoidHom.id Γ) (cocycleRep ρ ι D n) (twistedCochains ρ ι D n) :=
  ⟨Submodule.subtype _, fun _ _ => rfl⟩

def cocycleShortExact (n : ℕ) : RepShortExact (cocycleRep ρ ι D (n + 1)) (twistedCochains ρ ι D (n + 1)) (cocycleRep ρ ι D (n + 2)) where
  i := cocycleIncl ρ ι D (n + 1)
  p := diffToCocycles ρ ι D (n + 1)
  inj := Subtype.val_injective
  ex y := by
    constructor
    · intro hy
      exact ⟨⟨y, LinearMap.mem_ker.2 (congrArg Subtype.val hy)⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact Subtype.ext z.2
  surj z := ⟨hmap D (n + 1) z.1, Subtype.ext (twistedDifferential_homotopy_of_cocycle ρ ι D (n + 1) z.1 z.2)⟩

theorem twistedDifferential_zero_apply (F : (Fin 0 → Delta L L') → ArithmeticGroupCohomology.Fn a' N) (g : Fin 1 → Delta L L') (x : Fin 0 → Delta L L') :
    (twistedDifferential ρ ι D 0).l F g = levelQuotientRep₃ N D (g 0) (F x) - F x := by
  have e1 : ∀ z : Fin 0 → Delta L L', z = x := fun z => Subsingleton.elim z x
  show (inhomogeneousCochains.d (repD N D) 0).hom F g = _
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_one, e1 (fun i => g i.succ), e1 (Fin.contractNth _ _ _)]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, sub_eq_add_neg]

def twistedCochainShortExactZero : RepShortExact (AutomorphicCohomology.coefficientModule a ρ ι) (twistedCochains ρ ι D 0) (cocycleRep ρ ι D 1) where
  i := ⟨LinearMap.pi fun _ => levelInclusion₂ N D, fun _ _ => rfl⟩
  p := diffToCocycles ρ ι D 0
  inj f f' hff := by
    have := congrFun hff (fun i => i.elim0 : Fin 0 → Delta L L')
    exact ArithmeticGroupCohomology.Fn.ext (a := a) (N := N) fun g => congrArg (fun x : ArithmeticGroupCohomology.Fn a' N => x.val g) this
  ex y := by
    constructor
    · intro hy
      have hy' : (twistedDifferential ρ ι D 0).l y = 0 := congrArg Subtype.val hy
      let x0 : Fin 0 → Delta L L' := fun i => i.elim0
      have hk : ∀ k : L.K, twistedRightTranslate N k (y x0).val = (y x0).val := fun k => by
        have := congrFun hy' (fun _ => (k : Delta L L'))
        rw [twistedDifferential_zero_apply ρ ι D y _ x0] at this
        have h2 : levelQuotientRep₃ N D (k : Delta L L') (y x0) - y x0 = 0 := this
        exact congrArg ArithmeticGroupCohomology.Fn.val (sub_eq_zero.1 h2)
      refine ⟨⟨(y x0).val, inv_mem hk⟩, funext fun x => ArithmeticGroupCohomology.Fn.ext (a := a') (N := N) fun g => ?_⟩
      rw [Subsingleton.elim x x0]
      rfl
    · rintro ⟨f, rfl⟩
      refine Subtype.ext (funext fun g => ?_)
      show (twistedDifferential ρ ι D 0).l (fun _ => levelInclusion₂ N D f) g = 0
      rw [twistedDifferential_zero_apply ρ ι D _ g (fun i => i.elim0), fix_emb, sub_self]
  surj z := ⟨hmap D 0 z.1, Subtype.ext (twistedDifferential_homotopy_of_cocycle ρ ι D 0 z.1 z.2)⟩

def cocycleChainRep : ℕ → Rep T Γ
  | 0 => AutomorphicCohomology.coefficientModule a ρ ι
  | n + 1 => cocycleRep ρ ι D (n + 1)

def shortExactChain : ∀ i, RepShortExact (cocycleChainRep ρ ι D i) (twistedCochains ρ ι D i) (cocycleChainRep ρ ι D (i + 1))
  | 0 => twistedCochainShortExactZero ρ ι D
  | n + 1 => cocycleShortExact ρ ι D n

theorem twisted_level_descent (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (h : L'.K ≤ L.K) [(L'.K.subgroupOf L.K).FiniteIndex]
    (hchi : ∀ k : L'.K, (L'.χ k : S) = L.χ ⟨k.1, h k.2⟩) (hop : ∀ t, a.op t = a'.op t)
    (hcom : ∀ t (k : L.K), a'.op t * MonoidAlgebra.single k.1 1 - MonoidAlgebra.single k.1 1 * a'.op t ∈ L'.ideal)
    (I : Ideal T) (n : ℕ) (hI : ∀ j ≤ n, ∀ t ∈ I, ∀ x : AutomorphicCohomology.coefficientCohomology a' ρ ι j, t • x = 0) :
    ∀ t ∈ I ^ (n + 1), ∀ x : AutomorphicCohomology.coefficientCohomology a ρ ι n, t • x = 0 := by
  intro t ht x
  letI : Fintype (Delta L L') := Fintype.ofFinite _
  have D : Datum a a' := ⟨h, hchi, hop, hcom⟩
  exact shift_kill (shortExactChain ρ ι D) I n (fun i j hj t ht x => smul_cohomology_eq_zero_of_isControlledBy (isControlledBy_ptRep _ _) j t (hI j hj t ht) x)
    n le_rfl 0 t ht x

end NormFunctor.CochainDifferentials
end
end
section

open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace NormFunctor.CohomologyIsoCommuting
open ArithmeticGroupCohomology (Level)

section coh
variable {S 𝒢 T Γ : Type} [CommRing S] [Group 𝒢] [CommRing T] [Algebra S T] [Group Γ] {L : Level S 𝒢}
  {N : Type} [AddCommGroup N] [Module S N]

theorem twistedCohomology_iso_of_sub_mem_ideal (a b : L.Act T) (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (n : ℕ)
    (h : ∀ t, a.op t - b.op t ∈ L.ideal) : Nonempty (AutomorphicCohomology.coefficientCohomology a ρ ι n ≃ₗ[T] AutomorphicCohomology.coefficientCohomology b ρ ι n) := by
  let e : ArithmeticGroupCohomology.Fn a N ≃ₗ[T] ArithmeticGroupCohomology.Fn b N :=
    { toFun := fun f => f
      invFun := fun f => f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun t f => ArithmeticGroupCohomology.Fn.ext (a := b) (N := N) fun g => congrFun (Level.Act.congr N (h t) f.2) g }
  let E : (AutomorphicCohomology.coefficientRepresentation a ρ ι).Equiv (AutomorphicCohomology.coefficientRepresentation b ρ ι) := { e with isIntertwining' := fun g => LinearMap.ext fun f => rfl }
  exact ⟨((groupCohomology.functor T Γ n).mapIso (Rep.mkIso E)).toLinearEquiv⟩

theorem kill_congr (a b : L.Act T) (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (n : ℕ)
    (h : ∀ t, a.op t - b.op t ∈ L.ideal) (f : T) (hk : ∀ x : AutomorphicCohomology.coefficientCohomology a ρ ι n, f • x = 0) :
    ∀ x : AutomorphicCohomology.coefficientCohomology b ρ ι n, f • x = 0 := by
  obtain ⟨e⟩ := twistedCohomology_iso_of_sub_mem_ideal a b ρ ι n h
  intro x
  apply e.symm.injective
  rw [map_smul, hk, map_zero]
end coh

section sys
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢] {K : Subgroup 𝒢} {I : Type}

theorem ideal_le_hecke {x : MonoidAlgebra S 𝒢} (hx : x ∈ (Level.triv S K).ideal) : x ∈ (Level.triv S K).hecke :=
  fun y _ => (Level.triv S K).ideal.mul_mem_left y hx

theorem hecke_sys {a : (Level.triv S K).Act (MvPolynomial I S)} {X : I → Multiset 𝒢} (h : IsSys a X) (i : I) :
    opS S (X i) ∈ (Level.triv S K).hecke := by
  have := (Level.triv S K).hecke.sub_mem (a.mem (MvPolynomial.X i)) (ideal_le_hecke (h i))
  rwa [sub_sub_cancel] at this

theorem comm_sys {a : (Level.triv S K).Act (MvPolynomial I S)} {X : I → Multiset 𝒢} (h : IsSys a X) (i j : I) :
    opS S (X i) * opS S (X j) - opS S (X j) * opS S (X i) ∈ (Level.triv S K).ideal := by
  set A := a.op (MvPolynomial.X i)
  set B := a.op (MvPolynomial.X j)
  set di := A - opS S (X i)
  set dj := B - opS S (X j)
  have hdi : di ∈ (Level.triv S K).ideal := h i
  have hdj : dj ∈ (Level.triv S K).ideal := h j
  have hAB : A * B - B * A ∈ (Level.triv S K).ideal := by
    have h1 := a.mul (MvPolynomial.X i) (MvPolynomial.X j)
    have h2 := a.mul (MvPolynomial.X j) (MvPolynomial.X i)
    rw [mul_comm (MvPolynomial.X j)] at h2
    have := sub_mem h2 h1
    rwa [sub_sub_sub_cancel_left] at this
  have key : opS S (X i) * opS S (X j) - opS S (X j) * opS S (X i) =
      (A * B - B * A) - A * dj - di * B + di * dj + B * di + dj * A - dj * di := by
    simp only [di, dj]; noncomm_ring
  rw [key]
  refine sub_mem (add_mem (add_mem (add_mem (sub_mem (sub_mem hAB ((Level.triv S K).ideal.mul_mem_left _ hdj))
    (a.mem _ _ hdi)) ((Level.triv S K).ideal.mul_mem_left _ hdj)) ((Level.triv S K).ideal.mul_mem_left _ hdi)) (a.mem _ _ hdj))
    ((Level.triv S K).ideal.mul_mem_left _ hdi)

theorem canon {a : (Level.triv S K).Act (MvPolynomial I S)} {X : I → Multiset 𝒢} (h : IsSys a X) :
    ∃ c : (Level.triv S K).Act (MvPolynomial I S), c.op = ArithmeticGroupCohomology.polyOp (fun i => opS S (X i)) ∧ IsSys c X := by
  obtain ⟨c, hc, hX⟩ := (ArithmeticGroupCohomology.actMk S 𝒢 I (Level.triv S K)).1 (fun i => opS S (X i)) (hecke_sys h) (comm_sys h)
  exact ⟨c, hc, fun i => by rw [hX i, sub_self]; exact zero_mem _⟩

theorem sys_congr {a b : (Level.triv S K).Act (MvPolynomial I S)} {X : I → Multiset 𝒢} (ha : IsSys a X) (hb : IsSys b X) :
    ∀ t, a.op t - b.op t ∈ (Level.triv S K).ideal :=
  (ArithmeticGroupCohomology.actMk S 𝒢 I (Level.triv S K)).2.1 a b fun i => by
    have := sub_mem (ha i) (hb i)
    rwa [sub_sub_sub_cancel_right] at this
end sys

section com
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢]

theorem opS_commute_single (X : Multiset 𝒢) (k : 𝒢) (h : ∀ x ∈ X, Commute x k) :
    opS S X * MonoidAlgebra.single k 1 = MonoidAlgebra.single k 1 * opS S X := by
  unfold opS
  induction X using Multiset.induction_on with
  | empty => simp
  | cons x X ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_mul, mul_add, ih fun y hy => h y (Multiset.mem_cons_of_mem hy),
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, (h x (Multiset.mem_cons_self x X)).eq]

theorem one_sub_mem {K : Subgroup 𝒢} {k : 𝒢} (hk : k ∈ K) :
    MonoidAlgebra.single k (1 : S) - 1 ∈ (Level.triv S K).ideal := by
  have : MonoidAlgebra.single k (1 : S) - MonoidAlgebra.single 1 (((Level.triv S K).χ ⟨k, hk⟩ : Sˣ) : S) ∈
      (Level.triv S K).ideal := Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
  rwa [show (((Level.triv S K).χ ⟨k, hk⟩ : Sˣ) : S) = 1 from rfl, ← MonoidAlgebra.one_def] at this

theorem comm_single {Ks : Subgroup 𝒢} (o : MonoidAlgebra S 𝒢) (ho : o ∈ (Level.triv S Ks).hecke) {k₁ k₂ : 𝒢}
    (h₁ : k₁ ∈ Ks) (h₂ : o * MonoidAlgebra.single k₂ 1 = MonoidAlgebra.single k₂ 1 * o) :
    o * MonoidAlgebra.single (k₂ * k₁) 1 - MonoidAlgebra.single (k₂ * k₁) 1 * o ∈ (Level.triv S Ks).ideal := by
  have he := one_sub_mem (S := S) h₁
  set e := MonoidAlgebra.single k₁ (1 : S) - 1
  have hs : MonoidAlgebra.single (k₂ * k₁) (1 : S) = MonoidAlgebra.single k₂ 1 * MonoidAlgebra.single k₁ 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul]
  have key : o * MonoidAlgebra.single (k₂ * k₁) 1 - MonoidAlgebra.single (k₂ * k₁) 1 * o =
      MonoidAlgebra.single k₂ 1 * o * e - MonoidAlgebra.single k₂ 1 * (e * o) := by
    rw [hs, ← mul_assoc, h₂]; simp only [e]; noncomm_ring
  rw [key]
  exact sub_mem ((Level.triv S Ks).ideal.mul_mem_left _ he)
    ((Level.triv S Ks).ideal.mul_mem_left _ (ho e he))

def commutingOperatorAlgebra (Ks Kb : Subgroup 𝒢) : Subalgebra S (MonoidAlgebra S 𝒢) where
  carrier := {x | x ∈ (Level.triv S Ks).hecke ∧ ∀ k ∈ Kb,
    x * MonoidAlgebra.single k 1 - MonoidAlgebra.single k 1 * x ∈ (Level.triv S Ks).ideal}
  mul_mem' {x y} hx hy := ⟨(Level.triv S Ks).hecke.mul_mem hx.1 hy.1, fun k hk => by
    have e : x * y * MonoidAlgebra.single k 1 - MonoidAlgebra.single k 1 * (x * y) =
        x * (y * MonoidAlgebra.single k 1 - MonoidAlgebra.single k 1 * y) +
          (x * MonoidAlgebra.single k 1 - MonoidAlgebra.single k 1 * x) * y := by noncomm_ring
    rw [e]
    exact add_mem ((Level.triv S Ks).ideal.mul_mem_left _ (hy.2 k hk)) (hy.1 _ (hx.2 k hk))⟩
  add_mem' {x y} hx hy := ⟨(Level.triv S Ks).hecke.add_mem hx.1 hy.1, fun k hk => by
    have e : (x + y) * MonoidAlgebra.single k 1 - MonoidAlgebra.single k 1 * (x + y) =
        (x * MonoidAlgebra.single k 1 - MonoidAlgebra.single k 1 * x) +
          (y * MonoidAlgebra.single k 1 - MonoidAlgebra.single k 1 * y) := by noncomm_ring
    rw [e]; exact add_mem (hx.2 k hk) (hy.2 k hk)⟩
  algebraMap_mem' r := ⟨(Level.triv S Ks).hecke.algebraMap_mem r, fun k _ => by
    rw [Algebra.commutes, sub_self]; exact zero_mem _⟩

theorem polyOp_commutator_single_mem_ideal {Ks Kb : Subgroup 𝒢} {I : Type} (o : I → MonoidAlgebra S 𝒢) (h : ∀ i, o i ∈ commutingOperatorAlgebra Ks Kb)
    (t : MvPolynomial I S) : ∀ k ∈ Kb, ArithmeticGroupCohomology.polyOp o t * MonoidAlgebra.single k 1 -
      MonoidAlgebra.single k 1 * ArithmeticGroupCohomology.polyOp o t ∈ (Level.triv S Ks).ideal :=
  (ArithmeticGroupCohomology.PolynomialOperatorMap₂.polyOp_mem (commutingOperatorAlgebra Ks Kb) o h t).2
end com

end NormFunctor.CohomologyIsoCommuting
end
end
