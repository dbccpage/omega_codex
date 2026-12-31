import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.DiagonalTorusElement
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
section

open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace NearbyCycles
namespace AuxiliaryPlaceChoice

theorem exists_ne_of_many {V : Type} [Fintype V] (d : V → ℕ) (v₀ : V) (k : ℕ) (hd : 0 < d v₀)
    (hm : (k + 4) * d v₀ ≤ ∑ v, d v) : ∃ v, v ≠ v₀ := by
  by_contra h
  simp only [ne_eq, not_exists, not_not] at h
  have hs : ∑ v, d v = d v₀ := Fintype.sum_eq_single v₀ (fun b hb => absurd (h b) hb)
  rw [hs] at hm
  have : 4 * d v₀ ≤ (k + 4) * d v₀ := Nat.mul_le_mul_right _ (by omega)
  omega

end AuxiliaryPlaceChoice

theorem placesOverPrimeExist_holds : Classicality.InteriorCohomologyKernel.InteriorAnnihilation.PlacesOverPrimeExist := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢
  have hm := hF.loc.mem
  refine ⟨(hm _).2 ⟨F.v₀, Or.inl rfl⟩, (hm _).2 ⟨F.v₀, Or.inr rfl⟩, ?_⟩
  obtain ⟨v', hv'⟩ := AuxiliaryPlaceChoice.exists_ne_of_many F.Lc.d F.v₀ _ (hF.deg F.v₀) (hF.many F.v₀)
  exact ⟨F.pv v', (hm _).2 ⟨v', Or.inl rfl⟩, fun h => hv' (hF.loc.inj h), fun h => hF.loc.sep F.v₀ v' h.symm⟩

theorem compatibleIntegralAlgebra_holds : Classicality.InteriorCohomologyKernel.InteriorAnnihilation.CompatibleIntegralAlgebra := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢
  exact ⟨(Subring.inclusion (T := (Ol l).toSubring) (inf_le_right : OE E ≤ (Ol l).toSubring)).toAlgebra, fun o => rfl⟩

end NearbyCycles
end
end
section

open IsLocalRing
open LocalLiftingRing (OE)
open PolarisedDeformation (PS)

noncomputable section
namespace NearbyCycles

theorem towerIdealAnnihilates_holds : Classicality.InteriorCohomologyKernel.InteriorAnnihilation.TowerIdealAnnihilates := by
  intro Rk l hl E L h1 h2 q U h3 h4 F Z hF hZ hB 𝒢 h𝒢 o Φ D n i hΦ h
  have hk : Φ.𝒳t.κ = F.Λ.κ := hΦ.ext.1.kap.trans (Z.Pkt.hD.κ.trans (Z.Pkt.hE.κ.trans Z.Pkt.hC.κ))
  rw [hk, hΦ.ext.2.2] at h
  have hϖ : algebraMap (OE E) (PS E 2) F.ϖ ∈ maximalIdeal (PS E 2) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply]
    exact hF.coefficientConditions.irr.not_isUnit
  have hle : (F.I ^ F.Λ.κ n).map (algebraMap (OE E) (PS E 2)) ≤ maximalIdeal (PS E 2) ^ F.Λ.κ n := by
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ _
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl, rfl⟩
    exact hϖ
  refine eq_bot_iff.2 (Submodule.smul_le.2 fun r hr v _ => ?_)
  have hm : algebraMap (OE E) (PS E 2) r • (show (D.V.q i).X from v) ∈
      (maximalIdeal (PS E 2) ^ F.Λ.κ n • ⊤ : Submodule (PS E 2) (D.V.q i).X) :=
    Submodule.smul_mem_smul (hle (Ideal.mem_map_of_mem _ hr)) Submodule.mem_top
  rw [h, Submodule.mem_bot] at hm
  rw [Submodule.mem_bot]
  exact hm

end NearbyCycles
end
end
section

open CategoryTheory groupCohomology

noncomputable section
namespace NearbyCycles
namespace GroupCohomologyAnnihilation

theorem kill_coh {T G : Type} [CommRing T] [Group G] (M : Rep.{0} T G) (b : T) (hb : ∀ y : M.V, b • y = 0)
    (n : ℕ) (y : groupCohomology M n) : b • y = 0 := by
  induction y using groupCohomology_induction_on with
  | h c =>
    have hc : b • c = 0 := by
      apply (ModuleCat.mono_iff_injective (iCocycles M n)).1 inferInstance
      rw [map_smul, map_zero]
      ext g
      exact hb _
    rw [← map_smul, hc, map_zero]

end GroupCohomologyAnnihilation

theorem annihilatorKillsInteriorClasses_holds : Classicality.InteriorCohomologyKernel.InteriorAnnihilation.AnnihilatorKillsInteriorClasses := by
  intro Rk L _ _ T _ M b hb y _
  exact GroupCohomologyAnnihilation.kill_coh M b hb _ y

end NearbyCycles
end
end
section

open LocalLiftingRing (OE)
open PolarisedDeformation (PS)

noncomputable section
namespace NearbyCycles

theorem scalarsCompatible_holds : Classicality.InteriorCohomologyKernel.InteriorAnnihilation.ScalarsCompatible := by
  intro Rk l hl E L h1 h2 q U h3 h4 F Z hF hZ hB 𝒢 h𝒢 o Φ n K x hΦ hx h o'
  have e : Classicality.InteriorCohomologyKernel.PolynomialHeckeRing.φ F n (algebraMap (OE E) (Classicality.InteriorCohomologyKernel.PolynomialHeckeRing F n) o') =
      MvPolynomial.C (Φ.𝒳t.al _ (MvPowerSeries.C o') n) := by
    show MvPolynomial.map (F.tU n) (MvPolynomial.C (MvPolynomial.C (Ideal.Quotient.mk _ o'))) = _
    rw [MvPolynomial.map_C]
    show MvPolynomial.C (MvPolynomial.C (Classicality.TensorExtensionRing.inl _ _ _ (algebraMap (OE E) (F.𝒬t.WeylInvariantLevelRing F.I n) o'))) =
      MvPolynomial.C (MvPolynomial.C (Φ.𝒳t.s n (MvPowerSeries.C o')))
    rw [hΦ.ext.1.s₁ n]
    congr 2
    show algebraMap (OE E) (F.𝒬t.WeylInvariantLevelRing F.I n) o' ⊗ₜ[OE E] (1 : PS E 2) = (1 : F.𝒬t.WeylInvariantLevelRing F.I n) ⊗ₜ[OE E] MvPowerSeries.C o'
    rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply', MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  rw [e]
  exact h o'

end NearbyCycles
end
end
section

open AutomorphyLiftingStatement (Ql)
open scoped Classical

noncomputable section
namespace NearbyCycles
namespace ApproximationProductEvaluation
variable {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] {K : ℕ} {y : A → Ql l}

def IsIntegralApproximation₂ (K : ℕ) (y : A → Ql l) (a : A) (r : Ql l) : Prop := ‖y a - r‖ ≤ ‖(l : Ql l)‖ ^ K ∧ ‖r‖ ≤ 1

theorem um (a b : Ql l) {e : ℝ} (ha : ‖a‖ ≤ e) (hb : ‖b‖ ≤ e) : ‖a + b‖ ≤ e :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem ap_self (hy : Classicality.ApH K y) (a : A) : IsIntegralApproximation₂ K y a (y a) :=
  ⟨by simp, hy.1 a⟩

theorem ap_add (hy : Classicality.ApH K y) {a b : A} {r s : Ql l} (ha : IsIntegralApproximation₂ K y a r) (hb : IsIntegralApproximation₂ K y b s) : IsIntegralApproximation₂ K y (a + b) (r + s) := by
  refine ⟨?_, um _ _ ha.2 hb.2⟩
  have e : y (a + b) - (r + s) = (y (a + b) - (y a + y b)) + ((y a - r) + (y b - s)) := by ring
  rw [e]
  exact um _ _ ((hy.2.2 a b).1) (um _ _ ha.1 hb.1)

theorem ap_mul (hy : Classicality.ApH K y) {a b : A} {r s : Ql l} (ha : IsIntegralApproximation₂ K y a r) (hb : IsIntegralApproximation₂ K y b s) : IsIntegralApproximation₂ K y (a * b) (r * s) := by
  refine ⟨?_, ?_⟩
  · have e : y (a * b) - r * s = (y (a * b) - y a * y b) + ((y a - r) * y b + r * (y b - s)) := by ring
    rw [e]
    refine um _ _ ((hy.2.2 a b).2) (um _ _ ?_ ?_)
    · rw [norm_mul]
      calc ‖y a - r‖ * ‖y b‖ ≤ ‖(l : Ql l)‖ ^ K * 1 := mul_le_mul ha.1 (hy.1 b) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
        _ = _ := mul_one _
    · rw [norm_mul]
      calc ‖r‖ * ‖y b - s‖ ≤ 1 * ‖(l : Ql l)‖ ^ K := mul_le_mul ha.2 hb.1 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  · rw [norm_mul]
    calc ‖r‖ * ‖s‖ ≤ 1 * 1 := mul_le_mul ha.2 hb.2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem ap_one (hy : Classicality.ApH K y) : IsIntegralApproximation₂ K y (1 : A) 1 := ⟨hy.2.1, by simp⟩

theorem y_zero (hy : Classicality.ApH K y) : ‖y (0 : A)‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have h := (hy.2.2 (0 : A) 0).1
  have e : y ((0 : A) + 0) - (y 0 + y 0) = -y 0 := by rw [add_zero]; ring
  rwa [e, norm_neg] at h

theorem ap_zero (hy : Classicality.ApH K y) : IsIntegralApproximation₂ K y (0 : A) 0 := ⟨by simpa using y_zero hy, by simp⟩

theorem ap_neg (hy : Classicality.ApH K y) {a : A} {r : Ql l} (ha : IsIntegralApproximation₂ K y a r) : IsIntegralApproximation₂ K y (-a) (-r) := by
  refine ⟨?_, by rw [norm_neg]; exact ha.2⟩
  have h1 := (hy.2.2 a (-a)).1
  rw [add_neg_cancel] at h1
  have e : y (-a) - -r = (-(y 0 - (y a + y (-a))) + y 0) + -(y a - r) := by ring
  rw [e]
  refine um _ _ (um _ _ (by rw [norm_neg]; exact h1) (y_zero hy)) (by rw [norm_neg]; exact ha.1)

theorem ap_sub (hy : Classicality.ApH K y) {a b : A} {r s : Ql l} (ha : IsIntegralApproximation₂ K y a r) (hb : IsIntegralApproximation₂ K y b s) : IsIntegralApproximation₂ K y (a - b) (r - s) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ap_add hy ha (ap_neg hy hb)

theorem ap_nat (hy : Classicality.ApH K y) (m : ℕ) : IsIntegralApproximation₂ K y (m : A) (m : Ql l) := by
  induction m with
  | zero => simpa using ap_zero hy
  | succ m ih => simpa using ap_add hy ih (ap_one hy)

theorem ap_int (hy : Classicality.ApH K y) (m : ℤ) : IsIntegralApproximation₂ K y (m : A) (m : Ql l) := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using ap_nat hy k
  · simpa using ap_neg hy (ap_nat hy k)

theorem ap_pow (hy : Classicality.ApH K y) {a : A} {r : Ql l} (ha : IsIntegralApproximation₂ K y a r) (m : ℕ) : IsIntegralApproximation₂ K y (a ^ m) (r ^ m) := by
  induction m with
  | zero => simpa using ap_one hy
  | succ m ih => simpa [pow_succ] using ap_mul hy ih ha

theorem ap_prod (hy : Classicality.ApH K y) {ι : Type} (s : Finset ι) {a : ι → A} {r : ι → Ql l} (h : ∀ i ∈ s, IsIntegralApproximation₂ K y (a i) (r i)) :
    IsIntegralApproximation₂ K y (∏ i ∈ s, a i) (∏ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ap_one hy
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact ap_mul hy (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ap_aeval (hy : Classicality.ApH K y) {σ : Type} {s : σ → A} {v : σ → Ql l} (h : ∀ i, IsIntegralApproximation₂ K y (s i) (v i))
    (P : MvPolynomial σ ℤ) : IsIntegralApproximation₂ K y (MvPolynomial.aeval s P) (MvPolynomial.aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C m => simpa using ap_int hy m
  | add p p' hp hp' => simpa using ap_add hy hp hp'
  | mul_X p i hp => simpa using ap_mul hy hp (h i)

end ApproximationProductEvaluation
end NearbyCycles
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open AutomorphyLiftingStatement (Ql)
open IwahoriModel (Rank)
open Classicality Classicality.InteriorCohomologyKernel
open NearbyCycles.ApproximationProductEvaluation (IsIntegralApproximation₂ ap_self ap_pow ap_sub ap_mul ap_prod ap_one ap_zero ap_nat ap_aeval)
open scoped Classical

noncomputable section
namespace NearbyCycles
namespace ApproximationFiniteProduct

theorem fin_over {L : Type} [Field L] [NumberField L] (p : ℕ) (hp : p.Prime) :
    {w : Pl L | (p : 𝓞 L) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(p : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  simpa [Ideal.dvd_span_singleton] using hw

theorem fp_map {ι A B : Type} [CommRing A] [CommRing B] (h : A →+* B) {W : Set ι} (hW : W.Finite) (f : ι → A) :
    h (∏ᶠ w ∈ W, f w) = ∏ᶠ w ∈ W, h (f w) := by
  rw [finprod_mem_eq_finite_toFinset_prod _ hW, finprod_mem_eq_finite_toFinset_prod _ hW, map_prod]

theorem aeval_map {A B : Type} [CommRing A] [CommRing B] (h : A →+* B) (t : ℕ → A) (P : MvPolynomial ℕ ℤ) :
    h (MvPolynomial.aeval t P) = MvPolynomial.aeval (fun k => h (t k)) P := by
  induction P using MvPolynomial.induction_on with
  | C m => simp
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp => simp [hp]

theorem genN_map {A B : Type} [CommRing A] [CommRing B] (h : A →+* B) (N ℓ : ℕ) (t : ℕ → A) :
    h (WeightedShifting.heckeResultantGenericElement N ℓ t) = WeightedShifting.heckeResultantGenericElement N ℓ (fun k => h (t k)) := by
  unfold WeightedShifting.heckeResultantGenericElement
  rw [map_mul, map_prod, aeval_map]
  simp

theorem genN_congr {A : Type} [CommRing A] (N ℓ : ℕ) {t t' : ℕ → A} (h : ∀ k ≤ N, t k = t' k) :
    WeightedShifting.heckeResultantGenericElement N ℓ t = WeightedShifting.heckeResultantGenericElement N ℓ t' := by
  unfold WeightedShifting.heckeResultantGenericElement
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.Pres_aeval]
  have e : UnitarySimilitudeShimura.hpoly N ℓ t = UnitarySimilitudeShimura.hpoly N ℓ t' := by
    unfold UnitarySimilitudeShimura.hpoly
    exact Finset.sum_congr rfl fun j hj => by rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  rw [e]

section
variable {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] {K : ℕ} {y : A → Ql l}

theorem approxHom_comp {B : Type} [CommRing B] {x : B → Ql l} (hx : Classicality.ApH K x) (φ : A →+* B) : Classicality.ApH K (fun a => x (φ a)) :=
  ⟨fun b => hx.1 _, by simpa using hx.2.1, fun b b' => by simpa using hx.2.2 (φ b) (φ b')⟩

theorem ap_genN (hy : Classicality.ApH K y) (N ℓ : ℕ) {s : ℕ → A} {v : ℕ → Ql l} (h : ∀ k, IsIntegralApproximation₂ K y (s k) (v k)) :
    IsIntegralApproximation₂ K y (WeightedShifting.heckeResultantGenericElement N ℓ s) (WeightedShifting.heckeResultantGenericElement N ℓ v) := by
  unfold WeightedShifting.heckeResultantGenericElement
  exact ap_mul hy (ap_prod hy _ fun i _ => ap_sub hy (ap_pow hy (ap_nat hy ℓ) i) (ap_one hy)) (ap_aeval hy h _)

theorem ap_finprod (hy : Classicality.ApH K y) {ι : Type} {W : Set ι} (hW : W.Finite) {a : ι → A} {r : ι → Ql l}
    (h : ∀ i ∈ W, IsIntegralApproximation₂ K y (a i) (r i)) : IsIntegralApproximation₂ K y (∏ᶠ i ∈ W, a i) (∏ᶠ i ∈ W, r i) := by
  rw [finprod_mem_eq_finite_toFinset_prod _ hW, finprod_mem_eq_finite_toFinset_prod _ hW]
  exact ap_prod hy _ fun i hi => h i (hW.mem_toFinset.1 hi)
end

end ApproximationFiniteProduct
end NearbyCycles
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open AutomorphyLiftingStatement (Ql)
open IwahoriModel (Rank)
open Classicality Classicality.InteriorCohomologyKernel
open NearbyCycles.ApproximationProductEvaluation (IsIntegralApproximation₂ ap_self ap_pow ap_sub)
open NearbyCycles.ApproximationFiniteProduct (ap_finprod fin_over fp_map genN_map genN_congr approxHom_comp ap_genN ap_finprod)
open scoped Classical

noncomputable section
namespace NearbyCycles
namespace ApproximationComparison

section
variable {l : ℕ} [Fact l.Prime] {A T ι M : Type} [CommRing A] [CommRing T] [AddCommGroup M] [Module A M] {K : ℕ} {y : A → Ql l}

theorem core (hy : Classicality.ApH K y) (c : T →+* A) {W : Set ι} (hW : W.Finite) (N ℓ N₁ : ℕ) (t tt : ι → ℕ → T) (u : ι → ℕ → Ql l)
    (h1 : ∀ w ∈ W, ∀ k ≤ N, ∀ m : M, (c (t w k) - c (tt w k)) • m = 0)
    (h2 : ∀ w ∈ W, ∀ k ≤ N, IsIntegralApproximation₂ K y (c (tt w k)) (u w k)) :
    ∃ b : A, (∀ m : M, b • m = 0) ∧ ‖(∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (u w)) ^ N₁ - y (c (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (t w))) ^ N₁ - y b‖ ≤
      ‖(l : Ql l)‖ ^ K := by
  let I := Module.annihilator A M
  let π := Ideal.Quotient.mk I
  let G : A := ∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (fun k => c (tt w k))
  have hG : π (c (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (t w))) = π G := by
    rw [← RingHom.comp_apply, fp_map _ hW, fp_map _ hW]
    refine finprod_mem_congr rfl fun w hw => ?_
    rw [genN_map, genN_map]
    refine genN_congr _ _ fun k hk => ?_
    exact Ideal.Quotient.eq.2 (Module.mem_annihilator.2 (h1 w hw k hk))
  refine ⟨G ^ N₁ - (c (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (t w))) ^ N₁, fun m => ?_, ?_⟩
  · have hb : G ^ N₁ - (c (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (t w))) ^ N₁ ∈ I := by
      rw [← Ideal.Quotient.eq]
      simp only [map_pow]
      exact congrArg (· ^ N₁) hG.symm
    exact Module.mem_annihilator.1 hb m
  · have hA : IsIntegralApproximation₂ K y G (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (u w)) := by
      have e1 : G = ∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (fun k => if k ≤ N then c (tt w k) else 0) :=
        finprod_mem_congr rfl fun w _ => genN_congr _ _ fun k hk => by simp [hk]
      have e2 : ∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (u w) = ∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (fun k => if k ≤ N then u w k else 0) :=
        finprod_mem_congr rfl fun w _ => genN_congr _ _ fun k hk => by simp [hk]
      rw [e1, e2]
      refine ap_finprod hy hW fun w hw => ap_genN hy N ℓ fun k => ?_
      by_cases hk : k ≤ N
      · simpa [hk] using h2 w hw k hk
      · simpa [hk] using ApproximationProductEvaluation.ap_zero hy
    have h := (ap_sub hy (ap_pow hy hA N₁) (ap_pow hy (ap_self hy (c (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (t w)))) N₁)).1
    have e : (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (u w)) ^ N₁ - y (c (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (t w))) ^ N₁ -
        y (G ^ N₁ - (c (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (t w))) ^ N₁) =
        -(y (G ^ N₁ - (c (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (t w))) ^ N₁) -
          ((∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (u w)) ^ N₁ - y (c (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (t w))) ^ N₁)) := by ring
    rw [e, norm_neg]
    exact h
end

theorem auxElement_zero_eq_one {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (N : ℕ) (S : Finset (Pl F)) (w : Pl F) :
    WeightedShifting.tu p N S w 0 = 1 := by
  rw [WeightedShifting.tu, if_pos rfl]

theorem tu_eq_X {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (N : ℕ) (S : Finset (Pl F)) (w : Pl F)
    (k : ℕ) (hk0 : k ≠ 0) (h : w ∉ S ∧ UnitaryLift.cP w ≠ w ∧ k ≤ N) :
    WeightedShifting.tu p N S w k = MvPolynomial.X (⟨w, h.1, h.2.1⟩, ⟨k, by omega⟩) := by
  rw [WeightedShifting.tu, if_neg hk0, dif_pos h]

theorem iU_eq_tV [Rank] {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    (F : UnitaryHeckeFrame l E L q U) (n : ℕ) (w : Pl L) (k : ℕ) (hw : w ∉ F.PlacesWithAuxiliary n ∧ UnitaryLift.cP w ≠ w) (hk : k < 2 * Rank.r + 1) (hk0 : k ≠ 0) :
    F.iU n (⟨w, hw⟩, ⟨k, hk⟩) = Classicality.GenericElementValue.tV F n w k := by
  simp only [UnitaryHeckeFrame.iU, Classicality.GenericElementValue.tV, if_neg hk0]

theorem ap_of_eq {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] {K : ℕ} {y : A → Ql l} (hy : Classicality.ApH K y) {a : A} {r : Ql l}
    (h : y a = r) : IsIntegralApproximation₂ K y a r := h ▸ ap_self hy a

theorem core2 {l : ℕ} [Fact l.Prime] {A T ι M : Type} [CommRing A] [CommRing T] [AddCommGroup M] [Module A M] {K : ℕ}
    {y : A → Ql l} (hy : Classicality.ApH K y) (c : T →+* A) {W : Set ι} (hW : W.Finite) (N ℓ N₁ : ℕ) (t tt : ι → ℕ → T) (u : ι → ℕ → Ql l)
    (h1 : ∀ w ∈ W, ∀ k ≤ N, ∀ m : M, (c (t w k) - c (tt w k)) • m = 0)
    (h2 : ∀ w ∈ W, ∀ k ≤ N, IsIntegralApproximation₂ K y (c (tt w k)) (u w k)) {Lv Yc : Ql l} (hLv : Lv = ∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (u w))
    (hYc : Yc = y (c (∏ᶠ w ∈ W, WeightedShifting.heckeResultantGenericElement N ℓ (t w)))) :
    ∃ b : A, (∀ m : M, b • m = 0) ∧ ‖Lv ^ N₁ - Yc ^ N₁ - y b‖ ≤ ‖(l : Ql l)‖ ^ K := by
  subst hLv hYc
  exact core hy c hW N ℓ N₁ t tt u h1 h2

theorem phi_c [Rank] {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    (F : UnitaryHeckeFrame l E L q U) (n : ℕ) (a : F.𝒬t.T F.I n) : PolynomialHeckeRing.φ F n (PolynomialHeckeRing.c F n a) = MvPolynomial.C (F.tU n a) :=
  MvPolynomial.map_C _ _
end ApproximationComparison


theorem genAbs_holds : Classicality.InteriorCohomologyKernel.InteriorAnnihilation.GenAbs := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 n ℓ K N₁ g 𝓜 x hx hℓ hs hS hg hkl
  obtain ⟨t, rfl, ht⟩ := hg
  have hW := fin_over (L := L) ℓ hℓ
  have hy := approxHom_comp hx (PolynomialHeckeRing.φ F n)
  have hL : MvPolynomial.aeval (fun yy => x (PolynomialHeckeRing.φ F n (PolynomialHeckeRing.c F n (F.iU n yy)))) (WeightedShifting.gen l (2 * Rank.r) (F.PlacesWithAuxiliary n) ℓ) =
      ∏ᶠ w ∈ {w : Pl L | (ℓ : 𝓞 L) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ
        (fun k => MvPolynomial.aeval (fun yy => x (PolynomialHeckeRing.φ F n (PolynomialHeckeRing.c F n (F.iU n yy)))) (WeightedShifting.tu l (2 * Rank.r) (F.PlacesWithAuxiliary n) w k)) := by
    unfold WeightedShifting.gen
    exact (fp_map (A := WeightedShifting.HeckeRingUnitaryAwayS l (2 * Rank.r) (F.PlacesWithAuxiliary n)) (B := Ql l) (MvPolynomial.aeval (fun yy => x (PolynomialHeckeRing.φ F n (PolynomialHeckeRing.c F n (F.iU n yy))))).toRingHom hW _).trans (finprod_mem_congr rfl fun w _ => genN_map _ _ _ _)
  have tV0 : ∀ w, Classicality.GenericElementValue.tV F n w 0 = 1 := fun w => by simp [Classicality.GenericElementValue.tV]
  have tVk : ∀ w k, k ≠ 0 → ∀ hex : ∃ i, F.twistedPlaceIndex n i = (w, k), Classicality.GenericElementValue.tV F n w k = MvPolynomial.X hex.choose :=
    fun w k hk hex => by rw [Classicality.GenericElementValue.tV, if_neg hk, dif_pos hex]
  have h1 : ∀ w ∈ {w : Pl L | (ℓ : 𝓞 L) ∈ w.asIdeal}, ∀ k ≤ 2 * Rank.r, ∀ m : 𝓜.V,
      (PolynomialHeckeRing.c F n (t w k) - PolynomialHeckeRing.c F n (Classicality.GenericElementValue.tV F n w k)) • m = 0 := by
    intro w hw k hk m
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [(ht w hw).1, tV0, sub_self, zero_smul]
    · obtain ⟨i, hi, hti⟩ := (ht w hw).2 k hk1 hk
      have hex : ∃ i, F.twistedPlaceIndex n i = (w, k) := ⟨i, hi⟩
      rw [hti, tVk w k (by omega) hex, ← map_sub]
      exact hkl i hex.choose m (hi.trans hex.choose_spec.symm)
  have h2 : ∀ w ∈ {w : Pl L | (ℓ : 𝓞 L) ∈ w.asIdeal}, ∀ k ≤ 2 * Rank.r,
      IsIntegralApproximation₂ K (fun a => x (PolynomialHeckeRing.φ F n a)) (PolynomialHeckeRing.c F n (Classicality.GenericElementValue.tV F n w k))
        (MvPolynomial.aeval (fun yy => x (PolynomialHeckeRing.φ F n (PolynomialHeckeRing.c F n (F.iU n yy)))) (WeightedShifting.tu l (2 * Rank.r) (F.PlacesWithAuxiliary n) w k)) := by
    intro w hw k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [tV0, map_one, ApproximationComparison.auxElement_zero_eq_one, map_one]
      exact ApproximationProductEvaluation.ap_one hy
    · have hne : UnitaryLift.cP w ≠ w := AutomorphicCohomology.splitC_ne _ ℓ hℓ hs w hw
      rw [ApproximationComparison.tu_eq_X l _ _ w k (by omega) ⟨hS w hw, hne, hk⟩, MvPolynomial.aeval_X]
      refine ApproximationComparison.ap_of_eq hy ?_
      exact congrArg (fun z => x (PolynomialHeckeRing.φ F n (PolynomialHeckeRing.c F n z))) (ApproximationComparison.iU_eq_tV F n w k ⟨hS w hw, hne⟩ (by omega) (by omega)).symm
  exact ApproximationComparison.core2 hy (PolynomialHeckeRing.c F n) hW (2 * Rank.r) ℓ N₁ t (Classicality.GenericElementValue.tV F n) _ h1 h2 hL
    (congrArg x (ApproximationComparison.phi_c F n _).symm)

end NearbyCycles
end
end
