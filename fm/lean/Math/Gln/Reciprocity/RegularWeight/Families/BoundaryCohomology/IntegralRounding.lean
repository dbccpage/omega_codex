import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.FacesArgument
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.BoundaryAnnihilators
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace RoundingIntoIntegers
open Classicality Classicality.BoundaryPointStatements FramedDeformation.BoundaryPointStatements₂ FramedDeformation.PointApproximationStatements
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem ultrametric_norm_add_le₉ {a b : Ql l} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
theorem lne : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem eps_le (K : ℕ) : ‖(l : Ql l)‖ ^ K ≤ 1 := pow_le_one₀ (norm_nonneg _) LocalLiftingRing.norm_l.le
theorem mk_eq {K : ℕ} {o o' : OE E} (h : ‖(o : Ql l) - o'‖ ≤ ‖(l : Ql l)‖ ^ K) : NormFunctor.mkT E K o = NormFunctor.mkT E K o' := by
  apply Ideal.Quotient.eq.2
  rw [Ideal.mem_span_singleton]
  have hK : (l : Ql l) ^ K ≠ 0 := pow_ne_zero _ lne
  refine ⟨⟨((o : Ql l) - o') / (l : Ql l) ^ K, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, ?_⟩⟩, Subtype.ext ?_⟩
  · exact div_mem (sub_mem (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).1 (LocalLiftingRing.mem_coefficientRing_iff.1 o'.2).1) (pow_mem (by simp) _)
  · rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity)
  · push_cast; field_simp
theorem integersInclusion_refl (o : OE E) : NormFunctor.incO le_rfl o = o := Subtype.ext rfl
theorem round_hom {A : Type} [CommRing A] (c : OE E →+* A) (K : ℕ) (x : A → Ql l)
    (h1 : ∀ o : OE E, ‖x (c o) - o‖ ≤ ‖(l : Ql l)‖ ^ K) (h2 : ∀ b b', ‖x (b + b') - (x b + x b')‖ ≤ ‖(l : Ql l)‖ ^ K)
    (h3 : ∀ b b', ‖x (b * b') - x b * x b'‖ ≤ ‖(l : Ql l)‖ ^ K)
    (hc : ∀ b, ∃ o : OE E, ‖(o : Ql l) - x b‖ ≤ ‖(l : Ql l)‖ ^ K) :
    ∃ y : A →+* FramedDeformation.Trc E K, (∀ o, y (c o) = NormFunctor.mkT E K o) ∧
      ∀ b (o : OE E), ‖(o : Ql l) - x b‖ ≤ ‖(l : Ql l)‖ ^ K → y b = NormFunctor.mkT E K o := by
  choose r hr using hc
  have hy : ∀ b (o : OE E), ‖(o : Ql l) - x b‖ ≤ ‖(l : Ql l)‖ ^ K → NormFunctor.mkT E K (r b) = NormFunctor.mkT E K o := by
    intro b o h
    apply mk_eq
    have : (r b : Ql l) - o = (r b - x b) + -((o : Ql l) - x b) := by ring
    rw [this]; exact ultrametric_norm_add_le₉ (hr b) (by rwa [norm_neg])
  have hx1 : ∀ b, ‖x b‖ ≤ 1 := by
    intro b
    have : x b = (r b : Ql l) + -((r b : Ql l) - x b) := by ring
    rw [this]; exact ultrametric_norm_add_le₉ (LocalLiftingRing.nle _) (by rw [norm_neg]; exact (hr b).trans (eps_le K))
  refine ⟨{ toFun := fun b => NormFunctor.mkT E K (r b), map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    fun o => ?_, fun b o h => hy b o h⟩
  · rw [hy 1 1 (by rw [norm_sub_rev]; simpa using h1 1)]; exact map_one _
  · intro a b
    show NormFunctor.mkT E K (r (a * b)) = NormFunctor.mkT E K (r a) * NormFunctor.mkT E K (r b)
    rw [← map_mul]; apply hy
    have : ((r a * r b : OE E) : Ql l) - x (a * b) =
        (r a : Ql l) * ((r b : Ql l) - x b) + (((r a : Ql l) - x a) * x b + -(x (a * b) - x a * x b)) := by push_cast; ring
    rw [this]
    refine ultrametric_norm_add_le₉ ?_ (ultrametric_norm_add_le₉ ?_ ?_)
    · rw [norm_mul]
      calc ‖(r a : Ql l)‖ * ‖(r b : Ql l) - x b‖ ≤ 1 * ‖(r b : Ql l) - x b‖ := by gcongr; exact LocalLiftingRing.nle _
        _ ≤ _ := by rw [one_mul]; exact hr b
    · rw [norm_mul]
      calc ‖(r a : Ql l) - x a‖ * ‖x b‖ ≤ ‖(r a : Ql l) - x a‖ * 1 := by gcongr; exact hx1 b
        _ ≤ _ := by rw [mul_one]; exact hr a
    · rw [norm_neg]; exact h3 a b
  · show NormFunctor.mkT E K (r 0) = 0
    rw [hy 0 0 (by rw [norm_sub_rev]; simpa using h1 0)]; exact map_zero _
  · intro a b
    show NormFunctor.mkT E K (r (a + b)) = NormFunctor.mkT E K (r a) + NormFunctor.mkT E K (r b)
    rw [← map_add]; apply hy
    have : ((r a + r b : OE E) : Ql l) - x (a + b) =
        -(x (a + b) - (x a + x b)) + (((r a : Ql l) - x a) + ((r b : Ql l) - x b)) := by push_cast; ring
    rw [this]; exact ultrametric_norm_add_le₉ (by rw [norm_neg]; exact h2 a b) (ultrametric_norm_add_le₉ (hr a) (hr b))
  · show NormFunctor.mkT E K (r (c o)) = NormFunctor.mkT E K o
    exact hy _ _ (by rw [norm_sub_rev]; exact h1 o)
end
end RoundingIntoIntegers
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace ValuesAtEllStatements
open Classicality Classicality.BoundaryPointStatements FramedDeformation.BoundaryPointStatements₂ FramedDeformation.PointApproximationStatements
def ValEll : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n, IsIndexCompatible F e →
  ∃ j₀ : ℤ, ∀ bad : ℕ → Finset ℕ, ∃ ℓ : ℕ → ℕ, (∀ n, (ℓ n).Prime ∧ ℓ n ∉ bad n ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n)) ∧
    ∀ j : ℤ, j₀ - Rank.r ≤ j → j ≤ j₀ + 2 * Rank.r + 1 → ∃ g : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E),
      (∀ n, (g n).map (WeightedShifting.integersInclusion E) = WeightedShifting.siegelSatake l Rank.r (F.PlacesWithAuxiliary n) j (WeightedShifting.gen l (2 * Rank.r) (F.PlacesWithAuxiliary n) (ℓ n))) ∧ yP Z e g ≠ 0
def PtLev : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n, IsIndexCompatible F e →
  ∀ j₀ : ℤ, ∃ cg : ℕ, ∀ n K, ∃ x : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K,
      (∀ o, x (MvPolynomial.C o) = NormFunctor.mkT E K (NormFunctor.incO le_rfl o)) ∧ EllAt F j₀ cg K n x
def PtEll1 : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n, IsIndexCompatible F e →
  ∃ (j₀ : ℤ) (cg : ℕ), ∀ (K : ℕ) (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K),
      FramedDeformation.BoundaryPointStatements₂.ApproximatesPoint (U := U) (fun _ => K) x (yP Z e) → ∀ᶠ n in (U : Filter ℕ), EllAt F j₀ cg K n (x n)
end ValuesAtEllStatements
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace BoundaryPointStatements₂
open Classicality Classicality.BoundaryPointStatements FramedDeformation.PointApproximationStatements FramedDeformation.RoundingIntoIntegers
theorem internalPointsExist_of_integral (hI : PtInt) (hE : FramedDeformation.ValuesAtEllStatements.PtEll1) : InternalPointsExist := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hBd 𝒢 h𝒢 e he
  obtain ⟨j₀, cg, hE1⟩ := hE l E L q U F Z hF hZ hBd 𝒢 h𝒢 e he
  refine ⟨j₀, cg, fun K => ?_⟩
  obtain ⟨x', hA, hY⟩ := hI l E L q U F Z hF hZ hBd 𝒢 h𝒢 e he K
  have hv : ∀ b, yP Z e b ∈ OE E := fun b => hZ.val _
  have hc : ∀ᶠ n in (U : Filter ℕ), ∀ b, ∃ o : OE E, ‖(o : Ql l) - x' n b‖ ≤ ‖(l : Ql l)‖ ^ K := by
    by_contra hne
    rw [← Ultrafilter.eventually_not] at hne
    let b : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) := fun n =>
      if h : ∃ b, ∀ o : OE E, ‖(l : Ql l)‖ ^ K < ‖(o : Ql l) - x' n b‖ then h.choose else 0
    obtain ⟨n, h1, h2⟩ := (hne.and (hY b)).exists
    have h1' : ∃ b, ∀ o : OE E, ‖(l : Ql l)‖ ^ K < ‖(o : Ql l) - x' n b‖ := by
      push Not at h1; exact h1
    have hbn : ∀ o : OE E, ‖(l : Ql l)‖ ^ K < ‖(o : Ql l) - x' n (b n)‖ := by
      simp only [b, dif_pos h1']; exact h1'.choose_spec
    have h3 := hbn ⟨yP Z e b, hv b⟩
    rw [norm_sub_rev] at h2
    exact absurd h2 (not_le.2 h3)
  have hr : ∀ n, IsRingHomModPow F K n (x' n) → (∀ b, ∃ o : OE E, ‖(o : Ql l) - x' n b‖ ≤ ‖(l : Ql l)‖ ^ K) →
      ∃ y : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K, (∀ o, y (MvPolynomial.C o) = NormFunctor.mkT E K o) ∧
        ∀ b (o : OE E), ‖(o : Ql l) - x' n b‖ ≤ ‖(l : Ql l)‖ ^ K → y b = NormFunctor.mkT E K o :=
    fun n h h' => round_hom MvPolynomial.C K (x' n) h.1 h.2.1 h.2.2 h'
  let x₁ : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K := fun n =>
    if h : IsRingHomModPow F K n (x' n) ∧ ∀ b, ∃ o : OE E, ‖(o : Ql l) - x' n b‖ ≤ ‖(l : Ql l)‖ ^ K then (hr n h.1 h.2).choose
    else MvPolynomial.eval₂Hom (NormFunctor.mkT E K) (fun _ => 0)
  have hx₁c : ∀ n o, x₁ n (MvPolynomial.C o) = NormFunctor.mkT E K (NormFunctor.incO le_rfl o) := by
    intro n o
    simp only [x₁]
    split_ifs with h
    · rw [integersInclusion_refl]; exact (hr n h.1 h.2).choose_spec.1 o
    · rw [integersInclusion_refl]; exact MvPolynomial.eval₂Hom_C _ _ _
  have hx₁ : FramedDeformation.BoundaryPointStatements₂.ApproximatesPoint (U := U) (fun _ => K) x₁ (yP Z e) := by
    refine ⟨hx₁c, fun b K' => (hA.and (hc.and (hY b))).mono fun n ⟨h1, h2, h3⟩ => ⟨⟨yP Z e b, hv b⟩, ?_, ?_⟩⟩
    · simp only [sub_self, norm_zero]; positivity
    · show x₁ n (b n) = _
      simp only [x₁, dif_pos (And.intro h1 h2)]
      exact (hr n h1 h2).choose_spec.2 (b n) _ (by rw [norm_sub_rev]; exact h3)
  exact ⟨x₁, hx₁, hE1 K x₁ hx₁⟩
end BoundaryPointStatements₂
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace LiftWithNormLowerBound
open Classicality Classicality.BoundaryPointStatements FramedDeformation.BoundaryPointStatements₂ FramedDeformation.PointApproximationStatements FramedDeformation.ValuesAtEllStatements
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem lift_small {K c : ℕ} (hK : K ≤ c) (o : OE E) :
    ∃ o' : OE E, NormFunctor.mkT E K o' = NormFunctor.mkT E K o ∧ ‖(l : Ql l)‖ ^ c ≤ ‖(o' : Ql l)‖ := by
  have hle : ‖(l : Ql l)‖ ^ c ≤ ‖(l : Ql l)‖ ^ K := pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le hK
  by_cases h : ‖(l : Ql l)‖ ^ K ≤ ‖(o : Ql l)‖
  · exact ⟨o, rfl, hle.trans h⟩
  · push Not at h
    refine ⟨o + (l : OE E) ^ K, ?_, ?_⟩
    · rw [map_add, (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.mem_span_singleton_self _), add_zero]
    · have hc : (((o + (l : OE E) ^ K : OE E)) : Ql l) = (o : Ql l) + (l : Ql l) ^ K := by push_cast; rfl
      have hn : ‖(o : Ql l)‖ ≠ ‖(l : Ql l) ^ K‖ := by rw [norm_pow]; exact h.ne
      rw [hc, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn, norm_pow]
      exact hle.trans (le_max_right _ _)
theorem exists_lift_norm_ge {K c : ℕ} {o : OE E} {y : Ql l} (hy : ‖(l : Ql l)‖ ^ c ≤ ‖y‖) (ho : ‖(o : Ql l) - y‖ ≤ ‖(l : Ql l)‖ ^ K) :
    ∃ o' : OE E, NormFunctor.mkT E K o' = NormFunctor.mkT E K o ∧ ‖(l : Ql l)‖ ^ c ≤ ‖(o' : Ql l)‖ := by
  by_cases hK : K ≤ c
  · exact lift_small hK o
  refine ⟨o, rfl, ?_⟩
  by_contra h
  push Not at h
  have hlt : ‖(l : Ql l)‖ ^ K < ‖(l : Ql l)‖ ^ c :=
    pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) LocalLiftingRing.norm_l (by omega)
  have h2 : ‖y‖ ≤ max ‖(o : Ql l)‖ ‖(o : Ql l) - y‖ := by
    have := IsUltrametricDist.norm_add_le_max (o : Ql l) (-((o : Ql l) - y))
    have e : (o : Ql l) + -((o : Ql l) - y) = y := by ring
    rwa [e, norm_neg] at this
  exact absurd (h2.trans_lt (max_lt h (ho.trans_lt hlt))) (not_lt.2 hy)
end
end LiftWithNormLowerBound
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace AuxiliaryPrimeBoundMono
open Classicality Classicality.BoundaryPointStatements FramedDeformation.BoundaryPointStatements₂ FramedDeformation.PointApproximationStatements FramedDeformation.ValuesAtEllStatements
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
def IsGoodPrimeOutside (F : UnitaryHeckeFrame l E L q U) (j₀ : ℤ) (cg K n : ℕ) (y : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K)
    (bad : Finset ℕ) (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ℓ ∉ bad ∧ MiddleDegreeVanishing.SplitsCompletelyIn L ℓ ∧ ∀ j : ℤ, j₀ - Rank.r ≤ j → j ≤ j₀ + 2 * Rank.r + 1 →
    ∃ g : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E), g.map (WeightedShifting.integersInclusion E) = WeightedShifting.siegelSatake l Rank.r (F.PlacesWithAuxiliary n) j (WeightedShifting.gen l (2 * Rank.r) (F.PlacesWithAuxiliary n) ℓ) ∧
      ∃ o : OE E, Ideal.Quotient.mk _ o = y g ∧ ‖(l : Ql l)‖ ^ cg ≤ ‖(o : Ql l)‖
theorem ellAt_iff (F : UnitaryHeckeFrame l E L q U) (j₀ : ℤ) (cg K n : ℕ) (y : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K) :
    EllAt F j₀ cg K n y ↔ ∀ bad, ∃ ℓ, IsGoodPrimeOutside F j₀ cg K n y bad ℓ := Iff.rfl
theorem bad_ex (F : UnitaryHeckeFrame l E L q U) (j₀ : ℤ) (cg K n : ℕ) (y : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K) :
    ∃ bad, ¬EllAt F j₀ cg K n y → ¬∃ ℓ, IsGoodPrimeOutside F j₀ cg K n y bad ℓ := by
  by_cases h : EllAt F j₀ cg K n y
  · exact ⟨∅, fun h' => (h' h).elim⟩
  · rw [ellAt_iff] at h
    push Not at h
    obtain ⟨bad, hb⟩ := h
    exact ⟨bad, fun _ => by push Not; exact hb⟩
omit [Rank] in
theorem bound_ex (a b : ℤ) (v : ℤ → Ql l) (hv : ∀ j, a ≤ j → j ≤ b → v j ≠ 0) :
    ∃ c : ℕ, ∀ j, a ≤ j → j ≤ b → ‖(l : Ql l)‖ ^ c ≤ ‖v j‖ := by
  have H : ∀ j ∈ Finset.Icc a b, ∀ᶠ c in (atTop : Filter ℕ), ‖(l : Ql l)‖ ^ c ≤ ‖v j‖ := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    have hp : 0 < ‖v j‖ := norm_pos_iff.2 (hv j h1 h2)
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) LocalLiftingRing.norm_l).eventually (gt_mem_nhds hp)).mono
      fun _ h => h.le
  obtain ⟨c, hc⟩ := ((Filter.eventually_all_finset _).2 H).exists
  exact ⟨c, fun j h1 h2 => hc j (Finset.mem_Icc.2 ⟨h1, h2⟩)⟩
theorem ellAt_mono {F : UnitaryHeckeFrame l E L q U} {j₀ : ℤ} {c c' K n : ℕ}
    {y : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K} (h : EllAt F j₀ c K n y) (hc : c ≤ c') :
    EllAt F j₀ c' K n y := by
  intro bad
  obtain ⟨ℓ, h1, h2, h3, h4⟩ := h bad
  refine ⟨ℓ, h1, h2, h3, fun j a b => ?_⟩
  obtain ⟨g, hg, o, ho, hn⟩ := h4 j a b
  exact ⟨g, hg, o, ho, (pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le hc).trans hn⟩
end
end AuxiliaryPrimeBoundMono
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
open Classicality Classicality.BoundaryPointStatements FramedDeformation.BoundaryPointStatements₂ FramedDeformation.PointApproximationStatements FramedDeformation.ValuesAtEllStatements FramedDeformation.LiftWithNormLowerBound FramedDeformation.AuxiliaryPrimeBoundMono
theorem PointApproximationStatements.ptEll1_holds (hV : ValEll) : PtEll1 := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 e he
  obtain ⟨j₀, hj⟩ := hV l E L q U F Z hF hZ hB 𝒢 h𝒢 e he
  refine ⟨j₀, ?_⟩
  by_contra hne
  push Not at hne
  choose K x hA hN using hne
  have hN' : ∀ c, ∀ᶠ n in (U : Filter ℕ), ¬EllAt F j₀ c (K c) n (x c n) :=
    fun c => hN c
  choose badc hbadc using fun c n => bad_ex F j₀ c (K c) n (x c n)
  obtain ⟨ℓ, hℓ, hg⟩ := hj fun n => (Finset.range (n + 1)).biUnion fun c => badc c n
  have hg' : ∀ j : ℤ, ∃ g : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E), j₀ - Rank.r ≤ j → j ≤ j₀ + 2 * Rank.r + 1 →
      (∀ n, (g n).map (WeightedShifting.integersInclusion E) = WeightedShifting.siegelSatake l Rank.r (F.PlacesWithAuxiliary n) j (WeightedShifting.gen l (2 * Rank.r) (F.PlacesWithAuxiliary n) (ℓ n))) ∧ yP Z e g ≠ 0 := by
    intro j
    by_cases h : j₀ - Rank.r ≤ j ∧ j ≤ j₀ + 2 * Rank.r + 1
    · obtain ⟨g, hg1, hg2⟩ := hg j h.1 h.2
      exact ⟨g, fun _ _ => ⟨hg1, hg2⟩⟩
    · exact ⟨fun _ => 0, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose gg hgg using hg'
  obtain ⟨c, hc⟩ := bound_ex (j₀ - Rank.r) (j₀ + 2 * Rank.r + 1) (fun j => yP Z e (gg j)) fun j h1 h2 => (hgg j h1 h2).2
  have hge : ∀ᶠ n in (U : Filter ℕ), c ≤ n :=
    Filter.Eventually.filter_mono (hF.cof.trans Nat.cofinite_eq_atTop.le) (Filter.eventually_ge_atTop c)
  have hap : ∀ᶠ n in (U : Filter ℕ), ∀ j ∈ Finset.Icc (j₀ - Rank.r) (j₀ + 2 * Rank.r + 1), ∃ o : OE E,
      ‖(o : Ql l) - yP Z e (gg j)‖ ≤ ‖(l : Ql l)‖ ^ (K c) ∧ x c n (gg j n) = NormFunctor.mkT E (K c) o :=
    (Filter.eventually_all_finset _).2 fun j _ => (hA c).2 (gg j) (K c)
  obtain ⟨n, hn1, hn2, hn3⟩ := ((hN' c).and (hge.and hap)).exists
  apply hbadc c n hn1
  refine ⟨ℓ n, ?_⟩
  unfold IsGoodPrimeOutside
  refine ⟨(hℓ n).1, fun h => (hℓ n).2.1 (Finset.mem_biUnion.2 ⟨c, Finset.mem_range.2 (by omega), h⟩), (hℓ n).2.2, ?_⟩
  intro j h1 h2
  refine ⟨gg j n, (hgg j h1 h2).1 n, ?_⟩
  obtain ⟨o, ho1, ho2⟩ := hn3 j (Finset.mem_Icc.2 ⟨h1, h2⟩)
  obtain ⟨o', ho'1, ho'2⟩ := exists_lift_norm_ge (hc j h1 h2) ho1
  exact ⟨o', ho'1.trans ho2.symm, ho'2⟩
theorem PointApproximationStatements.ptEll_holds (hV : ValEll) (hL : PtLev) : PtEll := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 e he
  obtain ⟨j₀, cg, h1⟩ := PointApproximationStatements.ptEll1_holds hV l E L q U F Z hF hZ hB 𝒢 h𝒢 e he
  obtain ⟨cg', h2⟩ := hL l E L q U F Z hF hZ hB 𝒢 h𝒢 e he j₀
  refine ⟨j₀, max cg cg', fun K x hx => (h1 K x hx).mono fun n h => ellAt_mono h (le_max_left _ _), fun n K => ?_⟩
  obtain ⟨x, hx1, hx2⟩ := h2 n K
  exact ⟨x, hx1, ellAt_mono hx2 (le_max_right _ _)⟩
end FramedDeformation
end
end
section

set_option linter.unusedVariables false
theorem Classicality.boundaryPoint_of_integral_of_valuesAtEll (hI : FramedDeformation.PointApproximationStatements.PtInt) (hV : FramedDeformation.ValuesAtEllStatements.ValEll) (hP : WeightedShifting.SymmetricBoundaryPoint) : Classicality.BoundaryPointStatements.BdPt :=
  FramedDeformation.BoundaryPointStatements₂.bdPt_of (FramedDeformation.BoundaryPointStatements₂.internalPointsExist_of_integral hI (FramedDeformation.PointApproximationStatements.ptEll1_holds hV)) FramedDeformation.BoundaryPointStatements₂.hkC_holds FramedDeformation.BoundaryPointStatements₂.faceAnnihilationByCompactness_holds
    FramedDeformation.BoundaryPointStatements₂.sqS_holds FramedDeformation.BoundaryPointStatements₂.depthConstantLarge_holds FramedDeformation.BoundaryPointStatements₂.representationIsInternal_holds FramedDeformation.DiagonalPrecisionReduction.diag_holds hP
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace ApproximateInternalPoints
open Classicality
def IpZ : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ K : ℕ,
  ∃ x : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n) → Ql l,
    (∀ᶠ n in (U : Filter ℕ), (∀ b, ‖x n b‖ ≤ 1) ∧ ‖x n 1 - 1‖ ≤ ‖(l : Ql l)‖ ^ K ∧
      ∀ b b', ‖x n (b + b') - (x n b + x n b')‖ ≤ ‖(l : Ql l)‖ ^ K ∧ ‖x n (b * b') - x n b * x n b'‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
    ∀ b, ∀ᶠ n in (U : Filter ℕ), ‖x n (b n) - Z.ζ b‖ ≤ ‖(l : Ql l)‖ ^ K
def FromIp : Prop := IpZ → FramedDeformation.PointApproximationStatements.PtInt
end ApproximateInternalPoints
end FramedDeformation
end
end
