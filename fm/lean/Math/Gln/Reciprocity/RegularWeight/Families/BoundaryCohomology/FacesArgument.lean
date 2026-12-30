import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.BoundaryAnnihilators
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.FrobeniusApproximation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace FaceSetSelection
open Classicality Classicality.BoundaryPointStatements
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}

def faceSet (L : Fld) [NumberField L] [IsCMField L] : Finset (Finset ℕ × ℕ) :=
  ((Finset.range Rank.r).powerset.filter fun s => s.Nonempty ∧ ∀ j ∈ s, 0 < j ∧ j < Rank.r) ×ˢ
    Finset.range (dB (L := L) + 1)

theorem mem_faceSet {s : Finset ℕ} {j : ℕ} (hs : s.Nonempty) (hs' : ∀ i ∈ s, 0 < i ∧ i < Rank.r)
    (hj : j ≤ dB (L := L)) : (s, j) ∈ faceSet L := by
  refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun i hi => ?_, hs, hs'⟩, ?_⟩
  · exact Finset.mem_range.2 (hs' i hi).2
  · exact Finset.mem_range.2 (Nat.lt_succ_of_le hj)

def faceLevel (L : Fld) (n : ℕ) (w : Pl L) : ℕ := n * Module.finrank ℚ L + n + 1

def sphericalAction₂ (F : UnitaryHeckeFrame l E L q U) (n : ℕ) : (WeightedShifting.hyperspecialAwayLevel l Rank.r (F.PlacesWithAuxiliary n)).Act (WeightedShifting.HeckeRingGLAwayS l Rank.r (F.PlacesWithAuxiliary n)) :=
  Classical.choose (WeightedShifting.GLHeckeAction.act_g l Rank.r (F.PlacesWithAuxiliary n))

theorem sphericalAction_isSpherical (F : UnitaryHeckeFrame l E L q U) (n : ℕ) : WeightedShifting.IsSphG l (sphericalAction₂ F n) :=
  Classical.choose_spec (WeightedShifting.GLHeckeAction.act_g l Rank.r (F.PlacesWithAuxiliary n))

def faceAnnihilator₂ (F : UnitaryHeckeFrame l E L q U) (n : ℕ) (f : Finset ℕ × ℕ) : Ideal (WeightedShifting.HeckeRingGLAwayS l Rank.r (F.PlacesWithAuxiliary n)) :=
  Module.annihilator (WeightedShifting.HeckeRingGLAwayS l Rank.r (F.PlacesWithAuxiliary n))
    (WeightedShifting.HeckeCohomologyGL l (sphericalAction₂ F n) (WeightedShifting.cong Rank.r (F.PlacesWithAuxiliary n) (faceLevel L n) ⊓ AutomorphicCohomology.standardParabolic L Rank.r f.1) n f.2)

def KillsFaceAtPrecision (F : UnitaryHeckeFrame l E L q U) (Kn : ℕ → ℕ) (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n))
    (n K : ℕ) : Prop :=
  ∃ hK : K ≤ Kn n, ∃ σ : Finset ℕ, σ.Nonempty ∧ (∀ j ∈ σ, 0 < j ∧ j < Rank.r) ∧ ∃ q' ≤ dB (L := L),
    WeightedShifting.KillsContractedIdeal (m := Rank.r) (S := F.PlacesWithAuxiliary n) ((BoundaryPointStatements₂.red E hK).comp (x n)) (faceAnnihilator₂ F n (σ, q'))

def nonKillingWitness (F : UnitaryHeckeFrame l E L q U) (Kn : ℕ → ℕ) (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n))
    (K n : ℕ) (f : Finset ℕ × ℕ) : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) :=
  Classical.epsilon fun t : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) =>
    t.map (WeightedShifting.integersInclusion E) ∈ faceAnnihilator₂ F n f ∧ ∀ hK : K ≤ Kn n, (BoundaryPointStatements₂.red E hK).comp (x n) t ≠ 0

theorem selW_mem_annF_and_ne_zero (F : UnitaryHeckeFrame l E L q U) (Kn : ℕ → ℕ)
    (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n)) (K n : ℕ)
    (hK : K ≤ Kn n) (hn : ¬ KillsFaceAtPrecision F Kn x n K) (f : Finset ℕ × ℕ) (hf : f ∈ faceSet L) :
    (nonKillingWitness F Kn x K n f).map (WeightedShifting.integersInclusion E) ∈ faceAnnihilator₂ F n f ∧ ∀ hK : K ≤ Kn n, (BoundaryPointStatements₂.red E hK).comp (x n) (nonKillingWitness F Kn x K n f) ≠ 0 := by
  apply Classical.epsilon_spec (p := fun t : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) =>
    t.map (WeightedShifting.integersInclusion E) ∈ faceAnnihilator₂ F n f ∧ ∀ hK : K ≤ Kn n, (BoundaryPointStatements₂.red E hK).comp (x n) t ≠ 0)
  obtain ⟨hf1, hf2⟩ := Finset.mem_product.1 hf
  obtain ⟨-, hs, hs'⟩ := Finset.mem_filter.1 hf1
  have hq : f.2 ≤ dB (L := L) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hf2)
  by_contra hc
  push Not at hc
  exact hn ⟨hK, f.1, hs, hs', f.2, hq, fun t ht => by
    obtain ⟨_, h⟩ := hc t ht
    exact h⟩
end
end FaceSetSelection
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace ProductDeepAnnihilator
open Classicality Classicality.BoundaryPointStatements FramedDeformation.FaceSetSelection
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}

theorem point_eq_zero_of_deepAnn (N : ℕ) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n)
    (hz : ∀ t, DeepAnn F t → Z.ζ (cR _ (cB F N e t)) = 0) (t : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E))
    (ht : DeepAnn F t) : BoundaryPointStatements₂.yP Z e t = 0 := by
  have h := hz t ht
  have hf : cR _ (cB F N e t) = (Fintype.card (NormFunctor.WQ (q + q) Rank.r) : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)) *
      (cR _ fun n => BoundaryPointStatements₂.tE e n (t n)) ^ N := by
    funext n
    simp [cR, BoundaryPointStatements₂.annihilatorElement_eq_card_mul_pow]
  rw [hf, map_mul, map_natCast, map_pow] at h
  exact QuotientPowerVanishing.ex_pow_zero N _ _ Fintype.card_ne_zero h

theorem mem_prod_ann (n : ℕ) (g : Finset ℕ × ℕ → MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E))
    (f : Finset ℕ × ℕ) (hf : f ∈ faceSet L) (h : (g f).map (WeightedShifting.integersInclusion E) ∈ faceAnnihilator₂ F n f) :
    (∏ f' ∈ faceSet L, g f').map (WeightedShifting.integersInclusion E) ∈ faceAnnihilator₂ F n f := by
  rw [← Finset.mul_prod_erase _ _ hf, map_mul]
  exact Ideal.mul_mem_right _ _ h

theorem deep_of (hcof : (U : Filter ℕ) ≤ cofinite) (t : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E))
    (ht : ∀ᶠ n in (U : Filter ℕ), ∀ f ∈ faceSet L, (t n).map (WeightedShifting.integersInclusion E) ∈ faceAnnihilator₂ F n f) : DeepAnn F t := by
  intro k₀ mm₀
  have hge : ∀ᶠ n in (U : Filter ℕ), k₀ + ∑ w ∈ F.S, mm₀ w ≤ n :=
    hcof (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop _)
  filter_upwards [ht, hge] with n h1 h2
  refine ⟨n, by omega, faceLevel L n, fun w hw => ?_, fun i => Nat.le_add_left _ _, sphericalAction₂ F n, sphericalAction_isSpherical F n,
    fun s hs hs' j hj => ?_⟩
  · have := Finset.single_le_sum (f := mm₀) (fun _ _ => Nat.zero_le _) hw
    show mm₀ w ≤ n * Module.finrank ℚ L + n + 1
    omega
  · exact h1 (s, j) (mem_faceSet hs hs' hj)
end
end ProductDeepAnnihilator
end FramedDeformation
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace FaceAnnihilationCore
open Classicality Classicality.BoundaryPointStatements FramedDeformation.FaceSetSelection FramedDeformation.ProductDeepAnnihilator
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}

theorem claim_K (hcof : (U : Filter ℕ) ≤ cofinite) (N : ℕ) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n)
    (hz : ∀ t, DeepAnn F t → Z.ζ (cR _ (cB F N e t)) = 0) (Kn : ℕ → ℕ)
    (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n))
    (hKn : Tendsto Kn (U : Filter ℕ) atTop) (hax : BoundaryPointStatements₂.ApproximatesPoint (U := U) Kn x (BoundaryPointStatements₂.yP Z e)) (K : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), KillsFaceAtPrecision F Kn x n K := by
  by_contra hc
  have hn : ∀ᶠ n in (U : Filter ℕ), ¬ KillsFaceAtPrecision F Kn x n K := Ultrafilter.eventually_not.2 hc
  have hG : ∀ᶠ n in (U : Filter ℕ), ¬ KillsFaceAtPrecision F Kn x n K ∧ K ≤ Kn n ∧ (faceSet L).card * K + 1 ≤ Kn n :=
    hn.and ((hKn.eventually_ge_atTop K).and (hKn.eventually_ge_atTop _))
  let t : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) := fun n => ∏ f ∈ faceSet L, nonKillingWitness F Kn x K n f
  have hdeep : DeepAnn F t := deep_of hcof t (hG.mono fun n h f hf =>
    mem_prod_ann n (nonKillingWitness F Kn x K n) f hf (selW_mem_annF_and_ne_zero F Kn x K n h.2.1 h.1 f hf).1)
  have hy := point_eq_zero_of_deepAnn N e hz t hdeep
  obtain ⟨n, ⟨h1, h2, h3⟩, o, ho, hxo⟩ := (hG.and (hax.2 t ((faceSet L).card * K + 1))).exists
  rw [hy, sub_zero] at ho
  choose rp hrp using fun f => Ideal.Quotient.mk_surjective (I := Ideal.span {((l : OE E) ^ (Kn n))})
    (x n (nonKillingWitness F Kn x K n f))
  have norms_le_uniformBound : ∀ f ∈ faceSet L, ¬ ‖(rp f : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K := fun f hf hle => by
    have hs := (selW_mem_annF_and_ne_zero F Kn x K n h2 h1 f hf).2 h2
    apply hs
    rw [RingHom.comp_apply, ← hrp f]
    exact (QuotientPowerVanishing.mk_zero_iff K (rp f)).2 hle
  have hlt := QuotientPowerVanishing.prod_big (faceSet L) K rp norms_le_uniformBound
  have heq : NormFunctor.mkT E (Kn n) (∏ f ∈ faceSet L, rp f) = NormFunctor.mkT E (Kn n) o := by
    rw [map_prod, ← hxo]
    show _ = x n (∏ f ∈ faceSet L, nonKillingWitness F Kn x K n f)
    rw [map_prod]
    exact Finset.prod_congr rfl fun f _ => hrp f
  have hd := QuotientPowerVanishing.mk_eq heq
  have hp : ‖(l : Ql l)‖ ^ (Kn n) ≤ ‖(l : Ql l)‖ ^ ((faceSet L).card * K + 1) :=
    pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le h3
  have hsum : ‖((∏ f ∈ faceSet L, rp f : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ ((faceSet L).card * K + 1) := by
    have := IsUltrametricDist.norm_add_le_max (((∏ f ∈ faceSet L, rp f : OE E) : Ql l) - o) (o : Ql l)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hd.trans hp) ho)
  exact absurd hlt (not_lt.2 hsum)

theorem faceAnnihilationByCompactness_core (hcof : (U : Filter ℕ) ≤ cofinite) (N : ℕ) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n)
    (hz : ∀ t, DeepAnn F t → Z.ζ (cR _ (cB F N e t)) = 0) (Kn : ℕ → ℕ)
    (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E (Kn n))
    (hKn : Tendsto Kn (U : Filter ℕ) atTop) (hax : BoundaryPointStatements₂.ApproximatesPoint (U := U) Kn x (BoundaryPointStatements₂.yP Z e)) :
    ∃ (Kn' : ℕ → ℕ) (h : ∀ n, Kn' n ≤ Kn n), Tendsto Kn' (U : Filter ℕ) atTop ∧ BoundaryPointStatements₂.FaceAnnihilationData (U := U) Kn Kn' h x := by
  have hc := claim_K hcof N e hz Kn x hKn hax
  refine ⟨fun n => Nat.findGreatest (KillsFaceAtPrecision F Kn x n) (Kn n), fun n => Nat.findGreatest_le _, ?_, ?_⟩
  · refine tendsto_atTop.2 fun K₀ => (hc K₀).mono fun n hP => ?_
    have hK : K₀ ≤ Kn n := by
      obtain ⟨hK, -⟩ := hP
      exact hK
    exact Nat.le_findGreatest hK hP
  · refine ⟨fun n => n, faceLevel L, sphericalAction₂ F, tendsto_id.mono_left (by rw [← Nat.cofinite_eq_atTop]; exact hcof), fun n w hw => ?_, fun n v _ => rfl, sphericalAction_isSpherical F, (hc 0).mono fun n h0 => ?_⟩
    · show n * Module.finrank ℚ L ≤ n * Module.finrank ℚ L + n + 1
      omega
    · obtain ⟨hK, σ, h1, h2, q', hq, hk⟩ := Nat.findGreatest_spec (Nat.zero_le _) h0
      exact ⟨σ, h1, h2, q', hq, hk⟩
end
end FaceAnnihilationCore
end FramedDeformation
end
end
section

open IwahoriModel (Rank)

namespace FramedDeformation
namespace BoundaryPointStatements₂
theorem faceAnnihilationByCompactness_holds : FaceAnnihilationByCompactness := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hBd 𝒢 h𝒢 N e he hz Kn x hKn hax
  exact FaceAnnihilationCore.faceAnnihilationByCompactness_core hF.cof N e hz Kn x hKn hax
end BoundaryPointStatements₂
end FramedDeformation

end
section

open Filter NumberField
open CharactersWithLocalConditions (Fld G Gal Qb Zb)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical Topology

noncomputable section
namespace FramedDeformation
namespace GoodIndexCharacter

def dS (l : ℕ) [Fact l.Prime] (k : ℕ) : Subgroup (Ol l)ˣ where
  carrier := {u | ‖((u : Ol l) : Ql l) - 1‖ ≤ ‖(l : Ql l)‖ ^ k}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    have e : (((a * b : (Ol l)ˣ) : Ol l) : Ql l) - 1 =
        ((a : Ol l) : Ql l) * (((b : Ol l) : Ql l) - 1) + (((a : Ol l) : Ql l) - 1) := by
      push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ha)
    rw [norm_mul, (LocalLiftingRing.B.unit_norm a).1, one_mul]; exact hb
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have h := LocalLiftingRing.B.unit_norm a
    have h0 : ((a : Ol l) : Ql l) ≠ 0 := fun e => by simp [e] at h
    rw [h.2, show (((a : Ol l) : Ql l))⁻¹ - 1 = (((a : Ol l) : Ql l))⁻¹ * (1 - ((a : Ol l) : Ql l)) by
      field_simp, norm_mul, norm_inv, h.1, inv_one, one_mul, norm_sub_rev]
    exact ha

theorem mem_congruenceUnits_iff {l : ℕ} [Fact l.Prime] {k : ℕ} (u : (Ol l)ˣ) :
    u ∈ dS l k ↔ ‖((u : Ol l) : Ql l) - 1‖ ≤ ‖(l : Ql l)‖ ^ k := Iff.rfl

theorem close_mem {l : ℕ} [Fact l.Prime] {k : ℕ} (u v : (Ol l)ˣ)
    (h : ‖((v : Ol l) : Ql l) - ((u : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k) : u⁻¹ * v ∈ dS l k := by
  rw [mem_congruenceUnits_iff]
  have hu := LocalLiftingRing.B.unit_norm u
  have h0 : ((u : Ol l) : Ql l) ≠ 0 := fun e => by simp [e] at hu
  have e : (((u⁻¹ * v : (Ol l)ˣ) : Ol l) : Ql l) - 1 =
      (((u : Ol l) : Ql l))⁻¹ * (((v : Ol l) : Ql l) - ((u : Ol l) : Ql l)) := by
    show (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) * ((v : Ol l) : Ql l) - 1 = _
    rw [hu.2]; field_simp
  rw [e, norm_mul, norm_inv, hu.1, inv_one, one_mul]; exact h

theorem exists_good {A : Type} [CommGroup A] (B : ℕ) (hB : ∀ e, 0 < e → e ≤ B → ∃ a : A, a ^ (2 * e) ≠ 1) :
    ∃ a : A, ∀ e, 0 < e → e ≤ B → a ^ (2 * e) ≠ 1 := by
  by_cases hM : ∀ a : A, a ^ (2 * B).factorial = 1
  · have hex : Monoid.ExponentExists A := ⟨(2 * B).factorial, Nat.factorial_pos _, hM⟩
    obtain ⟨a, ha⟩ := Monoid.exists_orderOf_eq_exponent hex
    refine ⟨a, fun e he heB h => ?_⟩
    obtain ⟨b, hb⟩ := hB e he heB
    apply hb
    obtain ⟨k, hk⟩ : Monoid.exponent A ∣ 2 * e := by rw [← ha]; exact orderOf_dvd_of_pow_eq_one h
    rw [hk, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
  · push Not at hM
    obtain ⟨a, ha⟩ := hM
    refine ⟨a, fun e he heB h => ha ?_⟩
    obtain ⟨k, hk⟩ : 2 * e ∣ (2 * B).factorial := Nat.dvd_factorial (by omega) (by omega)
    rw [hk, pow_mul, h, one_pow]

def characterOnSubgroup {l : ℕ} [Fact l.Prime] {H : Subgroup G} (χ : G → (Ol l)ˣ) (h : AutomorphyLiftingStatement.IsHom H χ) : H →* (Ol l)ˣ where
  toFun g := χ g
  map_one' := by
    have e := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  map_mul' a b := h a a.2 b b.2

end GoodIndexCharacter
end FramedDeformation
end
end
section

open Filter NumberField
open CharactersWithLocalConditions (Fld G Gal Qb Zb IsFrob)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical Topology

noncomputable section
namespace FramedDeformation
namespace PrimePowerNonDivisibility
open GoodIndexCharacter

def plP (L : Fld) [NumberField L] (P : Ideal Zb) (hP : P.IsMaximal) : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
  haveI : (P.under (𝓞 L)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  ⟨P.under (𝓞 L), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField L)⟩

theorem not_dvd_of {l : ℕ} [Fact l.Prime] {k N m : ℕ} (hN : N ≠ 0)
    (h : ‖(l : Ql l)‖ ^ k < ‖(N : Ql l) ^ m - 1‖) : ¬ l ^ k ∣ N ^ m - 1 := by
  rintro ⟨j, hj⟩
  have h1 : 1 ≤ N ^ m := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hN)
  have e : (N : Ql l) ^ m - 1 = (l : Ql l) ^ k * (j : Ql l) := by
    have := congrArg (fun n : ℕ => (n : Ql l)) hj
    push_cast [Nat.cast_sub h1] at this; exact this
  rw [e, norm_mul, norm_pow] at h
  have hj1 := IsUltrametricDist.norm_natCast_le_one (Ql l) j
  have := mul_le_of_le_one_right (pow_nonneg (norm_nonneg (l : Ql l)) k) hj1
  linarith

theorem largeDepth_of_character_pow {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] (χ : G → (Ol l)ˣ) (c B : ℕ)
    (hχ : AutomorphyLiftingStatement.IsHom (Gal L) χ) (hcont : ContinuousOn (fun g => (((χ g : (Ol l)ˣ) : Ol l) : Ql l)) (Gal L))
    (hfr : ∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) φ, w ∉ UnitaryTraceFormula.ovP L l → Classicality.FrAt w φ →
      ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal)
    (norms_le_uniformBound : ∀ e, 0 < e → e ≤ B → ∃ g ∈ Gal L,
      ‖(l : Ql l)‖ ^ (c + 1) < ‖(((χ g ^ (2 * e) : (Ol l)ˣ) : Ol l) : Ql l) - 1‖) :
    WeightedShifting.IsLargePrimeExponent L l c B := by
  let f : Gal L →* (Ol l)ˣ ⧸ dS l (c + 1) := (QuotientGroup.mk' (dS l (c + 1))).comp (characterOnSubgroup χ hχ)
  have hf : ∀ (g : G) (hg : g ∈ Gal L) (n : ℕ), f ⟨g, hg⟩ ^ n = 1 ↔ χ g ^ n ∈ dS l (c + 1) := by
    intro g hg n
    show (QuotientGroup.mk' (dS l (c + 1)) (χ g)) ^ n = 1 ↔ _
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  obtain ⟨a, ha⟩ := exists_good (A := f.range) B fun e he heB => by
    obtain ⟨g, hg, hlt⟩ := norms_le_uniformBound e he heB
    refine ⟨⟨f ⟨g, hg⟩, ⟨g, hg⟩, rfl⟩, fun h => ?_⟩
    have h' : f ⟨g, hg⟩ ^ (2 * e) = 1 := by
      have := congrArg Subtype.val h
      rw [Subgroup.coe_pow] at this; exact this
    exact absurd ((hf g hg _).1 h') (by rw [mem_congruenceUnits_iff]; exact not_le.2 hlt)
  obtain ⟨⟨g, hg⟩, hga⟩ := a.2
  have hgood : ∀ e, 0 < e → e ≤ B → f ⟨g, hg⟩ ^ (2 * e) ≠ 1 := fun e he heB h =>
    ha e he heB (Subtype.ext (by rw [Subgroup.coe_pow, ← hga, h]; rfl))
  have hpos : (0 : ℝ) < ‖(l : Ql l)‖ ^ (c + 1) :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) _
  have hpre := (hcont g hg).tendsto (Metric.closedBall_mem_nhds _ hpos)
  obtain ⟨u, hu, hus⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpre
  obtain ⟨P, hPm, M, hBl, -, -, φ, hφu, hφ, -⟩ :=
    HilbertGaloisRepresentation.cheb_near L le_rfl hg hu {l} (by simpa using (Fact.out : l.Prime))
  have hφL : φ ∈ Gal L := hφ.1
  have hcl : ‖((χ φ : Ol l) : Ql l) - ((χ g : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1) := by
    have := hus ⟨hφu, hφL⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using this
  have heq : f ⟨φ, hφL⟩ = f ⟨g, hg⟩ := by
    show QuotientGroup.mk' (dS l (c + 1)) (χ φ) = QuotientGroup.mk' (dS l (c + 1)) (χ g)
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    apply close_mem; rw [norm_sub_rev]; exact hcl
  have hinv : f ⟨φ⁻¹, inv_mem hφL⟩ = (f ⟨g, hg⟩)⁻¹ := by rw [← heq, ← map_inv]; rfl
  let w := plP L P hPm
  have hwl : w ∉ UnitaryTraceFormula.ovP L l := by
    intro h
    apply hBl l (Finset.mem_singleton_self l)
    have : (l : 𝓞 L) ∈ P.under (𝓞 L) := h
    simpa using (Ideal.mem_comap.1 this)
  have hfrw : Classicality.FrAt w φ := ⟨P, ⟨hPm, rfl⟩, hφ⟩
  have hN := hfr w φ hwl hfrw
  have hN0 : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  refine ⟨w, hwl, fun e he heB => not_dvd_of hN0 ?_⟩
  have h1 : f ⟨φ⁻¹, inv_mem hφL⟩ ^ (2 * e) ≠ 1 := by rw [hinv, inv_pow, inv_ne_one]; exact hgood e he heB
  rw [Ne, hf, mem_congruenceUnits_iff, not_le] at h1
  have e1 : (((χ φ⁻¹ ^ (2 * e) : (Ol l)ˣ) : Ol l) : Ql l) = ((Ideal.absNorm w.asIdeal : ℕ) : Ql l) ^ (2 * e) := by
    rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, hN]; simp
  rwa [e1] at h1

end PrimePowerNonDivisibility
end FramedDeformation
end
end
section

namespace FramedDeformation
namespace BoundaryPointStatements₂

theorem depthConstantLarge_holds : FramedDeformation.BoundaryPointStatements₂.DepthConstantLarge := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hBd 𝒢 h𝒢
  refine FramedDeformation.PrimePowerNonDivisibility.largeDepth_of_character_pow 𝒢.χ 𝒢.c _ h𝒢.chi.1 h𝒢.chi.2.1 h𝒢.chi.2.2 fun e he heB => h𝒢.big e he ?_
  have : (2 * IwahoriModel.Rank.r) ^ 2 ≤ (4 * IwahoriModel.Rank.r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

end BoundaryPointStatements₂
end FramedDeformation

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
namespace PointApproximationStatements
open Classicality Classicality.BoundaryPointStatements FramedDeformation.BoundaryPointStatements₂
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
def EllAt (F : UnitaryHeckeFrame l E L q U) (j₀ : ℤ) (cg K n : ℕ) (y : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K) : Prop :=
  ∀ (bad : Finset ℕ), ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ MiddleDegreeVanishing.SplitsCompletelyIn L ℓ ∧ ∀ j : ℤ, j₀ - Rank.r ≤ j → j ≤ j₀ + 2 * Rank.r + 1 →
    ∃ g : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E), g.map (WeightedShifting.integersInclusion E) = WeightedShifting.siegelSatake l Rank.r (F.PlacesWithAuxiliary n) j (WeightedShifting.gen l (2 * Rank.r) (F.PlacesWithAuxiliary n) ℓ) ∧
      ∃ o : OE E, Ideal.Quotient.mk _ o = y g ∧ ‖(l : Ql l)‖ ^ cg ≤ ‖(o : Ql l)‖
def IsRingHomModPow (F : UnitaryHeckeFrame l E L q U) (K n : ℕ) (x : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) → Ql l) : Prop :=
  (∀ o : OE E, ‖x (MvPolynomial.C o) - o‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
  (∀ b b', ‖x (b + b') - (x b + x b')‖ ≤ ‖(l : Ql l)‖ ^ K) ∧ ∀ b b', ‖x (b * b') - x b * x b'‖ ≤ ‖(l : Ql l)‖ ^ K
end
def PtInt : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n, IsIndexCompatible F e →
  ∀ K : ℕ, ∃ x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) → Ql l, (∀ᶠ n in (U : Filter ℕ), IsRingHomModPow F K n (x n)) ∧
    ∀ b, ∀ᶠ n in (U : Filter ℕ), ‖x n (b n) - yP Z e b‖ ≤ ‖(l : Ql l)‖ ^ K
def PtEll : Prop := Classicality.T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n, IsIndexCompatible F e →
  ∃ (j₀ : ℤ) (cg : ℕ), (∀ (K : ℕ) (x : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K),
      FramedDeformation.BoundaryPointStatements₂.ApproximatesPoint (U := U) (fun _ => K) x (yP Z e) → ∀ᶠ n in (U : Filter ℕ), EllAt F j₀ cg K n (x n)) ∧
    ∀ n K, ∃ x : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* FramedDeformation.Trc E K,
      (∀ o, x (MvPolynomial.C o) = NormFunctor.mkT E K (NormFunctor.incO le_rfl o)) ∧ EllAt F j₀ cg K n x
end PointApproximationStatements
end FramedDeformation
end
end
