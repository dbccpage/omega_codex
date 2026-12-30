import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Defs
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ArrowLemmas

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter CharactersWithLocalConditions UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{0}} {d : ℕ}


namespace WeakLefschetz

section

variable {Λ : Type} [CommRing Λ] {U : Scheme.{0}} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem extensionByZero_cohomology_vanishing {l k : ℕ} [EtaleCohomologyTheory.Coef Λ l k] (hl : (l : κ) ≠ 0) {f : X ⟶ EtaleCohomologyTheory.Sp κ} (hf : EtaleCohomologyTheory.Good Λ d f)
    (j : U ⟶ X) [IsOpenImmersion j] [IsAffine U]
    {J : EtaleCohomologyTheory.D Λ X} [J.IsGE 0] [J.IsLE 0] {e : EtaleCohomologyTheory.DerivedArrowOver j 0 (EtaleCohomologyTheory.done Λ U) J} (he : e.IsExt0) (i : ℤ) (hi : i < d) :
    Subsingleton (EtaleCohomologyTheory.EtaleHypercohomology J i) := by
  have := hf.sm
  have : SmoothOfRelativeDimension d (j ≫ f) := by
    rw [← zero_add d]; exact smoothOfRelativeDimension_comp 0 d j f
  have : Smooth (j ≫ f) := SmoothOfRelativeDimension.smooth d _
  obtain ⟨t, ht, -⟩ := EtaleCohomologyTheory.poincare (Λ := Λ) hl d
  have duality := ht f hf J 0 0 i (2 * d - i) (by omega)
  have affine := EtaleCohomologyTheory.artin (Λ := Λ) hl (j ≫ f) d (EtaleCohomologyTheory.ExtensionByZeroVanishing.trdeg_smooth (j ≫ f) d) (EtaleCohomologyTheory.one Λ U) (2 * d - i) (by omega)
  have square : IsPullback j (𝟙 U) (𝟙 X) j := IsPullback.of_vert_isIso ⟨by simp⟩
  have zero : ∀ v : EtaleCohomologyTheory.DerivedArrowOver (𝟙 X) (2 * d - i) (EtaleCohomologyTheory.done Λ X) J, v = 0 := fun v => by
    obtain ⟨b, hb⟩ := (he.1.bij (𝟙 U) (j ≫ 𝟙 X) (by simp) (2 * d - i) (2 * d - i) (by omega) (EtaleCohomologyTheory.done Λ U)).2
      ((EtaleCohomologyTheory.DerivedArrowOver.u j).comp v (j ≫ 𝟙 X) _)
    obtain rfl : b = 0 := affine.elim _ _
    exact (he.bij square (EtaleCohomologyTheory.DerivedArrowOver.u j) (EtaleCohomologyTheory.ExtensionByZeroVanishing.isCart_unit j) (2 * d - i) 0).unique hb.symm (by rw [EtaleCohomologyTheory.DerivedArrowOver.comp_zero, EtaleCohomologyTheory.DerivedArrowOver.zero_comp])
  refine EtaleCohomologyTheory.ExtensionByZeroVanishing.dual_faithful (Λ := Λ) fun φ => ?_
  obtain ⟨v, rfl⟩ := duality.2 φ
  obtain ⟨w, hw⟩ := duality.2 0
  rw [← hw, zero v, zero w]

theorem torsion {l k : ℕ} [EtaleCohomologyTheory.Coef Λ l k] (hl : (l : κ) ≠ 0) {f : X ⟶ EtaleCohomologyTheory.Sp κ} (hf : EtaleCohomologyTheory.Good Λ d f)
    {c : Y ⟶ X} (hc : IsAmpleSection c) (n : ℤ) :
    (n < d → Function.Injective (EtaleCohomologyTheory.puL Λ c n)) ∧ (n + 1 < d → Function.Surjective (EtaleCohomologyTheory.puL Λ c n)) := by
  obtain ⟨closed, V, affine, complement⟩ := hc
  have : IsAffine V := affine
  obtain ⟨J, P, R, sub, res, ge, le⟩ := EtaleCohomologyTheory.exists_res_tri (Λ := Λ) c.isClosedEmbedding.isClosed_range (EtaleCohomologyTheory.done Λ X)
  have := (ge 0 inferInstance).1
  have := (le 0 inferInstance).1
  have range : Set.range c = (Set.range V.ι)ᶜ := by rw [Scheme.Opens.range_ι, complement, compl_compl]
  have sub' : EtaleCohomologyTheory.IsSub (Set.range V.ι)ᶜ R.a := range ▸ sub
  have vanish := extensionByZero_cohomology_vanishing hl hf V.ι (sub'.isExt0 V.ι (EtaleCohomologyTheory.ExtensionByZeroVanishing.isCart_unit V.ι))
  obtain ⟨φ, push, -, factor⟩ := res.exists_push c (EtaleCohomologyTheory.ExtensionByZeroVanishing.isCart_unit c)
  have bij := push.acyc n n (zero_add n)
  have key : ∀ x, EtaleCohomologyTheory.puL Λ c n x = φ.act (R.b.act x n) n := fun x => by
    rw [EtaleCohomologyTheory.h1_act_act φ R.b n x c (Category.comp_id c), factor]; rfl
  refine ⟨fun hn => (injective_iff_map_eq_zero _).2 fun x hx => ?_, fun hn y => ?_⟩
  · have zero : R.b.act x n = 0 := bij.1 (((key x).symm.trans hx).trans (EtaleCohomologyTheory.h1_act_zero φ (zero_add n)).symm)
    obtain ⟨y, rfl⟩ := EtaleCohomologyTheory.h1_tri_ex₂ R n x zero
    rw [(vanish n hn).elim y 0]
    exact EtaleCohomologyTheory.h1_act_zero _ (zero_add n)
  · obtain ⟨z, rfl⟩ := bij.2 y
    obtain ⟨w, rfl⟩ := EtaleCohomologyTheory.h1_tri_ex₃ R n (1 + n) rfl z ((vanish (1 + n) (by omega)).elim _ _)
    exact ⟨w, key w⟩

end

theorem level {f : X ⟶ Spec (.of Qb)} (hf : SP d f) {c : Y ⟶ X} (hc : IsAmpleSection c) (i n : ℕ) :
    (i < d → Function.Injective (EtaleCohomologyTheory.ConstantSheafCohomology.pull c (EtaleCohomologyTheory.Zn ℓ n) i)) ∧ (i + 1 < d → Function.Surjective (EtaleCohomologyTheory.ConstantSheafCohomology.pull c (EtaleCohomologyTheory.Zn ℓ n) i)) := by
  cases n with
  | zero => exact ⟨fun _ x y _ => (EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) i).elim x y, fun _ y => ⟨0, (EtaleCohomologyTheory.TorsionEtaleCohomology.sub_zero (l := ℓ) i).elim _ y⟩⟩
  | succ n =>
    have h := torsion (EtaleCohomologyTheory.natCast_Qb_ne_zero (l := ℓ)) (EtaleCohomologyTheory.good_of_smoothProper (l := ℓ) (R := Qb) (EtaleCohomologyTheory.natCast_Qb_ne_zero (l := ℓ)).isUnit hf n) hc (i : ℤ)
    refine ⟨fun hi x y hxy => ?_, fun hi y => ?_⟩
    · refine (EtaleCohomologyTheory.levelCohomologyEquiv (l := ℓ) X (n + 1) i).injective (h.1 (by omega) ?_)
      rw [← EtaleCohomologyTheory.levelCohomologyEquiv_pull, ← EtaleCohomologyTheory.levelCohomologyEquiv_pull, hxy]
    · obtain ⟨w, hw⟩ := h.2 (by omega) (EtaleCohomologyTheory.levelCohomologyEquiv (l := ℓ) Y (n + 1) i y)
      refine ⟨(EtaleCohomologyTheory.levelCohomologyEquiv (l := ℓ) X (n + 1) i).symm w, (EtaleCohomologyTheory.levelCohomologyEquiv (l := ℓ) Y (n + 1) i).injective ?_⟩
      rw [EtaleCohomologyTheory.levelCohomologyEquiv_pull, AddEquiv.apply_symm_apply, hw]

theorem limit_injective {c : Y ⟶ X} {i : ℕ} (h : ∀ n, Function.Injective (EtaleCohomologyTheory.ConstantSheafCohomology.pull c (EtaleCohomologyTheory.Zn ℓ n) i)) :
    Function.Injective (integralCohomologyPullback ℓ c i) := fun x y hxy =>
  Subtype.ext (funext fun n => h n ((EtaleCohomologyTheory.IntegralAdicCohomology.pull_apply c i n x).symm.trans
    ((congrArg (fun z : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i => z.1 n) hxy).trans (EtaleCohomologyTheory.IntegralAdicCohomology.pull_apply c i n y))))

theorem limit_surjective {c : Y ⟶ X} {i : ℕ} (h : ∀ n, Function.Bijective (EtaleCohomologyTheory.ConstantSheafCohomology.pull c (EtaleCohomologyTheory.Zn ℓ n) i)) :
    Function.Surjective (integralCohomologyPullback ℓ c i) := fun y => by
  choose x hx using fun n => (h n).2 (y.1 n)
  have compatible : x ∈ EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i := fun n m hm => (h m).1 (by
    have e : EtaleCohomologyTheory.ConstantSheafCohomology.pull c (EtaleCohomologyTheory.Zn ℓ m) i (EtaleCohomologyTheory.red X hm i (x n)) = EtaleCohomologyTheory.red Y hm i (EtaleCohomologyTheory.ConstantSheafCohomology.pull c (EtaleCohomologyTheory.Zn ℓ n) i (x n)) :=
      EtaleCohomologyTheory.ConstantSheafCohomology.pull_map c (EtaleCohomologyTheory.Zn.r hm) i (x n)
    rw [e, hx n, hx m]
    exact y.2 n m hm)
  exact ⟨⟨x, compatible⟩, Subtype.ext (funext fun n => (EtaleCohomologyTheory.IntegralAdicCohomology.pull_apply c i n ⟨x, compatible⟩).trans (hx n))⟩

end WeakLefschetz

theorem weak_lefschetz {f : X ⟶ Spec (.of Qb)} (hf : SP d f) {c : Y ⟶ X} (hc : IsAmpleSection c) (i : ℕ) :
    (i < d → Function.Injective ((EtaleCohomologyTheory.W ℓ).pull c i)) ∧ (i + 1 < d → Function.Bijective ((EtaleCohomologyTheory.W ℓ).pull c i)) := by
  have flat : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  have inj : i < d → Function.Injective ((integralCohomologyPullback ℓ c i).baseChange ℚ_[ℓ]) := fun hi =>
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ]) _
      (WeakLefschetz.limit_injective fun n => (WeakLefschetz.level hf hc i n).1 hi)
  exact ⟨inj, fun hi => ⟨inj (by omega), LinearMap.baseChange_surjective ℚ_[ℓ] (WeakLefschetz.limit_surjective fun n =>
    ⟨(WeakLefschetz.level hf hc i n).1 (by omega), (WeakLefschetz.level hf hc i n).2 hi⟩)⟩⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
