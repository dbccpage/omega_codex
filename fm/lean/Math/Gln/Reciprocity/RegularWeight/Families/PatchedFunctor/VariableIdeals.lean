import Mathlib
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.RegularSequences
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.PowerSeriesIsomorphisms
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.MultiplicationCone
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveEquivalences
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TripleSequenceIsogenies
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.SubringLinearCones
section

open MvPowerSeries

noncomputable section
namespace Classicality
namespace VariableIdealRegularity
section
variable {σ O : Type} [CommRing O]

def pIdeal (is : List σ) (a : O) : Ideal (MvPowerSeries σ O) where
  carrier := {f | ∀ m : σ →₀ ℕ, (∀ j ∈ is, m j = 0) → a ∣ coeff m f}
  add_mem' := fun hf hg m hm => by rw [map_add]; exact dvd_add (hf m hm) (hg m hm)
  zero_mem' := fun m _ => by simp
  smul_mem' := fun c f hf m hm => by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_left (hf p.2 fun j hj => ?_) _
    have h1 := congrArg (fun q : σ →₀ ℕ => q j) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
    simp only [Finsupp.add_apply] at h1
    have := hm j hj
    omega

theorem mem_pIdeal {is : List σ} {a : O} {f : MvPowerSeries σ O} :
    f ∈ pIdeal is a ↔ ∀ m : σ →₀ ℕ, (∀ j ∈ is, m j = 0) → a ∣ coeff m f := Iff.rfl

theorem divC {a : O} {z : MvPowerSeries σ O} (h : ∀ m, a ∣ coeff m z) : z ∈ Ideal.span {C a} := by
  choose w hw using h
  let W : MvPowerSeries σ O := fun m => w m
  refine Ideal.mem_span_singleton'.2 ⟨W, ?_⟩
  ext m
  rw [coeff_mul_C, hw m, mul_comm]
  rfl

theorem le_pIdeal (is : List σ) (a : O) : Ideal.ofList (is.map X) ⊔ Ideal.span {C a} ≤ pIdeal is a := by
  classical
  refine sup_le (Ideal.span_le.2 fun r hr => ?_) ((Ideal.span_singleton_le_iff_mem _).2 fun m _ => ?_)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    intro m hm
    rw [coeff_X]
    split_ifs with h
    · subst h
      have := hm j hj
      simp at this
    · exact dvd_zero _
  · rw [coeff_C]
    split_ifs
    · exact dvd_refl _
    · exact dvd_zero _

theorem pIdeal_le (is : List σ) (a : O) : pIdeal is a ≤ Ideal.ofList (is.map X) ⊔ Ideal.span {C a} := by
  classical
  induction is with
  | nil =>
    intro f hf
    simp only [List.map_nil, Ideal.ofList_nil, bot_sup_eq]
    exact divC fun m => hf m (by simp)
  | cons i is ih =>
    intro f hf
    let h : MvPowerSeries σ O := fun m => if m i = 0 then coeff m f else 0
    have hc : ∀ m, coeff m h = if m i = 0 then coeff m f else 0 := fun m => rfl
    have h1 : f - h ∈ Ideal.span {(X i : MvPowerSeries σ O)} := by
      refine Ideal.mem_span_singleton.2 (X_dvd_iff.2 fun m hm => ?_)
      rw [map_sub, hc, if_pos hm, sub_self]
    have h2 : h ∈ pIdeal is a := fun m hm => by
      rw [hc]
      split_ifs with h0
      · exact hf m fun j hj => by
          rcases List.mem_cons.1 hj with rfl | hj
          · exact h0
          · exact hm j hj
      · exact dvd_zero _
    rw [List.map_cons, Ideal.ofList_cons, sup_assoc, show f = (f - h) + h by ring]
    exact add_mem (Ideal.mem_sup_left h1) (Ideal.mem_sup_right (ih h2))

theorem memI (is : List σ) (a : O) (f : MvPowerSeries σ O) :
    f ∈ Ideal.ofList (is.map X) ⊔ Ideal.span {C a} ↔ f ∈ pIdeal is a :=
  ⟨fun h => le_pIdeal is a h, fun h => pIdeal_le is a h⟩

theorem coeffX (i : σ) (m : σ →₀ ℕ) (y : MvPowerSeries σ O) :
    coeff (m + Finsupp.single i 1) (X i * y) = coeff m y := by
  rw [X, add_comm, coeff_add_monomial_mul, one_mul]

theorem mem_variableIdeal_of_X_mul_mem {is : List σ} {i : σ} (hi : i ∉ is) (a : O) (y : MvPowerSeries σ O)
    (h : X i * y ∈ pIdeal is a) : y ∈ pIdeal is a := fun m hm => by
  have := h (m + Finsupp.single i 1) fun j hj => by
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [hm j hj, Ne.symm hji]
  rwa [coeffX] at this

theorem mem_variableIdeal_of_C_mul_mem {is : List σ} {b : O} (hb : ∀ c : O, b * c = 0 → c = 0) (y : MvPowerSeries σ O)
    (h : C b * y ∈ pIdeal is 0) : y ∈ pIdeal is 0 := fun m hm => by
  have := h m hm
  rw [coeff_C_mul, zero_dvd_iff] at this
  rw [hb _ this]
end
end VariableIdealRegularity
end Classicality
end
end
section

open MvPowerSeries

noncomputable section
namespace Classicality
namespace VariablesWeaklyRegular
section
variable {σ O : Type} [CommRing O]

theorem memI0 (is : List σ) (f : MvPowerSeries σ O) :
    f ∈ Ideal.ofList (is.map X) ↔ f ∈ VariableIdealRegularity.pIdeal is 0 := by
  rw [← VariableIdealRegularity.memI, map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq]

theorem wrX (ks js : List σ) (h : ∀ i (hi : i < ks.length), ks[i] ∉ ks.take i ++ js) (a : O) :
    RingTheory.Sequence.IsWeaklyRegular
      (MvPowerSeries σ O ⧸ (Ideal.ofList (js.map X) ⊔ Ideal.span {(C a : MvPowerSeries σ O)})) (ks.map (X (R := O))) := by
  refine ⟨fun i hi => (IntegerRingPowerSeriesRegularity.isSMulRegular_quotient_quotient_iff _ _ _).2 fun y hy => ?_⟩
  have hi' : i < ks.length := by simpa using hi
  rw [List.getElem_map] at hy
  rw [← List.map_take, ← sup_assoc, ← Ideal.ofList_append, ← List.map_append, VariableIdealRegularity.memI] at hy ⊢
  exact VariableIdealRegularity.mem_variableIdeal_of_X_mul_mem (h i hi') a y hy

theorem isWeaklyRegular_map_X (ks : List σ) (h : ∀ i (hi : i < ks.length), ks[i] ∉ ks.take i) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries σ O) (ks.map (X (R := O))) := by
  refine ⟨fun i hi => (IntegerRingPowerSeriesRegularity.regR _ _).2 fun y hy => ?_⟩
  have hi' : i < ks.length := by simpa using hi
  rw [List.getElem_map] at hy
  rw [← List.map_take, memI0] at hy ⊢
  exact VariableIdealRegularity.mem_variableIdeal_of_X_mul_mem (h i hi') 0 y hy

theorem isWeaklyRegular_map_X_append_C (ks : List σ) (h : ∀ i (hi : i < ks.length), ks[i] ∉ ks.take i) {b : O}
    (hb : ∀ c : O, b * c = 0 → c = 0) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries σ O) (ks.map (X (R := O)) ++ [C b]) := by
  refine ⟨fun i hi => (IntegerRingPowerSeriesRegularity.regR _ _).2 fun y hy => ?_⟩
  simp only [List.length_append, List.length_map, List.length_singleton] at hi
  by_cases hik : i < ks.length
  · rw [List.getElem_append_left (by simpa using hik), List.getElem_map,
      List.take_append_of_le_length (by simpa using hik.le), ← List.map_take, memI0] at hy
    rw [List.take_append_of_le_length (by simpa using hik.le), ← List.map_take, memI0]
    exact VariableIdealRegularity.mem_variableIdeal_of_X_mul_mem (h i hik) 0 y hy
  · obtain rfl : i = ks.length := by omega
    simp only [List.getElem_append_right (by simp : (ks.map (X (R := O))).length ≤ ks.length),
      List.length_map, Nat.sub_self, List.getElem_singleton] at hy
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), memI0] at hy ⊢
    exact VariableIdealRegularity.mem_variableIdeal_of_C_mul_mem hb y hy
end
end VariablesWeaklyRegular
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace Classicality
namespace ThreeVariableFiniteQuotient
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem maxLe3 (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) [IsLocalRing (OE E)] :
    maximalIdeal (PS E 3) ≤
      Ideal.ofList (([0, 1, 2] : List (Fin 3)).map X) ⊔ Ideal.span {(C ϖ : PS E 3)} := by
  intro f hf
  rw [VariableIdealRegularity.memI]
  intro m hm
  have hm0 : m = 0 := Finsupp.ext fun j => hm j (by fin_cases j <;> simp)
  subst hm0
  rw [coeff_zero_eq_constantCoeff_apply]
  exact IntegerRingPowerSeriesRegularity.dvd_of_max fd hϖ (LocalLiftingRing.A.mem_max.1 hf)

theorem finite_quotient_threeVar_of_X_mem_of_C_pow_mem (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) [IsLocalRing (OE E)] (r : ℕ)
    (K : Ideal (PS E 3)) (hX : ∀ j : Fin 3, (X j : PS E 3) ∈ K) (hC : (C (ϖ ^ r) : PS E 3) ∈ K) :
    Finite (PS E 3 ⧸ K) := by
  have hle : maximalIdeal (PS E 3) ^ r ≤ K := by
    refine le_trans (Ideal.pow_right_mono (maxLe3 fd hϖ) r) (le_trans (TwoVariableRegularQuotients.supPow _ _ r) ?_)
    rw [Ideal.span_singleton_pow, ← map_pow]
    refine sup_le (Ideal.span_le.2 fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).2 hC)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact hX j
  have : Finite (PS E 3 ⧸ maximalIdeal (PS E 3) ^ r) := PolarisedDeformation.ca2.fin_pow fd (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 3)) r
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective (S := maximalIdeal (PS E 3) ^ r) hle)
end
end ThreeVariableFiniteQuotient
end Classicality
end
end
section

namespace Classicality

theorem rings_holds (hR : ThreeVariableHeightRegularity.WeaklyRegularThreeVar) (hB : ThreeVariableHeightRegularity.RegularModPowersThreeVar) : HeckeConeTransportStatements.Rings :=
  PowerSeriesRingFacts.ringsOf ht3_holds hR hB

end Classicality

end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MultiplicationHomFiniteness
variable {R : ℕ → Type} [∀ n, CommRing (R n)]
def mulH {T T' : ComplexTower₂ R} (φ : T.Hom T') (c : ∀ n, R n) : T.Hom T' where
  σ := φ.σ
  mono := φ.mono
  f n i := ⟨fun j => c n • (φ.f n i).f j, fun j v => by
    simp only [LinearMap.smul_apply, map_smul, (φ.f n i).comm]⟩
  comm n i i' h j v := by
    simp only [LinearMap.smul_apply, map_smul]
    rw [φ.comm n h j v]
theorem smulTowerHom_apply {T T' : ComplexTower₂ R} (φ : T.Hom T') (c : ∀ n, R n) (n i j v) :
    ((mulH φ c).f n i).f j v = c n • (φ.f n i).f j v := rfl
end MultiplicationHomFiniteness

theorem MultiplicationHomFiniteness.main : HeckeConeTransportStatements.UnitMultipleConeFiniteness := by
  intro hOf hLes hLaw hFin hNak _ A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D hB _ _ _ M a ϖ v w k h e p l C C' hk hp he hϖ hl hI hM
    ⟨tf, hr, S, hS, ha, hL⟩ hCC
  obtain ⟨o1, o2, -⟩ := hOf A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB
  have n1 := MulConeFiniteness.nil_mono hI hM
  have n0 := MulConeFiniteness.nil_sub n1 S hS
  have n2 := MulConeFiniteness.nil_quo n1 S hS
  have ses := o2 (filteredSubmodule₂ M S hS) M (filteredQuotient₂ M S hS) S.subtype (fun _ _ => rfl) id monotone_id (fun _ => le_rfl) S.mkQ (fun _ _ => rfl)
    id monotone_id (fun i => Submodule.le_comap_map _ _) n0 n1 tendsto_id tendsto_id (Submodule.mkQ_surjective S)
    (LinearMap.exact_subtype_mkQ S) (fun i => ⟨i, le_rfl⟩) (fun i => ⟨i, le_rfl⟩)
  obtain ⟨Ψ, hΨ⟩ := UniformiserDivisibility₂.exists_hom 𝒳 P 𝒜 ℬ M S hS ϖ k a tf hr ha fun _ => le_rfl
  refine hFin _ U A (𝒳.al σ) _ _ _ _ _ (MultiplicationHomFiniteness.mulH Ψ C) ((fun _ => MvPolynomial.X a) * C) ϖ v k h e p w hk hp he hϖ ses
    (o1 _ n0).1 (o1 _ n1).1 (o1 _ n2).1 (o1 _ n0).2.2.1 (o1 _ n1).2.2.1 (o1 _ n2).2.2.1
    (fun y hy => (o1 M n1).2.2.2.2.1 y (MulConeFiniteness.nil_mono ((Ideal.span_singleton_le_iff_mem _).2 hy) hM))
    (fun i => ?_) (MulConeFiniteness.fin_one 𝒳 P 𝒜 ℬ hOf hLaw hNak D hB hI _ l _ hl (MulConeFiniteness.nil_quo hM S hS) hL)
  obtain ⟨i', h₁, h₂, H⟩ := hΨ i
  refine ⟨i', h₁, h₂, Eventually.of_forall fun n j x => ?_⟩
  rw [MultiplicationHomFiniteness.smulTowerHom_apply, Pi.mul_apply, mul_comm, mul_smul, smul_comm (𝒳.al σ ϖ n ^ k)]
  exact congrArg (C n • ·) (H n j x)
end Classicality
end
end
section

namespace Classicality
theorem unitMultipleConeFiniteness_holds : HeckeConeTransportStatements.UnitMultipleConeFiniteness := MultiplicationHomFiniteness.main
theorem indTr_holds : HeckeConeTransportStatements.IndTr := InducedRestrictionTransport.main
theorem modTr_holds : HeckeConeTransportStatements.ModTr := ModuleRangeTransport.main
end Classicality

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace Classicality
namespace ThreeVariableRegularSequence
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem regB (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) [IsLocalRing (OE E)]
    (js ks : List (Fin 3)) (h : ∀ i (hi : i < ks.length), ks[i] ∉ ks.take i ++ js)
    (hall : ∀ j : Fin 3, j ∈ js ++ ks) :
    T.RegularModuloPowers (C ϖ : PS E 3) (js.map X) (ks.map X) := fun r => by
  rw [← map_pow]
  refine ⟨VariablesWeaklyRegular.wrX ks js h _, ThreeVariableFiniteQuotient.finite_quotient_threeVar_of_X_mem_of_C_pow_mem fd hϖ r _ (fun j => ?_) ?_⟩
  · rcases List.mem_append.1 (hall j) with hj | hj
    · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (List.mem_map_of_mem hj)))
    · exact Ideal.mem_sup_right (Ideal.subset_span (List.mem_map_of_mem hj))
  · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
end
end ThreeVariableRegularSequence

theorem regularModPowersThreeVar_holds : ThreeVariableHeightRegularity.RegularModPowersThreeVar := fun _ _ _ _ _ fd hϖ =>
  ⟨ThreeVariableRegularSequence.regB fd hϖ [1, 2] [0] (by decide) (by decide),
    ThreeVariableRegularSequence.regB fd hϖ [1] [0, 2] (by decide) (by decide),
    ThreeVariableRegularSequence.regB fd hϖ [2] [0, 1] (by decide) (by decide)⟩

theorem weaklyRegularThreeVar_holds : ThreeVariableHeightRegularity.WeaklyRegularThreeVar := fun _ _ _ ϖ _ _ hϖ => by
  have hb : ∀ c : OE _, ϖ * c = 0 → c = 0 := fun c h => (mul_eq_zero.1 h).resolve_left hϖ.ne_zero
  exact ⟨VariablesWeaklyRegular.isWeaklyRegular_map_X [1, 2] (by decide), VariablesWeaklyRegular.isWeaklyRegular_map_X [1, 2, 0] (by decide),
    VariablesWeaklyRegular.isWeaklyRegular_map_X_append_C [1] (by decide) hb, VariablesWeaklyRegular.isWeaklyRegular_map_X_append_C [2] (by decide) hb, VariablesWeaklyRegular.isWeaklyRegular_map_X_append_C [1, 2] (by decide) hb⟩

end Classicality

end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace HeckeOperatorOnCochains
open KernelOperatorConvolution
section pw
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {N N' : Rep.{0} T Γ}

def cochainPointwiseHom (K : N.V →+ N'.V) (hK : ∀ γ v, K (N.ρ γ v) = N'.ρ γ (K v)) (j : ℕ) :
    IntegralDuality.coch 𝒜.fr ℬ.fr N j →+ IntegralDuality.coch 𝒜.fr ℬ.fr N' j where
  toFun v := ⟨fun y => K (v.1 y), fun γ y => by beta_reduce; rw [v.2.1 γ y, hK], fun y h => by beta_reduce; rw [v.2.2 y h, map_zero]⟩
  map_zero' := Subtype.ext (funext fun y => map_zero K)
  map_add' v w := Subtype.ext (funext fun y => map_add K _ _)
def complexPointwiseHom (K : N.V →+ N'.V) (hK : ∀ γ v, K (N.ρ γ v) = N'.ρ γ (K v)) (j : ℕ) : (cyC 𝒜 ℬ N).X j →+ (cyC 𝒜 ℬ N').X j :=
  cochainPointwiseHom 𝒜 ℬ K hK j

theorem complexPointwiseHom_apply_val (K : N.V →+ N'.V) (hK : ∀ γ v, K (N.ρ γ v) = N'.ρ γ (K v)) (j : ℕ) (v : (cyC 𝒜 ℬ N).X j) (y) :
    (complexPointwiseHom 𝒜 ℬ K hK j v).1 y = K (v.1 y) := rfl

theorem complexPointwiseHom_d (K : N.V →+ N'.V) (hK : ∀ γ v, K (N.ρ γ v) = N'.ρ γ (K v)) (j : ℕ) (v : (cyC 𝒜 ℬ N).X j) :
    complexPointwiseHom 𝒜 ℬ K hK (j + 1) ((cyC 𝒜 ℬ N).d j v) = (cyC 𝒜 ℬ N').d j (complexPointwiseHom 𝒜 ℬ K hK j v) :=
  Subtype.ext (funext fun y => by
    show K (if 𝒜.fr.mem (Set.range y) then IntegralDuality.alternatingFaceSum (j + 1) (v : IntegralDuality.coch 𝒜.fr ℬ.fr N j).1 y else 0) =
      if 𝒜.fr.mem (Set.range y) then IntegralDuality.alternatingFaceSum (j + 1) (fun z => K ((v : IntegralDuality.coch 𝒜.fr ℬ.fr N j).1 z)) y else 0
    split_ifs
    · simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]
    · exact map_zero K)
end pw
section ex
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem range_eq_ker_coefficientChangeMap_indMap (n : ℕ) {a b c : FiniteCoefficientModule A P.Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (hb : (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A b.X) = ⊥) (hs : FiniteCoefficientModule.IsShortExact₂ f g) (j : ℕ) :
    Function.Injective ((coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) f)).f j) ∧ Function.Surjective ((coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) g)).f j) ∧
    LinearMap.range ((coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) f)).f j) = LinearMap.ker ((coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) g)).f j) := by
  have := 𝒳.add n
  have fI := FunctorExactnessAnnihilation.exI 𝒳 b.fin hb le_rfl f.1 hs.1
  have gS := FunctorExactnessAnnihilation.exS 𝒳 b.fin hb le_rfl g.1 hs.2.1
  have fgE := FunctorExactnessAnnihilation.exE 𝒳 b.fin hb le_rfl f.1 g.1 hs.1 hs.2.1 (LinearMap.exact_iff.2 hs.2.2.symm)
  have gf : g.1 ∘ₗ f.1 = 0 := LinearMap.ext fun x => by
    have := LinearMap.mem_range_self f.1 x
    rw [hs.2.2] at this
    exact this
  refine ⟨(injective_iff_map_eq_zero _).2 fun v h0 => Subtype.ext (funext fun y => ?_),
    fun w => CochainMapExactness.exists_cochain_lift_indMap P (𝒳.F n) 𝒜 ℬ g j w fun y hy g' => gS _, ?_⟩
  · by_cases hy : 𝒜.fr.mem (Set.range y)
    · exact Subtype.ext (funext fun g' => (injective_iff_map_eq_zero (fm (𝒳.F n) f.1)).1 fI _
        (CochainMapExactness.value_eq_zero_of_cochainMap_eq_zero P (𝒳.F n) 𝒜 ℬ f j v h0 y hy g'))
    · exact (v : IntegralDuality.coch 𝒜.fr ℬ.fr _ j).2.2 y (Or.inl hy)
  · ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact LinearMap.mem_ker.2 (CochainMapExactness.cochainMap_indMap_comp_eq_zero P (𝒳.F n) 𝒜 ℬ f g (fun x => by rw [functorMap_comp₂, gf, KernelOperatorConvolution.functorMap_zero_apply]) j v)
    · intro hw
      exact CochainMapExactness.exists_cochain_lift_indMap P (𝒳.F n) 𝒜 ℬ f j w fun y hy g' =>
        (fgE _).1 (CochainMapExactness.value_eq_zero_of_cochainMap_eq_zero P (𝒳.F n) 𝒜 ℬ g j w (LinearMap.mem_ker.1 hw) y hy g')
end ex
section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) {P : HeckeMonoidDatum Γ 𝒢 Tp} (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ)

variable (P) in
def MemDoubleCoset₂ (t : Tp) (x : 𝒢) : Prop := ∃ k ∈ P.K, ∃ k' ∈ P.K, x = k * P.t t * k'

variable (hu : ∀ δ : P.Δ, ∃! t, MemDoubleCoset₂ P t δ)
def doubleCosetClass (d : Δ) : Tp := (hu (e.symm d)).exists.choose

theorem doubleCosetClass_eq_iff_symm (d : Δ) (t : Tp) : doubleCosetClass e hu d = t ↔ MemDoubleCoset₂ P t (e.symm d) := by
  constructor
  · rintro rfl; exact (hu (e.symm d)).exists.choose_spec
  · intro h; exact (hu _).unique (hu (e.symm d)).exists.choose_spec h

theorem doubleCosetClass_apply_eq_iff (δ : P.Δ) (t : Tp) : doubleCosetClass e hu (e δ) = t ↔ MemDoubleCoset₂ P t δ := by
  have := doubleCosetClass_eq_iff_symm e hu (e δ) t
  rwa [e.symm_apply_apply] at this

def submonoidEquivEmbedding : Δ →* 𝒢 := P.Δ.subtype.comp e.symm.toMonoidHom

theorem submonoidEquivEmbedding_apply (δ : P.Δ) : submonoidEquivEmbedding e (e δ) = δ := by simp [submonoidEquivEmbedding]

variable (ht : (P.t 1 : 𝒢) = 1)
include ht in
theorem cls_K (k : 𝒢) (hk : k ∈ P.K) : doubleCosetClass e hu (e ⟨k, P.le k hk⟩) = 1 :=
  (doubleCosetClass_apply_eq_iff e hu _ _).2 ⟨k, hk, 1, one_mem _, by rw [ht]; simp⟩

include ht in
theorem cls_one : doubleCosetClass e hu 1 = 1 := by
  have := cls_K e hu ht 1 (one_mem _)
  rwa [show (⟨1, P.le 1 (one_mem _)⟩ : P.Δ) = 1 from rfl, map_one] at this

include ht in
theorem cls_mem (d : Δ) (h : doubleCosetClass e hu d = 1) : submonoidEquivEmbedding e d ∈ P.K := by
  obtain ⟨k, hk, k', hk', h'⟩ := (doubleCosetClass_eq_iff_symm e hu d 1).1 h
  show ((e.symm d : P.Δ) : 𝒢) ∈ P.K
  rw [h', ht, mul_one]
  exact mul_mem hk hk'

include ht in
theorem mkBiKern {a b : FiniteCoefficientModule A Δ} (ψ : 𝒢 → (a.X →ₗ[A] b.X))
    (h : ∀ k k' g, doubleCosetClass e hu k = 1 → doubleCosetClass e hu k' = 1 → ψ (submonoidEquivEmbedding e k * g * submonoidEquivEmbedding e k') = (b.act k).comp ((ψ g).comp (a.act k')))
    (hf : {x : 𝒢 ⧸ P.K | ψ x.out ≠ 0}.Finite) : BiKern P (a := restrictFiniteModule₂ e.toMonoidHom a) (b := restrictFiniteModule₂ e.toMonoidHom b) ψ where
  left k hk g := by
    have := h (e ⟨k, P.le k hk⟩) 1 g (cls_K e hu ht k hk) (cls_one e hu ht)
    simp only [submonoidEquivEmbedding_apply, map_one, mul_one, Module.End.one_eq_id, LinearMap.comp_id] at this
    exact this
  right k hk g := by
    have := h 1 (e ⟨k, P.le k hk⟩) g (cls_one e hu ht) (cls_K e hu ht k hk)
    simp only [submonoidEquivEmbedding_apply, map_one, one_mul, Module.End.one_eq_id, LinearMap.id_comp] at this
    exact this
  fin := hf

def heckeOperatorOfKernel (n : ℕ) (a b : FiniteCoefficientModule A Δ) (ψ : 𝒢 → (a.X →ₗ[A] b.X))
    (h : ∀ k k' g, doubleCosetClass e hu k = 1 → doubleCosetClass e hu k' = 1 → ψ (submonoidEquivEmbedding e k * g * submonoidEquivEmbedding e k') = (b.act k).comp ((ψ g).comp (a.act k')))
    (hf : {x : 𝒢 ⧸ P.K | ψ x.out ≠ 0}.Finite) (j : ℕ) :
    (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j →+ (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom b))).X j :=
  haveI := 𝒳.add n
  HeckeOperatorOnCochains.complexPointwiseHom 𝒜 ℬ (kerOp (F := 𝒳.F n) (mkBiKern e hu ht ψ h hf)).toAddMonoidHom (fun γ v => kerOp_rho (mkBiKern e hu ht ψ h hf) γ v) j
end
end HeckeOperatorOnCochains
end Classicality
end
end
