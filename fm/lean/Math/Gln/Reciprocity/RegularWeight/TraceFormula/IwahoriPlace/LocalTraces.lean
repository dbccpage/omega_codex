import Gln.Reciprocity.RegularWeight.TraceFormula.IwahoriPlace.TestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.EvenRankIsobaricSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Signs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.HermitianForms
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.NilpotentPolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriPlaceLocalTraces
variable {E : Type} [Field E] [NumberField E] {w : Pl E}
theorem trace_iwahoriTestFunction_eq_sum_uEigenvalue (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) {N : ℕ} {σ : Rp (GLv (Fin N) w)} (g : σ.Good) : ∃ M : Multiset (Fin N → ℂ),
    (∀ β ∈ M, NonPolarizableAndCovers.HasIwahoriEigenvector σ β) ∧ (∀ α, NonPolarizableAndCovers.HasIwahoriEigenvector σ α → α ∈ M) ∧
    ∀ t, Antitone t → UnitaryTraceFormula.trK σ (IwahoriTestFunctions.AveragedIwahoriIndicator w N t) = (M.map fun β => NonPolarizableAndCovers.refinementEigenvalue w β t).sum :=
  IwahoriTestFunctionTrace.tr_F hO (SimpleTraceFormula.adm_gl g)
theorem loc_box (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) {a b : ℕ} {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1)
    {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)} (g : ρ.Good) (g' : ρ'.Good) : ∃ M : Multiset (Fin (a + b) → ℂ),
    (∀ β ∈ M, ∀ j, β j ≠ 0) ∧ (∀ α β, NonPolarizableAndCovers.HasIwahoriEigenvector ρ α → NonPolarizableAndCovers.HasIwahoriEigenvector ρ' β → RefinementConcatenation.cat μ w α β ∈ M) ∧
    ∀ t, Antitone t → UnitaryTraceFormula.trK ρ (fun x => UnitaryTraceFormula.trK ρ' fun y => UnitaryTraceFormula.leviTransfer μ (IwahoriTestFunctions.AveragedIwahoriIndicator w (a + b) t) x y) =
      (M.map fun β => NonPolarizableAndCovers.refinementEigenvalue w β t).sum := by
  obtain ⟨M, h1, h2, h3⟩ := IwahoriTestFunctionTrace.tr_F (w := w) hO (UnitaryTraceFormula.IndicatorTracePositivity.admissible_VR (μ := μ) hO hμ g g')
  refine ⟨M, fun β hβ => (h1 β hβ).1, fun α β hα hβ => h2 _ (RefinementConcatenation.induced_hasIwahoriEigenvector_concat hO hμ g g' hα hβ), fun t ht => ?_⟩
  rw [UnitaryTraceFormula.IndicatorTracePositivity.vD hO hμ g g' (IwahoriTestFunctions.cj_Ft hO t).1 (IwahoriTestFunctions.biInv_Km_Ft hO t) (IwahoriTestFunctions.cj_Ft hO t).2, h3 t ht]
section pp
variable (w) (N : ℕ)
def IsPositiveExponentialSum (v : ℕ → (Fin N → ℤ) → ℂ) : Prop := ∃ (ι : Type) (s : Finset ι) (r : ι → ℝ) (Z : ι → Multiset ℂ)
  (B : ι → Multiset (Fin N → ℂ)), (∀ i ∈ s, 0 ≤ r i ∧ 0 ∉ Z i ∧ ∀ β ∈ B i, ∀ j, β j ≠ 0) ∧
  ∀ k t, Antitone t → v k t = ∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum * ((B i).map fun β => NonPolarizableAndCovers.refinementEigenvalue w β t).sum
def HasNonvanishingRefinementTerm (γ : Fin N → ℂ) (v : ℕ → (Fin N → ℤ) → ℂ) : Prop := ∃ (ι : Type) (s : Finset ι) (r : ι → ℝ) (Z : ι → Multiset ℂ)
  (B : ι → Multiset (Fin N → ℂ)), (∀ i ∈ s, 0 ≤ r i ∧ 0 ∉ Z i ∧ ∀ β ∈ B i, ∀ j, β j ≠ 0) ∧
  (∀ k t, Antitone t → v k t = ∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum * ((B i).map fun β => NonPolarizableAndCovers.refinementEigenvalue w β t).sum) ∧
  ∃ i ∈ s, r i ≠ 0 ∧ Z i ≠ 0 ∧ γ ∈ B i
variable {w N}
theorem HasNonvanishingRefinementTerm.pp {γ v} (h : HasNonvanishingRefinementTerm w N γ v) : IsPositiveExponentialSum w N v := by
  obtain ⟨ι, s, r, Z, B, a, b, -⟩ := h
  exact ⟨ι, s, r, Z, B, a, b⟩
theorem IsPositiveExponentialSum.zero : IsPositiveExponentialSum w N fun _ _ => 0 :=
  ⟨Empty, ∅, fun _ => 0, fun _ => 0, fun _ => 0, by simp, by simp⟩
theorem IsPositiveExponentialSum.smul {v} (h : IsPositiveExponentialSum w N v) {c : ℝ} (hc : 0 ≤ c) : IsPositiveExponentialSum w N fun k t => (c : ℂ) * v k t := by
  obtain ⟨ι, s, r, Z, B, a, b⟩ := h
  refine ⟨ι, s, fun i => c * r i, Z, B, fun i hi => ⟨mul_nonneg hc (a i hi).1, (a i hi).2⟩, fun k t ht => ?_⟩
  beta_reduce
  rw [b k t ht, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring
theorem HasNonvanishingRefinementTerm.smul {γ v} (h : HasNonvanishingRefinementTerm w N γ v) {c : ℝ} (hc : 0 < c) : HasNonvanishingRefinementTerm w N γ fun k t => (c : ℂ) * v k t := by
  obtain ⟨ι, s, r, Z, B, a, b, i, hi, r0, z0, g0⟩ := h
  refine ⟨ι, s, fun i => c * r i, Z, B, fun i hi => ⟨mul_nonneg hc.le (a i hi).1, (a i hi).2⟩, fun k t ht => ?_,
    i, hi, mul_ne_zero hc.ne' r0, z0, g0⟩
  beta_reduce
  rw [b k t ht, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring
theorem HasNonvanishingRefinementTerm.add {γ v v'} (h : HasNonvanishingRefinementTerm w N γ v) (h' : IsPositiveExponentialSum w N v') : HasNonvanishingRefinementTerm w N γ fun k t => v k t + v' k t := by
  obtain ⟨ι, s, r, Z, B, a, b, i, hi, r0, z0, g0⟩ := h
  obtain ⟨ι', s', r', Z', B', a', b'⟩ := h'
  refine ⟨ι ⊕ ι', s.disjSum s', Sum.elim r r', Sum.elim Z Z', Sum.elim B B', ?_, fun k t ht => ?_,
    Sum.inl i, by simpa using hi, r0, z0, g0⟩
  · rintro (x | x) hx
    · exact a x (by simpa using hx)
    · exact a' x (by simpa using hx)
  · beta_reduce
    rw [Finset.sum_disjSum, b k t ht, b' k t ht]
    rfl
theorem IsPositiveExponentialSum.add {v v'} (h : IsPositiveExponentialSum w N v) (h' : IsPositiveExponentialSum w N v') : IsPositiveExponentialSum w N fun k t => v k t + v' k t := by
  obtain ⟨ι, s, r, Z, B, a, b⟩ := h
  obtain ⟨ι', s', r', Z', B', a', b'⟩ := h'
  refine ⟨ι ⊕ ι', s.disjSum s', Sum.elim r r', Sum.elim Z Z', Sum.elim B B', ?_, fun k t ht => ?_⟩
  · rintro (x | x) hx
    · exact a x (by simpa using hx)
    · exact a' x (by simpa using hx)
  · beta_reduce
    rw [Finset.sum_disjSum, b k t ht, b' k t ht]
    rfl
theorem IsPositiveExponentialSum.sum {J : Type} (s : Finset J) (v : J → ℕ → (Fin N → ℤ) → ℂ) (h : ∀ j ∈ s, IsPositiveExponentialSum w N (v j)) :
    IsPositiveExponentialSum w N fun k t => ∑ j ∈ s, v j k t := by
  induction s using Finset.induction_on with
  | empty => simpa using IsPositiveExponentialSum.zero
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert ha] using this
end pp
end EichlerShimuraIwahori.IwahoriPlaceLocalTraces
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.ExponentialSumRegrouping
open EichlerShimuraIwahori.IwahoriPlaceLocalTraces
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
theorem sum_cnt {U M : Multiset (Fin N → ℂ)} (f : (Fin N → ℂ) → ℂ) (l : M ≤ U) :
    (M.map f).sum = ∑ β ∈ U.toFinset, (M.count β : ℂ) * f β := by
  rw [Finset.sum_multiset_map_count, Finset.sum_subset (Multiset.toFinset_subset.2 (Multiset.subset_of_le l))
    fun β _ e => by simp [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 e)]]
  simp
theorem regroup {ι : Type} (s : Finset ι) (y : ι → ℂ) (B : ι → Multiset (Fin N → ℂ)) {U : Multiset (Fin N → ℂ)}
    (l : ∀ i ∈ s, B i ≤ U) (f : (Fin N → ℂ) → ℂ) :
    ∑ i ∈ s, y i * ((B i).map f).sum = ∑ β ∈ U.toFinset, (∑ i ∈ s, y i * ((B i).count β : ℂ)) * f β := by
  rw [Finset.sum_congr rfl fun i hi => by rw [sum_cnt f (l i hi), Finset.mul_sum], Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
theorem fin2 (hP : ∀ (ι : Type) (s : Finset ι) (r : ι → ℝ) (Z : ι → Multiset ℂ), (∀ i ∈ s, 0 ≤ r i ∧ 0 ∉ Z i) →
    (∀ k : ℕ, ∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0) → ∀ i ∈ s, r i = 0 ∨ Z i = 0)
    {γ : Fin N → ℂ} {v : ℕ → (Fin N → ℤ) → ℂ} (h : HasNonvanishingRefinementTerm w N γ v) {J : Type} (s' : Finset J) (x : J → ℕ → ℂ)
    (B' : J → Multiset (Fin N → ℂ)) (h0 : ∀ j ∈ s', ∀ β ∈ B' j, ∀ i, β i ≠ 0) (hγ : ∀ j ∈ s', γ ∉ B' j)
    (he : ∀ k t, Antitone t → v k t = ∑ j ∈ s', x j k * ((B' j).map fun β => NonPolarizableAndCovers.refinementEigenvalue w β t).sum) : False := by
  obtain ⟨ι, s, r, Z, B, a, b, i₀, hi₀, r0, z0, g0⟩ := h
  set U := (∑ i ∈ s, B i) + ∑ j ∈ s', B' j with hU
  have l1 : ∀ i ∈ s, B i ≤ U := fun i hi =>
    le_trans (Finset.single_le_sum (f := B) (fun _ _ => Multiset.zero_le _) hi) le_self_add
  have l2 : ∀ j ∈ s', B' j ≤ U := fun j hj =>
    le_trans (Finset.single_le_sum (f := B') (fun _ _ => Multiset.zero_le _) hj) le_add_self
  have nz : ∀ β ∈ U, ∀ i, β i ≠ 0 := fun β hβ => by
    rcases Multiset.mem_add.1 hβ with e | e
    · obtain ⟨i, hi, e⟩ := Multiset.mem_sum.1 e
      exact (a i hi).2.2 β e
    · obtain ⟨j, hj, e⟩ := Multiset.mem_sum.1 e
      exact h0 j hj β e
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w)
  have inj : Function.Injective fun (β : Fin N → ℂ) (_ : Unit) => β := fun a b e => congrFun e ()
  have key : ∀ k, ∑ i ∈ s, ((r i * (B i).count γ : ℝ) : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0 := by
    intro k
    let c : (Fin N → ℂ) → ℂ := fun β => (∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum * ((B i).count β : ℂ)) -
      ∑ j ∈ s', x j k * ((B' j).count β : ℂ)
    have hc : ∀ t : Fin N → ℤ, Antitone t → ∑ β ∈ U.toFinset, c β * NonPolarizableAndCovers.refinementEigenvalue w β t = 0 := fun t ht => by
      have e := (b k t ht).symm.trans (he k t ht)
      rw [regroup s (fun i => (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum) B l1, regroup s' (fun j => x j k) B' l2] at e
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
      rw [← e]
      exact Finset.sum_congr rfl fun β _ => by simp only [c, sub_mul]
    have := SimpleTraceFormula.cone Unit N (U.toFinset.image fun β _ => β) (fun α => c (α ()))
      (fun α hα u => by
        obtain ⟨β, hb, rfl⟩ := Finset.mem_image.1 hα
        exact nz β (Multiset.mem_toFinset.1 hb)) fun a' ha' => by
        rw [Finset.sum_image inj.injOn]
        have e := hc (a' ()) (ha' ()).antitone
        simp only [NonPolarizableAndCovers.refinementEigenvalue] at e
        simp only [Finset.univ_unique, Finset.prod_singleton]
        have P0 : (SymplecticTransfer.qv w : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB N i * (a' () i : ℂ)) ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero q0]; exact Complex.exp_ne_zero _
        refine mul_left_cancel₀ P0 ?_
        rw [mul_zero, Finset.mul_sum, ← e]
        exact Finset.sum_congr rfl fun β _ => by ring
    have cγ := this (fun _ => γ) (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2
      (Multiset.mem_of_le (l1 i₀ hi₀) g0)))
    simp only [c] at cγ
    rw [Finset.sum_eq_zero (s := s') (fun j hj => by rw [Multiset.count_eq_zero.2 (hγ j hj)]; simp), sub_zero] at cγ
    rw [← cγ]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rcases hP ι s (fun i => r i * (B i).count γ) Z (fun i hi => ⟨mul_nonneg (a i hi).1 (Nat.cast_nonneg _), (a i hi).2.1⟩)
    key i₀ hi₀ with e | e
  · exact mul_ne_zero r0 (Nat.cast_ne_zero.2 (Multiset.count_ne_zero.2 g0)) e
  · exact z0 e
end EichlerShimuraIwahori.ExponentialSumRegrouping
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriTestFunctionFamily
open EichlerShimuraIwahori.IwahoriPlaceLocalTraces
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
structure IsIwahoriTestFunctionFamily (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (u : Pl E) (f : ℕ → GLv (Fin N) u → ℂ) (w₁ : Pl E) (m : ℕ)
    (τs : ℕ → (Fin N → ℤ) → ProductTestFunction₅ E N) : Prop where
  fu : ∀ k t, (τs k t).f u = f k
  f1 : ∀ k t, (τs k t).f w₁ = IwahoriTestFunctions.AveragedIwahoriIndicator w₁ N t
  fs : ∀ k t, ∀ w ∈ W.W, w ∈ S → w ≠ u → w ≠ w₁ → (τs k t).f w = ind w N m
  fo : ∀ k t, ∀ w ∈ W.W, w ∉ S → (τs k t).f w = UnitaryTraceFormula.one w N
theorem exists_isIwahoriTestFunctionFamily (hO : LocalOrbitalIntegralBasics) (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (u : Pl E) (hu : u ∈ S) (f : ℕ → GLv (Fin N) u → ℂ)
    (hf : ∀ k, IsCompactConjugationInvariant (f k)) (w₁ : Pl E) (h1 : w₁ ∈ S) (hne : u ≠ w₁) (m : ℕ) : ∃ τs, IsIwahoriTestFunctionFamily W S u f w₁ m τs := by
  let g : ∀ w : Pl E, GLv (Fin N) w → ℂ := fun w => if w ∈ S then ind w N m else UnitaryTraceFormula.one w N
  have hg : ∀ w, IsCompactConjugationInvariant (g w) := fun w => by
    by_cases h : w ∈ S
    · simp only [g, if_pos h]; exact conjInvariant_congruenceIndicator hO N m
    · simp only [g, if_neg h]; exact conjInvariant_unitIndicator hO N
  let G : ℕ → (Fin N → ℤ) → ∀ w : Pl E, GLv (Fin N) w → ℂ := fun k t =>
    Function.update (Function.update g u (f k)) w₁ (IwahoriTestFunctions.AveragedIwahoriIndicator w₁ N t)
  refine ⟨fun k t => ⟨G k t, fun w => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · by_cases h : w = w₁
    · subst h; simp only [G, Function.update_self]; exact IwahoriTestFunctions.cj_Ft hO t
    · simp only [G]; rw [Function.update_of_ne h]
      by_cases h' : w = u
      · subst h'; simp only [Function.update_self]; exact hf k
      · rw [Function.update_of_ne h']; exact hg w
  · have : ∀ᶠ w in Filter.cofinite, w ∉ S := S.finite_toSet.compl_mem_cofinite
    filter_upwards [this] with w hw
    have a1 : w ≠ u := fun e => hw (e ▸ hu)
    have a2 : w ≠ w₁ := fun e => hw (e ▸ h1)
    simp only [G]
    rw [Function.update_of_ne a2, Function.update_of_ne a1]
    simp only [g, if_neg hw]
  · intro k t; show G k t u = f k
    simp only [G]; rw [Function.update_of_ne hne, Function.update_self]
  · intro k t; show G k t w₁ = _
    simp only [G, Function.update_self]
  · intro k t w _ hw e1 e2
    show G k t w = _
    simp only [G]; rw [Function.update_of_ne e2, Function.update_of_ne e1]; simp only [g, if_pos hw]
  · intro k t w _ hw
    have a1 : w ≠ u := fun e => hw (e ▸ hu)
    have a2 : w ≠ w₁ := fun e => hw (e ▸ h1)
    show G k t w = _
    simp only [G]; rw [Function.update_of_ne a2, Function.update_of_ne a1]; simp only [g, if_neg hw]
end EichlerShimuraIwahori.IwahoriTestFunctionFamily
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.TraceFormulaLocalTerms
open EichlerShimuraIwahori.IwahoriPlaceLocalTraces EichlerShimuraIwahori.IwahoriTestFunctionFamily
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
structure TermLocalTraceData (X : SpectralExpansionFamily E N) (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (u : Pl E) (f : ℕ → GLv (Fin N) u → ℂ) (m : ℕ)
    (w₁ : Pl E) (i : X.ι) (c : ℂ) (r : Pl E → ℂ) (Z : Multiset ℂ) (M : Multiset (Fin N → ℂ)) : Prop where
  ce : X.c i = c
  one : ∀ w ∈ W.W, w ∉ S → X.θ i w (UnitaryTraceFormula.one w N) = 1
  re : ∀ w ∈ W.W, w ∈ S → w ≠ u → w ≠ w₁ → X.θ i w (ind w N m) = r w
  ze : ∀ k, X.θ i u (f k) = (Z.map (· ^ (k + 1))).sum
  m0 : ∀ β ∈ M, ∀ j, β j ≠ 0
  me : ∀ t, Antitone t → X.θ i w₁ (IwahoriTestFunctions.AveragedIwahoriIndicator w₁ N t) = (M.map fun β => NonPolarizableAndCovers.refinementEigenvalue w₁ β t).sum
def TermLocalTraceDataWithSigns (X : SpectralExpansionFamily E N) (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (u : Pl E) (f : ℕ → GLv (Fin N) u → ℂ) (m : ℕ)
    (w₁ : Pl E) (i : X.ι) (c : ℝ) (r : Pl E → ℝ) (Z : Multiset ℂ) (M : Multiset (Fin N → ℂ)) : Prop :=
  TermLocalTraceData X W S u f m w₁ i c (fun w => r w) Z M ∧ 0 ≤ c ∧ (∀ w ∈ W.W, w ∈ S → w ≠ u → w ≠ w₁ → 0 ≤ r w) ∧ 0 ∉ Z
variable {W : UnitaryTraceComparison.Half E} {S : Finset (Pl E)} {u : Pl E} {f : ℕ → GLv (Fin N) u → ℂ} {w₁ : Pl E} {m : ℕ}
  {τs : ℕ → (Fin N → ℤ) → ProductTestFunction₅ E N} {R : Finset (Pl E)}
abbrev RemainingPlaces (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (u w₁ : Pl E) : Finset (Pl E) := ((S.filter (· ∈ W.W)).erase u).erase w₁
theorem term_eq2 {X : SpectralExpansionFamily E N} (Fm : IsIwahoriTestFunctionFamily W S u f w₁ m τs) (hu : u ∈ S) (huW : u ∈ W.W) (h1 : w₁ ∈ S) (h1W : w₁ ∈ W.W)
    (hne : u ≠ w₁) {i : X.ι} {c r Z M} (L : TermLocalTraceData X W S u f m w₁ i c r Z M) (k t) (ht : Antitone t) :
    X.c i * X.tm W i (τs k t) = (c * ∏ w ∈ RemainingPlaces W S u w₁, r w) * (Z.map (· ^ (k + 1))).sum *
      (M.map fun β => NonPolarizableAndCovers.refinementEigenvalue w₁ β t).sum := by
  rw [expansionTerm_eq_prod_filter (S := S) X i (τs k t) fun w a b => by rw [Fm.fo k t w a b]; exact L.one w a b,
    ← Finset.mul_prod_erase _ _ (Finset.mem_filter.2 ⟨hu, huW⟩),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_filter.2 ⟨h1, h1W⟩⟩),
    Fm.fu, Fm.f1, L.ze, L.me t ht, L.ce, Finset.prod_congr rfl (g := r) fun w hw => by
      obtain ⟨a1, hw⟩ := Finset.mem_erase.1 hw
      obtain ⟨a2, hw⟩ := Finset.mem_erase.1 hw
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hw
      rw [Fm.fs k t w b2 b1 a2 a1, L.re w b2 b1 a2 a1]]
  ring
theorem finsum_terms_eq_sum_iwahoriTestFamily (hO : LocalOrbitalIntegralBasics) {X : SpectralExpansionFamily E N} (hX : X.Ok W R) (Fm : IsIwahoriTestFunctionFamily W S u f w₁ m τs) (hu : u ∈ S) (h1 : w₁ ∈ S)
    (hf : ∀ k, SimpleTraceFormula.BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k)) (T : Set X.ι) (h1' : ∀ i ∈ T, ∀ w ∈ W.W, w ∉ S → X.θ i w (UnitaryTraceFormula.one w N) = 1) :
    ∃ s0 : Finset X.ι, (↑s0 ⊆ T) ∧ ∀ s : Finset X.ι, s0 ⊆ s → (↑s ⊆ T) → ∀ k t,
      ∑ᶠ i ∈ T, X.c i * X.tm W i (τs k t) = ∑ i ∈ s, X.c i * X.tm W i (τs k t) := by
  let m' : Pl E → ℕ := fun w => if w = u ∨ w = w₁ then 1 else if w ∈ S then m else 0
  have hm : ∀ᶠ w in Filter.cofinite, m' w = 0 := by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with w hw
    have hw' : w ∉ S := hw
    have : ¬ (w = u ∨ w = w₁) := by rintro (e | e) <;> subst e <;> contradiction
    simp [m', this, hw']
  have hF := hX.fin m' hm
  have hB : ∀ k t, ∀ w ∈ W.W, SimpleTraceFormula.BiInv (PrincipalCongruenceSubgroup₆ w N (m' w)) ((τs k t).f w) := fun k t w hw => by
    by_cases e : w = u
    · subst e
      simp only [m', true_or, if_true]; rw [Fm.fu]; exact hf k
    · by_cases e1 : w = w₁
      · subst e1
        simp only [m', or_true, if_true]; rw [Fm.f1]; exact IwahoriTestFunctions.biInv_Km_Ft hO t
      · have ne : ¬ (w = u ∨ w = w₁) := by rintro (x | x) <;> contradiction
        by_cases s : w ∈ S
        · simp only [m', if_neg ne, if_pos s]; rw [Fm.fs k t w hw s e e1]; exact biInvariant_congruenceIndicator N m
        · simp only [m', if_neg ne, if_neg s]; rw [Fm.fo k t w hw s]; exact one_bi hO N
  refine ⟨(hF.toFinset).filter (· ∈ T), fun i hi => (Finset.mem_filter.1 hi).2, fun s h0 hs k t => ?_⟩
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext i
  simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨h0 (Finset.mem_filter.2 ⟨hF.mem_toFinset.2 ?_, a⟩), b⟩
    have c0 := left_ne_zero_of_mul b
    have t0 := right_ne_zero_of_mul b
    rw [expansionTerm_eq_prod_filter (S := S) X i (τs k t) (fun w a' b' => by rw [Fm.fo k t w a' b']; exact h1' i a w a' b')] at t0
    refine ⟨c0, fun w hw => ⟨(τs k t).f w, (τs k t).cj w, hB k t w hw, ?_⟩⟩
    by_cases s' : w ∈ S
    · exact (Finset.prod_ne_zero_iff.1 t0) w (Finset.mem_filter.2 ⟨s', hw⟩)
    · rw [Fm.fo k t w hw s', h1' i a w hw s']; exact one_ne_zero
  · rintro ⟨a, b⟩; exact ⟨hs a, b⟩
end EichlerShimuraIwahori.TraceFormulaLocalTerms
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.TraceFormulaExponentialSums
open EichlerShimuraIwahori.IwahoriPlaceLocalTraces EichlerShimuraIwahori.IwahoriTestFunctionFamily EichlerShimuraIwahori.TraceFormulaLocalTerms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
variable {W : UnitaryTraceComparison.Half E} {S : Finset (Pl E)} {u : Pl E} {f : ℕ → GLv (Fin N) u → ℂ} {w₁ : Pl E} {m : ℕ}
  {τs : ℕ → (Fin N → ℤ) → ProductTestFunction₅ E N} {R : Finset (Pl E)}
theorem exponentialSum_all2 (hO : LocalOrbitalIntegralBasics) {X : SpectralExpansionFamily E N} (hX : X.Ok W R) (Fm : IsIwahoriTestFunctionFamily W S u f w₁ m τs) (hu : u ∈ S) (huW : u ∈ W.W)
    (h1 : w₁ ∈ S) (h1W : w₁ ∈ W.W) (hne : u ≠ w₁) (hf : ∀ k, SimpleTraceFormula.BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k)) (T : Set X.ι)
    (hL : ∀ i ∈ T, ∃ c r Z M, TermLocalTraceDataWithSigns X W S u f m w₁ i c r Z M) :
    IsPositiveExponentialSum w₁ N fun k t => ∑ᶠ i ∈ T, X.c i * X.tm W i (τs k t) := by
  choose! cc rr ZZ MM hL using hL
  obtain ⟨s0, hs0, h⟩ := finsum_terms_eq_sum_iwahoriTestFamily hO hX Fm hu h1 hf T fun i hi => (hL i hi).1.one
  refine ⟨X.ι, s0, fun i => cc i * ∏ w ∈ RemainingPlaces W S u w₁, rr i w, ZZ, MM, fun i hi =>
    ⟨mul_nonneg (hL i (hs0 hi)).2.1 (Finset.prod_nonneg fun w hw => ?_), (hL i (hs0 hi)).2.2.2,
      (hL i (hs0 hi)).1.m0⟩, fun k t ht => ?_⟩
  · obtain ⟨a1, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨a2, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hw
    exact (hL i (hs0 hi)).2.2.1 w b2 b1 a2 a1
  · refine (h s0 subset_rfl hs0 k t).trans (Finset.sum_congr rfl fun i hi => ?_)
    rw [term_eq2 Fm hu huW h1 h1W hne (hL i (hs0 hi)).1 k t ht]
    push_cast; ring
theorem ps_all2 (hO : LocalOrbitalIntegralBasics) {X : SpectralExpansionFamily E N} (hX : X.Ok W R) (Fm : IsIwahoriTestFunctionFamily W S u f w₁ m τs) (hu : u ∈ S) (huW : u ∈ W.W)
    (h1 : w₁ ∈ S) (h1W : w₁ ∈ W.W) (hne : u ≠ w₁) (hf : ∀ k, SimpleTraceFormula.BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k)) (T : Set X.ι)
    (i₀ : X.ι) (h₀ : i₀ ∈ T) (γ : Fin N → ℂ)
    (hL : ∀ i ∈ T, ∃ c r Z M, TermLocalTraceDataWithSigns X W S u f m w₁ i c r Z M ∧
      (i = i₀ → c ≠ 0 ∧ (∀ w ∈ W.W, w ∈ S → w ≠ u → w ≠ w₁ → r w ≠ 0) ∧ Z ≠ 0 ∧ γ ∈ M)) :
    HasNonvanishingRefinementTerm w₁ N γ fun k t => ∑ᶠ i ∈ T, X.c i * X.tm W i (τs k t) := by
  choose! cc rr ZZ MM hL hQ using hL
  obtain ⟨s0, hs0, h⟩ := finsum_terms_eq_sum_iwahoriTestFamily hO hX Fm hu h1 hf T fun i hi => (hL i hi).1.one
  have hs : (↑(insert i₀ s0) : Set X.ι) ⊆ T := fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | e
    · exact h₀
    · exact hs0 e
  refine ⟨X.ι, insert i₀ s0, fun i => cc i * ∏ w ∈ RemainingPlaces W S u w₁, rr i w, ZZ, MM, fun i hi =>
    ⟨mul_nonneg (hL i (hs hi)).2.1 (Finset.prod_nonneg fun w hw => ?_), (hL i (hs hi)).2.2.2,
      (hL i (hs hi)).1.m0⟩, fun k t ht => ?_, i₀, Finset.mem_insert_self _ _, ?_, (hQ i₀ h₀ rfl).2.2.1,
      (hQ i₀ h₀ rfl).2.2.2⟩
  · obtain ⟨a1, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨a2, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hw
    exact (hL i (hs hi)).2.2.1 w b2 b1 a2 a1
  · refine (h _ (Finset.subset_insert _ _) hs k t).trans (Finset.sum_congr rfl fun i hi => ?_)
    rw [term_eq2 Fm hu huW h1 h1W hne (hL i (hs hi)).1 k t ht]
    push_cast; ring
  · refine mul_ne_zero (hQ i₀ h₀ rfl).1 (Finset.prod_ne_zero_iff.2 fun w hw => ?_)
    obtain ⟨a1, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨a2, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hw
    exact (hQ i₀ h₀ rfl).2.1 w b2 b1 a2 a1
theorem finsum_terms_eq_sum_uEigenvalue (hO : LocalOrbitalIntegralBasics) {X : SpectralExpansionFamily E N} (hX : X.Ok W R) (Fm : IsIwahoriTestFunctionFamily W S u f w₁ m τs) (hu : u ∈ S) (huW : u ∈ W.W)
    (h1 : w₁ ∈ S) (h1W : w₁ ∈ W.W) (hne : u ≠ w₁) (hf : ∀ k, SimpleTraceFormula.BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k)) (T : Set X.ι)
    (γ : Fin N → ℂ) (hL : ∀ i ∈ T, ∃ c r Z M, TermLocalTraceData X W S u f m w₁ i c r Z M ∧ γ ∉ M) :
    ∃ (J : Type) (s' : Finset J) (x : J → ℕ → ℂ) (B' : J → Multiset (Fin N → ℂ)),
      (∀ j ∈ s', ∀ β ∈ B' j, ∀ i, β i ≠ 0) ∧ (∀ j ∈ s', γ ∉ B' j) ∧ ∀ k t, Antitone t →
        ∑ᶠ i ∈ T, X.c i * X.tm W i (τs k t) = ∑ j ∈ s', x j k * ((B' j).map fun β => NonPolarizableAndCovers.refinementEigenvalue w₁ β t).sum := by
  choose! cc rr ZZ MM hL hγ using hL
  obtain ⟨s0, hs0, h⟩ := finsum_terms_eq_sum_iwahoriTestFamily hO hX Fm hu h1 hf T fun i hi => (hL i hi).one
  refine ⟨X.ι, s0, fun i k => cc i * (∏ w ∈ RemainingPlaces W S u w₁, rr i w) * ((ZZ i).map (· ^ (k + 1))).sum, MM,
    fun i hi => (hL i (hs0 hi)).m0, fun i hi => hγ i (hs0 hi), fun k t ht => ?_⟩
  refine (h s0 subset_rfl hs0 k t).trans (Finset.sum_congr rfl fun i hi => ?_)
  rw [term_eq2 Fm hu huW h1 h1W hne (hL i (hs0 hi)) k t ht]
end EichlerShimuraIwahori.TraceFormulaExponentialSums
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriPacketTraces
open EichlerShimuraIwahori.IwahoriPlaceLocalTraces EichlerShimuraIwahori.IwahoriTestFunctionFamily EichlerShimuraIwahori.TraceFormulaLocalTerms EichlerShimuraIwahori.TraceFormulaExponentialSums
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {W : UnitaryTraceComparison.Half E} {μ : AutomorphicRepresentationsGL.Hecke E} {R : Finset (Pl E)}
theorem repIso_symm₂ {N : ℕ} {w : Pl E} {ρ ρ' : Rp (GLv (Fin N) w)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun g y => e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])⟩
theorem hasIwahoriEigenvector_component_of_cusp_form (hIL : NonPolarizableAndCovers.IwahoriRefinements) {n : ℕ} {p : WeightExpansionData W μ R n} {P : Cusp E (Fin (n + 1))} {i}
    (hi : ∀ w ∈ W.W, AutomorphicRepresentationsGL.IsIsomorphicRep (p.σ i w) (P.loc w)) {w : Pl E} (hw : w ∈ W.W) {α} (hα : NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w) α) :
    NonPolarizableAndCovers.HasIwahoriEigenvector (p.σ i w) α :=
  ((hIL E w (n + 1) (P.loc w) (Nat.succ_pos n) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good P w)).2.2 α hα).2.2 _ (repIso_symm₂ (hi w hw))
theorem isobaricSum_ps2 (h : SpectralInputs) (hU : Up) (hD : Down) (hIL : NonPolarizableAndCovers.IwahoriRefinements) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) (hUn : UnitaryLift.Unr E)
    {m₁ m₂ : ℕ} (pa : WeightExpansionData W μ R m₁) (pb : WeightExpansionData W μ R m₂) (hba : IsLargeCMField E (m₁ + 1)) (hbb : IsLargeCMField E (m₂ + 1))
    {Pa : Cusp E (Fin (m₁ + 1))} {Pb : Cusp E (Fin (m₂ + 1))}
    (Ca : Coh pa.l.a Pa) (Sa : SphIn Pa) (Cb : Coh pb.l.a Pb) (Sb : SphIn Pb) {S : Finset (Pl E)} {u w₁ : Pl E} {lam}
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (h1 : w₁ ∈ S) (h1W : w₁ ∈ W.W) (hne : u ≠ w₁) (h1R : w₁ ∉ R)
    (sph : ∀ w ∈ W.W, w ∉ S → (Pa.loc w).Sph ∧ (Pb.loc w).Sph)
    (su : (Pa.loc u).Sph ∧ (Pb.loc u).Sph)
    (hl : ∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (AutomorphicTensorProduct.sat (Pa.loc w)) (AutomorphicTensorProduct.sat (Pb.loc w)))
    (Hc : ∀ lA lB A B, IsIsobaricOfWeightAndSatakeSystem W (wt pa.l) lA A → IsIsobaricOfWeightAndSatakeSystem W (wt pb.l) lB B →
      (∀ᶠ w in Filter.cofinite, w ∈ W.W → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (lA w) (lB w)) →
      A = {AutomorphicTensorProduct.cf Pa (Nat.succ_pos m₁)} ∧ B = {AutomorphicTensorProduct.cf Pb (Nat.succ_pos m₂)})
    {f : ℕ → GLv (Fin (m₁ + 1 + (m₂ + 1))) u → ℂ} (hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ SimpleTraceFormula.BiInv (PrincipalCongruenceSubgroup₆ u _ 1) (f k))
    (hZ : ∀ (ρ : Rp (GLv (Fin (m₁ + 1)) u)) (ρ' : Rp (GLv (Fin (m₂ + 1)) u)), ρ.Good → ρ'.Good → ∃ Z : Multiset ℂ, 0 ∉ Z ∧
      (ρ.Sph → ρ'.Sph → Z ≠ 0) ∧ ∀ k, trK ρ (fun x => trK ρ' fun y => leviTransfer μ (f k) x y) = (Z.map (· ^ (k + 1))).sum)
    {α : Fin (m₁ + 1) → ℂ} {β : Fin (m₂ + 1) → ℂ} (hα : NonPolarizableAndCovers.HasIwahoriEigenvector (Pa.loc w₁) α) (hβ : NonPolarizableAndCovers.HasIwahoriEigenvector (Pb.loc w₁) β) :
    ∃ m₀, ∀ m ≥ m₀, ∀ τs, IsIwahoriTestFunctionFamily W S u f w₁ m τs →
      HasNonvanishingRefinementTerm w₁ (m₁ + 1 + (m₂ + 1)) (RefinementConcatenation.cat μ w₁ α β) fun k t => (SpectralExpansionFamily.box μ pa.X pb.X).part W S lam (τs k t) := by
  have hLR : LR E := lr_of h
  have hI := h
  obtain ⟨h0, hl0, hTr, hSe, hBo, hHc, hEu, hL, hIn, hPo, -, -, -, -, -, -, -, -, hSm, hTw, -⟩ := h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have B1 := hBo h0 hl0 hHc hTr hSe hEu E hUn (m₁ + 1) (m₂ + 1) W R μ pa.X pb.X hR pa.ok pb.ok
  have B2 := hBo h0 hl0 hHc hTr hSe hEu E hUn (m₁ + 1) (m₂ + 1) W R μ pa.H pb.H hR pa.twistedExpansion_admissible pb.twistedExpansion_admissible
  have hcof : ∀ᶠ w in Filter.cofinite, w ∉ S := S.finite_toSet.compl_mem_cofinite
  have nA := not_isNoncuspidalSystem_of_cuspidal hSm (isUnitaryCongruentIsobaric_singleton (p := pa) hTw Ca) (isIsobaricOfWeightAndSatakeSystem_singleton (p := pa) (W := W) hTw Ca)
  have nB := not_isNoncuspidalSystem_of_cuspidal hSm (isUnitaryCongruentIsobaric_singleton (p := pb) hTw Cb) (isIsobaricOfWeightAndSatakeSystem_singleton (p := pb) (W := W) hTw Cb)
  have eA : ∀ g, IsRegularUnitOutside W S u g → pa.X.part W S (fun w => AutomorphicTensorProduct.sat (Pa.loc w)) g = pa.H.part W S (fun w => AutomorphicTensorProduct.sat (Pa.loc w)) g :=
    fun g hg => by
      have := (pa.key S u _ g hRS hu huW hg).2 (Or.inl nA)
      rw [WeightExpansionData.H_part]; show _ = (1 / 2) * (auxiliaryDatum pa.ι (fun i => (pa.c i : ℂ)) pa.σ).part W S _ g
      rw [this]; ring
  have eB : ∀ g, IsRegularUnitOutside W S u g → pb.X.part W S (fun w => AutomorphicTensorProduct.sat (Pb.loc w)) g = pb.H.part W S (fun w => AutomorphicTensorProduct.sat (Pb.loc w)) g :=
    fun g hg => by
      have := (pb.key S u _ g hRS hu huW hg).2 (Or.inl nB)
      rw [WeightExpansionData.H_part]; show _ = (1 / 2) * (auxiliaryDatum pb.ι (fun i => (pb.c i : ℂ)) pb.σ).part W S _ g
      rw [this]; ring
  have uq : ∀ lA' lB' g g', IsRegularUnitOutside W S u g → IsRegularUnitOutside W S u g' → pa.X.part W S lA' g ≠ 0 → pb.X.part W S lB' g' ≠ 0 →
      (∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (lA' w) (lB' w)) →
      ∀ w ∈ W.W, w ∉ S → lA' w = AutomorphicTensorProduct.sat (Pa.loc w) ∧ lB' w = AutomorphicTensorProduct.sat (Pb.loc w) := fun lA' lB' g g' hg hg' x y e => by
    obtain ⟨A, hA⟩ := (pa.key S u lA' g hRS hu huW hg).1 x
    obtain ⟨B, hB⟩ := (pb.key S u lB' g' hRS hu huW hg').1 y
    obtain ⟨rfl, rfl⟩ := Hc lA' lB' A B hA hB (by
      filter_upwards [hcof] with w a b
      exact e w b a)
    intro w a b
    exact ⟨lam_eq hLR hU hTw hSm hba Ca hRS hu huW hg x hA w a b, lam_eq hLR hU hTw hSm hbb Cb hRS hu huW hg' y hB w a b⟩
  obtain ⟨ia, hia⟩ := ex_idx (W := W) (p := pa) hD hba Ca Sa
  obtain ⟨ib, hib⟩ := ex_idx (W := W) (p := pb) hD hbb Cb Sb
  choose m₀ hm₀ using fun w : Pl E => (hPo hO hTr hL).1 E w (m₁ + 1) (m₂ + 1) μ (Nat.succ_pos _) (Nat.succ_pos _)
  have fa : ∀ w, ∃ ℓ, w ∈ W.W → AutomorphicRepresentationsGL.Fixes (pa.σ ia w) (PrincipalCongruenceSubgroup₆ w _ ℓ) := fun w => by
    by_cases hw : w ∈ W.W
    · obtain ⟨ℓ, e⟩ := (hL hO hl0 E _ w (Nat.succ_pos m₁) _ (weightExpansionData_local_good pa ia hw)).2.2.2.2.2.1
      exact ⟨ℓ, fun _ => e⟩
    · exact ⟨0, fun e => absurd e hw⟩
  have fb : ∀ w, ∃ ℓ, w ∈ W.W → AutomorphicRepresentationsGL.Fixes (pb.σ ib w) (PrincipalCongruenceSubgroup₆ w _ ℓ) := fun w => by
    by_cases hw : w ∈ W.W
    · obtain ⟨ℓ, e⟩ := (hL hO hl0 E _ w (Nat.succ_pos m₂) _ (weightExpansionData_local_good pb ib hw)).2.2.2.2.2.1
      exact ⟨ℓ, fun _ => e⟩
    · exact ⟨0, fun e => absurd e hw⟩
  choose la hla using fa
  choose lb hlb using fb
  have hμ1 : ∀ x : (Fv E w₁)ˣ, ‖x.val‖ = 1 → μ.loc w₁ x = 1 := hR w₁ h1R
  have αa := hasIwahoriEigenvector_component_of_cusp_form hIL hia h1W hα
  have βb := hasIwahoriEigenvector_component_of_cusp_form hIL hib h1W hβ
  refine ⟨S.sup fun w => m₀ w ⊔ la w ⊔ lb w, fun m hm τs Fm => ?_⟩
  have hle : ∀ w ∈ S, m₀ w ≤ m ∧ la w ≤ m ∧ lb w ≤ m := fun w hw => by
    have := (Finset.le_sup (f := fun w => m₀ w ⊔ la w ⊔ lb w) hw).trans hm
    simp only [sup_le_iff] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hGt : ∀ k t, IsRegularUnitOutside W S u (τs k t) := fun k t => ⟨by rw [Fm.fu]; exact (hf k).1, fun w a b => Fm.fo k t w a b⟩
  have ev := fun k t => (B1.2.2 S u lam (τs k t) hRS hu (hGt k t)).2 pa.H pb.H (fun w => AutomorphicTensorProduct.sat (Pa.loc w))
    (fun w => AutomorphicTensorProduct.sat (Pb.loc w)) pa.twistedExpansion_admissible pb.twistedExpansion_admissible hl uq eA eB
  have OK2 := B2.1
  have key := ps_all2 (τs := τs) hO OK2 Fm hu huW h1 h1W hne (fun k => (hf k).2)
    {p | pa.H.In W S (fun w => AutomorphicTensorProduct.sat (Pa.loc w)) p.1 ∧ pb.H.In W S (fun w => AutomorphicTensorProduct.sat (Pb.loc w)) p.2} (ia, ib)
    ⟨fun w a b => weightExpansionData_parameter_eq_some pa (weightExpansionData_spherical_and_satake_eq hI hia a (sph w a b).1).1 (weightExpansionData_spherical_and_satake_eq hI hia a (sph w a b).1).2,
      fun w a b => weightExpansionData_parameter_eq_some pb (weightExpansionData_spherical_and_satake_eq hI hib a (sph w a b).2).1 (weightExpansionData_spherical_and_satake_eq hI hib a (sph w a b).2).2⟩ (RefinementConcatenation.cat μ w₁ α β) ?_
  · have e : (fun k t => (SpectralExpansionFamily.box μ pa.X pb.X).part W S lam (τs k t)) = _ := funext fun k => funext fun t => ev k t
    rw [e]
    exact key
  rintro p ⟨hp1, hp2⟩
  obtain ⟨ZZ, z0, zs, ze⟩ := hZ (pa.σ p.1 u) (pb.σ p.2 u) (weightExpansionData_local_good pa _ huW) (weightExpansionData_local_good pb _ huW)
  obtain ⟨MM, m0, mc, me⟩ := loc_box hO hμ1 (weightExpansionData_local_good pa p.1 h1W) (weightExpansionData_local_good pb p.2 h1W)
  have rr : ∀ w, ∃ r : ℝ, w ∈ W.W → w ∈ S → 0 ≤ r ∧ (SpectralExpansionFamily.box μ pa.H pb.H).θ p w (ind w _ m) = r ∧ (p = (ia, ib) → r ≠ 0) :=
    fun w => by
    by_cases hw : w ∈ W.W ∧ w ∈ S
    · obtain ⟨r, r0, re, rp⟩ := hm₀ w m (hle w hw.2).1 _ _ (weightExpansionData_local_good pa p.1 hw.1) (weightExpansionData_local_good pb p.2 hw.1)
      refine ⟨r, fun _ _ => ⟨r0, re, fun e => ?_⟩⟩
      subst e
      exact (rp (fix_mono hO (hle w hw.2).2.1 (hla w hw.1)) (fix_mono hO (hle w hw.2).2.2 (hlb w hw.1))).ne'
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hw⟩
  choose r hr using rr
  refine ⟨((pa.c p.1 : ℝ) / 2) * ((pb.c p.2 : ℝ) / 2), r, ZZ, MM, ⟨⟨?_, fun w a b => ?_, fun w a b _ _ => (hr w a b).2.1,
    ze, m0, me⟩, by positivity, fun w a b _ _ => (hr w a b).1, z0⟩, fun e => ?_⟩
  · show ((pa.c p.1 : ℂ) / 2) * ((pb.c p.2 : ℂ) / 2) = _
    push_cast; rfl
  · refine (OK2.sph p w a (fun e => b (hRS e)) (twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (AutomorphicTensorProduct.sat (Pa.loc w)) (AutomorphicTensorProduct.sat (Pb.loc w))) ?_).2.2.1
    simp [SpectralExpansionFamily.box, hp1 w a b, hp2 w a b]
  · subst e
    refine ⟨?_, fun w a b _ _ => (hr w a b).2.2 rfl, zs (weightExpansionData_spherical_and_satake_eq hI hia huW su.1).1 (weightExpansionData_spherical_and_satake_eq hI hib huW su.2).1, mc _ _ αa βb⟩
    have c1 := (pa.g.pos ia).ne'
    have c2 := (pb.g.pos ib).ne'
    positivity
end EichlerShimuraIwahori.IwahoriPacketTraces
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.TraceTermPositivity
open EichlerShimuraIwahori.IwahoriPlaceLocalTraces EichlerShimuraIwahori.IwahoriTestFunctionFamily EichlerShimuraIwahori.IwahoriPacketTraces
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {W : UnitaryTraceComparison.Half E} {μ : AutomorphicRepresentationsGL.Hecke E} {R : Finset (Pl E)}
theorem T_pos2 (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) (hIL : NonPolarizableAndCovers.IwahoriRefinements) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) (hUn : UnitaryLift.Unr E)
    {N m₁ m₂ : ℕ} (e : N = m₁ + 1 + (m₂ + 1)) (hb1 : IsLargeCMField E (m₁ + 1)) (hb2 : IsLargeCMField E (m₂ + 1)) (hBig : Big E N) {L : Wt E N}
    (hL : ∀ i, Antitone (L i))
    {la : AlgebraicWeight₂ (A0 E m₁)} {lb : AlgebraicWeight₂ (A0 E m₂)} {Pa : Cusp E (Fin (m₁ + 1))} {Pb : Cusp E (Fin (m₂ + 1))}
    (Ca : Coh la.a Pa) (Sa : SphIn Pa) (Cb : Coh lb.a Pb) (Sb : SphIn Pb) {S : Finset (Pl E)} {u w₁ : Pl E} {lam}
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (h1 : w₁ ∈ S) (h1W : w₁ ∈ W.W) (hne : u ≠ w₁) (h1R : w₁ ∉ R)
    (sph : ∀ w ∈ W.W, w ∉ S → (Pa.loc w).Sph ∧ (Pb.loc w).Sph)
    (su : (Pa.loc u).Sph ∧ (Pb.loc u).Sph)
    (hl : ∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (AutomorphicTensorProduct.sat (Pa.loc w)) (AutomorphicTensorProduct.sat (Pb.loc w)))
    {S₀ : Finset (Fin N)} (c0 : S₀.card = m₁ + 1) (wa : ∀ i, sub (L i) S₀ (m₁ + 1) = wt la i)
    (wb : ∀ i, sub (L i) S₀ᶜ (m₂ + 1) = wt lb i)
    (hsg : sgS S₀ = 1) (heps : centralSignProduct W μ (m₁ + 1) (m₂ + 1) = 1)
    (Hc : ∀ (Sf : AutomorphicRepresentationsGL.CP E → Finset (Fin N)) lA lB A B, (∀ i, (Sf i).card = m₁ + 1) →
      IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i) (m₁ + 1)) lA A → IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i)ᶜ (m₂ + 1)) lB B →
      (∀ᶠ w in Filter.cofinite, w ∈ W.W → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (lA w) (lB w)) →
      A = {AutomorphicTensorProduct.cf Pa (Nat.succ_pos m₁)} ∧ B = {AutomorphicTensorProduct.cf Pb (Nat.succ_pos m₂)} ∧ ∀ i, Sf i = S₀)
    {f : ℕ → GLv (Fin N) u → ℂ} (hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ SimpleTraceFormula.BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k))
    (hZ : ∀ (ρ : Rp (GLv (Fin (m₁ + 1)) u)) (ρ' : Rp (GLv (Fin (m₂ + 1)) u)), ρ.Good → ρ'.Good → ∃ Z : Multiset ℂ, 0 ∉ Z ∧
      (ρ.Sph → ρ'.Sph → Z ≠ 0) ∧ ∀ k, trK ρ (fun x => trK ρ' fun y => leviTransfer μ (e ▸ f k) x y) = (Z.map (· ^ (k + 1))).sum)
    {α : Fin (m₁ + 1) → ℂ} {β : Fin (m₂ + 1) → ℂ} (hα : NonPolarizableAndCovers.HasIwahoriEigenvector (Pa.loc w₁) α) (hβ : NonPolarizableAndCovers.HasIwahoriEigenvector (Pb.loc w₁) β) :
    ∃ T : SpectralExpansionFamily E N, T.Ok W R ∧ T.Rep W (EndoscopicKappaSum W (m₁ + 1) L) ∧ ∃ m₀, ∀ m ≥ m₀, ∀ τs, IsIwahoriTestFunctionFamily W S u f w₁ m τs →
      HasNonvanishingRefinementTerm w₁ N (e ▸ RefinementConcatenation.cat μ w₁ α β) fun k t => T.part W S lam (τs k t) := by
  subst e
  obtain ⟨pa, pb, T, ha, hb, o, r, p⟩ := mkT (W := W) h hK hm hR hUn hb1 hb2 hBig hL
  refine ⟨T, o, r, ?_⟩
  let j₀ : PositionSets E (m₁ + 1) (m₁ + 1 + (m₂ + 1)) := ⟨fun _ => S₀, Fintype.mem_piFinset.2 fun _ =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, c0⟩⟩
  have wA : wt (pa j₀).l = wt la := (ha j₀).trans (funext wa)
  have wB : wt (pb j₀).l = wt lb := (hb j₀).trans (funext wb)
  have Ca' : Coh (pa j₀).l.a Pa := by rw [a_eq wA]; exact Ca
  have Cb' : Coh (pb j₀).l.a Pb := by rw [a_eq wB]; exact Cb
  obtain ⟨m₀, hm₀⟩ := isobaricSum_ps2 h hU hD hIL hm hR hUn (pa j₀) (pb j₀) hb1 hb2 Ca' Sa Cb' Sb hRS hu huW h1 h1W hne h1R sph su hl
    (fun lA lB A B x y z => by
      rw [ha j₀] at x
      rw [hb j₀] at y
      obtain ⟨a1, a2, -⟩ := Hc j₀.1 lA lB A B (card_positionSets j₀) x y z
      exact ⟨a1, a2⟩) hf hZ hα hβ
  refine ⟨m₀, fun m hm' τs Fm => ?_⟩
  have hGt : ∀ k t, IsRegularUnitOutside W S u (τs k t) := fun k t => ⟨by rw [Fm.fu]; exact (hf k).1, fun w a b => Fm.fo k t w a b⟩
  have ev : (fun k t => T.part W S lam (τs k t)) = fun k t => (SpectralExpansionFamily.box μ (pa j₀).X (pb j₀).X).part W S lam (τs k t) :=
    funext fun k => funext fun t => by
    rw [p]
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, hsg, heps]
    · intro j _ hj
      by_contra c
      obtain ⟨lA, lB, A, B, x, y, z⟩ := exists_isobaric_twistedParameterSum h hUn hR hRS hu huW (hGt k t) (right_ne_zero_of_mul c)
      rw [ha j] at x
      rw [hb j] at y
      exact hj (Subtype.ext (funext (Hc j.1 lA lB A B (card_positionSets j) x y z).2.2))
    · simp
  rw [ev]
  exact hm₀ m hm' τs Fm
theorem ex_T2 (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) (hIL : NonPolarizableAndCovers.IwahoriRefinements) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) {n : ℕ}
    (hev : Even (n + 1)) (hB : IsLargeCMField E (n + 1 + 1)) {l : AlgebraicWeight₂ (A0 E n)} {l₁ : AlgebraicWeight₂ (A0 E 0)} {L : AlgebraicWeight₂ (A0 E (n + 1))}
    (w1 : ∀ i j, wt L i j.succ = wt l i j) (w2 : ∀ i, wt l₁ i 0 = wt L i 0 + (n + 1)) (i₀ : AutomorphicRepresentationsGL.CP E)
    {P : Cusp E (Fin (n + 1))} {P₁ : Cusp E (Fin (0 + 1))} (C : Coh l.a P) (Sp : SphIn P) (C₁ : Coh l₁.a P₁) (Sp₁ : SphIn P₁)
    {S : Finset (Pl E)} {u w₁ : Pl E} {lam : Pl E → Multiset ℂ}
    (hlam : ∀ w, lam w = twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (h1 : w₁ ∈ S) (h1W : w₁ ∈ W.W) (hne : u ≠ w₁) (h1R : w₁ ∉ R)
    (sph : ∀ w ∈ W.W, w ∉ S → (P.loc w).Sph ∧ (P₁.loc w).Sph)
    (su : (P.loc u).Sph ∧ (P₁.loc u).Sph) {f : ℕ → GLv (Fin (n + 1 + 1)) u → ℂ} (hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ SimpleTraceFormula.BiInv (PrincipalCongruenceSubgroup₆ u _ 1) (f k))
    (hZ : ∀ (a b : ℕ) (e : n + 1 + 1 = a + b), 0 < a → 0 < b → ∀ (ρ : Rp (GLv (Fin a) u)) (ρ' : Rp (GLv (Fin b) u)), ρ.Good → ρ'.Good →
      ∃ Z : Multiset ℂ, 0 ∉ Z ∧ (ρ.Sph → ρ'.Sph → Z ≠ 0) ∧
        ∀ k, trK ρ (fun x => trK ρ' fun y => leviTransfer μ (e ▸ f k) x y) = (Z.map (· ^ (k + 1))).sum)
    {α : Fin (n + 1) → ℂ} {β : Fin (0 + 1) → ℂ} (hα : NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w₁) α) (hβ : NonPolarizableAndCovers.HasIwahoriEigenvector (P₁.loc w₁) β)
    (i : ℕ) (hi : i ≤ n) :
    ∃ T : SpectralExpansionFamily E (n + 1 + 1), T.Ok W R ∧ T.Rep W (EndoscopicKappaSum W (i + 1) (wt L)) ∧ ∃ m₀, ∀ m ≥ m₀, ∀ τs, IsIwahoriTestFunctionFamily W S u f w₁ m τs →
      ((i = 0 ∨ i = n) → IsPositiveExponentialSum w₁ (n + 1 + 1) fun k t => T.part W S lam (τs k t)) ∧
      (i = n → HasNonvanishingRefinementTerm w₁ (n + 1 + 1) (RefinementConcatenation.cat μ w₁ α β) fun k t => T.part W S lam (τs k t)) ∧
      ((i ≠ 0 ∧ i ≠ n) → ∀ k t, T.part W S lam (τs k t) = 0) := by
  have hUn : UnitaryLift.Unr E := hB.1.1
  have hL : ∀ i, Antitone (wt L i) := fun i => L.anti _
  have n0 : n ≠ 0 := by
    rintro rfl
    simp at hev
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSm, hTw, -⟩ := id h
  have wZ : ∀ i, sub (wt L i) ({0} : Finset (Fin (n + 1 + 1))) (0 + 1) = wt l₁ i := fun i => funext fun j => by
    rw [sub_zero]
    have : j = 0 := Fin.ext (by have h2 := j.2; simp)
    rw [this, w2]
  have wC : ∀ i, sub (wt L i) ({0} : Finset (Fin (n + 1 + 1)))ᶜ (n + 1) = wt l i := fun i => funext fun j => by
    rw [sub_succ, w1]
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · have e : n + 1 + 1 = 0 + 1 + (n + 1) := by omega
    obtain ⟨T, o, r, m₀, q⟩ := T_pos2 (lam := lam) h hK hU hD hIL hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB) hB.1
      hL C₁ Sp₁ C Sp hRS hu huW h1 h1W hne h1R
      (fun w a b => (sph w a b).symm) su.symm (fun w _ _ => by rw [hlam]; unfold twistedParameterSum; exact add_comm _ _) (S₀ := {0})
      (by simp) wZ wC subsetSign_singleton_zero (eps_one (by simpa using hev))
      (fun Sf lA lB A B hc' x y z => by
        rcases hc_two hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨c, -⟩ | ⟨-, -, a1, a2, a3⟩
        · omega
        · exact ⟨a1, a2, a3⟩) hf (hZ _ _ e (by omega) (by omega)) hβ hα
    exact ⟨T, o, r, m₀, fun m hm' τs Fm => ⟨fun _ => (q m hm' τs Fm).pp, fun c => absurd c (by omega),
      fun c => absurd rfl c.1⟩⟩
  · by_cases hn : i = n
    · subst hn
      have e : i + 1 + 1 = i + 1 + (0 + 1) := rfl
      obtain ⟨T, o, r, m₀, q⟩ := T_pos2 (lam := lam) h hK hU hD hIL hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB)
        hB.1 hL C Sp C₁ Sp₁ hRS hu huW h1 h1W hne h1R
        sph su (fun w _ _ => hlam w) (S₀ := {0}ᶜ) (compl0_card i) wC (fun i' => by rw [compl_compl]; exact wZ i')
        (subsetSign_compl_singleton_zero hev) (eps_one (by simpa using hev))
        (fun Sf lA lB A B hc' x y z => by
          rcases hc_two hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨-, -, a1, a2, a3⟩ | ⟨c, -⟩
          · exact ⟨a1, a2, a3⟩
          · omega) hf (hZ _ _ e (by omega) (by omega)) hα hβ
      exact ⟨T, o, r, m₀, fun m hm' τs Fm => ⟨fun _ => (q m hm' τs Fm).pp, fun _ => q m hm' τs Fm,
        fun c => absurd rfl c.2⟩⟩
    · have e : n + 1 + 1 = i + 1 + (n - i + 1) := by omega
      obtain ⟨T, o, r, q⟩ := T_zero (S := S) (u := u) (lam := lam) h hK hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB)
        hB.1 hL hRS hu huW
        (fun Sf lA lB A B hc' x y z => by
          rcases hc_two hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨c, -⟩ | ⟨c, -⟩ <;> omega)
      refine ⟨T, o, r, 0, fun m _ τs Fm => ⟨fun c => by omega, fun c => absurd c hn, fun _ k t =>
        q _ ⟨by rw [Fm.fu]; exact (hf k).1, fun w a b => Fm.fo k t w a b⟩⟩⟩
end EichlerShimuraIwahori.TraceTermPositivity
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriTraceComparison
open EichlerShimuraIwahori.IwahoriPlaceLocalTraces EichlerShimuraIwahori.IwahoriTestFunctionFamily EichlerShimuraIwahori.TraceFormulaLocalTerms EichlerShimuraIwahori.TraceFormulaExponentialSums EichlerShimuraIwahori.TraceTermPositivity
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {W : UnitaryTraceComparison.Half E} {μ : AutomorphicRepresentationsGL.Hecke E} {R : Finset (Pl E)}
theorem core2 (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) (hFRM : AnisotropicFrameExistence) (hIL : NonPolarizableAndCovers.IwahoriRefinements) {k₀ n : ℕ} (hev : Even (n + 1))
    (hk : ForallCMAlgebraFrames fun E _ _ N 𝔅 _ _ _ _ _ A q => N = n + 1 + 1 → Emb A →
      (∃ i₀, A.p i₀ = 1 ∧ (∃ i, i ≠ i₀) ∧ ∀ i ≠ i₀, ∀ p, A.sg i p = 1) → ∀ l : AlgebraicWeight₂ A, IsArithmeticProgressionWeight k₀ (wt l) → ∃ M, TrU M l)
    (hB : IsLargeCMField E (n + 1 + 1)) {l : AlgebraicWeight₂ (A0 E n)} {l₁ : AlgebraicWeight₂ (A0 E 0)} {L : AlgebraicWeight₂ (A0 E (n + 1))} (D : DefiniteUnitaryForms₂ L) (hAP : IsArithmeticProgressionWeight k₀ (wt L))
    (w1 : ∀ i j, wt L i j.succ = wt l i j) (w2 : ∀ i, wt l₁ i 0 = wt L i 0 + (n + 1))
    {P : Cusp E (Fin (n + 1))} {P₁ : Cusp E (Fin (0 + 1))} (C : Coh l.a P) (Sp : SphIn P) (C₁ : Coh l₁.a P₁) (Sp₁ : SphIn P₁)
    (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) {S : Finset (Pl E)} {u w₁ : Pl E} {lam : Pl E → Multiset ℂ}
    (hlam : ∀ w, lam w = twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (sph : ∀ w ∈ W.W, w ∉ S → (P.loc w).Sph ∧ (P₁.loc w).Sph)
    (su : (P.loc u).Sph ∧ (P₁.loc u).Sph) (huR : u ∉ R)
    (h1 : w₁ ∈ S) (h1W : w₁ ∈ W.W) (hne : u ≠ w₁) (h1R : w₁ ∉ R)
    {α : Fin (n + 1) → ℂ} {β : Fin (0 + 1) → ℂ} (hα : NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w₁) α) (hβ : NonPolarizableAndCovers.HasIwahoriEigenvector (P₁.loc w₁) β) :
    ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ (∃ ρ, IsSplitLocalComponent D.q D.M Y w₁ ρ ∧ NonPolarizableAndCovers.HasIwahoriEigenvector ρ (RefinementConcatenation.cat μ w₁ α β)) ∧
      ∀ w ∈ W.W, w ∉ S → ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam w := by
  have hUn : UnitaryLift.Unr E := hB.1.1
  have hcard := hB.2.2
  obtain ⟨h0, hl0, hTr, hSe, hBo, hHc, hEu, hLo, hIn, hPo, hF, hG, hGD, hMu, hCn, hTn, hHp, hSy, hSm, hTw, -⟩ := id h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  obtain ⟨𝔅, _, _, _, _, _, A', q', hE', i₁, hp1, hne', hsg⟩ := hFRM h0 E hUn hcard (n + 1) hev (Nat.succ_pos n)
  obtain ⟨L', hL'⟩ := hF.2 E 𝔅 (n + 1 + 1) A' (Nat.succ_pos _) (wt L) (fun i => L.anti _)
  obtain ⟨M', hM'⟩ := hk E (n + 1 + 1) 𝔅 A' q' (Nat.succ_pos _) rfl hE' ⟨i₁, hp1, hne', hsg⟩ L' (by rw [hL']; exact hAP)
  obtain ⟨ι, c, Y, σ, g⟩ := hG h0 hl0 hLo E (n + 1 + 1) (StandardMatrixAlgebra E (n + 1 + 1)) (A0 E (n + 1)) D.q (Nat.succ_pos _) D.M D.tr.1 W
  obtain ⟨ι', c', Y', σ', g'⟩ := hG h0 hl0 hLo E (n + 1 + 1) 𝔅 A' q' (Nat.succ_pos _) M' hM'.1 W
  obtain ⟨i₀⟩ : Nonempty (AutomorphicRepresentationsGL.CP E) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨f, f1, f2, f3⟩ := (hIn hO hLo E (n + 1 + 1) (Nat.succ_pos _)).2 u
  have hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u _ 1) (f k) := fun k => ⟨(f1 k).2.1, (f1 k).2.2⟩
  have TT : ∀ i : Fin (n + 1), _ := fun i => ex_T2 h hK hU hD hIL hm hR hev hB w1 w2 i₀ C Sp C₁ Sp₁ hlam hRS hu huW h1 h1W
    hne h1R sph su hf (fun a b e ha hb ρ ρ' x y => f3 a b e μ ha hb (hR u huR) ρ ρ' x y) hα hβ i.1 (by have := i.2; omega)
  choose T To Tr m₀ Tm using TT
  obtain ⟨τs, Fm⟩ := exists_isIwahoriTestFunctionFamily hO W S u hu f (fun k => (f1 k).1) w₁ h1 hne (Finset.univ.sup m₀)
  have hTm := fun i => Tm i _ (Finset.le_sup (Finset.mem_univ i)) τs Fm
  obtain ⟨G, hGd⟩ : ∃ G, G = auxiliaryDatum ι (fun i => (c i : ℂ)) σ := ⟨_, rfl⟩
  obtain ⟨G', hG'd⟩ : ∃ G', G' = auxiliaryDatum ι' (fun i => (c' i : ℂ)) σ' := ⟨_, rfl⟩
  have Go : G.Ok W R := hGd ▸ expansion_admissible_mono g.ok (Finset.empty_subset _)
  have Go' : G'.Ok W R := hG'd ▸ expansion_admissible_mono g'.ok (Finset.empty_subset _)
  have hv : ∀ τ, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → G.val W τ = ∑ a ∈ Finset.range (n + 1 + 1 + 1), EndoscopicKappaSum W a (wt L) τ := fun τ hτ => by
    rw [hGd, val_gen h0 hCn hUn (Nat.succ_pos _) (hF.1 E (n + 1)).1 D.q L D.M D.tr g τ hτ]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [A0_p, cS_top]
  have hpN : ∀ i, i ≠ i₁ → A'.p i = n + 1 + 1 := fun i hi => by simp [Arc.p, hsg i hi]
  have hv' : ∀ τ, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → G'.val W τ =
      ∑ a ∈ Finset.range (n + 1 + 1 + 1), ((cS (n + 1 + 1) a 1 : ℤ) : ℂ) * EndoscopicKappaSum W a (wt L) τ := fun τ hτ => by
    rw [hG'd, val_gen h0 hCn hUn (Nat.succ_pos _) hE' q' L' M' hM' g' τ hτ, hL']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.prod_eq_single i₁ (fun i hi => by rw [hpN i hi, cS_top]; simp), hp1]
  let z : Bool ⊕ Fin (n + 1) → ℂ := Sum.elim (fun b => cond b ((n + 1 + 1 : ℕ) : ℂ) (-1))
    (fun i => -(((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)))
  let Yf : Bool ⊕ Fin (n + 1) → SpectralExpansionFamily E (n + 1 + 1) := Sum.elim (fun b => cond b G G') T
  have hYo : ∀ j, (Yf j).Ok W R := by
    rintro (b | i)
    · cases b
      · exact Go'
      · exact Go
    · exact To i
  obtain ⟨so, sv⟩ := (hSe hO hl0 E (n + 1 + 1) W R).2 _ z Yf hYo
  have ex : ∀ F : SpectralExpansionFamily E (n + 1 + 1) → ℂ, ∑ j, z j * F (Yf j) = ((n + 1 + 1 : ℕ) : ℂ) * F G - F G' -
      ∑ i : Fin (n + 1), (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)) * F (T i) := fun F => by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, z, Yf, cond_true, cond_false, neg_mul, Finset.sum_neg_distrib, one_mul]
    ring
  have hval : ∀ τ, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → (SpectralExpansionFamily.sum z Yf).val W τ = 0 := fun τ hτ => by
    rw [(sv τ).1, ex (fun X => X.val W τ)]
    have e : ∀ i : Fin (n + 1), (T i).val W τ = EndoscopicKappaSum W (i.1 + 1) (wt L) τ := fun i => (Tr i τ hτ).symm
    simp only [e]
    rw [hv τ hτ, hv' τ hτ, Fin.sum_univ_eq_sum_range (fun i => (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i + 1) 1 : ℤ) : ℂ)) *
      EndoscopicKappaSum W (i + 1) (wt L) τ)]
    exact sum_id (fun a => EndoscopicKappaSum W a (wt L) τ) (fun a => ((cS (n + 1 + 1) a 1 : ℤ) : ℂ)) _ n (by simp only [cS_a]; simp)
      (by simp only [cS_b n hev]; simp)
  have hpart : ∀ k t, (SpectralExpansionFamily.sum z Yf).part W S lam (τs k t) = 0 := fun k t =>
    ((hSe hO hl0 E (n + 1 + 1) W R).1 _ S (τs k t) so hRS (fun w a b => Fm.fo k t w a b)).2.2
      (fun τ' e1 e2 => hval τ' ⟨u, huW, by rw [e1 u hu, Fm.fu]; exact (f1 k).2.1⟩) lam
  have hp2 : ∀ k t, ((n + 1 + 1 : ℕ) : ℂ) * G.part W S lam (τs k t) - G'.part W S lam (τs k t) -
      ∑ i : Fin (n + 1), (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)) * (T i).part W S lam (τs k t) = 0 :=
    fun k t => by
    rw [← ex (fun X => X.part W S lam (τs k t)), ← (sv (τs k t)).2 S lam]
    exact hpart k t
  have hco : ∀ i : Fin (n + 1), (i.1 = 0 ∨ i.1 = n) →
      ((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ) = ((2 * (n : ℝ) + 2 : ℝ) : ℂ) := by
    rintro i (e | e)
    · rw [e, cS_c]; push_cast; ring
    · rw [e, cS_d n hev]; push_cast; ring
  have n0 : n ≠ 0 := by
    rintro rfl
    simp at hev
  let iN : Fin (n + 1) := ⟨n, by omega⟩
  have pT : ∀ i : Fin (n + 1), IsPositiveExponentialSum w₁ (n + 1 + 1) fun k t =>
      (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)) * (T i).part W S lam (τs k t) := fun i => by
    by_cases hc : i.1 = 0 ∨ i.1 = n
    · rw [hco i hc]
      exact ((hTm i).1 hc).smul (by positivity)
    · have e : (fun k t => (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)) * (T i).part W S lam (τs k t)) =
          fun _ _ => 0 := funext fun k => funext fun t => by rw [(hTm i).2.2 (not_or.1 hc) k t, mul_zero]
      rw [e]
      exact IsPositiveExponentialSum.zero
  have pS : HasNonvanishingRefinementTerm w₁ (n + 1 + 1) (RefinementConcatenation.cat μ w₁ α β) fun k t =>
      (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (iN.1 + 1) 1 : ℤ) : ℂ)) * (T iN).part W S lam (τs k t) := by
    rw [hco iN (Or.inr rfl)]
    exact ((hTm iN).2.1 rfl).smul (by positivity)
  have pr : IsPositiveExponentialSum w₁ (n + 1 + 1) fun k t => ∑ i ∈ Finset.univ.erase iN,
      (((n + 1 + 1 : ℕ) : ℂ) - ((cS (n + 1 + 1) (i.1 + 1) 1 : ℤ) : ℂ)) * (T i).part W S lam (τs k t) :=
    IsPositiveExponentialSum.sum _ _ fun i _ => pT i
  have pG' : IsPositiveExponentialSum w₁ (n + 1 + 1) fun k t => G'.part W S lam (τs k t) := by
    refine exponentialSum_all2 hO Go' Fm hu huW h1 h1W hne (fun k => (hf k).2) {i | G'.In W S lam i} fun i hi => ?_
    subst hG'd
    obtain ⟨Z, z0, -, ze⟩ := f2 (σ' i u) ((g'.irr i).2.2 u huW).1.1
    have rr : ∀ w, ∃ r : ℝ, w ∈ W.W → 0 ≤ r ∧ trK (σ' i w) (ind w _ (Finset.univ.sup m₀)) = r := fun w => by
      by_cases hw : w ∈ W.W
      · obtain ⟨r, r0, re, -⟩ := (hLo hO hl0 E _ w (Nat.succ_pos _) _ ((g'.irr i).2.2 w hw).1.1).2.2.2.2.1 (Finset.univ.sup m₀)
        exact ⟨r, fun _ => ⟨r0, re⟩⟩
      · exact ⟨0, fun e => absurd e hw⟩
    choose r hr using rr
    obtain ⟨MM, mm1, -, me⟩ := trace_iwahoriTestFunction_eq_sum_uEigenvalue (w := w₁) hO ((g'.irr i).2.2 w₁ h1W).1.1
    exact ⟨((c' i : ℕ) : ℝ), r, Z, MM, ⟨⟨by simp [auxiliaryDatum], fun w a b => (Go'.sph i w a (fun e => b (hRS e)) _ (hi w a b)).2.2.1,
      fun w a _ _ _ => (hr w a).2, ze, fun β hb => (mm1 β hb).1, me⟩, by positivity, fun w a _ _ _ => (hr w a).1, z0⟩⟩
  subst hGd
  obtain ⟨i, hi, hiw⟩ : ∃ i, (auxiliaryDatum ι (fun i => (c i : ℂ)) σ).In W S lam i ∧ NonPolarizableAndCovers.HasIwahoriEigenvector (σ i w₁) (RefinementConcatenation.cat μ w₁ α β) := by
    by_contra hno
    obtain ⟨J, s', x, B', h0', hγ', he'⟩ := finsum_terms_eq_sum_uEigenvalue hO Go Fm hu huW h1 h1W hne (fun k => (hf k).2)
      {i | (auxiliaryDatum ι (fun i => (c i : ℂ)) σ).In W S lam i} (RefinementConcatenation.cat μ w₁ α β) fun i hi => by
        obtain ⟨Z, -, -, ze⟩ := f2 (σ i u) ((g.irr i).2.2 u huW).1.1
        obtain ⟨MM, mm1, -, me⟩ := trace_iwahoriTestFunction_eq_sum_uEigenvalue (w := w₁) hO ((g.irr i).2.2 w₁ h1W).1.1
        exact ⟨(c i : ℂ), fun w => trK (σ i w) (ind w _ (Finset.univ.sup m₀)), Z, MM,
          ⟨rfl, fun w a b => (Go.sph i w a (fun e => b (hRS e)) _ (hi w a b)).2.2.1, fun w _ _ _ _ => rfl, ze,
            fun β hb => (mm1 β hb).1, me⟩, fun hm => hno ⟨i, hi, mm1 _ hm⟩⟩
    refine ExponentialSumRegrouping.fin2 (hPo hO hTr hLo).2 ((pS.add pr).add pG') s' (fun j k => ((n + 1 + 1 : ℕ) : ℂ) * x j k) B' h0' hγ'
      fun k t ht => ?_
    have e1 := hp2 k t
    have e2 : (auxiliaryDatum ι (fun i => (c i : ℂ)) σ).part W S lam (τs k t) = _ := he' k t ht
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iN), e2] at e1
    simp only [Finset.mul_sum, mul_assoc] at e1 ⊢
    linear_combination -e1
  exact ⟨Y i, (g.irr i).1, (g.irr i).2.1, ⟨σ i w₁, ((g.irr i).2.2 w₁ h1W).1, hiw⟩,
    fun w a b => ⟨σ i w, ((g.irr i).2.2 w a).1, (spherical_and_satake_of_eq_some (hi w a b)).1, (spherical_and_satake_of_eq_some (hi w a b)).2⟩⟩
end EichlerShimuraIwahori.IwahoriTraceComparison
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide Crystallinity.EvenRankSigns
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.TraceTermPositivityVariant
open EichlerShimuraIwahori.IwahoriPlaceLocalTraces EichlerShimuraIwahori.IwahoriTestFunctionFamily EichlerShimuraIwahori.IwahoriPacketTraces
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {W : UnitaryTraceComparison.Half E} {μ : AutomorphicRepresentationsGL.Hecke E} {R : Finset (Pl E)}
theorem T_pos2' (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) (hIL : NonPolarizableAndCovers.IwahoriRefinements) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) (hUn : UnitaryLift.Unr E)
    {N m₁ m₂ : ℕ} (e : N = m₁ + 1 + (m₂ + 1)) (hb1 : IsLargeCMField E (m₁ + 1)) (hb2 : IsLargeCMField E (m₂ + 1)) (hBig : Big E N) {L : Wt E N}
    (hL : ∀ i, Antitone (L i))
    {la : AlgebraicWeight₂ (A0 E m₁)} {lb : AlgebraicWeight₂ (A0 E m₂)} {Pa : Cusp E (Fin (m₁ + 1))} {Pb : Cusp E (Fin (m₂ + 1))}
    (Ca : Coh la.a Pa) (Sa : SphIn Pa) (Cb : Coh lb.a Pb) (Sb : SphIn Pb) {S : Finset (Pl E)} {u w₁ : Pl E} {lam}
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (h1 : w₁ ∈ S) (h1W : w₁ ∈ W.W) (hne : u ≠ w₁) (h1R : w₁ ∉ R)
    (sph : ∀ w ∈ W.W, w ∉ S → (Pa.loc w).Sph ∧ (Pb.loc w).Sph)
    (su : (Pa.loc u).Sph ∧ (Pb.loc u).Sph)
    (hl : ∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (AutomorphicTensorProduct.sat (Pa.loc w)) (AutomorphicTensorProduct.sat (Pb.loc w)))
    {S₀ : AutomorphicRepresentationsGL.CP E → Finset (Fin N)} (c0 : ∀ i, (S₀ i).card = m₁ + 1) (wa : ∀ i, sub (L i) (S₀ i) (m₁ + 1) = wt la i)
    (wb : ∀ i, sub (L i) (S₀ i)ᶜ (m₂ + 1) = wt lb i)
    (hsg : centralSignProduct W μ (m₁ + 1) (m₂ + 1) * ∏ i, (sgS (S₀ i) : ℂ) = 1)
    (Hc : ∀ (Sf : AutomorphicRepresentationsGL.CP E → Finset (Fin N)) lA lB A B, (∀ i, (Sf i).card = m₁ + 1) →
      IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i) (m₁ + 1)) lA A → IsIsobaricOfWeightAndSatakeSystem W (fun i => sub (L i) (Sf i)ᶜ (m₂ + 1)) lB B →
      (∀ᶠ w in Filter.cofinite, w ∈ W.W → lam w = twistedParameterSum μ (m₁ + 1) (m₂ + 1) w (lA w) (lB w)) →
      A = {AutomorphicTensorProduct.cf Pa (Nat.succ_pos m₁)} ∧ B = {AutomorphicTensorProduct.cf Pb (Nat.succ_pos m₂)} ∧ ∀ i, Sf i = S₀ i)
    {f : ℕ → GLv (Fin N) u → ℂ} (hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ SimpleTraceFormula.BiInv (PrincipalCongruenceSubgroup₆ u N 1) (f k))
    (hZ : ∀ (ρ : Rp (GLv (Fin (m₁ + 1)) u)) (ρ' : Rp (GLv (Fin (m₂ + 1)) u)), ρ.Good → ρ'.Good → ∃ Z : Multiset ℂ, 0 ∉ Z ∧
      (ρ.Sph → ρ'.Sph → Z ≠ 0) ∧ ∀ k, trK ρ (fun x => trK ρ' fun y => leviTransfer μ (e ▸ f k) x y) = (Z.map (· ^ (k + 1))).sum)
    {α : Fin (m₁ + 1) → ℂ} {β : Fin (m₂ + 1) → ℂ} (hα : NonPolarizableAndCovers.HasIwahoriEigenvector (Pa.loc w₁) α) (hβ : NonPolarizableAndCovers.HasIwahoriEigenvector (Pb.loc w₁) β) :
    ∃ T : SpectralExpansionFamily E N, T.Ok W R ∧ T.Rep W (EndoscopicKappaSum W (m₁ + 1) L) ∧ ∃ m₀, ∀ m ≥ m₀, ∀ τs, IsIwahoriTestFunctionFamily W S u f w₁ m τs →
      HasNonvanishingRefinementTerm w₁ N (e ▸ RefinementConcatenation.cat μ w₁ α β) fun k t => T.part W S lam (τs k t) := by
  subst e
  obtain ⟨pa, pb, T, ha, hb, o, r, p⟩ := mkT (W := W) h hK hm hR hUn hb1 hb2 hBig hL
  refine ⟨T, o, r, ?_⟩
  let j₀ : PositionSets E (m₁ + 1) (m₁ + 1 + (m₂ + 1)) := ⟨S₀, Fintype.mem_piFinset.2 fun i =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, c0 i⟩⟩
  have wA : wt (pa j₀).l = wt la := (ha j₀).trans (funext wa)
  have wB : wt (pb j₀).l = wt lb := (hb j₀).trans (funext wb)
  have Ca' : Coh (pa j₀).l.a Pa := by rw [a_eq wA]; exact Ca
  have Cb' : Coh (pb j₀).l.a Pb := by rw [a_eq wB]; exact Cb
  obtain ⟨m₀, hm₀⟩ := isobaricSum_ps2 h hU hD hIL hm hR hUn (pa j₀) (pb j₀) hb1 hb2 Ca' Sa Cb' Sb hRS hu huW h1 h1W hne h1R sph su hl
    (fun lA lB A B x y z => by
      rw [ha j₀] at x
      rw [hb j₀] at y
      obtain ⟨a1, a2, -⟩ := Hc j₀.1 lA lB A B (card_positionSets j₀) x y z
      exact ⟨a1, a2⟩) hf hZ hα hβ
  refine ⟨m₀, fun m hm' τs Fm => ?_⟩
  have hGt : ∀ k t, IsRegularUnitOutside W S u (τs k t) := fun k t => ⟨by rw [Fm.fu]; exact (hf k).1, fun w a b => Fm.fo k t w a b⟩
  have ev : (fun k t => T.part W S lam (τs k t)) = fun k t => (SpectralExpansionFamily.box μ (pa j₀).X (pb j₀).X).part W S lam (τs k t) :=
    funext fun k => funext fun t => by
    rw [p]
    rw [Finset.sum_eq_single j₀]
    · rw [show centralSignProduct W μ (m₁ + 1) (m₂ + 1) * ∏ i, (sgS (j₀.1 i) : ℂ) = 1 from hsg, one_mul]
    · intro j _ hj
      by_contra c
      obtain ⟨lA, lB, A, B, x, y, z⟩ := exists_isobaric_twistedParameterSum h hUn hR hRS hu huW (hGt k t) (right_ne_zero_of_mul c)
      rw [ha j] at x
      rw [hb j] at y
      exact hj (Subtype.ext (funext (Hc j.1 lA lB A B (card_positionSets j) x y z).2.2))
    · simp
  rw [ev]
  exact hm₀ m hm' τs Fm
theorem ex_T2' (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) (hIL : NonPolarizableAndCovers.IwahoriRefinements) (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) {n : ℕ}
    (n0 : n ≠ 0) (hB : IsLargeCMField E (n + 1 + 1)) {l : AlgebraicWeight₂ (A0 E n)} {l₁ : AlgebraicWeight₂ (A0 E 0)} {L : AlgebraicWeight₂ (A0 E (n + 1))}
    {pos : AutomorphicRepresentationsGL.CP E → Fin (n + 1 + 1)} (w1 : ∀ i, wt l i = sub (wt L i) {pos i}ᶜ (n + 1)) (w2 : ∀ i, wt l₁ i = sub (wt L i) {pos i} 1)
    (hs : centralSignProduct W μ (n + 1) 1 * ∏ i, (-1 : ℂ) ^ (pos i : ℕ) = 1) (i₀ : AutomorphicRepresentationsGL.CP E)
    {P : Cusp E (Fin (n + 1))} {P₁ : Cusp E (Fin (0 + 1))} (C : Coh l.a P) (Sp : SphIn P) (C₁ : Coh l₁.a P₁) (Sp₁ : SphIn P₁)
    {S : Finset (Pl E)} {u w₁ : Pl E} {lam : Pl E → Multiset ℂ}
    (hlam : ∀ w, lam w = twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (h1 : w₁ ∈ S) (h1W : w₁ ∈ W.W) (hne : u ≠ w₁) (h1R : w₁ ∉ R)
    (sph : ∀ w ∈ W.W, w ∉ S → (P.loc w).Sph ∧ (P₁.loc w).Sph)
    (su : (P.loc u).Sph ∧ (P₁.loc u).Sph) {f : ℕ → GLv (Fin (n + 1 + 1)) u → ℂ} (hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ SimpleTraceFormula.BiInv (PrincipalCongruenceSubgroup₆ u _ 1) (f k))
    (hZ : ∀ (a b : ℕ) (e : n + 1 + 1 = a + b), 0 < a → 0 < b → ∀ (ρ : Rp (GLv (Fin a) u)) (ρ' : Rp (GLv (Fin b) u)), ρ.Good → ρ'.Good →
      ∃ Z : Multiset ℂ, 0 ∉ Z ∧ (ρ.Sph → ρ'.Sph → Z ≠ 0) ∧
        ∀ k, trK ρ (fun x => trK ρ' fun y => leviTransfer μ (e ▸ f k) x y) = (Z.map (· ^ (k + 1))).sum)
    {α : Fin (n + 1) → ℂ} {β : Fin (0 + 1) → ℂ} (hα : NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w₁) α) (hβ : NonPolarizableAndCovers.HasIwahoriEigenvector (P₁.loc w₁) β)
    (i : ℕ) (hi : i ≤ n) :
    ∃ T : SpectralExpansionFamily E (n + 1 + 1), T.Ok W R ∧ T.Rep W (EndoscopicKappaSum W (i + 1) (wt L)) ∧ ∃ m₀, ∀ m ≥ m₀, ∀ τs, IsIwahoriTestFunctionFamily W S u f w₁ m τs →
      ((i = 0 ∨ i = n) → IsPositiveExponentialSum w₁ (n + 1 + 1) fun k t => T.part W S lam (τs k t)) ∧
      (i = n → HasNonvanishingRefinementTerm w₁ (n + 1 + 1) (RefinementConcatenation.cat μ w₁ α β) fun k t => T.part W S lam (τs k t)) ∧
      ((i ≠ 0 ∧ i ≠ n) → ∀ k t, T.part W S lam (τs k t) = 0) := by
  have hUn : UnitaryLift.Unr E := hB.1.1
  have hL : ∀ i, Antitone (wt L i) := fun i => L.anti _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSm, hTw, -⟩ := id h
  have wZ : ∀ i, sub (wt L i) ({pos i} : Finset (Fin (n + 1 + 1))) (0 + 1) = wt l₁ i := fun i => (w2 i).symm
  have wC : ∀ i, sub (wt L i) ({pos i} : Finset (Fin (n + 1 + 1)))ᶜ (n + 1) = wt l i := fun i => (w1 i).symm
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · have e : n + 1 + 1 = 0 + 1 + (n + 1) := by omega
    obtain ⟨T, o, r, m₀, q⟩ := T_pos2' (lam := lam) h hK hU hD hIL hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB) hB.1
      hL C₁ Sp₁ C Sp hRS hu huW h1 h1W hne h1R
      (fun w a b => (sph w a b).symm) su.symm (fun w _ _ => by rw [hlam]; unfold twistedParameterSum; exact add_comm _ _)
      (S₀ := fun i => {pos i}) (by simp) wZ wC
      (by
        have : centralSignProduct W μ (0 + 1) (n + 1) = centralSignProduct W μ (n + 1) 1 := by unfold centralSignProduct; simp
        rw [this, ← hs]; simp [sgS])
      (fun Sf lA lB A B hc' x y z => by
        rcases hc_two' hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨c, -⟩ | ⟨-, -, a1, a2, a3⟩
        · omega
        · exact ⟨a1, a2, a3⟩) hf (hZ _ _ e (by omega) (by omega)) hβ hα
    exact ⟨T, o, r, m₀, fun m hm' τs Fm => ⟨fun _ => (q m hm' τs Fm).pp, fun c => absurd c (by omega),
      fun c => absurd rfl c.1⟩⟩
  · by_cases hn : i = n
    · subst hn
      have e : i + 1 + 1 = i + 1 + (0 + 1) := rfl
      obtain ⟨T, o, r, m₀, q⟩ := T_pos2' (lam := lam) h hK hU hD hIL hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB)
        hB.1 hL C Sp C₁ Sp₁ hRS hu huW h1 h1W hne h1R
        sph su (fun w _ _ => hlam w) (S₀ := fun i => {pos i}ᶜ) (fun j => cc (pos j)) wC
        (fun i' => by rw [compl_compl]; exact wZ i')
        (by
          simp only [sign_compl_singleton]
          push_cast
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm (i + 1), pow_mul, neg_d W hm,
            one_pow, one_mul]
          exact hs)
        (fun Sf lA lB A B hc' x y z => by
          rcases hc_two' hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨-, -, a1, a2, a3⟩ | ⟨c, -⟩
          · exact ⟨a1, a2, a3⟩
          · omega) hf (hZ _ _ e (by omega) (by omega)) hα hβ
      exact ⟨T, o, r, m₀, fun m hm' τs Fm => ⟨fun _ => (q m hm' τs Fm).pp, fun _ => q m hm' τs Fm,
        fun c => absurd rfl c.2⟩⟩
    · have e : n + 1 + 1 = i + 1 + (n - i + 1) := by omega
      obtain ⟨T, o, r, q⟩ := T_zero (S := S) (u := u) (lam := lam) h hK hm hR hUn e (isLargeCMField_of_le (by omega) hB) (isLargeCMField_of_le (by omega) hB)
        hB.1 hL hRS hu huW
        (fun Sf lA lB A B hc' x y z => by
          rcases hc_two' hTw hSm hm w1 w2 i₀ C C₁ hlam e (by omega) (by omega) Sf hc' x y z with ⟨c, -⟩ | ⟨c, -⟩ <;> omega)
      refine ⟨T, o, r, 0, fun m _ τs Fm => ⟨fun c => by omega, fun c => absurd c hn, fun _ k t =>
        q _ ⟨by rw [Fm.fu]; exact (hf k).1, fun w a b => Fm.fo k t w a b⟩⟩⟩
end EichlerShimuraIwahori.TraceTermPositivityVariant
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide Crystallinity.EvenRankSigns
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriTraceComparisonVariant
open EichlerShimuraIwahori.IwahoriPlaceLocalTraces EichlerShimuraIwahori.IwahoriTestFunctionFamily EichlerShimuraIwahori.TraceFormulaLocalTerms EichlerShimuraIwahori.TraceFormulaExponentialSums EichlerShimuraIwahori.TraceTermPositivityVariant
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {W : UnitaryTraceComparison.Half E} {μ : AutomorphicRepresentationsGL.Hecke E} {R : Finset (Pl E)}
theorem core2' (h : SpectralInputs) (hK : Key) (hU : Up) (hD : Down) (hIL : NonPolarizableAndCovers.IwahoriRefinements) {n : ℕ} (n0 : n ≠ 0)
    (hB : IsLargeCMField E (n + 1 + 1)) {l : AlgebraicWeight₂ (A0 E n)} {l₁ : AlgebraicWeight₂ (A0 E 0)} {L : AlgebraicWeight₂ (A0 E (n + 1))} (D : DefiniteUnitaryForms₂ L)
    {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
    {A' : Arc (E := E) 𝔅 (n + 1 + 1)} (q' : HermitianMatrixFrame A') (hE' : Emb A') (L' : AlgebraicWeight₂ A') (hL' : wt L' = wt L) {M'} (hM' : TrU M' L')
    (hp : ∀ a ≤ n + 1 + 1, ∏ i, (cS (n + 1 + 1) a (A'.p i) : ℂ) = cq n a)
    {pos : AutomorphicRepresentationsGL.CP E → Fin (n + 1 + 1)} (w1 : ∀ i, wt l i = sub (wt L i) {pos i}ᶜ (n + 1)) (w2 : ∀ i, wt l₁ i = sub (wt L i) {pos i} 1)
    (hs : centralSignProduct W μ (n + 1) 1 * ∏ i, (-1 : ℂ) ^ (pos i : ℕ) = 1)
    {P : Cusp E (Fin (n + 1))} {P₁ : Cusp E (Fin (0 + 1))} (C : Coh l.a P) (Sp : SphIn P) (C₁ : Coh l₁.a P₁) (Sp₁ : SphIn P₁)
    (hm : IsSplittingCharacter μ) (hR : UnrOff μ R) {S : Finset (Pl E)} {u w₁ : Pl E} {lam : Pl E → Multiset ℂ}
    (hlam : ∀ w, lam w = twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
    (hRS : R ⊆ S) (hu : u ∈ S) (huW : u ∈ W.W) (sph : ∀ w ∈ W.W, w ∉ S → (P.loc w).Sph ∧ (P₁.loc w).Sph)
    (su : (P.loc u).Sph ∧ (P₁.loc u).Sph) (huR : u ∉ R)
    (h1 : w₁ ∈ S) (h1W : w₁ ∈ W.W) (hne : u ≠ w₁) (h1R : w₁ ∉ R)
    {α : Fin (n + 1) → ℂ} {β : Fin (0 + 1) → ℂ} (hα : NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w₁) α) (hβ : NonPolarizableAndCovers.HasIwahoriEigenvector (P₁.loc w₁) β) :
    ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ (∃ ρ, IsSplitLocalComponent D.q D.M Y w₁ ρ ∧ NonPolarizableAndCovers.HasIwahoriEigenvector ρ (RefinementConcatenation.cat μ w₁ α β)) ∧
      ∀ w ∈ W.W, w ∉ S → ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam w := by
  have hUn : UnitaryLift.Unr E := hB.1.1
  have hcard := hB.2.2
  obtain ⟨h0, hl0, hTr, hSe, hBo, hHc, hEu, hLo, hIn, hPo, hF, hG, hGD, hMu, hCn, hTn, hHp, hSy, hSm, hTw, -⟩ := id h
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  obtain ⟨ι, c, Y, σ, g⟩ := hG h0 hl0 hLo E (n + 1 + 1) (StandardMatrixAlgebra E (n + 1 + 1)) (A0 E (n + 1)) D.q (Nat.succ_pos _) D.M D.tr.1 W
  obtain ⟨ι', c', Y', σ', g'⟩ := hG h0 hl0 hLo E (n + 1 + 1) 𝔅 A' q' (Nat.succ_pos _) M' hM'.1 W
  obtain ⟨i₀⟩ : Nonempty (AutomorphicRepresentationsGL.CP E) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨f, f1, f2, f3⟩ := (hIn hO hLo E (n + 1 + 1) (Nat.succ_pos _)).2 u
  have hf : ∀ k, SupportedOnRegularSemisimple (f k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u _ 1) (f k) := fun k => ⟨(f1 k).2.1, (f1 k).2.2⟩
  have TT : ∀ i : Fin (n + 1), _ := fun i => ex_T2' h hK hU hD hIL hm hR n0 hB w1 w2 hs i₀ C Sp C₁ Sp₁ hlam hRS hu huW h1 h1W
    hne h1R sph su hf (fun a b e ha hb ρ ρ' x y => f3 a b e μ ha hb (hR u huR) ρ ρ' x y) hα hβ i.1 (by have := i.2; omega)
  choose T To Tr m₀ Tm using TT
  obtain ⟨τs, Fm⟩ := exists_isIwahoriTestFunctionFamily hO W S u hu f (fun k => (f1 k).1) w₁ h1 hne (Finset.univ.sup m₀)
  have hTm := fun i => Tm i _ (Finset.le_sup (Finset.mem_univ i)) τs Fm
  obtain ⟨G, hGd⟩ : ∃ G, G = auxiliaryDatum ι (fun i => (c i : ℂ)) σ := ⟨_, rfl⟩
  obtain ⟨G', hG'd⟩ : ∃ G', G' = auxiliaryDatum ι' (fun i => (c' i : ℂ)) σ' := ⟨_, rfl⟩
  have Go : G.Ok W R := hGd ▸ expansion_admissible_mono g.ok (Finset.empty_subset _)
  have Go' : G'.Ok W R := hG'd ▸ expansion_admissible_mono g'.ok (Finset.empty_subset _)
  have hv : ∀ τ, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → G.val W τ = ∑ a ∈ Finset.range (n + 1 + 1 + 1), EndoscopicKappaSum W a (wt L) τ := fun τ hτ => by
    rw [hGd, val_gen h0 hCn hUn (Nat.succ_pos _) (hF.1 E (n + 1)).1 D.q L D.M D.tr g τ hτ]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [A0_p, cS_top]
  have hv' : ∀ τ, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → G'.val W τ =
      ∑ a ∈ Finset.range (n + 1 + 1 + 1), cq n a * EndoscopicKappaSum W a (wt L) τ := fun τ hτ => by
    rw [hG'd, val_gen h0 hCn hUn (Nat.succ_pos _) hE' q' L' M' hM' g' τ hτ, hL']
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hp a (by have := Finset.mem_range.1 ha; omega)]
  let z : Bool ⊕ Fin (n + 1) → ℂ := Sum.elim (fun b => cond b (cq n 0) (-1))
    (fun i => -(cq n 0 - cq n (i.1 + 1)))
  let Yf : Bool ⊕ Fin (n + 1) → SpectralExpansionFamily E (n + 1 + 1) := Sum.elim (fun b => cond b G G') T
  have hYo : ∀ j, (Yf j).Ok W R := by
    rintro (b | i)
    · cases b
      · exact Go'
      · exact Go
    · exact To i
  obtain ⟨so, sv⟩ := (hSe hO hl0 E (n + 1 + 1) W R).2 _ z Yf hYo
  have ex : ∀ F : SpectralExpansionFamily E (n + 1 + 1) → ℂ, ∑ j, z j * F (Yf j) = cq n 0 * F G - F G' -
      ∑ i : Fin (n + 1), (cq n 0 - cq n (i.1 + 1)) * F (T i) := fun F => by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, z, Yf, cond_true, cond_false, neg_mul, Finset.sum_neg_distrib, one_mul]
    ring
  have hval : ∀ τ, (∃ u ∈ W.W, SupportedOnRegularSemisimple (τ.f u)) → (SpectralExpansionFamily.sum z Yf).val W τ = 0 := fun τ hτ => by
    rw [(sv τ).1, ex (fun X => X.val W τ)]
    have e : ∀ i : Fin (n + 1), (T i).val W τ = EndoscopicKappaSum W (i.1 + 1) (wt L) τ := fun i => (Tr i τ hτ).symm
    simp only [e]
    rw [hv τ hτ, hv' τ hτ, Fin.sum_univ_eq_sum_range (fun i => (cq n 0 - cq n (i + 1)) *
      EndoscopicKappaSum W (i + 1) (wt L) τ)]
    exact sum_id (fun a => EndoscopicKappaSum W a (wt L) τ) (fun a => cq n a) _ n rfl (by unfold cq; push_cast; ring)
  have hpart : ∀ k t, (SpectralExpansionFamily.sum z Yf).part W S lam (τs k t) = 0 := fun k t =>
    ((hSe hO hl0 E (n + 1 + 1) W R).1 _ S (τs k t) so hRS (fun w a b => Fm.fo k t w a b)).2.2
      (fun τ' e1 e2 => hval τ' ⟨u, huW, by rw [e1 u hu, Fm.fu]; exact (f1 k).2.1⟩) lam
  have hp2 : ∀ k t, cq n 0 * G.part W S lam (τs k t) - G'.part W S lam (τs k t) -
      ∑ i : Fin (n + 1), (cq n 0 - cq n (i.1 + 1)) * (T i).part W S lam (τs k t) = 0 :=
    fun k t => by
    rw [← ex (fun X => X.part W S lam (τs k t)), ← (sv (τs k t)).2 S lam]
    exact hpart k t
  have hco : ∀ i : Fin (n + 1), (i.1 = 0 ∨ i.1 = n) →
      cq n 0 - cq n (i.1 + 1) = ((4 * (n : ℝ) + 4 : ℝ) : ℂ) := by
    rintro i (e | e)
    · rw [e]; unfold cq; push_cast; ring
    · rw [e]; unfold cq; push_cast; ring
  let iN : Fin (n + 1) := ⟨n, by omega⟩
  have pT : ∀ i : Fin (n + 1), IsPositiveExponentialSum w₁ (n + 1 + 1) fun k t =>
      (cq n 0 - cq n (i.1 + 1)) * (T i).part W S lam (τs k t) := fun i => by
    by_cases hc : i.1 = 0 ∨ i.1 = n
    · rw [hco i hc]
      exact ((hTm i).1 hc).smul (by positivity)
    · have e : (fun k t => (cq n 0 - cq n (i.1 + 1)) * (T i).part W S lam (τs k t)) =
          fun _ _ => 0 := funext fun k => funext fun t => by rw [(hTm i).2.2 (not_or.1 hc) k t, mul_zero]
      rw [e]
      exact IsPositiveExponentialSum.zero
  have pS : HasNonvanishingRefinementTerm w₁ (n + 1 + 1) (RefinementConcatenation.cat μ w₁ α β) fun k t =>
      (cq n 0 - cq n (iN.1 + 1)) * (T iN).part W S lam (τs k t) := by
    rw [hco iN (Or.inr rfl)]
    exact ((hTm iN).2.1 rfl).smul (by positivity)
  have pr : IsPositiveExponentialSum w₁ (n + 1 + 1) fun k t => ∑ i ∈ Finset.univ.erase iN,
      (cq n 0 - cq n (i.1 + 1)) * (T i).part W S lam (τs k t) :=
    IsPositiveExponentialSum.sum _ _ fun i _ => pT i
  have pG' : IsPositiveExponentialSum w₁ (n + 1 + 1) fun k t => G'.part W S lam (τs k t) := by
    refine exponentialSum_all2 hO Go' Fm hu huW h1 h1W hne (fun k => (hf k).2) {i | G'.In W S lam i} fun i hi => ?_
    subst hG'd
    obtain ⟨Z, z0, -, ze⟩ := f2 (σ' i u) ((g'.irr i).2.2 u huW).1.1
    have rr : ∀ w, ∃ r : ℝ, w ∈ W.W → 0 ≤ r ∧ trK (σ' i w) (ind w _ (Finset.univ.sup m₀)) = r := fun w => by
      by_cases hw : w ∈ W.W
      · obtain ⟨r, r0, re, -⟩ := (hLo hO hl0 E _ w (Nat.succ_pos _) _ ((g'.irr i).2.2 w hw).1.1).2.2.2.2.1 (Finset.univ.sup m₀)
        exact ⟨r, fun _ => ⟨r0, re⟩⟩
      · exact ⟨0, fun e => absurd e hw⟩
    choose r hr using rr
    obtain ⟨MM, mm1, -, me⟩ := trace_iwahoriTestFunction_eq_sum_uEigenvalue (w := w₁) hO ((g'.irr i).2.2 w₁ h1W).1.1
    exact ⟨((c' i : ℕ) : ℝ), r, Z, MM, ⟨⟨by simp [auxiliaryDatum], fun w a b => (Go'.sph i w a (fun e => b (hRS e)) _ (hi w a b)).2.2.1,
      fun w a _ _ _ => (hr w a).2, ze, fun β hb => (mm1 β hb).1, me⟩, by positivity, fun w a _ _ _ => (hr w a).1, z0⟩⟩
  subst hGd
  obtain ⟨i, hi, hiw⟩ : ∃ i, (auxiliaryDatum ι (fun i => (c i : ℂ)) σ).In W S lam i ∧ NonPolarizableAndCovers.HasIwahoriEigenvector (σ i w₁) (RefinementConcatenation.cat μ w₁ α β) := by
    by_contra hno
    obtain ⟨J, s', x, B', h0', hγ', he'⟩ := finsum_terms_eq_sum_uEigenvalue hO Go Fm hu huW h1 h1W hne (fun k => (hf k).2)
      {i | (auxiliaryDatum ι (fun i => (c i : ℂ)) σ).In W S lam i} (RefinementConcatenation.cat μ w₁ α β) fun i hi => by
        obtain ⟨Z, -, -, ze⟩ := f2 (σ i u) ((g.irr i).2.2 u huW).1.1
        obtain ⟨MM, mm1, -, me⟩ := trace_iwahoriTestFunction_eq_sum_uEigenvalue (w := w₁) hO ((g.irr i).2.2 w₁ h1W).1.1
        exact ⟨(c i : ℂ), fun w => trK (σ i w) (ind w _ (Finset.univ.sup m₀)), Z, MM,
          ⟨rfl, fun w a b => (Go.sph i w a (fun e => b (hRS e)) _ (hi w a b)).2.2.1, fun w _ _ _ _ => rfl, ze,
            fun β hb => (mm1 β hb).1, me⟩, fun hm => hno ⟨i, hi, mm1 _ hm⟩⟩
    refine ExponentialSumRegrouping.fin2 (hPo hO hTr hLo).2 ((pS.add pr).add pG') s' (fun j k => cq n 0 * x j k) B' h0' hγ'
      fun k t ht => ?_
    have e1 := hp2 k t
    have e2 : (auxiliaryDatum ι (fun i => (c i : ℂ)) σ).part W S lam (τs k t) = _ := he' k t ht
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iN), e2] at e1
    simp only [Finset.mul_sum, mul_assoc] at e1 ⊢
    linear_combination -e1
  exact ⟨Y i, (g.irr i).1, (g.irr i).2.1, ⟨σ i w₁, ((g.irr i).2.2 w₁ h1W).1, hiw⟩,
    fun w a b => ⟨σ i w, ((g.irr i).2.2 w a).1, (spherical_and_satake_of_eq_some (hi w a b)).1, (spherical_and_satake_of_eq_some (hi w a b)).2⟩⟩
end EichlerShimuraIwahori.IwahoriTraceComparisonVariant
end
end
section
open scoped NumberField Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.EndoscopicSignSwap
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem exists_halfSystem_mem_eq_away (W : UnitaryTraceComparison.Half E) {w₁ : Pl E} (h : cP w₁ ≠ w₁) : ∃ W' : UnitaryTraceComparison.Half E, w₁ ∈ W'.W ∧
    ∀ w, w ≠ w₁ → w ≠ cP w₁ → (w ∈ W'.W ↔ w ∈ W.W) := by
  by_cases hw : w₁ ∈ W.W
  · exact ⟨W, hw, fun _ _ _ => Iff.rfl⟩
  have hc : cP w₁ ∈ W.W := ((W.spec w₁).1 h).resolve_left hw
  let P : Pl E → Prop := fun w => w = w₁ ∨ w = cP w₁
  have Pc : ∀ w, P (cP w) ↔ P w := fun w => by
    simp only [P]
    constructor
    · rintro (e | e)
      · right; rw [← e, UnitaryLift.conjPlace_conjPlace₆]
      · left; exact (Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆) e
    · rintro (e | e)
      · right; rw [e]
      · left; rw [e, UnitaryLift.conjPlace_conjPlace₆]
  refine ⟨⟨{w | if P w then w = w₁ else w ∈ W.W}, fun w => ?_, fun w hw' hc' => ?_⟩, by simp [P], fun w e1 e2 => ?_⟩
  · by_cases pw : P w
    · have pc : P (cP w) := (Pc w).2 pw
      simp only [Set.mem_ofPred_eq, if_pos pw, if_pos pc]
      rcases pw with e | e
      · subst e; exact ⟨fun _ => Or.inl rfl, fun _ => h⟩
      · subst e
        show cP (cP w₁) ≠ cP w₁ ↔ cP w₁ = w₁ ∨ cP (cP w₁) = w₁
        rw [UnitaryLift.conjPlace_conjPlace₆]; exact ⟨fun _ => Or.inr rfl, fun _ e => h e.symm⟩
    · have pc : ¬ P (cP w) := fun x => pw ((Pc w).1 x)
      simp only [Set.mem_ofPred_eq, if_neg pw, if_neg pc]
      exact W.spec w
  · simp only [Set.mem_ofPred_eq] at hw' hc'
    by_cases pw : P w
    · rw [if_pos pw] at hw'
      rw [if_pos ((Pc w).2 pw)] at hc'
      subst hw'
      exact h hc'
    · rw [if_neg pw] at hw'
      rw [if_neg (fun x => pw ((Pc w).1 x))] at hc'
      exact W.disj w hw' hc'
  · have pw : ¬ P w := by rintro (e | e) <;> contradiction
    show (if P w then w = w₁ else w ∈ W.W) ↔ w ∈ W.W
    rw [if_neg pw]
theorem eps_swap {W W' : UnitaryTraceComparison.Half E} {w₁ : Pl E} (hW : ∀ w, w ≠ w₁ → w ≠ cP w₁ → (w ∈ W'.W ↔ w ∈ W.W))
    {μ : AutomorphicRepresentationsGL.Hecke E} {R : Finset (Pl E)} (hR : UnrOff μ R) (h1 : w₁ ∉ R) (h2 : cP w₁ ∉ R) (a b : ℕ) :
    centralSignProduct W' μ a b = centralSignProduct W μ a b := by
  have one : ∀ w ∉ R, (μ.loc w ((-1) ^ (a * b)) : ℂ) = 1 := fun w hw => by
    rw [hR w hw _ (by simp)]; rfl
  unfold centralSignProduct
  refine finprod_mem_inter_mulSupport_eq _ _ _ (Set.ext fun w => ?_)
  simp only [Set.mem_inter_iff, Function.mem_mulSupport]
  constructor
  · rintro ⟨a1, a2⟩
    have e1 : w ≠ w₁ := by rintro rfl; exact a2 (one _ h1)
    have e2 : w ≠ cP w₁ := by rintro rfl; exact a2 (one _ h2)
    exact ⟨(hW w e1 e2).1 a1, a2⟩
  · rintro ⟨a1, a2⟩
    have e1 : w ≠ w₁ := by rintro rfl; exact a2 (one _ h1)
    have e2 : w ≠ cP w₁ := by rintro rfl; exact a2 (one _ h2)
    exact ⟨(hW w e1 e2).2 a1, a2⟩
end EichlerShimuraIwahori.EndoscopicSignSwap
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula UnitaryTraceFormula UnitaryTraceFormula.EvenRankSpectralSide
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.HalfSystemExistence
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem exists_halfSystem_mem_split_place {w₁ : Pl E} (h : cP w₁ ≠ w₁) : ∃ W : UnitaryTraceComparison.Half E, w₁ ∈ W.W := by
  obtain ⟨W⟩ := ex_half (E := E)
  by_cases hw : w₁ ∈ W.W
  · exact ⟨W, hw⟩
  have hc : cP w₁ ∈ W.W := ((W.spec w₁).1 h).resolve_left hw
  let P : Pl E → Prop := fun w => w = w₁ ∨ w = cP w₁
  have Pc : ∀ w, P (cP w) ↔ P w := fun w => by
    simp only [P]
    constructor
    · rintro (e | e)
      · right; rw [← e, UnitaryLift.conjPlace_conjPlace₆]
      · left; exact (Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆) e
    · rintro (e | e)
      · right; rw [e]
      · left; rw [e, UnitaryLift.conjPlace_conjPlace₆]
  refine ⟨⟨{w | if P w then w = w₁ else w ∈ W.W}, fun w => ?_, fun w hw' hc' => ?_⟩, by simp [P]⟩
  · by_cases pw : P w
    · have pc : P (cP w) := (Pc w).2 pw
      simp only [Set.mem_ofPred_eq, if_pos pw, if_pos pc]
      rcases pw with e | e
      · subst e; exact ⟨fun _ => Or.inl rfl, fun _ => h⟩
      · subst e
        show cP (cP w₁) ≠ cP w₁ ↔ cP w₁ = w₁ ∨ cP (cP w₁) = w₁
        rw [UnitaryLift.conjPlace_conjPlace₆]; exact ⟨fun _ => Or.inr rfl, fun _ e => h e.symm⟩
    · have pc : ¬ P (cP w) := fun x => pw ((Pc w).1 x)
      simp only [Set.mem_ofPred_eq, if_neg pw, if_neg pc]
      exact W.spec w
  · simp only [Set.mem_ofPred_eq] at hw' hc'
    by_cases pw : P w
    · rw [if_pos pw] at hw'
      rw [if_pos ((Pc w).2 pw)] at hc'
      subst hw'
      exact h hc'
    · rw [if_neg pw] at hw'
      rw [if_neg (fun x => pw ((Pc w).1 x))] at hc'
      exact W.disj w hw' hc'
end EichlerShimuraIwahori.HalfSystemExistence
open EichlerShimuraIwahori.HalfSystemExistence in
theorem EichlerShimuraIwahori.eVI : EichlerShimuraIwahori.IwahoriEigenvectorTransferOfInputs := by
  intro h hK hU hD hFRM hGp hLc hIM hIL n hev
  unfold ConjugatePlaceComponent ForallCMAlgebraFrames at hLc
  obtain ⟨k₀, hk1, hk⟩ := hGp (n + 1) hev
  refine ⟨k₀, hk1, ?_⟩
  intro E _ _ hB l l₁ L D hAP w1 w2 P P₁ C Sp C₁ Sp₁ μ R hm hR u hcu hu1 hu2 su su₁ w₁ α hc1 h1R hc1R hn1 hn1' hα s1
  obtain ⟨W, h1W⟩ := exists_halfSystem_mem_split_place hc1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTw, -⟩ := id h
  have t1 : ∀ w, (P.loc w).Sph → (P.loc (cP w)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (cP w)) = (AutomorphicTensorProduct.sat (P.loc w)).map (·⁻¹) :=
    ((hTw E W).1 (n + 1) (Nat.succ_pos n) (wt l) l.a P (fun _ => rfl) l.cj C).2.2
  have t2 : ∀ w, (P₁.loc w).Sph → (P₁.loc (cP w)).Sph ∧ AutomorphicTensorProduct.sat (P₁.loc (cP w)) = (AutomorphicTensorProduct.sat (P₁.loc w)).map (·⁻¹) :=
    ((hTw E W).1 (0 + 1) (Nat.succ_pos 0) (wt l₁) l₁.a P₁ (fun _ => rfl) l₁.cj C₁).2.2
  have hfin : {w | ¬ ((P.loc w).Sph ∧ (P₁.loc w).Sph)}.Finite :=
    Filter.eventually_cofinite.1 (((LocalHarmonicAnalysis.flathAll E _ P).unr.mono fun u h => h _ (LocalCoefficients.locF_holds E _ P u).1).and
      ((LocalHarmonicAnalysis.flathAll E _ P₁).unr.mono fun u h => h _ (LocalCoefficients.locF_holds E _ P₁ u).1))
  have gβ := hIL E w₁ (0 + 1) (P₁.loc w₁) (Nat.succ_pos 0) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good P₁ w₁)
  obtain ⟨β, hβ⟩ := gβ.1 (by obtain ⟨y, y0, hy⟩ := s1; exact ⟨y, y0, fun k hk => hy k (SimpleTraceFormula.Iw.I_le hk)⟩)
  have sβ : AutomorphicTensorProduct.sat (P₁.loc w₁) = Finset.univ.val.map β := (gβ.2.2 β hβ).2.1 s1
  have main : ∀ u', u' ∈ W.W → u' ∉ R → (P.loc u').Sph → (P₁.loc u').Sph → (∀ w, w ≠ u → w ≠ cP u → w ≠ u' ∧ cP w ≠ u') →
      u' ≠ w₁ →
      ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ (∃ ρ α', IsSplitLocalComponent D.q D.M Y w₁ ρ ∧ NonPolarizableAndCovers.HasIwahoriEigenvector ρ α' ∧
          ms α' = twistedParameterSum μ (n + 1) 1 w₁ (ms α) (AutomorphicTensorProduct.sat (P₁.loc w₁))) ∧
        ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → w ≠ w₁ → w ≠ cP w₁ → (P.loc w).Sph → (P₁.loc w).Sph →
          ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)) := by
    intro u' huW huR s s₁ hne hu'1
    obtain ⟨Y, y1, y2, ⟨ρ, hρ, hρi⟩, y3⟩ := IwahoriTraceComparison.core2 (W := W) (S := insert u' (insert w₁ (R ∪ hfin.toFinset)))
      (u := u') (w₁ := w₁) (lam := fun w => twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
      h hK hU hD hFRM hIL hev hk hB D hAP w1 w2 C Sp C₁ Sp₁ hm hR (fun _ => rfl)
      (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
      (Finset.mem_insert_self _ _) huW
      (fun w _ b => by
        by_contra c
        exact b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hfin.mem_toFinset.2 c)))))
      ⟨s, s₁⟩ huR (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h1W hu'1 h1R hα hβ
    have notS : ∀ w, w ≠ u' → w ≠ w₁ → w ∉ R → (P.loc w).Sph → (P₁.loc w).Sph →
        w ∉ insert u' (insert w₁ (R ∪ hfin.toFinset)) := fun w a a' b c d e => by
      rcases Finset.mem_insert.1 e with e | e
      · exact a e
      · rcases Finset.mem_insert.1 e with e | e
        · exact a' e
        · rcases Finset.mem_union.1 e with e | e
          · exact b e
          · exact (hfin.mem_toFinset.1 e) ⟨c, d⟩
    refine ⟨Y, y1, y2, ⟨ρ, _, hρ, hρi, (RefinementConcatenation.map_cat_eq_cmb μ α β).trans (by rw [sβ])⟩,
      fun w hw r1 r2 e1 e2 e3 e4 p1 p2 => ?_⟩
    obtain ⟨n1, n2⟩ := hne w e1 e2
    by_cases hW : w ∈ W.W
    · exact y3 w hW (notS w n1 e3 r1 p1 p2)
    · have hcW : cP w ∈ W.W := ((W.spec w).1 hw).resolve_left hW
      obtain ⟨x, rfl⟩ : ∃ x, w = cP x := ⟨cP w, (UnitaryLift.conjPlace_conjPlace₆ w).symm⟩
      have ex : cP (cP x) = x := UnitaryLift.conjPlace_conjPlace₆ x
      rw [ex] at hcW r2 n2
      have hx : cP x ≠ x := fun e => hW (by rw [e]; exact hcW)
      have x1 : x ≠ w₁ := fun e => e4 (by rw [e])
      have q1 := t1 (cP x) p1
      have q2 := t2 (cP x) p2
      rw [ex] at q1 q2
      obtain ⟨ρ, a1, a2, a3⟩ := y3 x hcW (notS x n2 x1 r2 q1.1 q2.1)
      obtain ⟨ρ', b1, -, b3, b4, -⟩ := hLc E (n + 1 + 1) (StandardMatrixAlgebra E (n + 1 + 1)) (A0 E (n + 1)) D.q (Nat.succ_pos _) D.M Y x ρ hx a1
      refine ⟨ρ', b1, b3.2 a2, ?_⟩
      rw [b4 a2, a3, (t1 x q1.1).2, (t2 x q2.1).2]
      exact map_inv_cmb_eq_cmb_map_inv _ _ (character_uniformiser_conjPlace_eq_inv hm hR hx r1)
  rcases (W.spec u).1 hcu with a | a
  · exact main u a hu1 su su₁ (fun w e1 e2 => ⟨e1, fun e => e2 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])⟩) hn1.symm
  · exact main (cP u) a hu2 (t1 u su).1 (t2 u su₁).1
      (fun w e1 e2 => ⟨e2, fun e => e1 ((Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆) e)⟩) hn1'.symm

open EichlerShimuraIwahori.EndoscopicSignSwap Crystallinity Crystallinity.EvenRankSigns in
theorem EichlerShimuraIwahori.iwahoriEigenvalueImplication_holds : EichlerShimuraIwahori.IwahoriCharpolyStatements.IwahoriEigenvalueImplication := by
  intro h hK hU hD hLc hIM hIL n hn
  unfold ConjugatePlaceComponent ForallCMAlgebraFrames at hLc
  have hFr := Crystallinity.frameTwoNegativePlaces₂
  obtain ⟨k₀, hk1, hk⟩ := Crystallinity.gP2 h.1 (n + 1)
  refine ⟨k₀, hk1, ?_⟩
  intro E _ _ hB h3 l l₁ L D i₀ i₁ pos W₀ hi01 ap0 ap1 w1 w2 P P₁ C Sp C₁ Sp₁ μ R hm hR hs u hcu hu1 hu2 su su₁
    w₁ α hc1 h1R hc1R hn1 hn1' hα s1
  obtain ⟨W, h1W, hWW⟩ := exists_halfSystem_mem_eq_away W₀ hc1
  have hs' : centralSignProduct W μ (n + 1) 1 * ∏ i, (-1 : ℂ) ^ (pos i : ℕ) = 1 := by rw [eps_swap hWW hR h1R hc1R]; exact hs
  obtain ⟨𝔅, _, _, _, _, _, A', q', hE', j₀, j₁, f0, f1, p0, p1, hsg⟩ := hFr E hB.1.1 (n + 1) i₀ i₁ hi01
  have hj : j₀ ≠ j₁ := by
    rintro rfl
    have e := congrArg InfinitePlace.mk (f0.symm.trans f1)
    simp only [AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding] at e
    exact hi01 (Subtype.ext e)
  have hj3 : ∃ j, j ≠ j₀ ∧ j ≠ j₁ := by
    have c1 : Fintype.card (AutomorphicRepresentationsGL.CP E) ≤ Fintype.card A'.I := by
      rw [Fintype.card_of_bijective A'.bij]
      exact Fintype.card_le_of_injective _ Subtype.val_injective
    by_contra c
    have : (Finset.univ : Finset A'.I) ⊆ {j₀, j₁} := fun j _ => by
      by_contra d
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at d
      exact c ⟨j, d⟩
    have := (Finset.card_le_card this).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  obtain ⟨L', hL'⟩ := h.2.2.2.2.2.2.2.2.2.2.1.2 E 𝔅 (n + 1 + 1) A' (Nat.succ_pos _) (wt L) (fun i => L.anti _)
  obtain ⟨M', hM'⟩ := hk E (n + 1 + 1) 𝔅 A' q' (Nat.succ_pos _) rfl hE' i₀ i₁ j₀ j₁ hj f0 f1 p0 p1 hj3 hsg L'
    (by rw [hL']; exact ap0) (by rw [hL']; exact ap1)
  have hp : ∀ a ≤ n + 1 + 1, ∏ i, (cS (n + 1 + 1) a (A'.p i) : ℂ) = cq n a := fun a ha => by
    rw [Fintype.prod_eq_mul j₀ j₁ hj fun j c => by
      rw [show A'.p j = n + 1 + 1 by simp [Arc.p, hsg j c.1 c.2], cS_top]; simp]
    rw [p0, p1, cS_succ_eq_add_one_sub_two_mul _ _ ha]
    unfold cq; push_cast; ring
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTw, -⟩ := id h
  have t1 : ∀ w, (P.loc w).Sph → (P.loc (cP w)).Sph ∧ AutomorphicTensorProduct.sat (P.loc (cP w)) = (AutomorphicTensorProduct.sat (P.loc w)).map (·⁻¹) :=
    ((hTw E W).1 (n + 1) (Nat.succ_pos n) (wt l) l.a P (fun _ => rfl) l.cj C).2.2
  have t2 : ∀ w, (P₁.loc w).Sph → (P₁.loc (cP w)).Sph ∧ AutomorphicTensorProduct.sat (P₁.loc (cP w)) = (AutomorphicTensorProduct.sat (P₁.loc w)).map (·⁻¹) :=
    ((hTw E W).1 (0 + 1) (Nat.succ_pos 0) (wt l₁) l₁.a P₁ (fun _ => rfl) l₁.cj C₁).2.2
  have hfin : {w | ¬ ((P.loc w).Sph ∧ (P₁.loc w).Sph)}.Finite :=
    Filter.eventually_cofinite.1 (((LocalHarmonicAnalysis.flathAll E _ P).unr.mono fun u h => h _ (LocalCoefficients.locF_holds E _ P u).1).and
      ((LocalHarmonicAnalysis.flathAll E _ P₁).unr.mono fun u h => h _ (LocalCoefficients.locF_holds E _ P₁ u).1))
  have gβ := hIL E w₁ (0 + 1) (P₁.loc w₁) (Nat.succ_pos 0) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good P₁ w₁)
  obtain ⟨β, hβ⟩ := gβ.1 (by obtain ⟨y, y0, hy⟩ := s1; exact ⟨y, y0, fun k hk => hy k (SimpleTraceFormula.Iw.I_le hk)⟩)
  have sβ : AutomorphicTensorProduct.sat (P₁.loc w₁) = Finset.univ.val.map β := (gβ.2.2 β hβ).2.1 s1
  have main : ∀ u', u' ∈ W.W → u' ∉ R → (P.loc u').Sph → (P₁.loc u').Sph → (∀ w, w ≠ u → w ≠ cP u → w ≠ u' ∧ cP w ≠ u') →
      u' ≠ w₁ →
      ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ (∃ ρ α', IsSplitLocalComponent D.q D.M Y w₁ ρ ∧ NonPolarizableAndCovers.HasIwahoriEigenvector ρ α' ∧
          ms α' = twistedParameterSum μ (n + 1) 1 w₁ (ms α) (AutomorphicTensorProduct.sat (P₁.loc w₁))) ∧
        ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → w ≠ w₁ → w ≠ cP w₁ → (P.loc w).Sph → (P₁.loc w).Sph →
          ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)) := by
    intro u' huW huR s s₁ hne hu'1
    obtain ⟨Y, y1, y2, ⟨ρ, hρ, hρi⟩, y3⟩ := IwahoriTraceComparisonVariant.core2' (W := W) (S := insert u' (insert w₁ (R ∪ hfin.toFinset)))
      (u := u') (w₁ := w₁) (lam := fun w => twistedParameterSum μ (n + 1) (0 + 1) w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
      h hK hU hD hIL hn.ne' hB D q' hE' L' hL' hM' hp w1 w2 hs' C Sp C₁ Sp₁ hm hR (fun _ => rfl)
      (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
      (Finset.mem_insert_self _ _) huW
      (fun w _ b => by
        by_contra c
        exact b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hfin.mem_toFinset.2 c)))))
      ⟨s, s₁⟩ huR (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h1W hu'1 h1R hα hβ
    have notS : ∀ w, w ≠ u' → w ≠ w₁ → w ∉ R → (P.loc w).Sph → (P₁.loc w).Sph →
        w ∉ insert u' (insert w₁ (R ∪ hfin.toFinset)) := fun w a a' b c d e => by
      rcases Finset.mem_insert.1 e with e | e
      · exact a e
      · rcases Finset.mem_insert.1 e with e | e
        · exact a' e
        · rcases Finset.mem_union.1 e with e | e
          · exact b e
          · exact (hfin.mem_toFinset.1 e) ⟨c, d⟩
    refine ⟨Y, y1, y2, ⟨ρ, _, hρ, hρi, (RefinementConcatenation.map_cat_eq_cmb μ α β).trans (by rw [sβ])⟩,
      fun w hw r1 r2 e1 e2 e3 e4 p1 p2 => ?_⟩
    obtain ⟨n1, n2⟩ := hne w e1 e2
    by_cases hW : w ∈ W.W
    · exact y3 w hW (notS w n1 e3 r1 p1 p2)
    · have hcW : cP w ∈ W.W := ((W.spec w).1 hw).resolve_left hW
      obtain ⟨x, rfl⟩ : ∃ x, w = cP x := ⟨cP w, (UnitaryLift.conjPlace_conjPlace₆ w).symm⟩
      have ex : cP (cP x) = x := UnitaryLift.conjPlace_conjPlace₆ x
      rw [ex] at hcW r2 n2
      have hx : cP x ≠ x := fun e => hW (by rw [e]; exact hcW)
      have x1 : x ≠ w₁ := fun e => e4 (by rw [e])
      have q1 := t1 (cP x) p1
      have q2 := t2 (cP x) p2
      rw [ex] at q1 q2
      obtain ⟨ρ, a1, a2, a3⟩ := y3 x hcW (notS x n2 x1 r2 q1.1 q2.1)
      obtain ⟨ρ', b1, -, b3, b4, -⟩ := hLc E (n + 1 + 1) (StandardMatrixAlgebra E (n + 1 + 1)) (A0 E (n + 1)) D.q (Nat.succ_pos _) D.M Y x ρ hx a1
      refine ⟨ρ', b1, b3.2 a2, ?_⟩
      rw [b4 a2, a3, (t1 x q1.1).2, (t2 x q2.1).2]
      exact map_inv_cmb_eq_cmb_map_inv _ _ (character_uniformiser_conjPlace_eq_inv hm hR hx r1)
  rcases (W.spec u).1 hcu with a | a
  · exact main u a hu1 su su₁ (fun w e1 e2 => ⟨e1, fun e => e2 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])⟩) hn1.symm
  · exact main (cP u) a hu2 (t1 u su).1 (t2 u su₁).1
      (fun w e1 e2 => ⟨e2, fun e => e1 ((Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆) e)⟩) hn1'.symm
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusCharpolyStability
open EichlerShimuraIwahori.IwahoriCharpolyStatements
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {P : Ideal Zb}

theorem cPol_of_cPol_dsum {n : ℕ} {r : Rep n (Ol p)} {c : Rep 1 (Ol p)} {H H₁ : ℂ[X]}
    (h : HasCharpolyAtPrime ι k P (UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter r c) (H * H₁)) (hc : HasCharpolyAtPrime ι k P c H₁) (h0 : H₁ ≠ 0) : HasCharpolyAtPrime ι k P r H := by
  intro φ hφ
  have e := h φ hφ
  rw [UnitaryTraceFormula.HeckePolynomialLimits.generic_directSumWithCharacter_val, UnitaryTraceFormula.HeckePolynomialLimits.charpoly_blockWithScalar, Polynomial.map_mul, hc φ hφ] at e
  exact mul_right_cancel₀ h0 e

theorem hp_pol (N : ℕ) (w : Pl k) (s : Multiset ℂ) :
    UnitaryTraceFormula.NormalizedHeckePolynomial N w s = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (s.map fun α => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α) := by
  simp [UnitaryTraceFormula.NormalizedHeckePolynomial, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]

theorem cPol_of_cPol_twist [IsCMField k] {N : ℕ} {w : Pl k} {r : Rep N (Ol p)} {ν : G → (Ol p)ˣ} {z : ℂ}
    (F : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P (r1 ν) (X - C z)) (s : Multiset ℂ) (h : HasCharpolyAtPrime ι k P (TensorProductLifting.tw r ν) (UnitaryTraceFormula.NormalizedHeckePolynomial N w (s.map (· * z)))) :
    HasCharpolyAtPrime ι k P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w s) := by
  intro φ hφ
  have t := UnitaryTraceFormula.HeckePolynomialLimits.character_inv_frobenius_eq ι F hφ
  rw [LocalCoefficients.Gal.gen_r1] at t
  have hc : ι.symm z = ((ν φ⁻¹ : Ol p) : Ql p) := by rw [← t]; simp
  have z0 : z ≠ 0 := by
    intro e
    apply (ν φ⁻¹).ne_zero
    have : ((ν φ⁻¹ : Ol p) : Ql p) = 0 := by rw [← hc, e, map_zero]
    exact_mod_cast this
  have h' := h φ hφ
  rw [Crystallinity.CrystallineWeightTwist.gen_tw, ← Matrix.charpoly_map, hp_pol] at h'
  rw [← Matrix.charpoly_map, hp_pol]
  have e1 : ((((ν φ⁻¹ : Ol p) : Ql p) • (gen r φ⁻¹).val).map ι.toRingHom) = z • (gen r φ⁻¹).val.map ι.toRingHom := by
    ext i j
    simp [← hc]
  rw [e1] at h'
  have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ h' z⁻¹
  rw [smul_smul, inv_mul_cancel₀ z0, one_smul] at this
  rw [this, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp_apply]
  field_simp

theorem cPol_of_iwN_of_natDegree_eq_one {r : Rep 1 (Ol p)} {H : ℂ[X]} (hH : H.natDegree = 1) (hm : H.Monic) (h : IwN ι k P r H) :
    HasCharpolyAtPrime ι k P r H := by
  intro φ hφ
  have e := h.1 φ hφ
  obtain ⟨c, hc⟩ : ∃ c, H = X - C c := ⟨-H.coeff 0, by
    conv_lhs => rw [hm.as_sum, hH]
    simp [sub_eq_add_neg]⟩
  subst hc
  rw [UnitaryTraceFormula.GaloisRepBaseChangeInduction.charpoly_fin_one_eq_X_sub_C, Polynomial.map_sub, map_X, map_C]
  simp only [Polynomial.map_sub, map_X, map_C, aeval_sub, aeval_X, aeval_C] at e
  have e4 := (Matrix.isNilpotent_trace_of_isNilpotent e).eq_zero
  rw [Matrix.trace_fin_one, Matrix.sub_apply, Matrix.algebraMap_matrix_apply, if_pos rfl, sub_eq_zero] at e4
  rw [e4]
  simp

end EichlerShimuraIwahori.FrobeniusCharpolyStability
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusCharpolyIsobaricSum
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.FrobeniusCharpolyStability
open AutomorphicRepresentationsGL (Hecke)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {P : Ideal Zb} {n : ℕ}

theorem hp1_ne (w : Pl k) (x : ℂ) : UnitaryTraceFormula.NormalizedHeckePolynomial 1 w ({x} : Multiset ℂ) ≠ 0 := by
  simp [UnitaryTraceFormula.NormalizedHeckePolynomial, X_sub_C_ne_zero]

theorem cPol_HP_of_spherical {w : Pl k} {μ χ : Hecke k} {ν : G → (Ol p)ˣ} {rj : Rep (n + 1) (Ol p)} {c' : Rep 1 (Ol p)}
    {α : Fin (n + 1) → ℂ}
    (hd : HasCharpolyAtPrime ι k P (UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter (TensorProductLifting.tw rj ν) (TensorProductLifting.tw c' (ν ^ (n + 1))))
      (NormalizedHeckePolynomial (n + 1 + 1) w (twistedParameterSum μ (n + 1) 1 w (ms α) (AutomorphicTensorProduct.sat (χ.cusp.loc w)))))
    (Fc : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P c' (NormalizedHeckePolynomial 1 w (AutomorphicTensorProduct.sat (χ.cusp.loc w))))
    (Fν : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P (r1 ν) (X - C ((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * (μ.loc w (SymplecticTransfer.unif w) : ℂ)⁻¹)))
    (χw : (χ.cusp.loc w).Sph) : HasCharpolyAtPrime ι k P rj (NormalizedHeckePolynomial (n + 1) w (ms α)) := by
  have sx := UnitaryTraceFormula.AttachedGaloisRepresentation.satake_character_eq_singleton χw
  rw [UnitaryTraceFormula.AttachedGaloisRepresentation.cmb_eq_map_add_singleton (n := n) μ χ w _ sx, HeckePolynomialIsobaricSum.heckePolynomial_combine_eq_mul] at hd
  have hc2 := Crystallinity.CrystallineWeightTwist.frob_tw Fc (HeckePolynomialIsobaricSum.frobenius_character_pow Fν (n + 1))
  rw [sx] at hc2
  exact cPol_of_cPol_twist Fν _ (cPol_of_cPol_dsum hd hc2.2 (hp1_ne _ _))

end EichlerShimuraIwahori.FrobeniusCharpolyIsobaricSum
end
end
