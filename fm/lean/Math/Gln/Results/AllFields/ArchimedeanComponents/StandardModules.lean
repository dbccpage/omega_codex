import Gln.Results.AllFields.ArchimedeanComponents.Steps
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.Uniqueness
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main

set_option autoImplicit false

open NumberField Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity
namespace StandardModule
open SymplecticTransfer (URep rt)
open AutomorphicRepresentation (HasExponentRealPart)
open ArchimedeanLanglandsParameter (W IsOrderedWeightBasis IsRealParameterOf IsComplexParameterOf)
open ArchimedeanWeilGroup (Cls trR trC IsStandardRealParameter IsStandardComplexParameter wAll)
open ArchimedeanWeilGroup.WeilGroupStructure
variable {F : Type} [Field F] {τ : F →+* ℂ} {n : ℕ} {a : Representation ℂ (W τ) (Fin n → ℂ)}

theorem linear_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : (Fin n → ℂ) →ₗ[ℂ] E) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖L y‖ ≤ C * ‖y‖ :=
  ⟨_, norm_nonneg _, (LinearMap.toContinuousLinearMap L).le_opNorm⟩

theorem norm_basis {b l u} (w : IsOrderedWeightBasis (n := n) a b l u) (z : ℂˣ) (i) : ‖a (toW τ z) (b i)‖ = ‖(z : ℂ)‖ ^ (2 * (u i).re) * ‖b i‖ := by
  rw [w.1 _ z i rfl, norm_smul]
  exact congrArg (· * _) (LocalHarmonicAnalysis.Lr.G.norm_complexCharacter _ _ z.ne_zero)

theorem bound_complex {b l u} (w : IsOrderedWeightBasis (n := n) a b l u) (h : ∀ i, (u i).re = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z y, ‖a (toW τ z) y‖ ≤ C * ‖y‖ := by
  choose C C0 hC using fun i => linear_bound (b.coord i)
  refine ⟨∑ i, C i * ‖b i‖, Finset.sum_nonneg fun i _ => mul_nonneg (C0 i) (norm_nonneg _), fun z y => ?_⟩
  conv_lhs => rw [← b.sum_repr y, map_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_smul, norm_smul, norm_basis w, h, mul_zero, Real.rpow_zero, one_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hC i y) (norm_nonneg _)

theorem bounded [NumberField F] {b l u} (w : IsOrderedWeightBasis (n := n) a b l u) : HasExponentRealPart a 0 ↔ ∃ C : ℝ, ∀ x y, ‖a x y‖ ≤ C * ‖y‖ := by
  constructor
  · rintro ⟨b, l, u, w, h⟩
    obtain ⟨C, C0, hC⟩ := bound_complex w h
    have c (x : W τ) (hx : ArchimedeanWeilGroup.InC x.1) (y) : ‖a x y‖ ≤ C * ‖y‖ := by
      obtain ⟨z, e, -⟩ := exists_eq_complexUnitToQuat_of_inC hx
      obtain rfl : x = toW τ z := Subtype.ext e
      exact hC z y
    by_cases hτ : ArchimedeanWeilGroup.IsRealEmbedding τ
    · obtain ⟨D, D0, hD⟩ := linear_bound (a ⟨quatJUnit, j_mem τ hτ⟩)
      refine ⟨C + C * D, fun x y => (cases τ x).elim (fun hx => (c x hx y).trans ?_) fun hx => ?_⟩
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg C0 D0)) (norm_nonneg _)
      · obtain ⟨z, e⟩ := exists_eq_mul_quatJUnit_of_inJ hx
        obtain rfl : x = toW τ z * ⟨quatJUnit, j_mem τ hτ⟩ := Subtype.ext e
        rw [map_mul, Module.End.mul_apply, add_mul, mul_assoc]
        exact ((hC z _).trans (mul_le_mul_of_nonneg_left (hD y) C0)).trans (le_add_of_nonneg_left (mul_nonneg C0 (norm_nonneg _)))
    · exact ⟨C, fun x => c x (inC_of_not_isRealEmbedding hτ x)⟩
  · rintro ⟨C, hC⟩
    refine ⟨b, l, u, w, fun i => by_contra fun h => ?_⟩
    have p : 0 < |C| + 1 := by positivity
    have q := Real.rpow_pos_of_pos p (2 * (u i).re)⁻¹
    have := hC (toW τ (Units.mk0 _ (Complex.ofReal_ne_zero.2 q.ne'))) (b i)
    rw [norm_basis w, Units.val_mk0, Complex.norm_real, Real.norm_of_nonneg q.le, Real.rpow_inv_rpow p.le (mul_ne_zero two_ne_zero h)] at this
    have := le_of_mul_le_mul_right this (norm_pos_iff.2 (b.ne_zero i))
    linarith [le_abs_self C]

theorem pure_iff [NumberField F] {b l u} (w : IsOrderedWeightBasis (n := n) a b l u) {ψ : ArchimedeanWeilGroup.ComplexParameter₄}
    (h : ∀ b l u, IsOrderedWeightBasis (n := n) a b l u → ψ = Finset.univ.val.map fun i => (l i, u i)) : HasExponentRealPart a 0 ↔ ∀ p ∈ ψ, p.2.re = 0 := by
  constructor
  · rintro ⟨b, l, u, w, e⟩ p hp
    rw [h b l u w] at hp
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    exact e i
  · refine fun e => ⟨b, l, u, w, fun i => e (l i, u i) ?_⟩
    rw [h b l u w]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)

open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr in
theorem simple_complex (c : Fin n → ℤ × ℂ) (h : ∀ i, (c i).2.re = 0) : InducedModule.Simp (RankinSelbergTheory.UnitaryExponents.ComplexPrincipalSeries c) := by
  have g := InducedModule.LocalUniqueMaximal.gkP c
  refine ⟨fun e => ?_, fun N le gk => or_iff_not_imp_right.2 fun ne => ?_⟩
  · obtain ⟨R, hR, -⟩ := InducedModule.complex_principalSeries_unique_maximal n c fun i j _ => by rw [h, h]; exact zero_lt_one.trans_eq (zero_add _).symm
    exact not_lt_bot (hR.trans_eq e)
  obtain ⟨f₁, h₁, hn⟩ := SetLike.exists_of_lt (lt_of_le_of_ne le ne)
  obtain ⟨f₀, h₀, z, w⟩ := (InducedModule.sepa_holds ℂ n _ (RankinSelbergTheory.UnitaryExponents.ComplexPrincipalSeries c) le_rfl fun k hk f hf => (g f hf).2.2.1 k hk).1 N le
    (fun k hk f hf => (gk f hf).2.2.1 k hk) f₁ h₁ hn
  have b := InducedModule.StableSubspacesSchur.isGK_bot (𝕜 := ℂ) (n := n)
  have v := InducedModule.coefficientsDeterminedByJets ℂ n (fun i => chC (c i).1 (c i).2) (fun i => chC (c i).1 (c i).2) (N.prod ⊥) (fun _ => ⟨G.qcC _ _, G.qcC _ _⟩)
    (fun p hp => ⟨le hp.1, bot_le (a := RankinSelbergTheory.UnitaryExponents.ComplexPrincipalSeries c) hp.2, fun k hk => ⟨(gk _ hp.1).2.2.1 k hk, (b _ hp.2).2.2.1 k hk⟩,
      fun X => ⟨(gk _ hp.1).2.2.2 X, (b _ hp.2).2.2.2 X⟩⟩) f₀ h₀ 0 (zero_mem _) fun p hp => (z _ hp.1).trans (by simp [LocalHarmonicAnalysis.Lr.pr])
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  refine (LocalHarmonicAnalysis.irreducible_principalSeries_complex n _ (fun _ => G.qcC _ _) (fun i x hx => ?_) f₀ f (G.continuous_of_smoothG h₀.1) (G.continuous_of_smoothG (le hf).1) h₀.2.2 (le hf).2.2
    ((v (f, 0) ⟨hf, zero_mem _⟩).trans (funext fun _ => by simp [LocalHarmonicAnalysis.Lr.pr]))).resolve_left fun e => w (by simp [e, LocalHarmonicAnalysis.Lr.pr])
  rw [G.norm_complexCharacter _ _ hx, h, mul_zero, Real.rpow_zero]

theorem unique_class {Φ : Type} {S S' : Φ → Prop} {t : Φ → (Quaternion ℝ)ˣ → ℂ} {Q : Representation ℂ (W τ) (Fin n → ℂ) → Prop}
    (q : ∀ b, Q b ↔ ∃ φ, S φ ∧ Cls b (t φ)) (one : ∃! φ, S' φ) (same : ∀ φ, S' φ ↔ S φ)
    (ex : ∀ φ, S φ → ∃ a : Representation ℂ (W τ) (Fin n → ℂ), Cls a (t φ)) :
    ∃ a : Representation ℂ (W τ) (Fin n → ℂ), ∀ b, Q b ↔ Nonempty (a.Equiv b) := by
  obtain rfl : S' = S := funext fun φ => propext (same φ)
  obtain ⟨φ, s, u⟩ := one
  obtain ⟨a, c⟩ := ex φ s
  refine ⟨a, fun b => (q b).trans ⟨?_, fun e => ⟨φ, s, ((wAll.w4a F τ _ a _ c).2.2.2.2 _ b).1 e⟩⟩⟩
  rintro ⟨ψ, s', c'⟩
  exact wAll.w2 F τ _ a _ b _ c (u ψ s' ▸ c')

theorem real [NumberField F] (B : St_bridge) (pos : 0 < n) (hτ : ArchimedeanWeilGroup.IsRealEmbedding τ) : Standard (n := n) (τ := τ) IsRealParameterOf where
  module R a := ⟨fun ⟨b, l, u, e, x, h1, h2, h3, h⟩ => ⟨_, h, b, l, u, e, x, h1, h2, h3, rfl⟩,
    fun ⟨_, h, b, l, u, e, x, h1, h2, h3, m⟩ => ⟨b, l, u, e, x, h1, h2, h3, (congrArg R m).mpr h⟩⟩
  data a M r := by
    obtain ⟨φ, ⟨β, c, ε, cd, an, rfl, rfl⟩, cl⟩ := ((wAll.w3 F τ _ a n).1 hτ _).1 r
    obtain ⟨S, A⟩ := LocalHarmonicAnalysis.Lr.admissible_real LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv n β c ε cd an
    obtain ⟨b, l, u, -, -, -, w, -⟩ := r
    have p : HasExponentRealPart a 0 ↔ ∀ i, (c i).2 = 0 := (pure_iff w fun b l u w => (wAll.w3e.2.2.2 F τ _ a n b l u w).1 _ cl).trans
      ⟨fun h i => AutomorphicRepComparison.Lt.res_of h _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i)),
        fun h => AutomorphicRepComparison.Lt.res_re fun p hp => by obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp; exact h i⟩
    refine ⟨_, _, _, S, rfl, A, p.trans ⟨fun h => funext fun _ => h _, fun h => β.surj.forall.2 (congrFun h)⟩, fun h => ?_⟩
    exact (InducedModule.simD n β c ε cd).2 (fun s t => (p.1 h s).trans (p.1 h t).symm) (InducedModule.uniqueMaximal_all n β c ε cd trivial (.inl an))
  quotient a M r := InducedModule.stdAll.2 F τ n a M hτ trivial r
  bounded a M := fun ⟨_, _, _, _, _, _, w, _⟩ => bounded w
  parameter σ := by
    have := σ.nontriv
    obtain ⟨v, hv⟩ := exists_ne (0 : σ.E)
    have m := fun P => ((B ℝ n pos σ).2.2 v hv P).2.2
    refine unique_class (fun b => (wAll.w3 F τ _ b n).1 hτ _) (LocalHarmonicAnalysis.langlandsUnitaryReal₂ n σ v hv) (fun φ => ?_) ?_
    · exact exists₃_congr fun β c ε => and_congr_right' (and_congr_right' (and_congr_right' (m _).symm))
    · rintro _ ⟨β, c, ε, cd, an, rfl, -⟩
      exact (ArchimedeanWeilGroup.w3b wAll.l1 F τ hτ n β c ε cd an).imp fun _ h => h.1

theorem complex [NumberField F] (B : St_bridge) (pos : 0 < n) (hτ : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ) : Standard (n := n) (τ := τ) IsComplexParameterOf where
  module R a := ⟨fun ⟨b, l, u, w, h⟩ => ⟨_, h, b, l, u, w, rfl⟩, fun ⟨_, h, b, l, u, w, m⟩ => ⟨b, l, u, w, (congrArg R m).mpr h⟩⟩
  data a M r := by
    obtain ⟨φ, ⟨c, an, rfl, rfl⟩, cl⟩ := ((wAll.w3 F τ _ a n).2 hτ _).1 r
    obtain ⟨b, l, u, w, -⟩ := r
    have p : HasExponentRealPart a 0 ↔ ∀ i, (c i).2.re = 0 := (pure_iff w fun b l u w => (wAll.w3e.2.2.2 F τ _ a n b l u w).2 _ cl).trans
      ⟨fun h i => h _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i)),
        fun h p hp => by obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp; exact h i⟩
    exact ⟨_, _, _, ⊥, congrArg _ (AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite _), LocalHarmonicAnalysis.Lr.admissible_principalSeries_complex (fun i => (c i).1) (fun i => (c i).2) an,
      p.trans ⟨fun h => funext h, congrFun⟩, fun h => simple_complex c (p.1 h)⟩
  quotient a M r := InducedModule.stdAll.1 F τ n a M hτ r
  bounded a M := fun ⟨_, _, _, w, _⟩ => bounded w
  parameter σ := by
    have := σ.nontriv
    obtain ⟨v, hv⟩ := exists_ne (0 : σ.E)
    have m := fun P => ((B ℂ n pos σ).2.2 v hv P).2.2
    refine unique_class (fun b => (wAll.w3 F τ _ b n).2 hτ _) (LocalHarmonicAnalysis.langlandsUnitaryComplex₂ n σ v hv) (fun φ => ?_) ?_
    · exact exists_congr fun c => and_congr_right' (and_congr_right' (m _).symm)
    · rintro _ ⟨c, -, rfl, -⟩
      exact (wAll.w3e.2.2.1 F τ n).2 hτ _ (by simp)
end StandardModule

theorem s_standard (b : St_bridge) : St_standard := fun _ _ _ _ _ pos => ⟨StandardModule.real b pos, StandardModule.complex b pos⟩

end MainClauses.ArithmeticGeometry.Infinity
