import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.NilpotentEvaluation
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.CoefficientIsomorphism
import Mathlib.RingTheory.AdicCompletion.Topology
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.PowerSeriesQuotients
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.LatticeFiniteness
section

noncomputable section
namespace ChangeOfWeight
namespace ShiftedPointRestriction
open MvPowerSeries MvPowerSeries.WithPiTopology

section core
variable {O : Type} [CommRing O] [IsDomain O] [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]
  [IsLinearTopology O O] [CompleteSpace O] [T2Space O]

theorem regCore {N : ℕ} (V : Finset (Fin N)) (b : Fin N → O) (hb : ∀ s, IsTopologicallyNilpotent (b s))
    (hb' : ∀ s, IsTopologicallyNilpotent ((-b) s)) (hb0 : ∀ s, s ∉ V → b s = 0) :
    (Ideal.span ((fun s => (X s : MvPowerSeries (Fin N) O) - C (b s)) '' (V : Set (Fin N)))).IsPrime ∧
    (∀ c : O, C c ∈ Ideal.span ((fun s => (X s : MvPowerSeries (Fin N) O) - C (b s)) '' (V : Set (Fin N))) →
      c = 0) ∧
    (∀ s, s ∉ V → ∀ c : O,
      (X s : MvPowerSeries (Fin N) O) - C c ∉ Ideal.span ((fun s => (X s : MvPowerSeries (Fin N) O) - C (b s)) '' (V : Set (Fin N)))) := by
  rw [← ker_evalVariablesAt V b hb hb' hb0]
  haveI : IsDomain (MvPowerSeries (Fin N) O) := NoZeroDivisors.to_isDomain _
  refine ⟨RingHom.ker_isPrime _, fun c hc => ?_, fun s hs c hc => ?_⟩
  · rw [RingHom.mem_ker, evalVariablesAt_C] at hc
    have := congrArg (coeff 0) hc
    simpa using this
  · rw [RingHom.mem_ker, map_sub, evalVariablesAt_X V b hb hb0, if_neg hs, evalVariablesAt_C] at hc
    have := congrArg (coeff (Finsupp.single s 1)) hc
    simp [coeff_X, coeff_C] at this
end core

def vSet {N r : ℕ} (j : Fin r → Fin N) (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun s => ∃ i : Fin r, (i : ℕ) < k ∧ j i = s)

def bVal {O : Type} [Zero O] {N r : ℕ} (j : Fin r → Fin N) (k : ℕ) (v : Fin k → O) : Fin N → O := fun s =>
  if h : ∃ i : Fin r, (i : ℕ) < k ∧ j i = s then v ⟨h.choose, h.choose_spec.1⟩ else 0

theorem bVal_j {O : Type} [Zero O] {N r : ℕ} (j : Fin r → Fin N) (hj : Function.Injective j) (k : ℕ)
    (v : Fin k → O) (i : Fin r) (hi : (i : ℕ) < k) : bVal j k v (j i) = v ⟨i, hi⟩ := by
  have h : ∃ i' : Fin r, (i' : ℕ) < k ∧ j i' = j i := ⟨i, hi, rfl⟩
  rw [bVal, dif_pos h]
  have e : h.choose = i := hj h.choose_spec.2
  have e' : ((h.choose : Fin r) : ℕ) = i := congrArg Fin.val e
  congr 1
  exact Fin.ext e'

theorem bVal_out {O : Type} [Zero O] {N r : ℕ} (j : Fin r → Fin N) (k : ℕ) (v : Fin k → O) (s : Fin N)
    (hs : s ∉ vSet j k) : bVal j k v s = 0 := by
  rw [bVal, dif_neg]
  intro h; exact hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem bVal_mem {O : Type} [CommRing O] {N r : ℕ} (j : Fin r → Fin N) (k : ℕ) (v : Fin k → O) (P : Ideal O)
    (hv : ∀ i, v i ∈ P) (s : Fin N) : bVal j k v s ∈ P := by
  rw [bVal]; split_ifs
  · exact hv _
  · exact P.zero_mem

theorem parameterIdeal_eq_span_X_sub_C {O : Type} [CommRing O] {N r : ℕ} (j : Fin r → Fin N) (hj : Function.Injective j) (k : ℕ)
    (a : Fin k → MvPowerSeries (Fin N) O) (v : Fin k → O) (ha : ∀ i, a i = C (v i)) :
    parI (fun i => (X (j i) : MvPowerSeries (Fin N) O)) k a =
      Ideal.span ((fun s => (X s : MvPowerSeries (Fin N) O) - C (bVal j k v s)) '' (vSet j k : Set (Fin N))) := by
  unfold parI
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨j i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, rfl⟩), ?_⟩
    simp only
    rw [bVal_j j hj k v i hi, ha]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
    refine ⟨i, hi, ?_⟩
    simp only
    rw [bVal_j j hj k v i hi, ha]

end ShiftedPointRestriction
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight.AdicLimitSumFiniteness
open IsLocalRing

theorem parameterIdeal_zero_eq_bot {A : Type} [CommRing A] {r : ℕ} (σ : Fin r → A) (a : Fin 0 → A) : parI σ 0 a = ⊥ := by
  rw [parI, Ideal.span_eq_bot]
  rintro x ⟨i, hi, -⟩
  exact absurd hi (Nat.not_lt_zero _)

theorem parameterIdeal_succ_eq_sup {A : Type} [CommRing A] {r : ℕ} (σ : Fin r → A) (k : ℕ) (hk : k < r) (a : Fin (k + 1) → A) :
    parI σ (k + 1) a = parI σ k (Fin.init a) ⊔ Ideal.span {σ ⟨k, hk⟩ - a (Fin.last k)} := by
  apply le_antisymm
  · rw [parI, Ideal.span_le]
    rintro x ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · refine Ideal.mem_sup_left (Ideal.subset_span ⟨i, h, ?_⟩)
      simp [Fin.init]
    · refine Ideal.mem_sup_right (Ideal.subset_span ?_)
      have hi' : i = ⟨k, hk⟩ := Fin.ext h
      subst hi'
      rfl
  · refine sup_le ?_ ?_
    · rw [parI, Ideal.span_le]
      rintro x ⟨i, hi, rfl⟩
      exact Ideal.subset_span ⟨i, Nat.lt_succ_of_lt hi, by simp [Fin.init]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.subset_span ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩

theorem parameterIdeal_zero_le {A : Type} [CommRing A] {r : ℕ} (σ : Fin r → A) (k : ℕ) (a : Fin k → A) :
    parI σ 0 (Fin.elim0 : Fin 0 → A) ≤ parI σ k a := by
  rw [parameterIdeal_zero_eq_bot]; exact bot_le

theorem finite_quotient_map_maximalIdeal_pow {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (hfin : Finite (A ⧸ maximalIdeal A))
    (I : Ideal A) (i : ℕ) : Finite ((A ⧸ I) ⧸ (maximalIdeal A ^ i).map (algebraMap A (A ⧸ I))) := by
  have h2 : Finite (A ⧸ maximalIdeal A ^ i) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) i
  let f : A →+* (A ⧸ I) ⧸ (maximalIdeal A ^ i).map (algebraMap A (A ⧸ I)) :=
    (Ideal.Quotient.mk _).comp (algebraMap A (A ⧸ I))
  have hf : Function.Surjective f :=
    (Ideal.Quotient.mk_surjective).comp Ideal.Quotient.mk_surjective
  have hle : maximalIdeal A ^ i ≤ RingHom.ker f := fun a ha => by
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
  refine Finite.of_surjective (Ideal.Quotient.lift _ f hle) fun y => ?_
  obtain ⟨a, rfl⟩ := hf y
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

end ChangeOfWeight.AdicLimitSumFiniteness
end
section

noncomputable section
namespace ChangeOfWeight
namespace VariableZeroRestriction
open MvPowerSeries IsLocalRing ChangeOfWeight.ShiftedPointRestriction

theorem ringY {O' : Type} [CommRing O'] {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] (oe : O ≃+* O')
    {N r c₁ : ℕ} (j : Fin r → Fin N) (jy : Fin N) (n : Fin r → ℕ) (a₀ : Fin r → O) (ϖ : O')
    [Algebra O' (MvPowerSeries (Fin N) O)] (A₀ : Subring (MvPowerSeries (Fin N) O))
    (hcomp : IsAdicComplete (maximalIdeal O) O) (hϖ : oe.symm ϖ ∈ maximalIdeal O) (hc : 1 ≤ c₁)
    (hj : Function.Injective j) (hjy : ∀ i, j i ≠ jy) (ha₀ : ∀ i, a₀ i ∈ maximalIdeal O)
    (halg : ∀ x : O', algebraMap O' (MvPowerSeries (Fin N) O) x = C (oe.symm x))
    (hA₀ : ∀ f, f ∈ A₀ ↔ ∀ d : Fin N →₀ ℕ, d jy ≠ 0 → coeff d f = 0)
    (I : Ideal (MvPowerSeries (Fin N) O))
    (hI : I = parI (fun i => X (j i) - C (a₀ i)) r (parameterValues (MvPowerSeries (Fin N) O) ϖ c₁ n)) :
    ∃ e : MvPowerSeries (Fin N) O ⧸ I ≃+ (ℕ → MvPowerSeries (Fin N) O ⧸ (I ⊔ Ideal.span {X jy})),
      (∀ c ∈ A₀, ∀ x k, e (Ideal.Quotient.mk I c * x) k = Ideal.Quotient.mk _ c * e x k) ∧
      (∀ x k, e (Ideal.Quotient.mk I (X jy) * x) k = if k = 0 then 0 else e x (k - 1)) ∧
      (∀ x, e x 0 = Ideal.Quotient.factor le_sup_left x) ∧
      ∀ c ∈ A₀, e (Ideal.Quotient.mk I c) = fun k => if k = 0 then Ideal.Quotient.mk _ c else 0 := by
  classical
  let _ : WithIdeal O := ⟨maximalIdeal O⟩
  have hadic : IsAdic (maximalIdeal O) := rfl
  obtain ⟨hcs, ht2⟩ := (IsAdic.isAdicComplete_iff hadic).1 hcomp
  let v : Fin r → O := fun i => a₀ i + oe.symm (ϖ ^ c₁ * (n i : O'))
  have hv : ∀ i, v i ∈ maximalIdeal O := by
    intro i
    refine add_mem (ha₀ i) ?_
    simp only [map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hϖ _ (by omega))
  have hpar : parI (fun i => (X (j i) : MvPowerSeries (Fin N) O) - C (a₀ i)) r
      (parameterValues (MvPowerSeries (Fin N) O) ϖ c₁ n) = parI (fun i => X (j i)) r (fun i => C (v i)) := by
    unfold parI
    congr 1
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by simp [parameterValues, halg, v, sub_sub, map_add]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by simp [parameterValues, halg, v, sub_sub, map_add]⟩
  have heq := parameterIdeal_eq_span_X_sub_C j hj r (fun i => C (v i)) v (fun i => rfl)
  have hb : ∀ s, IsTopologicallyNilpotent (bVal j r v s) := fun s =>
    WithIdeal.isTopologicallyNilpotent_of_mem (bVal_mem j r v _ hv s)
  have hb' : ∀ s, IsTopologicallyNilpotent ((-bVal j r v) s) := fun s =>
    WithIdeal.isTopologicallyNilpotent_of_mem
      (show (-bVal j r v) s ∈ maximalIdeal O from (maximalIdeal O).neg_mem_iff.2 (bVal_mem j r v _ hv s))
  have hVs : vSet j r = Finset.univ.image j := by
    ext s; simp [vSet]
  have hcard : Fintype.card {s // s ∉ vSet j r} = N - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hVs, Finset.card_image_of_injective _ hj]
    simp
  have hV : jy ∉ vSet j r := by
    rw [hVs, Finset.mem_image]
    rintro ⟨i, _, h⟩
    exact hjy i h
  let eτ : Fin (N - r) ≃ {s // s ∉ vSet j r} := (Fintype.equivFinOfCardEq hcard).symm
  let rho := evalToComplementRingHom (vSet j r) (bVal j r v) eτ hb
  have hker : I = RingHom.ker rho := by
    rw [hI, hpar, heq, ← ker_evalVariablesAt _ _ hb hb' (bVal_out j r v), ker_rho _ _ _ hb (bVal_out j r v)]
  have hy : rho (X jy) = X (eτ.symm ⟨jy, hV⟩) := by
    simp only [rho]
    rw [rho_X, rhoPt, dif_neg hV]
  have h0 : ∀ c ∈ A₀, yFree (eτ.symm ⟨jy, hV⟩) (rho c) := by
    intro c hc
    have hc' : setVariablesZero {jy} c = c := (yFree_iff jy c).1 ((hA₀ c).1 hc)
    rw [yFree_iff]
    simp only [rho]
    rw [← specialisation_setVarsZero_comm _ _ _ hb jy hV, hc']
  exact exists_coeff_equiv_quotient rho (rho_surj _ _ _ hb) I hker (X jy) _ hy A₀ h0

end VariableZeroRestriction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
open MvPowerSeries IsLocalRing ChangeOfWeight.ShiftedPointRestriction ChangeOfWeight.VariableZeroRestriction

theorem stdYHolds : ChangeOfWeight.T.StandardModulePowerSeries := by
  intro F _ O' _ L s ϖ hL lam hlam O _ _ _ oe N r c₁ j jy n a₀ _ _ A₀ Vy V₀ hnoe hcomp hϖ hc hj hjy ha₀ halg
    hA₀ hVy hV₀
  classical
  obtain ⟨e, he1, he2, he0, heC⟩ := ringY oe j jy n a₀ ϖ A₀ hcomp hϖ hc hj hjy ha₀ halg hA₀ _ rfl
  obtain ⟨ε, hε, hεa, hF⟩ := hVy
  obtain ⟨ε₀, hε₀, hεa₀, hF₀⟩ := hV₀
  haveI := hL.pid
  obtain ⟨nb, ⟨bs⟩⟩ := ChangeOfWeight.StandardClassicalModule.basis_ex L s lam Finset.univ
  have hO : ∀ x : O', algebraMap O' (MvPowerSeries (Fin N) O) x ∈ A₀ := by
    intro x
    rw [halg, hA₀]
    intro d hd
    rw [coeff_C, if_neg]
    rintro rfl
    exact hd rfl
  have he0' : ∀ (a : MvPowerSeries (Fin N) O) x,
      e (Ideal.Quotient.mk _ a * x) 0 = Ideal.Quotient.mk _ a * e x 0 := by
    intro a x
    rw [he0, he0, map_mul, Ideal.Quotient.factor_mk]
  have hdec : ∀ i, ∀ m ∈ maximalIdeal (MvPowerSeries (Fin N) O) ^ i, ∃ b ∈ A₀,
      b ∈ maximalIdeal (MvPowerSeries (Fin N) O) ^ i ∧ ∃ c, m = b + X jy * c := by
    intro i m hm
    obtain ⟨b, hb, hbi, c, hc⟩ := exists_variable_free_add_X_mul_of_mem_pow jy i m hm
    exact ⟨b, (hA₀ b).2 hb, hbi, c, hc⟩
  obtain ⟨eV, hact, hA0, hy, hfa, hfb, h0⟩ := exists_coeff_equiv_module (maximalIdeal _) (X_mem_max jy) hdec hO e he1 he2 he0' heC
    bs (hL.act lam hlam Finset.univ) Vy V₀ ε ε₀ hε hεa hF hε₀ hεa₀ hF₀
  refine ⟨isCokernelOfSmul_of_coeff _ Vy V₀ eV hact hy hfa hfb h0, ?_, ?_, eV, hact, hA0, hy, hfa, hfb⟩
  · intro v
    apply ε₀.injective
    ext f
    rw [hε₀, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)),
      zero_mul, map_zero, LinearMap.zero_apply]
  · intro a
    obtain ⟨b, hb, -, c, hc⟩ := hdec 0 a (by simp)
    exact ⟨b, hb, c, hc⟩

end ChangeOfWeight
end
end
