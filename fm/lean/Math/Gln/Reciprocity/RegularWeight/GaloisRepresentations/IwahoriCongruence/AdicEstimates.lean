import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.ShimuraVarietyStatement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Main
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.NonOrdinaryVanishing
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.TwistedInvolution
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.FromShimuraVariety
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section
open scoped Classical NumberField
open Polynomial NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace AdicRootNormEstimates

section
variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem sum_lt {α : Type} (s : Finset α) (f : α → F) {c : ℝ} (hc : 0 < c) (h : ∀ a ∈ s, ‖f a‖ < c) :
    ‖∑ a ∈ s, f a‖ < c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (h a (Finset.mem_insert_self a s)) ?_)
    exact ih fun b hb => h b (Finset.mem_insert_of_mem hb)

theorem ultra_root {P : F[X]} (hP : P.Monic) {x : F}
    (h : ∀ i < P.natDegree, ‖P.coeff i‖ * ‖x‖ ^ i < ‖x‖ ^ P.natDegree) (hx : 0 < ‖x‖ ^ P.natDegree) :
    P.eval x ≠ 0 := by
  intro h0
  rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at h0
  have hs : ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i‖ < ‖x ^ P.natDegree‖ := by
    rw [norm_pow]
    exact sum_lt _ _ hx fun i hi => by rw [norm_mul, norm_pow]; exact h i (Finset.mem_range.1 hi)
  have e : x ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
  rw [e, norm_neg] at hs
  exact lt_irrefl _ hs

theorem int_norm {s : F} (hs : IsIntegral ℤ s) : ‖s‖ ≤ 1 := by
  by_contra h1
  push Not at h1
  obtain ⟨P, hP, hPs⟩ := hs
  have hm : (P.map (algebraMap ℤ F)).Monic := hP.map _
  have hd : (P.map (algebraMap ℤ F)).natDegree = P.natDegree := hP.natDegree_map _
  refine ultra_root hm (x := s) (fun i hi => ?_) (pow_pos (lt_trans one_pos h1) _) (by rwa [eval_map, ← aeval_def])
  rw [hd] at hi ⊢
  rw [coeff_map, eq_intCast]
  calc ‖((P.coeff i : ℤ) : F)‖ * ‖s‖ ^ i ≤ 1 * ‖s‖ ^ i := by
        gcongr; exact IsUltrametricDist.norm_intCast_le_one F _
    _ = ‖s‖ ^ i := one_mul _
    _ < ‖s‖ ^ P.natDegree := pow_lt_pow_right₀ h1 hi
end

section
variable {l : ℕ} [Fact l.Prime]

theorem q_ne {Q : ℚ_[l][X]} (hQ : Q.Monic) (hc : ∀ i < Q.natDegree, ‖Q.coeff i‖ < 1) {x : Ql l} (hx : 1 ≤ ‖x‖) :
    aeval x Q ≠ 0 := by
  rw [aeval_def, ← eval_map]
  have hm : (Q.map (algebraMap ℚ_[l] (Ql l))).Monic := hQ.map _
  have hd : (Q.map (algebraMap ℚ_[l] (Ql l))).natDegree = Q.natDegree := hQ.natDegree_map _
  refine ultra_root hm (fun i hi => ?_) (pow_pos (lt_of_lt_of_le one_pos hx) _)
  rw [hd] at hi ⊢
  rw [coeff_map]
  have hn : ‖algebraMap ℚ_[l] (Ql l) (Q.coeff i)‖ = ‖Q.coeff i‖ := PadicAlgCl.norm_extends l (Q.coeff i)
  rw [hn]
  calc ‖Q.coeff i‖ * ‖x‖ ^ i < 1 * ‖x‖ ^ i := by
        gcongr
        exact hc i hi
    _ = ‖x‖ ^ i := one_mul _
    _ ≤ ‖x‖ ^ Q.natDegree := pow_le_pow_right₀ hx hi.le

theorem norm_nat {n : ℕ} (hn : ¬ l ∣ n) : ‖(n : Ql l)‖ = 1 := by
  have e : (n : Ql l) = algebraMap ℚ_[l] (Ql l) (n : ℚ_[l]) := (map_natCast _ n).symm
  rw [e, PadicAlgCl.norm_extends l, Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hn

theorem norm_ge {x : Ql l} (hx : x ≠ 0) {n : ℕ} (hn : ¬ l ∣ n) (hi : IsIntegral ℤ ((n : Ql l) / x)) : 1 ≤ ‖x‖ := by
  have h := int_norm hi
  rw [norm_div, norm_nat hn, div_le_one (norm_pos_iff.2 hx)] at h
  exact h
end

theorem not_dvd_residue_card {k : Fld} [NumberField k] {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) {l : ℕ} (hl : l.Prime)
    (hlv : (l : Zb) ∉ v.P) : ¬ l ∣ UnitarySimilitudeShimura.qw w := by
  intro hd
  have hmax := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  obtain ⟨r, _, n, hr, e⟩ := FiniteField.card' (𝓞 k ⧸ w.asIdeal)
  have h1 : (r : 𝓞 k) ∈ w.asIdeal := by
    have h2 : ((Fintype.card (𝓞 k ⧸ w.asIdeal) : ℕ) : 𝓞 k ⧸ w.asIdeal) = 0 := Nat.cast_card_eq_zero _
    rw [e, Nat.cast_pow] at h2
    have h3 := pow_eq_zero_iff (n.ne_zero) |>.1 h2
    rwa [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem] at h3
  rw [UnitarySimilitudeShimura.qw, Nat.card_eq_fintype_card, e] at hd
  have hlr : l = r := (Nat.prime_dvd_prime_iff_eq hl hr).1 (hl.dvd_of_dvd_pow hd)
  subst hlr
  apply hlv
  have := v.ov ▸ h1
  rw [Ideal.mem_comap, map_natCast] at this
  exact this

end AdicRootNormEstimates
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter UnitarySimilitudeShimura
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.J
def ConstituentRepIwahoriIntegral : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (I : Inf k B N) (T : Tower C I) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Subgroup (UnitarySimilitudeGroupType B C))
  (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)), Hyp k E₀ B N C S → T.Full E₀ → (∃ X : Pack T E₀ l, V.PIw X) → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) →
  (∃ K', T.sm K' ∧ K' ≤ K) →
  ConstU P → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → HasMultiplicityOneRegular P → HasGenericSplitParameters N P →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
    (∀ (w : Pl k) (ψ : Spl B N w) (K' : Subgroup (UnitarySimilitudeGroupType B C)) (_ : Model T E₀ K' ψ) (v : Over k w), T.sm K' → K' ≤ K →
      SplitE E₀ w → GoodAt E₀ K' ψ → (l : Zb) ∉ v.P →
      ∀ a y α c (z : ℂ), IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α → IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c →
        rt _ c y = z • y → HasFrobeniusCharpoly ι k v.P r (∏ i, (X - Polynomial.C (z * (qw w : ℂ) ^ (N - 1) / α i)))) ∧
    ∀ (w : Pl k) (ψ : Spl B N w) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (y : UnitarySimilitudeGroupType B C → ℂ) (u : ℕ → Bool → ℂ), SplitE E₀ w →
      V.IsIwahoriLevelAt E₀ K ψ → IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → Nonempty (V.IwahoriLevelModel T E₀ K ψ v c) → (l : Zb) ∉ v.P →
      y ∈ P ⊓ subgroupFixedVectors K (rt _) → y ≠ 0 → (∀ j ≤ N, ∀ b, hk K (rt _) (V.IwahoriHeckeFunction K ψ c j b) y = u j b • y) →
      (∀ j ≤ N, ∀ b, u j b ≠ 0) → (∀ j ≤ N, ∀ b, ∃ c : ℕ, IsIntegral ℤ ((qw w : ℂ) ^ c / u j b)) →
      IwN ι k v.P r (∏ i ∈ Finset.range N, (X * Polynomial.C (u (i + 1) false) - Polynomial.C ((qw w : ℂ) ^ (N - 1 - i) * u i true)))
def ConstituentRepIntegralOfInputs : Prop := V.IwahoriEichlerShimuraPackage → RDw → (∀ (l : ℕ) [Fact l.Prime], SemisimplificationKilling l ∧ Laws l) → ConstituentRepIwahoriIntegral
end EichlerShimuraIwahori.J
end
end
section
open scoped Classical TensorProduct
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeEigenvalueIntegrality₂
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.CongruenceOperatorEigenvalues

section
variable {L R M : Type} [Field L] [Ring R] [Algebra L R] [AddCommGroup M] [Module L M] [Module R M]
  [IsScalarTower L R M] {v : M}

theorem eig_mul {A B' : R} {a b : L} (hA : A • v = a • v) (hB : B' • v = b • v) : (A * B') • v = (a * b) • v := by
  rw [mul_smul, hB, smul_comm, hA, smul_smul, mul_comm]

theorem eig_lin {A B' : R} {a b : L} (hA : A • v = a • v) (hB : B' • v = b • v) (c d : L) :
    (c • A - d • B') • v = (c * a - d * b) • v := by
  rw [sub_smul, smul_assoc, smul_assoc, hA, hB, smul_smul, smul_smul, sub_smul]

theorem eig_list (f : ℕ → R) (fa : ℕ → L) (s : List ℕ) (h : ∀ i ∈ s, f i • v = fa i • v) :
    (s.map f).prod • v = (s.map fa).prod • v := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.prod_cons]
    exact eig_mul (h a (List.mem_cons_self ..)) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem eig_pow {A : R} {a : L} (hA : A • v = a • v) (n : ℕ) : (A ^ n) • v = (a ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact eig_mul ih hA

theorem eig_aeval {A : R} {a : L} (hA : A • v = a • v) (P : L[X]) : (aeval A P) • v = (P.eval a) • v := by
  induction P using Polynomial.induction_on with
  | C c => simp [Algebra.algebraMap_eq_smul_one, smul_assoc]
  | add p q hp hq => simp [add_smul, hp, hq]
  | monomial n c ih =>
    have e1 : aeval A (C c * X ^ (n + 1)) = aeval A (C c * X ^ n) * A := by
      rw [pow_succ, ← mul_assoc, map_mul _ (C c * X ^ n), aeval_X]
    rw [e1, eig_mul ih hA]
    simp [pow_succ, mul_assoc]
end

section
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {L : Type} [Field L] {ι : L ≃+* ℂ}

def eichlerShimuraScalar (ι : L ≃+* ℂ) (u : ℕ → Bool → ℂ) (N q : ℕ) (β : L) : L :=
  ((List.range N).map fun i => β * ι.symm (u (i + 1) false) - (q : L) ^ (N - 1 - i) * ι.symm (u i true)).prod

def totalProductScalar (ι : L ≃+* ℂ) (u : ℕ → Bool → ℂ) (N : ℕ) : L :=
  ((List.range (N + 1)).map fun j => ι.symm (u j false) * ι.symm (u j true)).prod

theorem un_scalarEichlerShimura_smul_eigenvector (Uh : ℕ → Bool → LevelHeckeFunctions K) (N q : ℕ) {y : Γ → ℂ} (u : ℕ → Bool → ℂ)
    (hu : ∀ j ≤ N, ∀ b, hk K (rt Γ) (Uh j b).1 y = u j b • y) (β : L) (B' : ℕ) (Q' : L[X]) :
    un ((scalarEichlerShimuraOperator Uh N q β ^ B' * aeval (heckeUProduct (L := L) Uh N) Q') • mkB K ι y) =
      ι (eichlerShimuraScalar ι u N q β ^ B' * Q'.eval (totalProductScalar ι u N)) • y := by
  have hg : ∀ j ≤ N, ∀ b, uGen (L := L) Uh j b • mkB K ι y = ι.symm (u j b) • mkB K ι y := fun j hj b => by
    apply underlyingFunction_injective K ι
    rw [uGen, big_gen, un_smul_eq_map_smul, RingEquiv.apply_symm_apply]
    exact hu j hj b
  have hE : scalarEichlerShimuraOperator Uh N q β • mkB K ι y = eichlerShimuraScalar ι u N q β • mkB K ι y := by
    refine eig_list _ _ _ fun i hi => ?_
    have hi' := List.mem_range.1 hi
    exact eig_lin (hg _ (by omega) _) (hg _ (by omega) _) _ _
  have hU : heckeUProduct (L := L) Uh N • mkB K ι y = totalProductScalar ι u N • mkB K ι y := by
    refine eig_list _ _ _ fun j hj => ?_
    have hj' := List.mem_range.1 hj
    exact eig_mul (hg _ (by omega) _) (hg _ (by omega) _)
  rw [eig_mul (eig_pow hE B') (eig_aeval hU Q'), un_smul_eq_map_smul]
  rfl
end

end HeckeEigenvalueIntegrality₂
end EichlerShimuraIwahori
end
end
section
open scoped Classical TensorProduct
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace AdicVanishingCriterion
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.CongruenceOperatorEigenvalues EichlerShimuraIwahori.HeckeEigenvalueIntegrality₂

variable {l : ℕ} [Fact l.Prime]

theorem one_le_norm_tall {ι : Ql l ≃+* ℂ} (u : ℕ → Bool → ℂ) (N q : ℕ) (hq : ¬ l ∣ q) (hu0 : ∀ j ≤ N, ∀ b, u j b ≠ 0)
    (hint : ∀ j ≤ N, ∀ b, ∃ c : ℕ, IsIntegral ℤ ((q : ℂ) ^ c / u j b)) : 1 ≤ ‖totalProductScalar ι u N‖ := by
  have h1 : ∀ j ≤ N, ∀ b, 1 ≤ ‖ι.symm (u j b)‖ := fun j hj b => by
    obtain ⟨c, hc⟩ := hint j hj b
    have hm := hc.map (ι.symm.toRingHom.toIntAlgHom)
    have e : (ι.symm.toRingHom.toIntAlgHom) ((q : ℂ) ^ c / u j b) = ((q ^ c : ℕ) : Ql l) / ι.symm (u j b) := by
      simp [map_div₀, map_pow, map_natCast]
    rw [e] at hm
    refine AdicRootNormEstimates.norm_ge (by simpa using hu0 j hj b) (fun hd => hq ((Fact.out : l.Prime).dvd_of_dvd_pow hd)) hm
  unfold totalProductScalar
  have key : ∀ s : List ℕ, (∀ j ∈ s, j ≤ N) →
      1 ≤ ‖(s.map fun j => ι.symm (u j false) * ι.symm (u j true)).prod‖ := by
    intro s
    induction s with
    | nil => simp
    | cons a s ih =>
      intro hs
      simp only [List.map_cons, List.prod_cons, norm_mul]
      have ha := hs a (List.mem_cons_self ..)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (h1 a ha false) (h1 a ha true))
        (ih fun j hj => hs j (List.mem_cons_of_mem _ hj))
  exact key _ fun j hj => Nat.lt_succ_iff.1 (List.mem_range.1 hj)

variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V₀ : Type} [AddCommGroup V₀] [Module ℚ_[l] V₀]
  {R₀ : Γ →* Module.End ℚ_[l] V₀} {ι : Ql l ≃+* ℂ}

theorem zero_of_Z {y : Γ → ℂ} (E : Module.End (Ql l) (Ql l ⊗[ℚ_[l]] subgroupFixedVectors K R₀))
    (hZ : ∀ (Z : RR K (Ql l)) (lamL : Ql l), un (Z • mkB K ι y) = ι lamL • y →
      ∃ m : ℕ, (E * act (genV (Ql l) R₀) Z * E - lamL • E) ^ m = 0)
    (Z : RR K (Ql l)) {lam : Ql l} (hlam : lam ≠ 0) (hZy : un (Z • mkB K ι y) = ι lam • y)
    {x : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K R₀} (hEx : E x = x) (hZx : act (genV (Ql l) R₀) Z x = 0) : x = 0 := by
  obtain ⟨m, hm⟩ := hZ (lam⁻¹ • Z) 1 (by
    rw [smul_assoc, un_smul_eq_map_smul, hZy, smul_smul, ← map_mul, inv_mul_cancel₀ hlam])
  refine SandwichEigenvalueNilpotency.zero_of_nil one_ne_zero hm hEx ?_
  have : act (genV (Ql l) R₀) (lam⁻¹ • Z) x = 0 := by
    simp only [UnitarySimilitudeShimura.D.act, map_smul, LinearMap.smul_apply] at hZx ⊢
    rw [hZx, smul_zero]
  rw [this, map_zero]

theorem core2 (Uh : ℕ → Bool → LevelHeckeFunctions K) (N q : ℕ) (hq : ¬ l ∣ q) {y : Γ → ℂ} (u : ℕ → Bool → ℂ)
    (hu : ∀ j ≤ N, ∀ b, hk K (rt Γ) (Uh j b).1 y = u j b • y) (hu0 : ∀ j ≤ N, ∀ b, u j b ≠ 0)
    (hint : ∀ j ≤ N, ∀ b, ∃ c : ℕ, IsIntegral ℤ ((q : ℂ) ^ c / u j b))
    (E : Module.End (Ql l) (Ql l ⊗[ℚ_[l]] subgroupFixedVectors K R₀))
    (hZ : ∀ (Z : RR K (Ql l)) (lamL : Ql l), un (Z • mkB K ι y) = ι lamL • y →
      ∃ m : ℕ, (E * act (genV (Ql l) R₀) Z * E - lamL • E) ^ m = 0)
    {g : Module.End ℚ_[l] V₀} (hg : CommutesWithGroup R₀ g)
    (hkil : ∃ B' : ℕ, V.KillsOrdinaryPart (subgroupFixedVectors K R₀) (V.ProdUOperators N fun j b => hk K R₀ (Uh j b).1)
      (V.eichlerShimuraOperator N q (fun j b => hk K R₀ (Uh j b).1) g ^ B'))
    {β : Ql l} {x : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K R₀} (hx0 : x ≠ 0) (hEx : E x = x) (hgx : galoisRestrictFixedVectorsBaseChange (Ql l) K hg x = β • x) :
    eichlerShimuraScalar ι u N q β = 0 := by
  obtain ⟨B', hK⟩ := hkil
  obtain ⟨Q, hQ, hQc, h0⟩ := IwahoriHeckeIntertwiningRestriction.restricted_operator_eq_zero_of_kilO N q (uW := fun j b => heckeOperatorOnFixedVectors R₀ (Uh j b))
    (fun j b x => coe_heckeOperatorOnFixedVectors R₀ (Uh j b) x) (gW := galoisRestrictFixedVectors K hg) (fun x => coe_galoisRestrictFixedVectors hg x) hK
  have hZx := act_scalarEichlerShimura_eq_zero_of_eigenvector Uh N q hg h0 hgx
  by_contra hne
  have hQt : (Q.map (algebraMap ℚ_[l] (Ql l))).eval (totalProductScalar ι u N) ≠ 0 := by
    rw [eval_map, ← aeval_def]
    exact AdicRootNormEstimates.q_ne hQ hQc (one_le_norm_tall u N q hq hu0 hint)
  exact hx0 (zero_of_Z E hZ _ (mul_ne_zero (pow_ne_zero _ hne) hQt) (un_scalarEichlerShimura_smul_eigenvector Uh N q u hu β B' _) hEx hZx)

end AdicVanishingCriterion
end EichlerShimuraIwahori
end
end
section
open scoped Classical TensorProduct
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace CongruenceRelationAnnihilator
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.CongruenceOperatorEigenvalues EichlerShimuraIwahori.HeckeEigenvalueIntegrality₂ EichlerShimuraIwahori.IwahoriHeckeIntertwiningRestriction

variable {l : ℕ} [Fact l.Prime]

theorem exists_monic_mul_aeval_prodU_eq_zero {V₀ : Type} [AddCommGroup V₀] [Module ℚ_[l] V₀] {W₀ : Submodule ℚ_[l] V₀} (N : ℕ)
    {uW : ℕ → Bool → Module.End ℚ_[l] W₀} {u : ℕ → Bool → Module.End ℚ_[l] V₀}
    (hu : ∀ j b, IsRestrictionOfEnd (uW j b) (u j b)) {FW : Module.End ℚ_[l] W₀} {F : Module.End ℚ_[l] V₀} (hF : IsRestrictionOfEnd FW F)
    (h : V.KillsOrdinaryPart W₀ (V.ProdUOperators N u) F) :
    ∃ Q : ℚ_[l][X], Q.Monic ∧ (∀ i < Q.natDegree, ‖Q.coeff i‖ < 1) ∧ FW * aeval (V.ProdUOperators N uW) Q = 0 := by
  obtain ⟨Q, hQ, hQc, hK⟩ := h
  refine ⟨Q, hQ, hQc, LinearMap.ext fun x => Subtype.ext ?_⟩
  have hA : IsRestrictionOfEnd (V.ProdUOperators N uW) (V.ProdUOperators N u) := IsRestrictionOfEnd.prod (fun j => (hu _ _).mul (hu _ _)) _
  rw [Module.End.mul_apply, hF _, (hA.aeval Q) x]
  exact hK x x.2

variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V₀ : Type} [AddCommGroup V₀] [Module ℚ_[l] V₀]
  {R₀ : Γ →* Module.End ℚ_[l] V₀} {ι : Ql l ≃+* ℂ}

theorem core2i (Uh : ℕ → Bool → LevelHeckeFunctions K) (N q : ℕ) (hq : ¬ l ∣ q) {y : Γ → ℂ} (u : ℕ → Bool → ℂ)
    (hu : ∀ j ≤ N, ∀ b, hk K (rt Γ) (Uh j b).1 y = u j b • y) (hu0 : ∀ j ≤ N, ∀ b, u j b ≠ 0)
    (hint : ∀ j ≤ N, ∀ b, ∃ c : ℕ, IsIntegral ℤ ((q : ℂ) ^ c / u j b))
    (E : Module.End (Ql l) (Ql l ⊗[ℚ_[l]] subgroupFixedVectors K R₀))
    (hZ : ∀ (Z : RR K (Ql l)) (lamL : Ql l), un (Z • mkB K ι y) = ι lamL • y →
      ∃ m : ℕ, (E * act (genV (Ql l) R₀) Z * E - lamL • E) ^ m = 0)
    {g : Module.End ℚ_[l] V₀} (hg : CommutesWithGroup R₀ g)
    (hkil : ∃ B' : ℕ, V.KillsOrdinaryPart (subgroupFixedVectors K R₀) (V.ProdUOperators N fun j b => hk K R₀ (Uh j b).1) ((g - 1) ^ B'))
    {β : Ql l} {x : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K R₀} (hx0 : x ≠ 0) (hEx : E x = x) (hgx : galoisRestrictFixedVectorsBaseChange (Ql l) K hg x = β • x) :
    β = 1 := by
  obtain ⟨B', hK⟩ := hkil
  have h1 : IsRestrictionOfEnd (galoisRestrictFixedVectors K hg) g := fun x => coe_galoisRestrictFixedVectors hg x
  have hF : IsRestrictionOfEnd ((galoisRestrictFixedVectors K hg - 1) ^ B') ((g - 1) ^ B') := (h1.sub IsRestrictionOfEnd.one).pow B'
  obtain ⟨Q, hQ, hQc, h0⟩ := exists_monic_mul_aeval_prodU_eq_zero N (uW := fun j b => heckeOperatorOnFixedVectors R₀ (Uh j b))
    (fun j b x => coe_heckeOperatorOnFixedVectors R₀ (Uh j b) x) hF hK
  set Φ := Module.End.baseChangeHom ℚ_[l] (Ql l) (subgroupFixedVectors K R₀)
  have hΦ := congrArg Φ h0
  rw [map_zero, map_mul, map_pow, map_sub, map_one, ← Polynomial.aeval_algHom_apply] at hΦ
  have eU : Φ (V.ProdUOperators N fun j b => heckeOperatorOnFixedVectors R₀ (Uh j b)) = act (genV (Ql l) R₀) (heckeUProduct Uh N) := by
    simp only [V.ProdUOperators, heckeUProduct, uGen, UnitarySimilitudeShimura.D.act, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, map_mul, FreeAlgebra.lift_ι_apply]
    rfl
  rw [eU] at hΦ
  set Z₁ : RR K (Ql l) := aeval (heckeUProduct Uh N) (Q.map (algebraMap ℚ_[l] (Ql l)))
  have eZ : act (genV (Ql l) R₀) Z₁ = aeval (act (genV (Ql l) R₀) (heckeUProduct Uh N)) Q := by
    rw [UnitarySimilitudeShimura.D.act, ← Polynomial.aeval_algHom_apply, ← UnitarySimilitudeShimura.D.act, Polynomial.aeval_map_algebraMap]
  have hw : galoisRestrictFixedVectorsBaseChange (Ql l) K hg (act (genV (Ql l) R₀) Z₁ x) = β • act (genV (Ql l) R₀) Z₁ x := by
    have hc := act_comm (fun g' => gen_gal_comm (L := Ql l) hg g') Z₁
    rw [← Module.End.mul_apply, ← hc, Module.End.mul_apply, hgx, map_smul]
  have hpow : ∀ n : ℕ, ((Φ (galoisRestrictFixedVectors K hg) - 1) ^ n) (act (genV (Ql l) R₀) Z₁ x) =
      (β - 1) ^ n • act (genV (Ql l) R₀) Z₁ x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, Module.End.one_apply]
      have : Φ (galoisRestrictFixedVectors K hg) = galoisRestrictFixedVectorsBaseChange (Ql l) K hg := rfl
      rw [this, hw, pow_succ, ← smul_smul, sub_smul, one_smul]
  have hZx : act (genV (Ql l) R₀) (((β - 1) ^ B') • Z₁) x = 0 := by
    have eS : act (genV (Ql l) R₀) (((β - 1) ^ B') • Z₁) = ((β - 1) ^ B') • act (genV (Ql l) R₀) Z₁ := by
      simp only [UnitarySimilitudeShimura.D.act, map_smul]
    rw [eS, LinearMap.smul_apply, ← hpow, eZ, ← Module.End.mul_apply, hΦ]
    rfl
  by_contra hne
  have hQt : (Q.map (algebraMap ℚ_[l] (Ql l))).eval (totalProductScalar ι u N) ≠ 0 := by
    rw [eval_map, ← aeval_def]
    exact AdicRootNormEstimates.q_ne hQ hQc (AdicVanishingCriterion.one_le_norm_tall u N q hq hu0 hint)
  have hZy : un ((((β - 1) ^ B') • Z₁) • mkB K ι y) = ι ((β - 1) ^ B' * (Q.map (algebraMap ℚ_[l] (Ql l))).eval
      (totalProductScalar ι u N)) • y := by
    have h1 := un_scalarEichlerShimura_smul_eigenvector (ι := ι) Uh N q u hu 0 0 (Q.map (algebraMap ℚ_[l] (Ql l)))
    rw [pow_zero, one_mul, pow_zero, one_mul] at h1
    rw [smul_assoc, un_smul_eq_map_smul, h1, smul_smul, ← map_mul]
  exact hx0 (AdicVanishingCriterion.zero_of_Z E hZ _ (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hne)) hQt) hZy hEx hZx)

end CongruenceRelationAnnihilator
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori
namespace FixedVectorEigenvalueList
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.SandwichCombinationLevel

theorem list_fin {R : Type} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem eig_K {X : Pack T E₀ l} {ι : Ql l ≃+* ℂ} {K K₀ : Subgroup (UnitarySimilitudeGroupType B C)} (hle : K₀ ≤ K)
    [Fintype (K ⧸ K₀.subgroupOf K)] [FiniteDimensional ℚ_[l] (subgroupFixedVectors K₀ (X.R (N - 1)))]
    {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} {y₁ y : UnitarySimilitudeGroupType B C → ℂ} (hy : y ∈ P ⊓ subgroupFixedVectors K (rt _))
    {f₀ : LevelHeckeFunctions K₀ →₀ Ql l} {sw₀ : LevelHeckeFunctions K₀ → LevelHeckeFunctions K₀} {eR₀ : RR K₀ (Ql l)} (h₀ : IsSandwichCombination X ι K₀ P y₁ f₀ sw₀ eR₀)
    {f₁ : LevelHeckeFunctions K₀ →₀ Ql l} {sw₁ : LevelHeckeFunctions K₀ → LevelHeckeFunctions K₀} {eR₁ : RR K₀ (Ql l)} (h₁ : IsSandwichCombination X ι K₀ P y f₁ sw₁ eR₁)
    {f₂ : LevelHeckeFunctions K →₀ Ql l} {sw₂ : LevelHeckeFunctions K → LevelHeckeFunctions K} {eR₂ : RR K (Ql l)} (h₂ : IsSandwichCombination X ι K P y f₂ sw₂ eR₂)
    {h h' : RR K₀ (Ql l)} (hh : un (h • mkB K₀ ι y₁) = y) (hh' : un (h' • mkB K₀ ι y) = y₁)
    {r : Rep N (Ol l)}
    (hcp : ∀ g ∈ Gal k, ∀ hW : (∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f₀ sw₀),
          GaloisOnFixedVectors X K₀ g x ∈ LinearMap.range (EVf (X.R (N - 1)) f₀ sw₀)),
        (gen r g).val.charpoly = LinearMap.charpoly ((GaloisOnFixedVectors X K₀ g).restrict hW))
    {g : G} (hg : g ∈ Gal k) {β : Ql l} (hβ : β ∈ (gen r g).val.charpoly.roots) :
    ∃ x₂ : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K (X.R (N - 1)), x₂ ≠ 0 ∧ EVf (X.R (N - 1)) f₂ sw₂ x₂ = x₂ ∧
      GaloisOnFixedVectors X K g x₂ = β • x₂ := by
  set E := EVf (X.R (N - 1)) f₀ sw₀
  have hW : ∀ x ∈ LinearMap.range E, GaloisOnFixedVectors X K₀ g x ∈ LinearMap.range E := by
    rintro _ ⟨t, rfl⟩
    exact ⟨GaloisOnFixedVectors X K₀ g t, LinearMap.congr_fun (h₀.2.2.2.2.1 g) t⟩
  have hroot : (LinearMap.charpoly ((GaloisOnFixedVectors X K₀ g).restrict hW)).IsRoot β := by
    rw [← hcp g hg hW]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).1 hβ
  obtain ⟨x₀, hx₀⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ β).2 hroot).exists_hasEigenvector
  have hx0 : (x₀ : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K₀ (X.R (N - 1))) ≠ 0 := fun h0 => hx₀.2 (Subtype.ext h0)
  have hEx : E x₀ = x₀ := by
    obtain ⟨t, ht⟩ := x₀.2
    rw [← ht, ← Module.End.mul_apply, h₀.2.2.1]
  have hgx : GaloisOnFixedVectors X K₀ g x₀ = β • (x₀ : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K₀ (X.R (N - 1))) :=
    congrArg Subtype.val hx₀.apply_eq_smul
  exact CharpolyRootsNilpotent.transport hle hy h₀ h₁ h₂ hh hh' hx0 hEx hgx

end FixedVectorEigenvalueList
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori
namespace EichlerShimuraScalarEvaluation
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.SandwichCombinationLevel EichlerShimuraIwahori.CongruenceOperatorEigenvalues EichlerShimuraIwahori.HeckeEigenvalueIntegrality₂

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem eval_map_prod_eq_hscl (ι : Ql l ≃+* ℂ) (u : ℕ → Bool → ℂ) (q : ℕ) (β : Ql l) :
    ((∏ i ∈ Finset.range N, (Polynomial.X * Polynomial.C (u (i + 1) false) -
      Polynomial.C ((q : ℂ) ^ (N - 1 - i) * u i true))).map ι.symm.toRingHom).eval β = eichlerShimuraScalar ι u N q β := by
  rw [eichlerShimuraScalar, FixedVectorEigenvalueList.list_fin, Polynomial.map_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [map_mul, map_pow, map_natCast]
  ring

theorem iwN_of {X : Pack T E₀ l} {ι : Ql l ≃+* ℂ} {K K₀ : Subgroup (UnitarySimilitudeGroupType B C)} (hle : K₀ ≤ K)
    [Fintype (K ⧸ K₀.subgroupOf K)] [FiniteDimensional ℚ_[l] (subgroupFixedVectors K₀ (X.R (N - 1)))]
    {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} {y₁ y : UnitarySimilitudeGroupType B C → ℂ} (hy : y ∈ P ⊓ subgroupFixedVectors K (rt _))
    {f₀ : LevelHeckeFunctions K₀ →₀ Ql l} {sw₀ : LevelHeckeFunctions K₀ → LevelHeckeFunctions K₀} {eR₀ : RR K₀ (Ql l)} (h₀ : IsSandwichCombination X ι K₀ P y₁ f₀ sw₀ eR₀)
    {f₁ : LevelHeckeFunctions K₀ →₀ Ql l} {sw₁ : LevelHeckeFunctions K₀ → LevelHeckeFunctions K₀} {eR₁ : RR K₀ (Ql l)} (h₁ : IsSandwichCombination X ι K₀ P y f₁ sw₁ eR₁)
    {f₂ : LevelHeckeFunctions K →₀ Ql l} {sw₂ : LevelHeckeFunctions K → LevelHeckeFunctions K} {eR₂ : RR K (Ql l)} (h₂ : IsSandwichCombination X ι K P y f₂ sw₂ eR₂)
    {h h' : RR K₀ (Ql l)} (hh : un (h • mkB K₀ ι y₁) = y) (hh' : un (h' • mkB K₀ ι y) = y₁)
    {r : Rep N (Ol l)}
    (hcp : ∀ g ∈ Gal k, ∀ hW : (∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f₀ sw₀),
          GaloisOnFixedVectors X K₀ g x ∈ LinearMap.range (EVf (X.R (N - 1)) f₀ sw₀)),
        (gen r g).val.charpoly = LinearMap.charpoly ((GaloisOnFixedVectors X K₀ g).restrict hW))
    (Uh : ℕ → Bool → LevelHeckeFunctions K) {w : Pl k} (v : Over k w) (q : ℕ) (hq : ¬ l ∣ q) (u : ℕ → Bool → ℂ)
    (hu : ∀ j ≤ N, ∀ b, hk K (rt _) (Uh j b).1 y = u j b • y) (hu0 : ∀ j ≤ N, ∀ b, u j b ≠ 0)
    (hint : ∀ j ≤ N, ∀ b, ∃ c : ℕ, IsIntegral ℤ ((q : ℂ) ^ c / u j b))
    (hF : ∀ g ∈ Gal k, IsFrob k v.P g⁻¹ → ∃ B' : ℕ, V.KillsOrdinaryPart (subgroupFixedVectors K (X.R (N - 1)))
      (V.ProdUOperators N fun j b => hk K (X.R (N - 1)) (Uh j b).1)
      (V.eichlerShimuraOperator N q (fun j b => hk K (X.R (N - 1)) (Uh j b).1) (X.ρ (N - 1) g) ^ B'))
    (hIn : ∀ g ∈ Ine v.P ⊓ Gal k, ∃ B' : ℕ, V.KillsOrdinaryPart (subgroupFixedVectors K (X.R (N - 1)))
      (V.ProdUOperators N fun j b => hk K (X.R (N - 1)) (Uh j b).1) ((X.ρ (N - 1) g - 1) ^ B')) :
    IwN ι k v.P r (∏ i ∈ Finset.range N, (Polynomial.X * Polynomial.C (u (i + 1) false) -
      Polynomial.C ((q : ℂ) ^ (N - 1 - i) * u i true))) := by
  refine ⟨fun φ hφ => ?_, fun s hs => ?_⟩
  · have hg : φ⁻¹ ∈ Gal k := inv_mem hφ.1
    refine CharpolyRootsNilpotent.nil_of_roots _ _ fun β hβ => ?_
    obtain ⟨x₂, hx0, hEx, hgx⟩ := FixedVectorEigenvalueList.eig_K hle hy h₀ h₁ h₂ hh hh' hcp hg hβ
    rw [galoisOnFixedVectors_of_mem X K hg] at hgx
    rw [eval_map_prod_eq_hscl]
    exact AdicVanishingCriterion.core2 Uh N q hq u hu hu0 hint _ h₂.2.2.2.2.2.2.2 (pack_cg X (N - 1) hg)
      (hF _ hg (by rwa [inv_inv])) hx0 hEx hgx
  · have hg : s ∈ Gal k := hs.2
    have e : aeval (gen r s).val (Polynomial.X - Polynomial.C (1 : Ql l)) = (gen r s).val - 1 := by simp
    rw [← e]
    refine CharpolyRootsNilpotent.nil_of_roots _ _ fun β hβ => ?_
    obtain ⟨x₂, hx0, hEx, hgx⟩ := FixedVectorEigenvalueList.eig_K hle hy h₀ h₁ h₂ hh hh' hcp hg hβ
    rw [galoisOnFixedVectors_of_mem X K hg] at hgx
    have h1 := CongruenceRelationAnnihilator.core2i Uh N q hq u hu hu0 hint _ h₂.2.2.2.2.2.2.2 (pack_cg X (N - 1) hg) (hIn s hs) hx0
      hEx hgx
    simp [h1]

end EichlerShimuraScalarEvaluation
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.SandwichCombinationLevel

set_option maxHeartbeats 1600000 in
theorem J.constituentRepIwahoriLevelOfInputs' : J.ConstituentRepIntegralOfInputs := by
  intro _ _ _ k E₀ _ _ B _ _ _ _ _ N _ C S I T l _ ι K P hyp hFull ⟨X, hPIw⟩ hoK hcK ⟨K₀, hsm₀, hK₀⟩ hP hne
    hmult hgen
  have hS := stSoft
  have hC := stC
  have hB1 := stB1 stSoft
  have hB2 := ordinaryFixedPointsDefiniteComparison_holds
  have hCN := parahoricToSphericalLevel'
  obtain ⟨itg, -, hinc, descentField1, hlev⟩ := hS k E₀ B N C S hyp
  haveI := itg
  obtain ⟨y₁, hy₁, hy₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hyL : ∀ {y : UnitarySimilitudeGroupType B C → ℂ}, y ∈ P ⊓ subgroupFixedVectors K (rt _) → ∀ L ≤ K, y ∈ P ⊓ subgroupFixedVectors L (rt _) :=
    fun hy L hL => ⟨hy.1, FixedVectorTraceGalois.fix_le (rt _) hL hy.2⟩
  obtain ⟨f₀, sw₀, eR₀, -, h₀, fd₀, hfr₀⟩ :=
    small_level_middle_degree_finrank hS hC hB1 hB2 hCN X ι hyp hFull hsm₀ hP hmult hgen (hyL hy₁ K₀ hK₀) hy₁0
  haveI := fd₀
  obtain ⟨r, hr, hss, hcp, htriv⟩ := IwahoriConstituentRepresentation.rep_of X hsm₀ f₀ sw₀ h₀.2.2.1 h₀.2.2.2.2.1 hfr₀
  refine ⟨r, hr, hss, fun w ψ K' M' v hsm' hK' hsp hG hl a y α c z hI hy hy0 hE hcz hz =>
    FrobeniusHeckeCompatibility.frobH_of hS hC hB1 hB2 hCN X ι hyp hFull hsm₀ hK₀ hP hmult hgen hy₁ hy₁0 h₀ hfr₀ hcp htriv M' v hsm'
      hK' hsp hG hl hI hy hy0 hE hcz hz, fun w ψ v c y u hsp hIw hcz hM hl hyK hy0 hu hu0 hint => ?_⟩
  have hw : conjPlace k w ≠ w := (descentField1 w 1 hsp one_ne_zero).1
  obtain ⟨a, hI, -, -, hcm⟩ := hinc w ψ hw
  have hq0 : (qw w : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₆ w)
  have hcc : ∀ g, c * g = g * c := by
    obtain ⟨-, c₁, -, h2, hu'⟩ := descentField1 w (qw w : ℚ)⁻¹ hsp (inv_ne_zero hq0)
    rw [hu' c hcz]
    exact fun g => (Subgroup.mem_center_iff.1 h2 g).symm
  let Uh : ℕ → Bool → LevelHeckeFunctions K := fun j b => ⟨V.IwahoriHeckeFunction K ψ c j b, IwahoriHeckeIntertwiningRestriction.hFn_UF_of_central hIw hI hcm hcc j b⟩
  obtain ⟨ho₀, hc₀⟩ := T.small_isOpen_isCompact K₀ hsm₀
  obtain ⟨w₀, -, ψ₀, hsp₀, hG₀, -, -⟩ := (hFull K₀ hsm₀).2 ∅
  obtain ⟨f₁, sw₁, eR₁, -, e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
    SandwichElementExistence.exists_E' hS hC hB1 X ι hyp ho₀ hc₀ hP (hyL hyK K₀ hK₀) hy0 hmult hgen hsp₀ hG₀
  have h₁ : IsSandwichCombination X ι K₀ P y f₁ sw₁ eR₁ := ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
  haveI : FiniteDimensional ℚ_[l] (subgroupFixedVectors K (X.R (N - 1))) :=
    Submodule.finiteDimensional_of_le (FixedVectorTraceGalois.fix_le (X.R (N - 1)) hK₀)
  obtain ⟨R, hR⟩ := (hlev K hoK hcK).2.2.1 K hoK hcK
  obtain ⟨w₁, hw₁, -, hsp₁, -, -, -⟩ := (hFull K₀ hsm₀).2 R
  obtain ⟨ψ₁, hG₁, -⟩ := hR w₁ hw₁ hsp₁
  obtain ⟨f₂, sw₂, eR₂, -, d1, d2, d3, d4, d5, d6, d7, d8⟩ :=
    SandwichElementExistence.exists_E' hS hC hB1 X ι hyp hoK hcK hP hyK hy0 hmult hgen hsp₁ hG₁
  have h₂ : IsSandwichCombination X ι K P y f₂ sw₂ eR₂ := ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩
  obtain ⟨h, hh⟩ := FiniteIndexGaloisAction.exists_h hS ι hyp ho₀ hc₀ hP (hyL hy₁ K₀ hK₀) hy₁0 (hyL hyK K₀ hK₀)
  obtain ⟨h', hh'⟩ := FiniteIndexGaloisAction.exists_h hS ι hyp ho₀ hc₀ hP (hyL hyK K₀ hK₀) hy0 (hyL hy₁ K₀ hK₀)
  haveI : Fintype (K ⧸ K₀.subgroupOf K) := @Fintype.ofFinite _ (FiniteIndexGaloisAction.fin_idx hcK ho₀)
  have hq : ¬ l ∣ qw w := AdicRootNormEstimates.not_dvd_residue_card v (Fact.out) hl
  obtain ⟨hPF, hPI⟩ := hPIw K w ψ v c hIw hcz hM hl (N - 1)
  haveI := v.max
  refine EichlerShimuraScalarEvaluation.iwN_of hK₀ hyK h₀ h₁ h₂ hh hh' hcp Uh v (qw w) hq u hu hu0 hint (fun g hg hφ => ?_) hPI
  have hd : g⁻¹ ∈ Dec v.P := frob_Dec hφ
  exact hPF g ⟨by simpa using inv_mem hd, hg⟩ hφ

end EichlerShimuraIwahori

end
end
