import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.RightTranslations
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Commutativity
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}
  {B B' : Poly k} {F : G k n → ℂ} {ψ : AddChar (Adele k) Circle} {y y' A : ℝ} {p₀ d : ℕ}

open MvPolynomial

namespace HeckeAction

def fixedSpace (H : Set (G k n)) : Submodule ℂ (G k n → ℂ) where
  carrier := {F | Fixed H F}
  zero_mem' _ _ _ := rfl
  add_mem' h h' a ha g := by simp [h a ha g, h' a ha g]
  smul_mem' c _ h a ha g := by simp [h a ha g]

variable {P : Submodule ℂ (G k n → ℂ)} {Φ : (G k n → ℂ) → G k n → ℂ}

theorem heckeX_mem (hP : ∀ j, ∀ F ∈ P, heckeT v j F ∈ P) (j : ℕ) : ∀ F ∈ P, heckeX v j F ∈ P := by
  induction j using Nat.strong_induction_on with | _ j ih => ?_
  intro F hF
  rw [heckeX]
  exact sub_mem (P.smul_mem _ (hP _ F hF)) (sum_mem fun i _ => ih i i.2 _ (hP _ F hF))

theorem heckeX_commute (hΦ : IsLinearMap ℂ Φ) (hP : ∀ j, ∀ F ∈ P, heckeT v j F ∈ P)
    (h : ∀ j, ∀ F ∈ P, heckeT v j (Φ F) = Φ (heckeT v j F)) (j : ℕ) : ∀ F ∈ P, heckeX v j (Φ F) = Φ (heckeX v j F) := by
  induction j using Nat.strong_induction_on with | _ j ih => ?_
  intro F hF
  rw [heckeX, heckeX, hΦ.map_sub, hΦ.map_smul, h j F hF]
  refine congrArg _ ((Finset.sum_congr rfl fun i _ => ?_).trans (map_sum (hΦ.mk' _) _ _).symm)
  rw [h _ F hF, ih i i.2 _ (hP _ F hF)]; rfl

end HeckeAction
open HeckeAction

theorem fixed_heckeX (hF : Fixed (congruence n {v} 0) F) (w : Place k) (j : ℕ) : Fixed (congruence n {v} 0) (heckeX w j F) :=
  heckeX_mem (P := fixedSpace _) (fun j _ h => fixed_heckeT h w j) j F hF

theorem HeckeAction.fixed_foldr (hF : Fixed (congruence n {v} 0) F) (l : List (Power k)) :
    Fixed (congruence n {v} 0) (l.foldr (fun x => heckeX x.1 x.2) F) := by
  induction l with
  | nil => exact hF
  | cons x l ih => exact fixed_heckeX ih _ _

theorem fixed_act (hF : Fixed (congruence n {v} 0) F) (B : Poly k) : Fixed (congruence n {v} 0) (act B F) :=
  (fixedSpace _).sum_mem fun _ _ => (fixedSpace _).smul_mem _ (fixed_foldr hF _)

theorem Unram.act (hF : Unram B F) (B' : Poly k) : Unram B (act B' F) := fun x hx => fixed_act (hF x hx) B'

namespace HeckeAction

theorem heckeX_comm {w : Place k} (hv : Fixed (congruence n {v} 0) F) (hw : Fixed (congruence n {w} 0) F) (i j : ℕ) :
    heckeX v i (heckeX w j F) = heckeX w j (heckeX v i F) := by
  let P := fixedSpace (congruence n {v} 0) ⊓ fixedSpace (congruence n {w} 0)
  have hP (u j) : ∀ F ∈ P, heckeT u j F ∈ P := fun F h => ⟨fixed_heckeT h.1 u j, fixed_heckeT h.2 u j⟩
  exact heckeX_commute (isLinearMap_heckeX w j) (hP v) (fun i F hF =>
    (heckeX_commute (isLinearMap_heckeT v i) (hP w) (fun j F hF => heckeT_comm hF.2 hF.1 j i) j F hF).symm) i F ⟨hv, hw⟩

theorem foldr_perm {l l' : List (Power k)} (p : l.Perm l') (h : ∀ x ∈ l, Fixed (congruence n {x.1} 0) F) :
    l.foldr (fun x => heckeX x.1 x.2) F = l'.foldr (fun x => heckeX x.1 x.2) F := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [List.foldr_cons, List.foldr_cons, ih fun x hx => h x (by simp [hx])]
  | swap x y l => exact heckeX_comm (fixed_foldr (h y (by simp)) l) (fixed_foldr (h x (by simp)) l) _ _
  | trans p _ ih ih' => exact (ih h).trans (ih' fun x hx => h x (p.mem_iff.2 hx))

omit [NumberField k] in
theorem mem_vars_of_toList {a} (ha : a ∈ B.support) {x} (hx : x ∈ a.toMultiset.toList) : x ∈ B.vars :=
  (mem_vars_iff_mem_support x).2 ⟨a, ha, by simpa using hx⟩

theorem act_right_of_hasOrder (hF : Unram B F) {κ : G k n} (hκ : ∀ x ∈ B.vars, HasOrder κ x.1 0) :
    act B (right κ F) = right κ (act B F) := by
  have key (l : List (Power k)) (h : ∀ x ∈ l, x ∈ B.vars) :
      l.foldr (fun x => heckeX x.1 x.2) (right κ F) = right κ (l.foldr (fun x => heckeX x.1 x.2) F) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      have hx := h x (by simp)
      rw [List.foldr_cons, List.foldr_cons, ih fun x hx => h x (by simp [hx])]
      exact heckeX_commute (Φ := right κ) (P := fixedSpace _) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun j _ h => fixed_heckeT h _ j)
        (fun j _ h => heckeT_right h (hκ x hx) j) _ _ (fixed_foldr (hF x hx) l)
  funext g
  rw [right, act, act, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a ha => by rw [key _ fun x => mem_vars_of_toList ha]; rfl

variable (n) in
theorem act_eq_sum_right (B : Poly k) : ∃ (S : Finset (G k n)) (c : G k n → ℂ), (∀ F, act B F = ∑ a ∈ S, c a • right a⁻¹ F) ∧
    (∀ a ∈ S, infPart a⁻¹ = 1 ∧ ∀ i j, IsInt (a i j)) ∧
    ∀ y, HasDegreeLE y B → ∑ a ∈ S, ‖c a‖ ≤ mass B * Real.exp ((2 * n + 1) * y) ∧ ∀ a ∈ S, absDet a ∈ Set.Icc (Real.exp (-y)) 1 := by
  obtain ⟨S, c, e, h, le⟩ := act_eq_sum n B
  refine ⟨S, c, fun F => funext fun g => by simp [e, right], fun a ha => ⟨?_, (h a ha).2⟩, le⟩
  simpa using agree_none_iff.1 ((h a ha).1 none (by simp))

theorem exists_ne_zero {S : Finset (G k n)} {c : G k n → ℂ} {g} (h : (∑ a ∈ S, c a • right a⁻¹ F) g ≠ 0) :
    ∃ a ∈ S, F (g * a⁻¹) ≠ 0 := by
  rw [Finset.sum_apply] at h
  obtain ⟨a, ha, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, ha, right_ne_zero_of_mul h⟩

end HeckeAction

theorem act_mul (h : Unram B F) (h' : Unram B' F) : act (B * B') F = act B (act B' F) := by
  rw [B.as_sum, Finset.sum_mul, act_sum, act_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [B'.as_sum, Finset.mul_sum, act_sum, act_sum, act_sum_right]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [monomial_mul_monomial, act_monomial, act_monomial b, act_smul_right, act_monomial, smul_smul, mul_comm]
  congr 1
  rw [mono, mono, mono, ← List.foldr_append]
  refine (foldr_perm ?_ fun x hx => ?_).symm
  · rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]; simp only [Multiset.coe_toList, map_add]
  · exact (List.mem_append.1 hx).elim (fun hx => h x (mem_vars_of_toList ha hx)) fun hx => h' x (mem_vars_of_toList hb hx)

theorem continuous_act (hF : Continuous F) (B : Poly k) : Continuous (act B F) := by
  obtain ⟨S, c, e, -⟩ := act_eq_sum n B
  rw [funext (e F)]
  fun_prop

theorem isSmooth_act (hF : IsSmooth F) (B : Poly k) : IsSmooth (act B F) := by
  obtain ⟨S, c, e, -⟩ := act_eq_sum_right n B
  exact e F ▸ isSmooth_sum fun a _ => (hF.right _).smul _

theorem IsWhittaker.act (hF : IsWhittaker ψ F) (B : Poly k) : IsWhittaker ψ (act B F) := fun u hu g => by
  rw [← act_left, show (fun g => F (u * g)) = generic ψ u • F from funext (hF u hu), act_smul_right]; rfl

open scoped Pointwise in
theorem CompactMod.act {H : Subgroup (G k n)} (hF : CompactMod H F) (B : Poly k) : CompactMod H (act B F) := by
  obtain ⟨S, c, e, -⟩ := act_eq_sum_right n B
  obtain ⟨C, hC, h⟩ := hF
  refine ⟨C * S, hC.mul S.finite_toSet.isCompact, fun g hg => ?_⟩
  obtain ⟨a, ha, ne⟩ := exists_ne_zero (e F ▸ hg)
  obtain ⟨u, hu, m⟩ := h _ ne
  exact ⟨u, hu, _, m, a, ha, by group⟩

theorem IsTest.act (hF : IsTest p₀ ψ y F) (hp : p₀.Prime) (hB : ∀ x ∈ B.vars, below x.1 ≠ p₀) (hy : HasDegreeLE y' B) :
    IsTest p₀ ψ (y + y') (act B F) := by
  have un : Unram B F := fun x hx κ hκ => hF.level κ <| Cong_le_principalCongruenceAdelic (by
    rintro _ rfl h
    exact hB x hx ((Nat.prime_dvd_prime_iff_eq (prime_below _) hp).1 ((prime_below _).dvd_of_dvd_pow h))) hκ
  have fix (H : Subgroup (G k n)) (le : H ≤ Kmax k n) (h : Fixed H F) : Fixed H (Family.act B F) := fixed_iff.2 fun κ hκ => by
    rw [← act_right_of_hasOrder un fun x _ => (le hκ).2 x.1, fixed_iff.1 h κ hκ]
  refine ⟨hF.whittaker.act B, isSmooth_act hF.smooth B, fix _ (principalCongruence_le_maximalCompact _) hF.level, fix _ inf_le_right hF.real, fun g hg => ?_⟩
  obtain ⟨S, c, e, h, le⟩ := act_eq_sum_right n B
  obtain ⟨a, ha, ne⟩ := exists_ne_zero (e F ▸ hg)
  simpa using mul_mem_supp (a := a) (hF.support ne) (by simpa using (h a ha).1) (h a ha).2 ((le y' hy).2 a ha).1

theorem Tame.act (hF : Tame d A F) (hs : IsSmooth F) (hy : HasDegreeLE y B) :
    Tame d (mass B * Real.exp ((2 * n + 1) * y) * A) (act B F) := by
  obtain ⟨S, c, e, h, le⟩ := act_eq_sum_right n B
  rw [e]
  refine (tame_sum (fun a ha => (hF.right_of_finite (h a ha).1).smul (c a)) fun a _ => (hs.right _).smul _).mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le y hy).1 hF.nonneg

theorem completeSymmetric_newton (α : Multiset ℂ) (hj : 0 < j) :
    (α.map (· ^ j)).sum = j * hsym α j - ∑ i ∈ Finset.Ico 1 j, (α.map (· ^ i)).sum * hsym α (j - i) := by
  let H (α : Multiset ℂ) := (α.map fun a => PowerSeries.mk (a ^ ·)).prod
  let P (α : Multiset ℂ) := PowerSeries.mk fun i => (α.map (· ^ (i + 1))).sum
  have one (a : ℂ) : PowerSeries.derivative (PowerSeries.mk (a ^ ·)) = P {a} * PowerSeries.mk (a ^ ·) := by
    ext m
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Finset.sum_congr rfl (g := fun _ => a ^ (m + 1))]
    · simp [mul_comm]
    · intro x hx
      obtain rfl : x.1 + x.2 = m := by simpa using hx
      simp [P]; ring
  have key : PowerSeries.derivative (H α) = P α * H α := by
    induction α using Multiset.induction with
    | empty => ext; simp [H, P]
    | cons a α ih =>
      rw [show H (a ::ₘ α) = PowerSeries.mk (a ^ ·) * H α by simp [H], show P (a ::ₘ α) = P {a} + P α by ext; simp [P],
        Derivation.leibniz, one, ih]
      simp only [smul_eq_mul]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hj
  have := congrArg (PowerSeries.coeff m) key
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at this
  have h0 : PowerSeries.coeff 0 (H α) = 1 := by simp [H, map_multiset_prod, Function.comp_def]
  simp only [Nat.sub_self, h0, P, PowerSeries.coeff_mk] at this
  simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, add_comm 1, Nat.add_sub_add_right, hsym, Nat.cast_succ]
  linear_combination -this

theorem act_eigen {α : Place k → Multiset ℂ} (h : ∀ x ∈ B.vars, ∀ j, heckeT x.1 j F = hsym (α x.1) j • F) :
    act B F = eval (powerSums α) B • F := by
  have hX (x) (hx : x ∈ B.vars) (j : ℕ) (hj : 0 < j) : heckeX x.1 j F = ((α x.1).map (· ^ j)).sum • F := by
    induction j using Nat.strong_induction_on with | _ j ih => ?_
    have h0 (F : G k n → ℂ) : heckeX x.1 0 F = 0 := by rw [heckeX]; simp
    rw [heckeX, completeSymmetric_newton _ hj, sub_smul, h x hx, mul_smul, Finset.sum_smul,
      Fin.sum_univ_eq_sum_range fun i => heckeX x.1 i (heckeT x.1 (j - i) F), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hj, h0, zero_add]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    rw [Finset.mem_Ico] at hi
    rw [h x hx, (isLinearMap_heckeX _ _).map_smul, ih i hi.2 hi.1, smul_smul, mul_comm]
  have key (l : List (Power k)) (h : ∀ x ∈ l, x ∈ B.vars) :
      l.foldr (fun x => heckeX x.1 x.2) F = (l.map (powerSums α)).prod • F := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.foldr_cons, ih fun x hx => h x (by simp [hx]), (isLinearMap_heckeX _ _).map_smul, hX x (h x (by simp)) _ x.2.pos,
        smul_smul, mul_comm]
      rfl
  rw [act, eval_eq, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [key _ fun x => mem_vars_of_toList ha, smul_smul, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  classical
  simp [Finset.prod_multiset_map_count]

end AutomorphicGLn.Family
