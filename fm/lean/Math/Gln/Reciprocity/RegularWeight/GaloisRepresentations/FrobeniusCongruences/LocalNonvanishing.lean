import Gln.Reciprocity.RegularWeight.NumberFields.Places.ComplexConjugation
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace BoundedPurityNonvanishing
def SBd : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n A : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin n))
  (wt : (F →+* ℂ) → Fin n → ℤ), 0 < n → P.Wt wt → (∀ τ i, |wt τ i| ≤ A) →
  ∃ x : ℝ, |x| ≤ A ∧ ∀ w, (P.loc w).Sph → ∀ z ∈ AutomorphicTensorProduct.sat (P.loc w), ‖z‖ = (SymplecticTransfer.qv w : ℝ) ^ x
def tB (m q : ℕ) (A : Multiset ℂ) (k : ℕ) : ℂ := (q : ℂ) ^ (((k * (m - k) : ℕ) : ℂ) / 2) * A.esymm k
def tU (m q : ℕ) (j : ℤ) (A B : Multiset ℂ) (k : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), if a + b = k then
    (q : ℂ) ^ (a * (m - b)) * ((q : ℂ) ^ (j * a) * tB m q A a) * ((q : ℂ) ^ (-(j * b)) * tB m q B b) else 0
def LocalResultantNonvanishing₂ : Prop := ∀ (m A₀ B₀ q : ℕ) (j : ℤ) (x : ℝ) (A B : Multiset ℂ), 1 < m → 2 ≤ q → A.card = m → B.card = m →
  (∀ z ∈ A, ‖z‖ = (q : ℝ) ^ x) → (∀ z ∈ B, ‖z‖ = (q : ℝ) ^ (-x)) → |x| ≤ A₀ → WeightedShifting.OkJ m A₀ B₀ j →
  MvPolynomial.aeval (tU m q j A B) (UnitarySimilitudeShimura.CC.Pres (2 * m) q) ≠ 0 ∧
  Polynomial.resultant (UnitarySimilitudeShimura.hpoly m q (tB m q A))
    ((UnitarySimilitudeShimura.hpoly m q (tB m q B)).comp (Polynomial.C ((q : ℂ) ^ ((m : ℤ) + 2 * j)) * Polynomial.X)) m m ≠ 0
def Bridge : Prop := ∀ (m A B' : ℕ) (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ) (l₂ ℓ₀ : ℕ) (x : ℝ), 1 < m → 0 < l₂ → (∀ w, cv w ^ l₂ = 1) →
  ℓ₀.Prime → ℓ₀ ≠ l → |x| ≤ A →
  (∀ w : Pl L, (ℓ₀ : 𝓞 L) ∈ w.asIdeal → Ideal.absNorm w.asIdeal = ℓ₀ ∧ cP w ≠ w ∧ (π'.loc w).Sph ∧
    (AutomorphicTensorProduct.sat (π'.loc w)).card = m ∧ ∀ z ∈ AutomorphicTensorProduct.sat (π'.loc w), ‖z‖ = (SymplecticTransfer.qv w : ℝ) ^ x) →
  WeightedShifting.GenericValueCongruence.val ι π' A B' cv ℓ₀ ≠ 0
end BoundedPurityNonvanishing
end AutomorphicCohomology
end
end
section
open Polynomial Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace HeckePolynomialRoots

theorem ex_fin (A : Multiset ℂ) : ∃ α : Fin (Multiset.card A) → ℂ, A = Finset.univ.val.map α := by
  refine ⟨fun i => A.toList.get (Fin.cast (by simp) i), ?_⟩
  rw [Fin.univ_val_map]
  conv_lhs => rw [← Multiset.coe_toList A]
  congr 1
  apply List.ext_get <;> simp

def rq (q : ℕ) : ℂ := (q : ℂ) ^ ((1 : ℂ) / 2)

theorem cpow_half_eq_rq_pow (q n : ℕ) : (q : ℂ) ^ ((n : ℂ) / 2) = rq q ^ n := by
  rw [rq, ← Complex.cpow_nat_mul]; congr 1; ring

theorem rq_sq_eq_natCast (q : ℕ) : rq q ^ 2 = (q : ℂ) := by
  rw [← cpow_half_eq_rq_pow]; norm_num

theorem rq_ne_zero (q : ℕ) (hq : 0 < q) : rq q ≠ 0 := by
  intro h
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  exact hq' (by rw [← rq_sq_eq_natCast, h]; ring)

theorem q_zpow (q : ℕ) (z : ℤ) : (q : ℂ) ^ z = rq q ^ (2 * z) := by
  rw [zpow_mul, ← rq_sq_eq_natCast]; norm_cast

theorem q_pow (q n : ℕ) : (q : ℂ) ^ n = rq q ^ ((2 * n : ℕ) : ℤ) := by
  rw [zpow_natCast, pow_mul, rq_sq_eq_natCast]

theorem tri (k : ℕ) : ((k * (k - 1) / 2 : ℕ) : ℤ) * 2 = (k : ℤ) * ((k : ℤ) - 1) := by
  have h := Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have e : ((k * (k - 1) / 2 : ℕ) : ℤ) * 2 = ((k * (k - 1) / 2 * 2 : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; rfl
    rw [e, h, Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]

theorem hpoly_fin {N q : ℕ} (c : ℂ) (α : Fin N → ℂ) (t : ℕ → ℂ)
    (h : ∀ k ≤ N, (q : ℂ) ^ (k * (k - 1) / 2) * t k = c ^ k * (univ.val.map α).esymm k) :
    UnitarySimilitudeShimura.hpoly N q t = ∏ i, (X - C (c * α i)) := by
  have e1 : (∏ i, (X - C (c * α i)) : ℂ[X]) = ((univ.val.map fun i => c * α i).map fun r => X - C r).prod := by
    rw [Multiset.map_map]; rfl
  rw [e1, Multiset.prod_X_sub_X_eq_sum_esymm]
  simp only [Multiset.card_map, card_val, card_univ, Fintype.card_fin, UnitarySimilitudeShimura.hpoly]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have es : (univ.val.map fun i => c * α i).esymm k = c ^ k * (univ.val.map α).esymm k := by
    rw [Finset.esymm_map_val, Finset.esymm_map_val, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 hS).2]
  rw [es, ← h k hk, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

end HeckePolynomialRoots
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace HeckePolynomialRoots
open Polynomial Finset

theorem hp_block {m q : ℕ} (hq : 0 < q) (hm : 0 < m) (α : Fin m → ℂ) :
    UnitarySimilitudeShimura.hpoly m q (BoundedPurityNonvanishing.tB m q (univ.val.map α)) = ∏ i, (X - C (rq q ^ ((m : ℤ) - 1) * α i)) := by
  refine hpoly_fin _ α _ fun k hk => ?_
  rw [BoundedPurityNonvanishing.tB, cpow_half_eq_rq_pow, ← mul_assoc, q_pow]
  congr 1
  rw [← zpow_natCast (rq q) (k * (m - k)), ← zpow_natCast (rq q ^ ((m : ℤ) - 1)) k, ← zpow_mul,
    ← zpow_add₀ (rq_ne_zero q hq)]
  congr 1
  have t := tri k
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hk]
  linear_combination t

theorem prod_exp {m : ℕ} (c : ℂ) (α : Fin m → ℂ) :
    (∏ i, (X - C (c * α i)) : ℂ[X]) = ∑ a ∈ range (m + 1), monomial (m - a) ((-1) ^ a * (c ^ a * (univ.val.map α).esymm a)) := by
  rw [← hpoly_fin (q := 1) c α (fun a => c ^ a * (univ.val.map α).esymm a) (fun k _ => by simp), UnitarySimilitudeShimura.hpoly]
  refine sum_congr rfl fun a _ => ?_
  simp

theorem hpow {m q : ℕ} (hq : 0 < q) (j : ℤ) {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    (q : ℂ) ^ ((a + b) * (a + b - 1) / 2) * ((q : ℂ) ^ (a * (m - b)) * (q : ℂ) ^ (j * a) *
      (q : ℂ) ^ (((a * (m - a) : ℕ) : ℂ) / 2) * (q : ℂ) ^ (-(j * b)) * (q : ℂ) ^ (((b * (m - b) : ℕ) : ℂ) / 2)) =
    (rq q ^ (3 * (m : ℤ) - 1 + 2 * j)) ^ a * (rq q ^ ((m : ℤ) - 1 - 2 * j)) ^ b := by
  have h0 := rq_ne_zero q hq
  rw [cpow_half_eq_rq_pow, cpow_half_eq_rq_pow, q_pow, q_pow, q_zpow, q_zpow, ← zpow_natCast (rq q) (a * (m - a)),
    ← zpow_natCast (rq q) (b * (m - b)), ← zpow_natCast (rq q ^ (3 * (m : ℤ) - 1 + 2 * j)) a,
    ← zpow_natCast (rq q ^ ((m : ℤ) - 1 - 2 * j)) b, ← zpow_mul, ← zpow_mul]
  simp only [← zpow_add₀ h0]
  congr 1
  have t := tri (a + b)
  rw [Nat.cast_add] at t
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub ha, Nat.cast_sub hb]
  linear_combination t

end HeckePolynomialRoots
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace HeckePolynomialRoots
open Polynomial Finset

theorem hp_U {m q : ℕ} (hq : 0 < q) (j : ℤ) (α β : Fin m → ℂ) :
    UnitarySimilitudeShimura.hpoly (2 * m) q (BoundedPurityNonvanishing.tU m q j (univ.val.map α) (univ.val.map β)) =
      (∏ i, (X - C (rq q ^ (3 * (m : ℤ) - 1 + 2 * j) * α i))) * ∏ i, (X - C (rq q ^ ((m : ℤ) - 1 - 2 * j) * β i)) := by
  rw [prod_exp, prod_exp, sum_mul_sum]
  simp only [monomial_mul_monomial]
  rw [UnitarySimilitudeShimura.hpoly]
  have step : ∀ k ∈ range (2 * m + 1), monomial (2 * m - k) ((-1) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) *
      BoundedPurityNonvanishing.tU m q j (univ.val.map α) (univ.val.map β) k) =
      ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), if a + b = k then
        monomial (m - a + (m - b)) ((-1) ^ a * ((rq q ^ (3 * (m : ℤ) - 1 + 2 * j)) ^ a * (univ.val.map α).esymm a) *
          ((-1) ^ b * ((rq q ^ ((m : ℤ) - 1 - 2 * j)) ^ b * (univ.val.map β).esymm b))) else 0 := by
    intro k _
    rw [BoundedPurityNonvanishing.tU, mul_sum, map_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mul_sum, map_sum]
    refine sum_congr rfl fun b hb => ?_
    have ha' : a ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ha)
    have hb' : b ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hb)
    split_ifs with h
    · subst h
      rw [show 2 * m - (a + b) = m - a + (m - b) by omega]
      congr 1
      simp only [BoundedPurityNonvanishing.tB]
      linear_combination ((-1) ^ (a + b) * (univ.val.map α).esymm a * (univ.val.map β).esymm b) * hpow hq j ha' hb'
    · simp
  rw [sum_congr rfl step, sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have ha' : a ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ha)
  have hb' : b ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hb)
  rw [sum_ite_eq, if_pos (mem_range.2 (by omega))]

end HeckePolynomialRoots
end AutomorphicCohomology
end
end
section
open Polynomial Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace LocalResultantNonvanishing
open HeckePolynomialRoots

theorem norm_rq_zpow {q : ℕ} (hq : 0 < q) (z : ℤ) : ‖rq q ^ z‖ = (q : ℝ) ^ ((z : ℝ) / 2) := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [norm_zpow, rq, show ((q : ℂ)) = ((q : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos q0]
  rw [← Real.rpow_intCast, ← Real.rpow_mul q0.le]
  congr 1
  simp; ring

theorem rpow_inj {q : ℕ} (hq : 2 ≤ q) {u v : ℝ} (h : (q : ℝ) ^ u = (q : ℝ) ^ v) : u = v := by
  have q1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hl := congrArg Real.log h
  rw [Real.log_rpow (by linarith), Real.log_rpow (by linarith)] at hl
  have : 0 < Real.log q := Real.log_pos q1
  exact mul_right_cancel₀ this.ne' hl

theorem res_lin {m : ℕ} (u v : Fin m → ℂ) (d : ℂ) :
    resultant (∏ i, (X - C (u i))) ((∏ k, (X - C (v k))).comp (C d * X)) m m = ∏ i, ∏ k, (d * u i - v k) := by
  have hm : ∀ i ∈ (univ : Finset (Fin m)), (X - C (u i)).Monic := fun i _ => monic_X_sub_C _
  have hm' : ∀ i ∈ (univ : Finset (Fin m)), (X - C (v i)).Monic := fun i _ => monic_X_sub_C _
  have hd : (∏ i, (X - C (u i))).natDegree = m := by
    rw [natDegree_prod_of_monic _ _ hm]; simp
  have hdv : (∏ i, (X - C (v i))).natDegree = m := by
    rw [natDegree_prod_of_monic _ _ hm']; simp
  have hg : ((∏ k, (X - C (v k))).comp (C d * X)).natDegree ≤ m := by
    refine natDegree_comp_le.trans ?_
    rw [hdv]
    calc _ ≤ m * 1 := Nat.mul_le_mul le_rfl ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = m := mul_one m
  conv_lhs => enter [3]; rw [← hd]
  rw [resultant_prod_left _ _ _ _ (by simp) hg]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hg, eval_comp]
  simp [eval_prod]

end LocalResultantNonvanishing
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace LocalResultantNonvanishing
open HeckePolynomialRoots

theorem ex_fin' {m : ℕ} (A : Multiset ℂ) (h : Multiset.card A = m) : ∃ α : Fin m → ℂ, A = univ.val.map α := by
  subst h; exact ex_fin A

theorem norm_natCast_zpow {q : ℕ} (z : ℤ) : ‖(q : ℂ) ^ z‖ = (q : ℝ) ^ (z : ℝ) := by
  rw [norm_zpow, Complex.norm_natCast, Real.rpow_intCast]

theorem d_bd {m A₀ B₀ : ℕ} {j : ℤ} {x : ℝ} (hx : |x| ≤ A₀) (hj : WeightedShifting.OkJ m A₀ B₀ j) :
    (m : ℝ) ≤ m + 2 * j + 2 * x ∨ m + 2 * j + 2 * x ≤ -(m : ℝ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rcases hj.2 with h | h
  · left
    have : (A₀ : ℝ) ≤ j := by exact_mod_cast h
    linarith
  · right
    have : (j : ℝ) ≤ -((m : ℝ) + A₀) := by exact_mod_cast h
    linarith

theorem one_add_eq {q : ℕ} (hq : 2 ≤ q) {a b : ℝ} (h : (q : ℝ) * (q : ℝ) ^ a = (q : ℝ) ^ b) : 1 + a = b :=
  rpow_inj hq (by rw [Real.rpow_add (by positivity), Real.rpow_one]; exact h)

theorem localNonvanishing_holds : BoundedPurityNonvanishing.LocalResultantNonvanishing₂ := by
  intro m A₀ B₀ q j x A B hm hq hA hB nA nB hx hj
  have hq0 : 0 < q := by omega
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq0
  obtain ⟨α, rfl⟩ := ex_fin' A hA
  obtain ⟨β, rfl⟩ := ex_fin' B hB
  have nα : ∀ i, ‖α i‖ = (q : ℝ) ^ x := fun i => nA _ (Multiset.mem_map_of_mem _ (mem_univ i))
  have nβ : ∀ i, ‖β i‖ = (q : ℝ) ^ (-x) := fun i => nB _ (Multiset.mem_map_of_mem _ (mem_univ i))
  have hd := d_bd hx hj
  have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · set u : Fin m → ℂ := fun i => rq q ^ (3 * (m : ℤ) - 1 + 2 * j) * α i with hu
    set v : Fin m → ℂ := fun i => rq q ^ ((m : ℤ) - 1 - 2 * j) * β i with hv
    set γ : Fin (2 * m) → ℂ := fun i => Fin.append u v (Fin.cast (two_mul m) i) with hγ
    have hU : UnitarySimilitudeShimura.hpoly (2 * m) q (BoundedPurityNonvanishing.tU m q j (univ.val.map α) (univ.val.map β)) = ∏ i, (X - C (γ i)) := by
      rw [hp_U hq0]
      symm
      calc ∏ i, (X - C (γ i)) = ∏ i : Fin (m + m), (X - C (Fin.append u v i)) :=
            Fintype.prod_equiv (finCongr (two_mul m)) _ _ (fun i => rfl)
        _ = _ := by rw [Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right, hu, hv]
    set e₁ : ℝ := ((3 * (m : ℤ) - 1 + 2 * j : ℤ) : ℝ) / 2 + x with he₁
    set e₂ : ℝ := (((m : ℤ) - 1 - 2 * j : ℤ) : ℝ) / 2 + -x with he₂
    have nγ : ∀ i, ‖γ i‖ = (q : ℝ) ^ e₁ ∨ ‖γ i‖ = (q : ℝ) ^ e₂ := by
      intro i
      refine Fin.addCases (motive := fun i' => ‖Fin.append u v i'‖ = (q : ℝ) ^ e₁ ∨ ‖Fin.append u v i'‖ = (q : ℝ) ^ e₂)
        (fun i => ?_) (fun i => ?_) (Fin.cast (two_mul m) i)
      · left; rw [Fin.append_left, hu]; simp only
        rw [norm_mul, norm_rq_zpow hq0, nα, ← Real.rpow_add q0]
      · right; rw [Fin.append_right, hv]; simp only
        rw [norm_mul, norm_rq_zpow hq0, nβ, ← Real.rpow_add q0]
    rw [UnitarySimilitudeShimura.CC.Pres_eig q _ γ hU]
    refine prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun k _ => sub_ne_zero.2 fun h => ?_
    have hn := congrArg norm h
    rw [norm_mul, Complex.norm_natCast] at hn
    have ed : e₁ - e₂ = m + 2 * j + 2 * x := by rw [he₁, he₂]; push_cast; ring
    rcases nγ i with hi | hi <;> rcases nγ k with hk | hk <;> rw [hi, hk] at hn <;>
      (have h2 := one_add_eq hq hn
       rcases hd with hd | hd <;> linarith)
  · rw [hp_block hq0 (by omega) α, hp_block hq0 (by omega) β]
    have hr := res_lin (fun i => rq q ^ ((m : ℤ) - 1) * α i) (fun k => rq q ^ ((m : ℤ) - 1) * β k)
      ((q : ℂ) ^ ((m : ℤ) + 2 * j))
    rw [hr]
    have hc : 0 < ‖rq q ^ ((m : ℤ) - 1)‖ := norm_pos_iff.2 (zpow_ne_zero _ (rq_ne_zero q hq0))
    refine prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun k _ => sub_ne_zero.2 fun h => ?_
    have hn := congrArg norm h
    rw [norm_mul, norm_mul, norm_mul, norm_natCast_zpow, nα, nβ] at hn
    have h2 : (q : ℝ) ^ (((m : ℤ) + 2 * j : ℤ) : ℝ) * (q : ℝ) ^ x = (q : ℝ) ^ (-x) := by
      have := hn
      field_simp at this
      nlinarith [this, hc]
    rw [← Real.rpow_add q0] at h2
    have h3 := rpow_inj hq h2
    push_cast at h3
    rcases hd with hd | hd <;> linarith

end LocalResultantNonvanishing
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace ComplexEmbeddingTwist
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)

theorem iota_zpow (u : (Ol l)ˣ) (n : ℤ) :
    ι (((u ^ n : (Ol l)ˣ) : Ol l) : Ql l) = (ι ((u : Ol l) : Ql l)) ^ n := by
  let f : (Ol l)ˣ →* ℂˣ := Units.map (ι.toRingHom.toMonoidHom.comp (Ol l).subtype.toMonoidHom)
  have h := congrArg Units.val (map_zpow f u n)
  rw [Units.val_zpow_eq_zpow_val] at h
  exact h

theorem iota_qu_eq_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (hl : ℓ ≠ l) (w : Pl L) (hw : Ideal.absNorm w.asIdeal = ℓ) :
    ι (((WeightedShifting.qu l w : (Ol l)ˣ) : Ol l) : Ql l) = (ℓ : ℂ) := by
  have hnd : ¬ l ∣ Ideal.absNorm w.asIdeal := by
    rw [hw]; intro h
    exact hl ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hℓ).1 h).symm
  have hu := TameTaylorWilesSystems.A2.isUnit_natCast_of_not_dvd₂ (l := l) hnd
  unfold WeightedShifting.qu
  rw [dif_pos hu]
  show ι (((Ideal.absNorm w.asIdeal : ℕ) : Ol l) : Ql l) = _
  rw [hw]; simp

theorem twist_heckeVariable₄ (m : ℕ) (S : Finset (Pl L)) (j : ℤ) (w : Pl L) (a : ℕ) (b : Bool) :
    WeightedShifting.tw l m S j (WeightedShifting.tv l m S w a b) =
      C (((WeightedShifting.qu l w ^ (if b then j * a else -(j * a)) : (Ol l)ˣ) : Ol l)) * WeightedShifting.tv l m S w a b := by
  unfold WeightedShifting.tv
  by_cases h0 : a = 0
  · subst h0; cases b <;> simp
  · rw [if_neg h0]
    by_cases h : w ∉ S ∧ cP w ≠ w ∧ a ≤ m
    · rw [dif_pos h, WeightedShifting.tw, aeval_X]
    · rw [dif_neg h]; simp

end ComplexEmbeddingTwist
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace GenericElementNonvanishing
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)

def HasPureBlockParameters (m ℓ : ℕ) (x : ℝ) (φ : WeightedShifting.HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ql l) (Aw Bw : Pl L → Multiset ℂ) : Prop :=
  ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → Ideal.absNorm w.asIdeal = ℓ ∧ cP w ≠ w ∧ Multiset.card (Aw w) = m ∧
    Multiset.card (Bw w) = m ∧ (∀ z ∈ Aw w, ‖z‖ = (ℓ : ℝ) ^ x) ∧ (∀ z ∈ Bw w, ‖z‖ = (ℓ : ℝ) ^ (-x)) ∧
    ∀ i ≤ m, ι (φ (WeightedShifting.tv l m ∅ w i true)) = BoundedPurityNonvanishing.tB m ℓ (Aw w) i ∧
      ι (φ (WeightedShifting.tv l m ∅ (cP w) i false)) = BoundedPurityNonvanishing.tB m ℓ (Bw w) i

theorem nz_finprod {T : Type} [CommRing T] (ψ : T →+* ℂ) (s : Set (Pl L)) (f : Pl L → T)
    (h : ∀ w ∈ s, ψ (f w) ≠ 0) : ψ (∏ᶠ w ∈ s, f w) ≠ 0 :=
  finprod_mem_induction (fun z => ψ z ≠ 0) (by simp) (fun a b ha hb => by rw [map_mul]; exact mul_ne_zero ha hb) h

theorem psi_C {m : ℕ} (φ : WeightedShifting.HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ql l) (u : Ol l) :
    ι (φ (MvPolynomial.C u)) = ι (u : Ql l) := by
  rw [← MvPolynomial.algebraMap_eq, φ.commutes]; rfl

theorem res0_ne_zero_of_pure (lz : BoundedPurityNonvanishing.LocalResultantNonvanishing₂) {m A₀ B₀ ℓ : ℕ} (hm : 1 < m) (hℓ : ℓ.Prime) (hl : ℓ ≠ l) {j : ℤ}
    (hj : WeightedShifting.OkJ m A₀ B₀ j) {x : ℝ} (hx : |x| ≤ A₀) (φ : WeightedShifting.HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ql l)
    (Aw Bw : Pl L → Multiset ℂ) (hP : HasPureBlockParameters ι m ℓ x φ Aw Bw) : φ (WeightedShifting.twistedBlockResultant l m ∅ j ℓ) ≠ 0 := by
  set ψ : WeightedShifting.HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →+* ℂ := ι.toRingHom.comp φ.toRingHom with hψ
  suffices h : ψ (WeightedShifting.twistedBlockResultant l m ∅ j ℓ) ≠ 0 by
    intro h0; apply h; rw [hψ, RingHom.comp_apply]; simp [h0]
  unfold WeightedShifting.twistedBlockResultant
  refine nz_finprod _ _ _ fun w hw => ?_
  obtain ⟨hn, hc, cA, cB, nA, nB, hv⟩ := hP w hw
  rw [← Polynomial.resultant_map_map, UnitarySimilitudeShimura.CC.hpoly_map, Polynomial.map_comp, UnitarySimilitudeShimura.CC.hpoly_map]
  have e1 : UnitarySimilitudeShimura.hpoly m ℓ (ψ ∘ fun i => WeightedShifting.tv l m ∅ w i true) = UnitarySimilitudeShimura.hpoly m ℓ (BoundedPurityNonvanishing.tB m ℓ (Aw w)) :=
    UnitarySimilitudeShimura.CC.hpoly_congr fun i hi => (hv i hi).1
  have e2 : UnitarySimilitudeShimura.hpoly m ℓ (ψ ∘ fun i => WeightedShifting.tv l m ∅ (cP w) i false) = UnitarySimilitudeShimura.hpoly m ℓ (BoundedPurityNonvanishing.tB m ℓ (Bw w)) :=
    UnitarySimilitudeShimura.CC.hpoly_congr fun i hi => (hv i hi).2
  have e3 : (Polynomial.C (MvPolynomial.C (((WeightedShifting.qu l w ^ ((m : ℤ) + 2 * j) : (Ol l)ˣ) : Ol l))) * Polynomial.X).map ψ =
      Polynomial.C ((ℓ : ℂ) ^ ((m : ℤ) + 2 * j)) * Polynomial.X := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    congr 2
    rw [hψ, RingHom.comp_apply]
    show ι (φ _) = _
    rw [psi_C, ComplexEmbeddingTwist.iota_zpow ι, ComplexEmbeddingTwist.iota_qu_eq_prime ι hℓ hl w hn]
  rw [e1, e2, e3]
  exact (lz m A₀ B₀ ℓ j x (Aw w) (Bw w) hm hℓ.two_le cA cB nA nB hx hj).2

end GenericElementNonvanishing
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace GenericElementNonvanishing
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)

theorem iota_coe_pow (u : Ol l) (n : ℕ) : ι (((u ^ n : Ol l)) : Ql l) = (ι (u : Ql l)) ^ n := by
  rw [← map_pow]; rfl

theorem psi_tw {m ℓ : ℕ} (hℓ : ℓ.Prime) (hl : ℓ ≠ l) (φ : WeightedShifting.HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ql l) (j : ℤ)
    (w : Pl L) (hn : Ideal.absNorm w.asIdeal = ℓ) (a : ℕ) (b : Bool) :
    ι (φ (WeightedShifting.tw l m ∅ j (WeightedShifting.tv l m ∅ w a b))) =
      (ℓ : ℂ) ^ (if b then j * a else -(j * a)) * ι (φ (WeightedShifting.tv l m ∅ w a b)) := by
  rw [ComplexEmbeddingTwist.twist_heckeVariable₄, map_mul, map_mul, psi_C, ComplexEmbeddingTwist.iota_zpow ι, ComplexEmbeddingTwist.iota_qu_eq_prime ι hℓ hl w hn]

theorem satU_tu_eq_tU {m ℓ : ℕ} (hℓ : ℓ.Prime) (hl : ℓ ≠ l) {x : ℝ} (φ : WeightedShifting.HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ql l)
    (Aw Bw : Pl L → Multiset ℂ) (hP : HasPureBlockParameters ι m ℓ x φ Aw Bw) (j : ℤ) (w : Pl L) (hw : (ℓ : 𝓞 L) ∈ w.asIdeal)
    (k : ℕ) (hk : k ≤ 2 * m) :
    ι (φ (WeightedShifting.siegelSatake l m ∅ j (WeightedShifting.tu l (2 * m) ∅ w k))) = BoundedPurityNonvanishing.tU m ℓ j (Aw w) (Bw w) k := by
  obtain ⟨hn, hc, cA, cB, nA, nB, hv⟩ := hP w hw
  have hwc : (ℓ : 𝓞 L) ∈ (cP w).asIdeal := (UnitarySimilitudeShimura.E.nat_mem_cPl w ℓ).2 hw
  have hnc := (hP (cP w) hwc).1
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [BoundedPurityNonvanishing.tU, Finset.sum_eq_single_of_mem 0 (by simp)
      (fun a _ ha => Finset.sum_eq_zero fun b _ => if_neg (by omega)),
      Finset.sum_eq_single_of_mem 0 (by simp) (fun b _ hb => if_neg (by omega))]
    simp [WeightedShifting.tu, BoundedPurityNonvanishing.tB, Multiset.esymm, Multiset.powersetCard_zero_left]
  · have hd : w ∉ (∅ : Finset (Pl L)) ∧ cP w ≠ w ∧ k ≤ 2 * m := ⟨Finset.notMem_empty w, hc, hk⟩
    rw [WeightedShifting.tu, if_neg (by omega), dif_pos hd, WeightedShifting.siegelSatake, AlgHom.comp_apply, aeval_X]
    simp only [map_sum, BoundedPurityNonvanishing.tU]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    split_ifs with hab
    · have ha' : a ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hb' : b ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, psi_C, iota_coe_pow, ComplexEmbeddingTwist.iota_qu_eq_prime ι hℓ hl w hn, psi_tw ι hℓ hl φ j w hn,
        psi_tw ι hℓ hl φ j (cP w) hnc, (hv a ha').1, (hv b hb').2]
      simp
    · simp

end GenericElementNonvanishing
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace GenericElementNonvanishing
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)

theorem map_genericElement_ne_zero (lz : BoundedPurityNonvanishing.LocalResultantNonvanishing₂) {m A₀ B₀ ℓ : ℕ} (hm : 1 < m) (hℓ : ℓ.Prime) (hl : ℓ ≠ l) {j : ℤ}
    (hj : WeightedShifting.OkJ m A₀ B₀ j) {x : ℝ} (hx : |x| ≤ A₀) (φ : WeightedShifting.HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ql l)
    (Aw Bw : Pl L → Multiset ℂ) (hP : HasPureBlockParameters ι m ℓ x φ Aw Bw) : φ (WeightedShifting.twistedSatakeGeneric l m ∅ j ℓ) ≠ 0 := by
  set ψ : WeightedShifting.HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →+* ℂ := ι.toRingHom.comp φ.toRingHom with hψ
  suffices h : ψ (WeightedShifting.twistedSatakeGeneric l m ∅ j ℓ) ≠ 0 by
    intro h0; apply h; rw [hψ, RingHom.comp_apply]; simp [h0]
  unfold WeightedShifting.twistedSatakeGeneric
  rw [map_mul]
  refine mul_ne_zero ?_ ?_
  · rw [map_natCast]; exact_mod_cast (Fact.out : l.Prime).ne_zero
  · set ψU : WeightedShifting.HeckeRingUnitaryAwayS l (2 * m) (∅ : Finset (Pl L)) →+* ℂ := ψ.comp (WeightedShifting.siegelSatake l m ∅ j).toRingHom with hψU
    show ψU (WeightedShifting.gen l (2 * m) ∅ ℓ) ≠ 0
    unfold WeightedShifting.gen
    refine nz_finprod ψU _ _ fun w hw => ?_
    unfold WeightedShifting.heckeResultantGenericElement
    rw [map_mul, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i hi => ?_) ?_
    · rw [map_sub, map_pow, map_natCast, map_one, sub_ne_zero]
      have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
      have : 1 < ℓ ^ i := Nat.one_lt_pow (by omega) hℓ.one_lt
      exact_mod_cast this.ne'
    · have key := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) (WeightedShifting.tu l (2 * m) ∅ w) ψU.toIntAlgHom)
        (UnitarySimilitudeShimura.CC.Pres (2 * m) ℓ)
      change ψU.toIntAlgHom _ ≠ 0
      rw [AlgHom.comp_apply] at key
      have hcg : UnitarySimilitudeShimura.hpoly (2 * m) ℓ (fun i => ψU.toIntAlgHom (WeightedShifting.tu l (2 * m) ∅ w i)) =
          UnitarySimilitudeShimura.hpoly (2 * m) ℓ (BoundedPurityNonvanishing.tU m ℓ j (Aw w) (Bw w)) :=
        UnitarySimilitudeShimura.CC.hpoly_congr fun k hk => satU_tu_eq_tU ι hℓ hl φ Aw Bw hP j w hw k hk
      rw [key, UnitarySimilitudeShimura.CC.Pres_aeval, hcg, ← UnitarySimilitudeShimura.CC.Pres_aeval]
      obtain ⟨hn, hc, cA, cB, nA, nB, hv⟩ := hP w hw
      exact (lz m A₀ B₀ ℓ j x (Aw w) (Bw w) hm hℓ.two_le cA cB nA nB hx hj).1

end GenericElementNonvanishing
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace ComplexHeckeCharacterValues
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ)

def thC : WeightedShifting.HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ql l :=
  aeval fun x => (((cv x.1.1 ^ (if x.2.2 then ((x.2.1 : ℕ) : ℤ) else -((x.2.1 : ℕ) : ℤ)) : (Ol l)ˣ) : Ol l) : Ql l) *
    WeightedShifting.thP l ι m ∅ π' (X x)

theorem thS_rename_inl (p : WeightedShifting.HeckeRingGLAwayS l m (∅ : Finset (Pl L))) :
    WeightedShifting.thS ι π' 0 ∅ (rename Sum.inl p) = WeightedShifting.thP l ι m ∅ π' p := by
  have h : (WeightedShifting.thS ι π' 0 ∅).comp (rename Sum.inl) = WeightedShifting.thP l ι m ∅ π' := by
    refine MvPolynomial.algHom_ext fun x => ?_
    simp [WeightedShifting.thS]
  exact AlgHom.congr_fun h p

theorem thS_heckeOperatorScaling (p : WeightedShifting.HeckeRingGLAwayS l m (∅ : Finset (Pl L))) :
    WeightedShifting.thS ι π' 0 ∅ (WeightedShifting.heckeOperatorScaling l m 0 ∅ Fin.elim0 cv (rename Sum.inl p)) = thC ι π' cv p := by
  have h : ((WeightedShifting.thS ι π' 0 ∅).comp (WeightedShifting.heckeOperatorScaling l m 0 ∅ Fin.elim0 cv)).comp (rename Sum.inl) = thC ι π' cv := by
    refine MvPolynomial.algHom_ext fun x => ?_
    simp [WeightedShifting.thS, WeightedShifting.heckeOperatorScaling, thC]
  exact AlgHom.congr_fun h p

end ComplexHeckeCharacterValues
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace ComplexHeckeCharacterValues
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ)

theorem esymm_zero' (s : Multiset ℂ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem esymm_map_mul (c : ℂ) (s : Multiset ℂ) (i : ℕ) : (s.map fun z => c * z).esymm i = c ^ i * s.esymm i := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  have h : ∀ t ∈ s.powersetCard i, ((Multiset.prod ∘ Multiset.map fun z => c * z) t) = c ^ i * t.prod := by
    intro t ht
    have g : ∀ u : Multiset ℂ, (u.map fun z => c * z).prod = c ^ Multiset.card u * u.prod := by
      intro u
      induction u using Multiset.induction_on with
      | empty => simp
      | cons a u ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, Multiset.prod_cons]; ring
    simp only [Function.comp]
    rw [g, (Multiset.mem_powersetCard.1 ht).2]
  rw [Multiset.map_congr rfl h, Multiset.sum_map_mul_left]

theorem ev_eq {ℓ : ℕ} (w : Pl L) (hn : Ideal.absNorm w.asIdeal = ℓ) (i : ℕ) (s : Multiset ℂ) :
    UnitaryTraceFormula.ev w m i s = BoundedPurityNonvanishing.tB m ℓ s i := by
  simp only [UnitaryTraceFormula.ev, BoundedPurityNonvanishing.tB, SymplecticTransfer.qv, hn]
  norm_cast

theorem eigensystem_heckeVariable (w : Pl L) (hc : cP w ≠ w) (i : ℕ) (hi : i ≤ m) (b : Bool) :
    ι (WeightedShifting.thP l ι m ∅ π' (WeightedShifting.tv l m ∅ w i b)) =
      UnitaryTraceFormula.ev w m i (if b then AutomorphicTensorProduct.sat (π'.loc w) else (AutomorphicTensorProduct.sat (π'.loc w)).map (·⁻¹)) := by
  unfold WeightedShifting.tv
  by_cases h0 : i = 0
  · subst h0; simp [UnitaryTraceFormula.ev, esymm_zero']
  · rw [if_neg h0, dif_pos ⟨Finset.notMem_empty w, hc, hi⟩]
    simp [WeightedShifting.thP]

theorem twistedEigensystem_heckeVariable (w : Pl L) (hc : cP w ≠ w) (i : ℕ) (hi : i ≤ m) (b : Bool) :
    ι (thC ι π' cv (WeightedShifting.tv l m ∅ w i b)) = (ι ((cv w : Ol l) : Ql l)) ^ (if b then (i : ℤ) else -(i : ℤ)) *
      UnitaryTraceFormula.ev w m i (if b then AutomorphicTensorProduct.sat (π'.loc w) else (AutomorphicTensorProduct.sat (π'.loc w)).map (·⁻¹)) := by
  unfold WeightedShifting.tv
  by_cases h0 : i = 0
  · subst h0; simp [UnitaryTraceFormula.ev, esymm_zero']
  · rw [if_neg h0, dif_pos ⟨Finset.notMem_empty w, hc, hi⟩]
    simp only [thC, aeval_X, map_mul]
    rw [ComplexEmbeddingTwist.iota_zpow ι]
    simp [WeightedShifting.thP]

end ComplexHeckeCharacterValues
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace PurityTransferToComplex
open ComplexHeckeCharacterValues
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ)

def SplitSphericalPlaceFacts (ℓ : ℕ) (x : ℝ) : Prop := ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → Ideal.absNorm w.asIdeal = ℓ ∧ cP w ≠ w ∧
  (π'.loc w).Sph ∧ Multiset.card (AutomorphicTensorProduct.sat (π'.loc w)) = m ∧ ∀ z ∈ AutomorphicTensorProduct.sat (π'.loc w), ‖z‖ = (SymplecticTransfer.qv w : ℝ) ^ x

theorem qv_eq_of_absNorm_eq {ℓ : ℕ} (w : Pl L) (hn : Ideal.absNorm w.asIdeal = ℓ) : (SymplecticTransfer.qv w : ℝ) = ℓ := by
  simp [SymplecticTransfer.qv, hn]

theorem ptOk_thP_satake {ℓ : ℕ} {x : ℝ} (H : SplitSphericalPlaceFacts π' ℓ x) :
    GenericElementNonvanishing.HasPureBlockParameters ι m ℓ x (WeightedShifting.thP l ι m ∅ π') (fun w => AutomorphicTensorProduct.sat (π'.loc w))
      (fun w => (AutomorphicTensorProduct.sat (π'.loc (cP w))).map (·⁻¹)) := by
  intro w hw
  obtain ⟨hn, hc, hs, hcard, hnorm⟩ := H w hw
  obtain ⟨hnc, hcc, -, hcardc, hnormc⟩ := H (cP w) ((UnitarySimilitudeShimura.E.nat_mem_cPl w ℓ).2 hw)
  refine ⟨hn, hc, hcard, by rw [Multiset.card_map, hcardc], fun z hz => by rw [hnorm z hz, qv_eq_of_absNorm_eq w hn],
    fun z hz => ?_, fun i hi => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    have q0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    rw [norm_inv, hnormc y hy, qv_eq_of_absNorm_eq (cP w) hnc, Real.rpow_neg q0]
  · rw [eigensystem_heckeVariable ι π' w hc i hi true, ev_eq w hn]; rfl
  · rw [eigensystem_heckeVariable ι π' (cP w) hcc i hi false, ev_eq (cP w) hnc]; rfl

theorem norm_eq_one_of_pow_eq_one₅ {l₂ : ℕ} (hl₂ : 0 < l₂) (hcv : ∀ w, cv w ^ l₂ = 1) (w : Pl L) : ‖ι ((cv w : Ol l) : Ql l)‖ = 1 := by
  have e := ComplexEmbeddingTwist.iota_zpow ι (cv w) (l₂ : ℤ)
  rw [zpow_natCast, zpow_natCast, hcv w] at e
  simp only [Units.val_one, OneMemClass.coe_one, map_one] at e
  exact Complex.norm_eq_one_of_pow_eq_one e.symm (by omega)

end PurityTransferToComplex
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace PurityTransferToComplex
open ComplexHeckeCharacterValues
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ)

theorem ptOk_thC_twisted_satake {ℓ l₂ : ℕ} {x : ℝ} (hl₂ : 0 < l₂) (hcv : ∀ w, cv w ^ l₂ = 1) (H : SplitSphericalPlaceFacts π' ℓ x) :
    GenericElementNonvanishing.HasPureBlockParameters ι m ℓ x (thC ι π' cv) (fun w => (AutomorphicTensorProduct.sat (π'.loc w)).map fun z => ι ((cv w : Ol l) : Ql l) * z)
      (fun w => ((AutomorphicTensorProduct.sat (π'.loc (cP w))).map (·⁻¹)).map fun z => (ι ((cv (cP w) : Ol l) : Ql l))⁻¹ * z) := by
  intro w hw
  obtain ⟨hn, hc, hs, hcard, hnorm⟩ := H w hw
  obtain ⟨hnc, hcc, -, hcardc, hnormc⟩ := H (cP w) ((UnitarySimilitudeShimura.E.nat_mem_cPl w ℓ).2 hw)
  have n1 := norm_eq_one_of_pow_eq_one₅ ι cv hl₂ hcv w
  have n2 := norm_eq_one_of_pow_eq_one₅ ι cv hl₂ hcv (cP w)
  refine ⟨hn, hc, by rw [Multiset.card_map, hcard], by rw [Multiset.card_map, Multiset.card_map, hcardc],
    fun z hz => ?_, fun z hz => ?_, fun i hi => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, n1, one_mul, hnorm y hy, qv_eq_of_absNorm_eq w hn]
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hy
    have q0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    rw [norm_mul, norm_inv, n2, inv_one, one_mul, norm_inv, hnormc u hu, qv_eq_of_absNorm_eq (cP w) hnc, Real.rpow_neg q0]
  · rw [twistedEigensystem_heckeVariable ι π' cv w hc i hi true, ev_eq w hn]
    simp only [↓reduceIte, BoundedPurityNonvanishing.tB, esymm_map_mul, zpow_natCast]
    ring
  · rw [twistedEigensystem_heckeVariable ι π' cv (cP w) hcc i hi false, ev_eq (cP w) hnc]
    simp only [Bool.false_eq_true, ↓reduceIte, BoundedPurityNonvanishing.tB, esymm_map_mul, zpow_neg, zpow_natCast, inv_pow]
    ring

theorem bridge : BoundedPurityNonvanishing.Bridge := by
  intro m A B' L _ _ l _ ι π' cv l₂ ℓ₀ x hm hl₂ hcv hℓ hl hx H
  unfold WeightedShifting.GenericValueCongruence.val WeightedShifting.genAll
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
  have hj' := (Finset.mem_filter.1 hj).2
  rw [map_mul, thS_rename_inl, thS_heckeOperatorScaling, map_mul, map_mul]
  have P1 := ptOk_thP_satake ι π' H
  have P2 := ptOk_thC_twisted_satake ι π' cv hl₂ hcv H
  exact mul_ne_zero
    (mul_ne_zero (GenericElementNonvanishing.map_genericElement_ne_zero ι LocalResultantNonvanishing.localNonvanishing_holds hm hℓ hl hj' hx _ _ _ P1)
      (GenericElementNonvanishing.res0_ne_zero_of_pure ι LocalResultantNonvanishing.localNonvanishing_holds hm hℓ hl hj' hx _ _ _ P1))
    (mul_ne_zero (GenericElementNonvanishing.map_genericElement_ne_zero ι LocalResultantNonvanishing.localNonvanishing_holds hm hℓ hl hj' hx _ _ _ P2)
      (GenericElementNonvanishing.res0_ne_zero_of_pure ι LocalResultantNonvanishing.localNonvanishing_holds hm hℓ hl hj' hx _ _ _ P2))

end PurityTransferToComplex
end AutomorphicCohomology
end
end
