import Gln.Results.Clauses.Motives.CorrespondenceRing.CompositionSteps
import Gln.Results.Clauses.Schemes.ProjectiveSpace.IntegralProducts
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.TraceMap

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Product

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{0}}

theorem one_cup (K : St_cup ℓ) {i j : ℕ} (hi : 0 = i) (h : i + j = j) (u : H ℓ X i) (hu : HEq (one ℓ X) u) (x : H ℓ X j) : adicCupProduct j h u x = x := by
  subst hi
  cases hu
  exact K.one_cup h x

theorem prod_nil (z : Fin 0 → H ℓ X 2) : HEq (one ℓ X) (prod 0 z) := by
  rw [prod]

theorem nil_cup (K : St_cup ℓ) (z z' z'' : Fin 0 → H ℓ X 2) (h : 2 * 0 + 2 * 0 = 2 * 0) : prod 0 z = adicCupProduct (2 * 0) h (prod 0 z') (prod 0 z'') := by
  have e := one_cup K (i := 2 * 0) (j := 2 * 0) rfl h (prod 0 z') (prod_nil z') (prod 0 z'')
  rw [e, Subsingleton.elim z z'']

theorem prod_succ {n : ℕ} (z : Fin (n + 1) → H ℓ X 2) (z' : Fin n → H ℓ X 2) (h : Fin.init z = z') :
    prod (n + 1) z = adicCupProduct (2 * (n + 1)) (by omega) (prod n z') (z (Fin.last n)) := by
  rw [prod, h]

end

theorem monomial (K : Cup) (n : ℕ) (β : Fin n → Bool) : ∃ (i j : ℕ) (h : i + j = n), ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (a b : H ℓ X 2),
    prod n (fun t => if β t then a else b) = adicCupProduct (2 * n) (by omega) (prod i fun _ => a) (prod j fun _ => b) := by
  induction n with
  | zero => exact ⟨0, 0, rfl, fun ℓ _ X a b => nil_cup (K ℓ) (fun t => if β t then a else b) (fun _ => a) (fun _ => b) rfl⟩
  | succ n ih =>
    obtain ⟨i, j, h, hp⟩ := ih (Fin.init β)
    have e : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (a b : H ℓ X 2), prod (n + 1) (fun t => if β t then a else b) =
        adicCupProduct (2 * (n + 1)) (by omega) (prod i fun _ => a) (adicCupProduct (2 * (j + 1)) (by omega) (prod j fun _ => b) (if β (Fin.last n) then a else b)) := fun ℓ _ X a b => by
      rw [← (K ℓ).assoc (i := 2 * i) (j := 2 * j) (k := 2) (a := 2 * n) (b := 2 * (j + 1)) (c := 2 * (n + 1)) (by omega) (by omega) (by omega) (by omega),
        ← hp, prod_succ _ (fun t => if Fin.init β t then a else b) rfl]
    by_cases hβ : β (Fin.last n)
    · refine ⟨i + 1, j, by omega, fun ℓ _ X a b => ?_⟩
      rw [e, ite_eq_left hβ, (K ℓ).comm (i := 2 * j) (j := 2) (k := 2 * (j + 1)) _ (by omega) (prod j fun _ => b) a, pow_mul', neg_one_sq, one_pow, one_smul, 
        ← (K ℓ).assoc (i := 2 * i) (j := 2) (k := 2 * j) (a := 2 * (i + 1)) (b := 2 * (j + 1)) (c := 2 * (n + 1)) (by omega) (by omega) (by omega) (by omega),
        prod_succ (fun _ => a) (fun _ => a) rfl]
    · refine ⟨i, j + 1, by omega, fun ℓ _ X a b => ?_⟩
      rw [e, ite_eq_right hβ, prod_succ (fun _ => b) (fun _ => b) rfl]

theorem binomial (K : Cup) (d d' : ℕ) : ∃ N : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (a b : H ℓ X 2), (∀ i, d < i → (prod i fun _ => a) = 0) →
    (∀ i, d' < i → (prod i fun _ => b) = 0) →
    prod (d + d') (fun _ => a + b) = (N : ℚ_[ℓ]) • adicCupProduct (2 * (d + d')) (by omega) (prod d fun _ => a) (prod d' fun _ => b) := by
  choose i j h hp using monomial K (d + d')
  refine ⟨∑ β, if i β = d then 1 else 0, fun ℓ _ X a b ha hb => ?_⟩
  obtain ⟨μ, hμ⟩ := (K ℓ).multilinear X (d + d')
  have e : a + b = ∑ c : Bool, if c then a else b := by simp
  rw [← hμ, e, μ.map_sum fun _ (c : Bool) => if c then a else b, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hμ, hp]
  suffices ∀ u v (e : 2 * u + 2 * v = 2 * (d + d')), adicCupProduct _ e (prod u fun _ => a) (prod v fun _ => b) =
      ((if u = d then 1 else 0 : ℕ) : ℚ_[ℓ]) • adicCupProduct (2 * (d + d')) (by omega) (prod d fun _ => a) (prod d' fun _ => b) from this _ _ _
  clear hp h hμ μ
  intro u v e
  rcases lt_trichotomy u d with l | rfl | l
  · rw [hb v (by omega), map_zero, ite_eq_right l.ne, Nat.cast_zero, zero_smul]
  · obtain rfl : v = d' := by omega
    rw [ite_eq_left rfl, Nat.cast_one, one_smul]
  · rw [ha u l, map_zero, LinearMap.zero_apply, ite_eq_right l.ne', Nat.cast_zero, zero_smul]

variable {κ : Type} [Field κ] [IsAlgClosed κ] {Z : Scheme.{0}} {z : Z ⟶ Sp κ} {d n : ℕ}

theorem vanish (K : Cup) (space : All SpaceLevel) (φ : Z ⟶ Space κ d) [IsFinite φ] (ℓ : ℕ) [Fact ℓ.Prime] (hl : (ℓ : κ) ≠ 0) (i : ℕ) (hi : 2 * d < i) :
    Subsingleton (H ℓ Z i) := by
  have l : ∀ m : ℕ, Subsingleton (EtaleCohomologyTheory.EtaleHypercohomology (EtaleCohomologyTheory.done (ZMod (ℓ ^ (m + 1))) Z) i) := fun m =>
    haveI := (space (ZMod (ℓ ^ (m + 1))) ℓ (m + 1) κ hl d).1.cd hl ((EtaleCohomologyTheory.push _ φ).obj (EtaleCohomologyTheory.one _ Z)) i (by omega)
    ((EtaleCohomologyTheory.counitArrow_isPush φ (EtaleCohomologyTheory.one _ Z)).acyc i i (zero_add _)).2.subsingleton
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨m, x, hx⟩ := (K ℓ).rat_surj v
  rw [(K ℓ).ext x ((0 : ℤ_[ℓ]) • x) fun m => (l m).elim _ _, (K ℓ).rat_smul, PadicInt.coe_zero, zero_smul] at hx
  exact (smul_eq_zero.1 hx).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero))

theorem power (K : Cup) (proj : St_projection) (degreeAt : St_degreeAt) (space : All SpaceLevel) (prime : St_prime) (hz : IsPrime d z) {e : Z ⟶ Space κ n}
    (he : IsClosedImmersion e) (hez : e ≫ Space.π κ n = z) : ∃ m : ℕ, m ≠ 0 ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → (∀ i, 2 * d < i → Subsingleton (H ℓ Z i)) ∧
      ∀ h : Hyper ℓ κ, primeTrace ℓ d z (prod d fun _ => pull e 2 (h.h n)) = (m : ℚ_[ℓ]) • prod d fun _ => h.h d := by
  obtain ⟨M, φ, V, hl, hf, hV, hE, hD, -⟩ := proj κ d n Z e (hez ▸ hz.2) ⊥ (by simp)
  obtain ⟨m, hm, h0⟩ := (degreeAt κ d Z φ).2.2 V hV hE
  have := hz.1
  refine ⟨m, (h0 hD.nonempty.to_subtype).ne', fun ℓ _ hℓ => ⟨vanish K space φ ℓ hℓ, fun h => ?_⟩⟩
  rw [← h.linear ⟨hl.1, M, fun L _ => hl.2 L⟩, ← (K ℓ).pull_prod φ d fun _ => h.h d]
  exact ((prime κ ℓ hℓ d Z).1 z hz).1 φ (hl.1.trans hez) m hm _

end Product

open Product

theorem st_product (cup : Cup) (maps : St_maps) (_graph : St_graph) (proj : St_projection) (degreeAt : St_degreeAt) (space : All SpaceLevel) (prime : St_prime)
    (_degree : St_degree) : St_product := by
  intro κ _ _ d d' Z Z' z z' hz hz'
  have hw := isPrime maps hz hz'
  obtain ⟨n, e, he, hez⟩ := hz.2.1
  obtain ⟨n', e', he', hez'⟩ := hz'.2.1
  obtain ⟨n'', σ, k, hk, hkz, hσ⟩ := segre maps he he' hez hez'
  obtain ⟨m, m0, hm⟩ := power cup proj degreeAt space prime hz he hez
  obtain ⟨m', m0', hm'⟩ := power cup proj degreeAt space prime hz' he' hez'
  obtain ⟨M, M0, hM⟩ := power cup proj degreeAt space prime hw hk hkz
  obtain ⟨N, hN⟩ := binomial cup d d'
  refine ⟨hw, M / (max N 1 * m * m' : ℕ), by positivity, fun ℓ _ hℓ => ⟨(hm ℓ hℓ).1, fun h x x' s s' hx hx' => ?_⟩⟩
  have c : (m : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 m0
  have c' : (m' : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 m0'
  obtain rfl : x = (s / m) • prod d fun _ => pull e 2 (h.h n) := ((prime κ ℓ hℓ d Z).1 z hz).2.2.1.1 (by
    rw [hx, map_smul, (hm ℓ hℓ).2, smul_smul, div_mul_cancel₀ _ c])
  obtain rfl : x' = (s' / m') • prod d' fun _ => pull e' 2 (h.h n') := ((prime κ ℓ hℓ d' Z').1 z' hz').2.2.1.1 (by
    rw [hx', map_smul, (hm' ℓ hℓ).2, smul_smul, div_mul_cancel₀ _ c'])
  have e1 : pull k 2 (h.h n'') = pull (pullback.fst z z') 2 (pull e 2 (h.h n)) + pull (pullback.snd z z') 2 (pull e' 2 (h.h n')) :=
    (h.segre hσ).trans (congrArg₂ _ (LinearMap.congr_fun (EtaleCohomologyTheory.W_pull_comp _ _ _) _) (LinearMap.congr_fun (EtaleCohomologyTheory.W_pull_comp _ _ _) _))
  have e2 := (hM ℓ hℓ).2 h
  rw [e1, hN ℓ _ _ _ (fun i hi => by
      rw [← (cup ℓ).pull_prod _ i fun _ => pull e 2 (h.h n), ((hm ℓ hℓ).1 (2 * i) (by omega)).elim (prod _ _) 0, map_zero]) (fun i hi => by
      rw [← (cup ℓ).pull_prod _ i fun _ => pull e' 2 (h.h n'), ((hm' ℓ hℓ).1 (2 * i) (by omega)).elim (prod _ _) 0, map_zero]), map_smul] at e2
  have N0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, zero_smul, eq_comm, smul_eq_zero] at e2
    exact e2.elim (Nat.cast_ne_zero.2 M0) (h.top _).1
  have c'' : (N : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 N0
  rw [← eq_inv_smul_iff₀ c''] at e2
  simp only [map_smul, LinearMap.smul_apply, (cup ℓ).pull_prod]
  rw [e2, smul_smul, smul_smul, smul_smul, max_eq_left (Nat.one_le_iff_ne_zero.2 N0)]
  congr 1
  push_cast
  field_simp

end MainClauses.ArithmeticGeometry.Chow
