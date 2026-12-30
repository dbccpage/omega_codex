import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.MorphismsSectionsBaseChange
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace FrobeniusPowerSequence

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem frob_add (m n : ℤ) (c : F) : frob p (m + n) c = frob p m (frob p n c) := by
  unfold frob
  rw [zpow_add]
  rfl

theorem frob_zero (c : F) : frob p 0 c = c := by
  unfold frob
  simp

theorem frob_one (c : F) : frob p 1 c = c ^ p := by
  unfold frob
  simp [frobenius_def]

theorem frob_sum {ι : Type} (n : ℤ) (t : Finset ι) (g : ι → F) :
    frob p n (∑ j ∈ t, g j) = ∑ j ∈ t, frob p n (g j) := by
  unfold frob
  exact map_sum _ _ _

theorem frob_map_zero (n : ℤ) : frob p n (0 : F) = 0 := by
  unfold frob
  exact map_zero _

theorem frob_neg (n : ℤ) (c : F) : frob p n (-c) = - frob p n c := by
  unfold frob
  exact map_neg _ _

theorem p_pos : (0 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).pos

theorem p_two : (2 : ℝ) ≤ p := by
  exact_mod_cast (Fact.out : p.Prime).two_le

theorem norm_frob_nat (n : ℕ) (c : F) : ‖frob p (n : ℤ) c‖ = ‖c‖ ^ ((p : ℝ) ^ n) := by
  induction n with
  | zero => simp [frob_zero]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by push_cast; ring
    rw [e, frob_add, frob_one, norm_pow, ih, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c)]
    congr 1

theorem norm_frob (n : ℤ) (c : F) : ‖frob p n c‖ = ‖c‖ ^ ((p : ℝ) ^ n) := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using norm_frob_nat k c
  · have h := norm_frob_nat (p := p) k (frob p (-(k : ℤ)) c)
    rw [← frob_add] at h
    simp only [add_neg_cancel, frob_zero] at h
    have hp := (p_pos (p := p))
    have hk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp k
    rw [h, ← Real.rpow_mul (norm_nonneg _), zpow_neg, zpow_natCast, mul_inv_cancel₀ hk.ne',
      Real.rpow_one]

theorem norm_frob_le (k : ℤ) {g : F} {b : ℝ} (h : ‖g‖ ≤ Real.exp b) :
    ‖frob p k g‖ ≤ Real.exp (b * (p : ℝ) ^ k) := by
  rw [norm_frob, Real.exp_mul]
  exact Real.rpow_le_rpow (norm_nonneg _) h (zpow_pos p_pos k).le

theorem norm_frob_neg_le (k : ℤ) {g : F} {b : ℝ} (h : ‖g‖ ≤ Real.exp (b * (p : ℝ) ^ k)) :
    ‖frob p (-k) g‖ ≤ Real.exp b := by
  have h1 := norm_frob_le (p := p) (-k) h
  rwa [mul_assoc, ← zpow_add₀ (p_pos (p := p)).ne', add_neg_cancel, zpow_zero, mul_one] at h1

theorem rp1 (i : ℤ) : (p : ℝ) ^ ((i : ℝ) / ((1 : ℕ) : ℝ)) = (p : ℝ) ^ i := by
  rw [Nat.cast_one, div_one, Real.rpow_intCast]

theorem rp0 (i : ℤ) : (p : ℝ) ^ (i : ℝ) = (p : ℝ) ^ i := Real.rpow_intCast _ _

theorem rp2 (i : ℤ) : (p : ℝ) ^ (((i : ℝ) + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) = (p : ℝ) ^ i * p := by
  have e : ((i : ℝ) + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ) = ((i + 1 : ℤ) : ℝ) := by push_cast; simp
  rw [e, Real.rpow_intCast, zpow_add₀ p_pos.ne', zpow_one]

def idx (p : ℕ) (B : ℝ) : ℤ := ⌊Real.logb p (1 / B)⌋

def ExpIndexBound (p : ℕ) (r B : ℝ) : ℝ := Real.exp p * r ^ idx p B

theorem one_lt_p : (1 : ℝ) < p := lt_of_lt_of_le one_lt_two p_two

theorem idx_le {B : ℝ} (hB : 0 < B) : B * (p : ℝ) ^ idx p B ≤ 1 := by
  have h : (p : ℝ) ^ idx p B ≤ 1 / B := by
    rw [← Real.rpow_intCast]
    have h1 : ((idx p B : ℤ) : ℝ) ≤ Real.logb p (1 / B) := Int.floor_le _
    exact (Real.le_logb_iff_rpow_le one_lt_p (by positivity)).1 h1
  calc B * (p : ℝ) ^ idx p B ≤ B * (1 / B) := by gcongr
    _ = 1 := by field_simp

theorem idx_ge {B : ℝ} (hB : 0 < B) (K : ℕ) (h : B ≤ ((p : ℝ) ^ K)⁻¹) : (K : ℤ) ≤ idx p B := by
  refine Int.le_floor.2 ?_
  refine (Real.le_logb_iff_rpow_le one_lt_p (by positivity)).2 ?_
  have hp : (0 : ℝ) < (p : ℝ) ^ K := pow_pos p_pos K
  rw [Int.cast_natCast, Real.rpow_natCast, one_div]
  exact (le_inv_comm₀ hp hB).2 h

theorem W_pos {r : ℝ} (hr : 0 < r) (B : ℝ) : 0 < ExpIndexBound p r B :=
  mul_pos (Real.exp_pos _) (zpow_pos hr _)

theorem W_one {r B : ℝ} (hr : 0 < r) (hB : 0 < B) :
    Real.exp (B * (p : ℝ) ^ idx p B) * r ^ idx p B ≤ ExpIndexBound p r B := by
  unfold ExpIndexBound
  have h := idx_le (p := p) hB
  have h2 : (1 : ℝ) ≤ p := one_lt_p.le
  have h3 : 0 < r ^ idx p B := zpow_pos hr _
  gcongr
  linarith

theorem W_two {r B b : ℝ} (hr : 0 < r) (hB : 0 < B) (hb : b ≤ B) :
    Real.exp (b * ((p : ℝ) ^ idx p B * p)) * r ^ idx p B ≤ ExpIndexBound p r B := by
  unfold ExpIndexBound
  have h := idx_le (p := p) hB
  have h0 : (0 : ℝ) < (p : ℝ) ^ idx p B := zpow_pos p_pos _
  have h3 : 0 < r ^ idx p B := zpow_pos hr _
  gcongr
  calc b * ((p : ℝ) ^ idx p B * p) ≤ B * ((p : ℝ) ^ idx p B * p) := by
        have := p_pos (p := p); gcongr
    _ = (B * (p : ℝ) ^ idx p B) * p := by ring
    _ ≤ 1 * p := by have := p_pos (p := p); gcongr
    _ = p := one_mul _

theorem W_lim {r η B1 : ℝ} (hr : 0 < r) (hr1 : r < 1) (hη : 0 < η) (hη1 : η < 1) (hB : 0 < B1) :
    Filter.Tendsto (fun n : ℕ => ExpIndexBound p r (η ^ n * B1)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hE := Real.exp_pos (p : ℝ)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε hE) hr1
  have h1 : Filter.Tendsto (fun n : ℕ => η ^ n * B1) Filter.atTop (nhds (0 * B1)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hη.le hη1).mul_const B1
  rw [zero_mul] at h1
  have hq : (0 : ℝ) < ((p : ℝ) ^ K)⁻¹ := inv_pos.2 (pow_pos p_pos K)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds hq))
  refine ⟨N, fun n hn => ?_⟩
  have hb : 0 < η ^ n * B1 := mul_pos (pow_pos hη n) hB
  have hi := idx_ge (p := p) hb K (hN n hn).le
  rw [Real.dist_eq, sub_zero, abs_of_pos (W_pos hr _)]
  unfold ExpIndexBound
  have h2 : r ^ idx p (η ^ n * B1) ≤ r ^ K := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ hr hr1.le hi
  calc Real.exp p * r ^ idx p (η ^ n * B1) ≤ Real.exp p * r ^ K := by gcongr
    _ < Real.exp p * (ε / Real.exp p) := by gcongr
    _ = ε := by field_simp

theorem consts (m : ℕ) (hm : 0 < m) : ∃ θ η : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < η ∧ η < 1 ∧ 1 / 2 ≤ η ∧
    1 ≤ η * θ ^ (m + 1) * ((m : ℝ) + 1 - m / p) := by
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set t : ℝ := 1 / (4 * ((m : ℝ) + 1)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 8 := by
    rw [ht]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hb := one_add_mul_le_pow (a := -t) (by linarith) (m + 1)
  have hb2 : (1 : ℝ) + ((m + 1 : ℕ) : ℝ) * (-t) = 3 / 4 := by
    push_cast; rw [ht]; field_simp; ring
  rw [hb2] at hb
  have hq : (3 : ℝ) / 2 ≤ (m : ℝ) + 1 - m / p := by
    have h1 : (m : ℝ) / p ≤ m / 2 := by
      have := p_two (p := p)
      gcongr
    linarith
  set Θ : ℝ := (1 + -t) ^ (m + 1) with hΘ
  set q : ℝ := (m : ℝ) + 1 - m / p with hqd
  have hΘq : 9 / 8 ≤ Θ * q := by nlinarith
  have hpos : 0 < Θ * q := by linarith
  refine ⟨1 + -t, max (1 / (Θ * q)) (1 / 2), by linarith, by linarith, by positivity, ?_,
    le_max_right _ _, ?_⟩
  · refine max_lt ?_ (by norm_num)
    rw [div_lt_one hpos]; linarith
  · have : 1 / (Θ * q) * Θ * q = 1 := by field_simp
    calc (1 : ℝ) = 1 / (Θ * q) * Θ * q := this.symm
      _ ≤ max (1 / (Θ * q)) (1 / 2) * Θ * q := by
        have h0 : 0 < Θ := by linarith [hb]
        have h1 : 0 < q := by linarith
        gcongr
        exact le_max_left _ _

theorem zero_le_kapp (m : ℕ) : 0 ≤ amGmConstant m := by unfold amGmConstant; positivity

theorem p_pow_ge (e : ℕ) (he : 0 < e) : (2 : ℝ) ≤ (p : ℝ) ^ e := by
  calc (2 : ℝ) ≤ p := p_two
    _ = (p : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (p : ℝ) ^ e := pow_le_pow_right₀ one_lt_p.le he

theorem ineq_c {m e : ℕ} {θ η A0 A1 : ℝ} (hθ : 0 < θ) (hη : 0 < η)
    (h : 1 ≤ η * θ ^ (m + 1) * ((m : ℝ) + 1 - m / p)) (hq : 0 ≤ (m : ℝ) + 1 - m / p)
    (hA0 : 0 < A0) (hA : θ * A0 < A1) (he : m ≤ e) :
    amGmConstant m * A0 ^ (m + 1) / (p : ℝ) ^ e ≤ η * (normalisedSecondConstant p m * A1 ^ (m + 1)) := by
  have hκ := zero_le_kapp m
  have hp := p_pos (p := p)
  have h1 : (θ * A0) ^ (m + 1) ≤ A1 ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) hA.le _
  rw [mul_pow] at h1
  have hpm : (p : ℝ) ^ m ≤ (p : ℝ) ^ e := pow_le_pow_right₀ one_lt_p.le he
  have hpm0 : 0 < (p : ℝ) ^ m := pow_pos hp m
  calc amGmConstant m * A0 ^ (m + 1) / (p : ℝ) ^ e ≤ amGmConstant m * A0 ^ (m + 1) / (p : ℝ) ^ m := by gcongr
    _ = 1 * (amGmConstant m * A0 ^ (m + 1)) / (p : ℝ) ^ m := by ring
    _ ≤ (η * θ ^ (m + 1) * ((m : ℝ) + 1 - m / p)) * (amGmConstant m * A0 ^ (m + 1)) / (p : ℝ) ^ m := by
        gcongr
    _ = η * (((m : ℝ) + 1 - m / p) * amGmConstant m / (p : ℝ) ^ m * (θ ^ (m + 1) * A0 ^ (m + 1))) := by
        ring
    _ ≤ η * (((m : ℝ) + 1 - m / p) * amGmConstant m / (p : ℝ) ^ m * A1 ^ (m + 1)) := by gcongr
    _ = η * (normalisedSecondConstant p m * A1 ^ (m + 1)) := rfl

theorem seq_ex {α β : Type} [Nonempty β] {P : ℕ → α → Prop} {Q : ℕ → α → α → β → Prop} {a0 : α}
    (h0 : P 0 a0) (hs : ∀ n y, P n y → ∃ y' b, P (n + 1) y' ∧ Q n y y' b) :
    ∃ (Y : ℕ → α) (b : ℕ → β), Y 0 = a0 ∧ (∀ n, P n (Y n)) ∧ ∀ n, Q n (Y n) (Y (n + 1)) (b n) := by
  classical
  let nx : (n : ℕ) → {y // P n y} → {y // P (n + 1) y} := fun n y =>
    ⟨(hs n y.1 y.2).choose, (hs n y.1 y.2).choose_spec.choose_spec.1⟩
  let S : (n : ℕ) → {y // P n y} := fun n => Nat.rec ⟨a0, h0⟩ (fun n y => nx n y) n
  refine ⟨fun n => (S n).1, fun n => (hs n (S n).1 (S n).2).choose_spec.choose, rfl,
    fun n => (S n).2, fun n => ?_⟩
  exact (hs n (S n).1 (S n).2).choose_spec.choose_spec.2

end FrobeniusPowerSequence
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace AnnulusSumBounds
open FrobeniusPowerSequence

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem restrict_digitSum_eq_sum_term (A : AnnulusRings p F) (x : ℤ →₀ F) :
    A.a1 (A.ds x) = ∑ i ∈ x.support, A.a1 (A.trm (x i) i) := by
  unfold AnnulusRings.ds teichmullerDigitSum Finsupp.sum AnnulusRings.trm
  exact map_sum _ _ _

theorem merge {A : AnnulusRings p F} (hB : BoundedElementsClosure A) (ξ : ℤ →₀ F) (L : Finset ℤ) (g : ℤ → F) (k : ℤ → ℤ)
    (b M : ℝ) (I : ℤ) (hb : 0 ≤ b)
    (h0 : ∑ i ∈ ξ.support, frob p (-i) (ξ i) = ∑ ε ∈ L, g ε)
    (h1 : ∀ i : ℤ, ‖ξ i‖ ≤ Real.exp (b * (p : ℝ) ^ i))
    (h2 : ∀ ε ∈ L, ‖g ε‖ ≤ Real.exp b)
    (h3 : ∀ i : ℤ, ‖ξ i‖ * (A.ρ ^ p) ^ i ≤ M)
    (h4 : ∀ ε ∈ L, ‖frob p (k ε) (g ε)‖ * (A.ρ ^ p) ^ (k ε) ≤ M)
    (h5 : Real.exp (b * (p : ℝ) ^ I) * (A.ρ ^ p) ^ I ≤ M) :
    ∃ r, Eqv A 1 M (A.a1 (A.ds ξ) - ∑ ε ∈ L, A.a1 (A.trm (frob p (k ε) (g ε)) (k ε))) r ∧
      Bdd A 1 (b / (p : ℝ) ^ A.e) r ∧ ‖r‖ ≤ M := by
  classical
  let cc : ℤ ⊕ ℤ → F := Sum.elim (fun i => ξ i) (fun ε => frob p (k ε) (g ε))
  let s : ℤ ⊕ ℤ → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  let kk : ℤ ⊕ ℤ → ℤ := Sum.elim id k
  have c1 : ∀ j ∈ ξ.support.disjSum L, ‖cc j‖ ≤ Real.exp (b * (p : ℝ) ^ (kk j : ℝ)) := by
    intro j hj
    rw [rp0]
    rcases j with i | ε
    · exact h1 i
    · exact norm_frob_le _ (h2 ε (by simpa using hj))
  have c2 : ∀ j ∈ ξ.support.disjSum L, ‖cc j‖ * (A.ρ ^ p) ^ kk j ≤ M := by
    intro j hj
    rcases j with i | ε
    · exact h3 i
    · exact h4 ε (by simpa using hj)
  obtain ⟨r, e, hr, hn⟩ := hB.col1 (ℤ ⊕ ℤ) (ξ.support.disjSum L) cc s kk b M I hb c1 c2
    (by rwa [rp0])
  refine ⟨r, ?_, hr, hn⟩
  have e1 : ∑ j ∈ ξ.support.disjSum L, (s j : A.B1) * A.a1 (A.trm (cc j) (kk j)) =
      A.a1 (A.ds ξ) - ∑ ε ∈ L, A.a1 (A.trm (frob p (k ε) (g ε)) (k ε)) := by
    rw [Finset.sum_disjSum, restrict_digitSum_eq_sum_term, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp [s, cc, kk]
  have e2 : ∑ j ∈ ξ.support.disjSum L, (s j : F) * frob p (I - kk j) (cc j) = 0 := by
    rw [Finset.sum_disjSum]
    have a1 : ∀ i ∈ ξ.support, ((s (Sum.inl i) : ℤ) : F) * frob p (I - kk (Sum.inl i)) (cc (Sum.inl i))
        = frob p I (frob p (-i) (ξ i)) := by
      intro i _
      simp only [s, kk, cc, Sum.elim_inl, id, Int.cast_one, one_mul]
      rw [← frob_add, sub_eq_add_neg]
    have a2 : ∀ ε ∈ L, ((s (Sum.inr ε) : ℤ) : F) * frob p (I - kk (Sum.inr ε)) (cc (Sum.inr ε))
        = - frob p I (g ε) := by
      intro ε _
      simp only [s, kk, cc, Sum.elim_inr, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [← frob_add, sub_add_cancel]
    rw [Finset.sum_congr rfl a1, Finset.sum_congr rfl a2, ← frob_sum, h0, Finset.sum_neg_distrib,
      ← frob_sum, add_neg_cancel]
  rw [e1, e2] at e
  have e3 : A.a1 (A.trm (0 : F) I) = 0 := by
    unfold AnnulusRings.trm
    simp
  rwa [e3, zero_add] at e

def tt (A' : AnnulusRings p F) (c : ℤ → F) (k : ℤ → ℤ) (x : F) (ε : ℤ) : A'.B1 :=
  A'.a1 (A'.trm (frob p (k ε) (c ε * frob p ε x)) (k ε))

structure Dat (A A' : AnnulusRings p F) (m : ℕ) (X : RootExtensionData A A' m) (ω : ℤ →₀ F) (r : A'.B1)
    (c : ℤ → F) (k : ℤ → ℤ) (A0 A1 η : ℝ) : Prop where
  hB : BoundedElementsClosure A'
  hX : TeichmullerEigenSeries A
  hP : RootExtensionProductBounds A A' m X
  hD : ∀ x f, IsTeichmullerSeries A x f →
    HasSum (fun ε => A'.a1 (A'.trm (frob p (k ε) (c ε * frob p ε x)) (k ε)))
      (X.β1 (A.a1 f) * A'.a1 (A'.ds ω)) ∧
    ∀ ε, ‖frob p (k ε) (c ε * frob p ε x)‖ * (A'.ρ ^ p) ^ k ε ≤ ‖A.a1 f‖ * ‖A'.a1 (A'.ds ω)‖
  hF : AdditiveSeriesBounds p m c A0 A1
  hr : Bdd A' (m + 1) (A0 * (p : ℝ) ^ (-(A'.e : ℝ) / ((m + 1 : ℕ) : ℝ))) r
  η0 : 0 < η
  η1 : η < 1
  ηh : 1 / 2 ≤ η
  hc : amGmConstant m * A0 ^ (m + 1) / (p : ℝ) ^ A'.e ≤ η * (normalisedSecondConstant p m * A1 ^ (m + 1))
  hA0 : 0 < A0

variable {A A' : AnnulusRings p F} {m : ℕ} {X : RootExtensionData A A' m} {ω : ℤ →₀ F} {r : A'.B1} {c : ℤ → F}
  {k : ℤ → ℤ} {A0 A1 η : ℝ}

theorem tail (D : Dat A A' m X ω r c k A0 A1 η) {x : F} {f : A.B} (hf : IsTeichmullerSeries A x f)
    (L : Finset ℤ) {b : ℝ} (hb : 0 ≤ b) (hout : ∀ ε, ε ∉ L → ‖c ε * frob p ε x‖ ≤ Real.exp b) :
    ∃ T, X.β1 (A.a1 f) * A'.a1 (A'.ds ω) = ∑ ε ∈ L, tt A' c k x ε + T ∧ Bdd A' 1 b T ∧
      ‖T‖ ≤ ‖A.a1 f‖ * ‖A'.a1 (A'.ds ω)‖ := by
  have hs := (D.hD x f hf).1
  have hT : HasSum (fun ε : {ε // ε ∉ L} => tt A' c k x ε)
      (X.β1 (A.a1 f) * A'.a1 (A'.ds ω) - ∑ ε ∈ L, tt A' c k x ε) := by
    refine (Finset.hasSum_compl_iff L).2 ?_
    rw [sub_add_cancel]
    exact hs
  refine ⟨_, by ring, D.hB.hsum 1 b _ _ _ one_pos hb hT fun j => ?_, ?_⟩
  · refine D.hB.trm 1 b _ _ ?_
    rw [rp1]
    exact norm_frob_le _ (hout j.1 j.2)
  · refine AnnulusCarryBound.normHasSum (by positivity) hT fun j => ?_
    have h := (D.hD x f hf).2 j.1
    show ‖A'.a1 (A'.tm (frob p (k j.1) (c j.1 * frob p j.1 x)) *
      ((A'.π ^ (k j.1) : A'.Bˣ) : A'.B))‖ ≤ _
    rw [A'.term1]
    exact h

theorem prodb (D : Dat A A' m X ω r c k A0 A1 η) {x : F} {f : A.B} (hf : IsTeichmullerSeries A x f) {χ : ℝ}
    (hχ : 0 < χ) (hx : ‖x‖ ≤ Real.exp (-χ)) :
    Bdd A' 1 (amGmConstant m * A0 ^ (m + 1) / (p : ℝ) ^ A'.e / χ ^ m) (X.β1 (A.a1 f) * r) := by
  have hp := p_pos (p := p)
  have h := D.hP.prod x f χ _ r hf hχ hx
    (mul_nonneg D.hA0.le (Real.rpow_nonneg hp.le _)) D.hr
  have e : amGmConstant m * (A0 * (p : ℝ) ^ (-(A'.e : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) / χ ^ m =
      amGmConstant m * A0 ^ (m + 1) / (p : ℝ) ^ A'.e / χ ^ m := by
    have e1 : ((p : ℝ) ^ (-(A'.e : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) = ((p : ℝ) ^ A'.e)⁻¹ := by
      rw [← Real.rpow_mul_natCast hp.le, div_mul_cancel₀ _ (by positivity), Real.rpow_neg hp.le,
        Real.rpow_natCast]
    rw [mul_pow, e1]
    ring
  rwa [e] at h

end AnnulusSumBounds
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace SuccessiveApproximationStep
open FrobeniusPowerSequence AnnulusSumBounds

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]
variable {A A' : AnnulusRings p F} {m : ℕ} {X : RootExtensionData A A' m} {ω : ℤ →₀ F} {r : A'.B1} {c : ℤ → F}
  {k : ℤ → ℤ} {A0 A1 η : ℝ}

theorem ring_norm_sub_le_max {R : Type} [NormedCommRing R] [IsUltrametricDist R] (a b : R) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem fin (D : Dat A A' m X ω r c k A0 A1 η) {x : F} {f : A.B} {χ : ℝ} {L : Finset ℤ}
    (hf : IsTeichmullerSeries A x f) (hχ : 0 < χ) (hx : ‖x‖ ≤ Real.exp (-χ)) {y rem : A'.B1} {ξ : ℤ →₀ F}
    {b b' M : ℝ} {I : ℤ} (hy : y = A'.a1 (A'.ds ξ) + rem) (hrem : Bdd A' 1 b' rem)
    (hremn : ‖rem‖ ≤ M) (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (h0 : ∑ i ∈ ξ.support, frob p (-i) (ξ i) = ∑ ε ∈ L, c ε * frob p ε x)
    (h1 : ∀ i : ℤ, ‖ξ i‖ ≤ Real.exp (b * (p : ℝ) ^ i))
    (h2 : ∀ ε ∈ L, ‖c ε * frob p ε x‖ ≤ Real.exp b)
    (hout : ∀ ε, ε ∉ L → ‖c ε * frob p ε x‖ ≤ Real.exp b')
    (h3 : ∀ i : ℤ, ‖ξ i‖ * (A'.ρ ^ p) ^ i ≤ M)
    (hM : ‖A.a1 f‖ * max ‖A'.a1 (A'.ds ω)‖ ‖r‖ ≤ M)
    (h5 : Real.exp (b * (p : ℝ) ^ I) * (A'.ρ ^ p) ^ I ≤ M)
    (hbb : b / (p : ℝ) ^ A'.e ≤ b')
    (hc : amGmConstant m * A0 ^ (m + 1) / (p : ℝ) ^ A'.e / χ ^ m ≤ b') :
    ∃ y'', Eqv A' 1 M (y - X.β1 (A.a1 f) * (A'.a1 (A'.ds ω) + r)) y'' ∧ Bdd A' 1 b' y'' ∧
      ‖y''‖ ≤ M := by
  obtain ⟨T, hT, hTb, hTn⟩ := tail D hf L hb' hout
  have hC1 : ‖A.a1 f‖ * ‖A'.a1 (A'.ds ω)‖ ≤ M :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)) hM
  have hC2 : ‖A.a1 f‖ * ‖r‖ ≤ M :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)) hM
  obtain ⟨r1, e, hr1, hn⟩ := merge D.hB ξ L (fun ε => c ε * frob p ε x) k b M I hb h0 h1 h2 h3
    (fun ε _ => le_trans ((D.hD x f hf).2 ε) hC1) h5
  have e' : Eqv A' 1 M (A'.a1 (A'.ds ξ) - ∑ ε ∈ L, tt A' c k x ε) r1 := e
  have hFn : ‖X.β1 (A.a1 f) * r‖ ≤ M := (norm_mul_le _ _).trans (by rw [X.n1]; exact hC2)
  have hFb : Bdd A' 1 b' (X.β1 (A.a1 f) * r) := D.hB.mono 1 _ _ _ hc (prodb D hf hχ hx)
  refine ⟨r1 + (rem - T - X.β1 (A.a1 f) * r), ?_, ?_, ?_⟩
  · have h := D.hB.eadd 1 M _ _ (rem - T - X.β1 (A.a1 f) * r) e'
    have e4 : y - X.β1 (A.a1 f) * (A'.a1 (A'.ds ω) + r) =
        (A'.a1 (A'.ds ξ) - ∑ ε ∈ L, tt A' c k x ε) + (rem - T - X.β1 (A.a1 f) * r) := by
      rw [hy, mul_add, hT]; ring
    rwa [e4]
  · have hh := D.hB
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact hh.add 1 b' _ _ one_pos hb' (hh.mono 1 _ _ _ hbb hr1)
      (hh.add 1 b' _ _ one_pos hb' (hh.add 1 b' _ _ one_pos hb' hrem (hh.neg 1 b' _ one_pos hb' hTb))
        (hh.neg 1 b' _ one_pos hb' hFb))
  · have hTM := hTn.trans hC1
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn ?_)
    refine (ring_norm_sub_le_max _ _).trans (max_le ?_ hFn)
    exact (ring_norm_sub_le_max _ _).trans (max_le hremn hTM)

theorem step (D : Dat A A' m X ω r c k A0 A1 η) {b0 : ℝ}
    (hst : ∀ (B b : ℝ) (c' : F), 0 < B → B < b0 → 0 < b → ‖c'‖ ≤ Real.exp B →
      ∃ (x : F) (χ : ℝ) (L : Finset ℤ), 0 < χ ∧ ‖x‖ ≤ Real.exp (-χ) ∧
        normalisedSecondConstant p m * A1 ^ (m + 1) ≤ B * χ ^ m ∧ ∑ ε ∈ L, c ε * frob p ε x = c' ∧
        (∀ ε ∈ L, ‖c ε * frob p ε x‖ ≤ Real.exp B) ∧
        ∀ ε ∉ L, ‖c ε * frob p ε x‖ ≤ Real.exp b)
    {B : ℝ} (hB0 : 0 < B) (hBb : B < b0) {y : A'.B1} (hy : Bdd A' 1 B y) :
    ∃ (x : F) (χ : ℝ) (f : A.B) (y' : A'.B1), 0 < χ ∧ IsTeichmullerSeries A x f ∧ ‖x‖ ≤ Real.exp (-χ) ∧
      normalisedSecondConstant p m * A1 ^ (m + 1) ≤ B * χ ^ m ∧
      Eqv A' 1 (max (max ‖y‖ (‖A.a1 f‖ * max ‖A'.a1 (A'.ds ω)‖ ‖r‖)) (ExpIndexBound p (A'.ρ ^ p) B))
        (y - X.β1 (A.a1 f) * (A'.a1 (A'.ds ω) + r)) y' ∧
      Bdd A' 1 (η * B) y' ∧ ‖y'‖ ≤ ExpIndexBound p (A'.ρ ^ p) B := by
  have hρ : 0 < A'.ρ ^ p := pow_pos A'.ρ0 p
  have hW : 0 < ExpIndexBound p (A'.ρ ^ p) B := W_pos hρ B
  have hη := D.η0
  have hηB : 0 < η * B := mul_pos hη hB0
  obtain ⟨ε0, hε0, hsm⟩ := D.hB.small 1 (η * B) one_pos hηB
  obtain ⟨ξ, hξ1, hξ2⟩ := hy (min ε0 (ExpIndexBound p (A'.ρ ^ p) B)) (lt_min hε0 hW)
  have hrem : Bdd A' 1 (η * B) (y - A'.a1 (A'.ds ξ)) := hsm _ (hξ1.trans_le (min_le_left _ _))
  have hremn : ‖y - A'.a1 (A'.ds ξ)‖ ≤ ExpIndexBound p (A'.ρ ^ p) B := (hξ1.trans_le (min_le_right _ _)).le
  have hξ : ∀ i : ℤ, ‖ξ i‖ ≤ Real.exp (B * (p : ℝ) ^ i) := fun i => by
    have h := hξ2 i
    rwa [rp1] at h
  have hc' : ‖∑ i ∈ ξ.support, frob p (-i) (ξ i)‖ ≤ Real.exp B :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
      (fun i _ => norm_frob_neg_le i (hξ i))
  obtain ⟨x, χ, L, hχ, hx, hc2, hsum, hin, hout⟩ := hst B (η * B) _ hB0 hBb hηB hc'
  have hx1 : ‖x‖ < 1 := hx.trans_lt (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
  obtain ⟨f, hf⟩ := D.hX.ex x hx1
  refine ⟨x, χ, f, ?_⟩
  set M := max (max ‖y‖ (‖A.a1 f‖ * max ‖A'.a1 (A'.ds ω)‖ ‖r‖)) (ExpIndexBound p (A'.ρ ^ p) B) with hMd
  have hyM : ‖y‖ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hCM : ‖A.a1 f‖ * max ‖A'.a1 (A'.ds ω)‖ ‖r‖ ≤ M :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hWM : ExpIndexBound p (A'.ρ ^ p) B ≤ M := le_max_right _ _
  have h3 : ∀ i : ℤ, ‖ξ i‖ * (A'.ρ ^ p) ^ i ≤ M := fun i => by
    refine (A'.orth1 ξ i).trans ?_
    have e : A'.a1 (teichmullerDigitSum A'.tm A'.π ξ) = y - (y - A'.a1 (A'.ds ξ)) := by
      unfold AnnulusRings.ds; ring
    rw [e]
    exact (ring_norm_sub_le_max _ _).trans (max_le hyM (hremn.trans hWM))
  have hpe : 1 / (p : ℝ) ^ A'.e ≤ η := by
    have h2 := p_pow_ge (p := p) A'.e A'.he
    have : 1 / (p : ℝ) ^ A'.e ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    exact this.trans D.ηh
  have hχm : 0 < χ ^ m := pow_pos hχ m
  obtain ⟨y2, e2, hb2, hn2⟩ := fin D (y := y) (ξ := ξ) (rem := y - A'.a1 (A'.ds ξ)) (b := B)
    (b' := η * B) (M := M) (I := idx p B) hf hχ hx (by ring) hrem (hremn.trans hWM) hB0.le hηB.le
    hsum.symm hξ hin hout h3 hCM ((W_one hρ hB0).trans hWM)
    (by
      have : B / (p : ℝ) ^ A'.e = (1 / (p : ℝ) ^ A'.e) * B := by ring
      rw [this]; gcongr)
    (by
      rw [div_le_iff₀ hχm]
      calc amGmConstant m * A0 ^ (m + 1) / (p : ℝ) ^ A'.e ≤ η * (normalisedSecondConstant p m * A1 ^ (m + 1)) := D.hc
        _ ≤ η * (B * χ ^ m) := by gcongr
        _ = η * B * χ ^ m := by ring)
  have hηle : η * B ≤ B := by
    have := D.η1
    nlinarith
  obtain ⟨ω2, r2, e3, -, hb3, hr3, hn3⟩ := D.hB.boundedMergeWindow 1 (η * B) (ExpIndexBound p (A'.ρ ^ p) B) y2 (idx p B)
    one_pos hηB hb2 (by rw [rp2]; exact W_two hρ hB0 hηle)
  refine ⟨A'.a1 (A'.ds ω2) + r2, hχ, hf, hx, hc2, ?_, ?_, hn3⟩
  · exact D.hB.trans 1 M _ _ _ e2 (D.hB.emono 1 _ M _ _ (max_le hn2 hWM) e3)
  · refine D.hB.add 1 _ _ _ one_pos hηB.le (fun ε hε => ⟨ω2, by simpa using hε, hb3⟩) ?_
    refine D.hB.mono 1 _ _ _ ?_ hr3
    have h1 : (p : ℝ) ^ (-(A'.e : ℝ) / ((1 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_lt_p.le (by simp)
    calc η * B * (p : ℝ) ^ (-(A'.e : ℝ) / ((1 : ℕ) : ℝ)) ≤ η * B * 1 := by gcongr
      _ = η * B := mul_one _

theorem start (D : Dat A A' m X ω r c k A0 A1 η) {b0 : ℝ} (hb0 : 0 < b0)
    (hc2 : 0 ≤ normalisedSecondConstant p m * A1 ^ (m + 1)) :
    ∃ (x : F) (χ : ℝ) (f : A.B) (y : A'.B1) (M : ℝ), 0 < χ ∧ IsTeichmullerSeries A x f ∧ ‖x‖ = Real.exp (-χ) ∧
      normalisedSecondConstant p m * A1 ^ (m + 1) < b0 * χ ^ m ∧
      Eqv A' 1 M (0 - X.β1 (A.a1 f) * (A'.a1 (A'.ds ω) + r)) y ∧
      Bdd A' 1 (η * (normalisedSecondConstant p m * A1 ^ (m + 1) / χ ^ m)) y := by
  obtain ⟨x, χ, L, hχ, hx, hc, hsum, hout⟩ := D.hF.start b0 η hb0 D.η0
  have hx1 : ‖x‖ < 1 := by rw [hx, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  obtain ⟨f, hf⟩ := D.hX.ex x hx1
  have hχm : 0 < χ ^ m := pow_pos hχ m
  have hκ := zero_le_kapp m
  have hA := D.hA0
  have hb : 0 ≤ amGmConstant m * A0 ^ (m + 1) / χ ^ m := by positivity
  have hb' : 0 ≤ η * (normalisedSecondConstant p m * A1 ^ (m + 1) / χ ^ m) :=
    mul_nonneg D.η0.le (div_nonneg hc2 hχm.le)
  set M := max (‖A.a1 f‖ * max ‖A'.a1 (A'.ds ω)‖ ‖r‖)
    (Real.exp (amGmConstant m * A0 ^ (m + 1) / χ ^ m * (p : ℝ) ^ (0 : ℤ)) * (A'.ρ ^ p) ^ (0 : ℤ)) with hMd
  have hM0 : 0 ≤ M := le_max_of_le_right (by simp; positivity)
  have hq : amGmConstant m * A0 ^ (m + 1) / (p : ℝ) ^ A'.e / χ ^ m ≤
      η * (normalisedSecondConstant p m * A1 ^ (m + 1) / χ ^ m) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right D.hc hχm.le
  have hz : (0 : A'.B1) = A'.a1 (A'.ds (0 : ℤ →₀ F)) + 0 := by simp [restrict_digitSum_eq_sum_term]
  obtain ⟨y2, e2, hb2, -⟩ := fin D (y := 0) (ξ := 0) (rem := 0)
    (b := amGmConstant m * A0 ^ (m + 1) / χ ^ m) (b' := η * (normalisedSecondConstant p m * A1 ^ (m + 1) / χ ^ m)) (M := M)
    (I := 0) hf hχ hx.le hz (D.hB.zero _ _) (by simpa using hM0) hb hb'
    (by simpa using hsum.symm) (fun i => by simpa using (Real.exp_pos _).le)
    (fun ε _ => D.hF.arithGeomMeanBound x χ ε hχ hx.le) hout (fun i => by simpa using hM0)
    (le_max_left _ _) (le_max_right _ _)
    (by
      have e : amGmConstant m * A0 ^ (m + 1) / χ ^ m / (p : ℝ) ^ A'.e =
          amGmConstant m * A0 ^ (m + 1) / (p : ℝ) ^ A'.e / χ ^ m := by ring
      rw [e]; exact hq)
    hq
  exact ⟨x, χ, f, y2, M, hχ, hf, hx, hc, e2, hb2⟩

end SuccessiveApproximationStep
end
end PhiModuleTheory.C
end
section

open scoped BigOperators
open Filter Topology

namespace PhiModuleTheory.C
noncomputable section
namespace TelescopingLimitBound
open FrobeniusPowerSequence AnnulusSumBounds SuccessiveApproximationStep

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]
variable {A A' : AnnulusRings p F} {m : ℕ} {X : RootExtensionData A A' m}

theorem chg {f : A.B} (hf : A.fa f = A.pw 1 * A.a1 f) (b : A'.B) :
    X.β1 (A.a1 f) * (A'.a1 b - A'.pw ((m + 1 : ℕ) : ℤ) * A'.fa b) =
      A'.a1 (X.β f * b) - A'.pw 1 * A'.fa (X.β f * b) := by
  have e1 : A'.a1 (X.β f) = X.β1 (A.a1 f) := X.a1 f
  have e2 : A'.fa (X.β f) = X.β1 (A.fa f) := by
    show A'.φ (A'.a2 (X.β f)) = X.β1 (A.φ (A.a2 f))
    rw [X.a2, X.φ]
  have e3 : X.β1 (A.pw 1) = A'.pw m := by
    unfold AnnulusRings.pw
    rw [← X.a1, zpow_one, X.π]
    simp
  have e4 : A'.pw ((m + 1 : ℕ) : ℤ) = A'.pw 1 * A'.pw m := by
    unfold AnnulusRings.pw
    rw [← map_mul, ← Units.val_mul, ← zpow_add]
    congr 3
    push_cast; ring
  rw [map_mul A'.a1, map_mul A'.fa, e1, e2, hf, map_mul, e3, e4]
  ring

theorem bound_seq {u : ℕ → ℝ} {d : ℝ} (hd : 0 < d) (hu : ∀ n, u n < d) (N : ℕ) :
    ∃ D, D < d ∧ d / 2 ≤ D ∧ ∀ n < N, u n ≤ D := by
  induction N with
  | zero => exact ⟨d / 2, by linarith, le_rfl, by simp⟩
  | succ N ih =>
    obtain ⟨D, h1, h2, h3⟩ := ih
    refine ⟨max D (u N), max_lt h1 (hu N), h2.trans (le_max_left _ _), fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
    · exact (h3 n h).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem lim_part (hX : TeichmullerEigenSeries A) {fn : ℕ → A.B} {xn : ℕ → F} {f0 : A.B}
    (hfn : ∀ n, IsTeichmullerSeries A (xn n) (fn n)) (hlt : ∀ n, ‖A.a1 (fn n)‖ < ‖A.a1 f0‖)
    (hx : Tendsto (fun n => ‖xn n‖) atTop (𝓝 0)) :
    Tendsto fn atTop (𝓝 0) ∧ ∃ S, HasSum fn S ∧ A.fa S = A.pw 1 * A.a1 S ∧
      ‖A.a1 S‖ < ‖A.a1 f0‖ := by
  have ht : Tendsto fn atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hs⟩ := hX.small ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hx.eventually (gt_mem_nhds hδ))
    exact ⟨N, fun n hn => by simpa using hs _ _ (hfn n) (hN n hn)⟩
  refine ⟨ht, ?_⟩
  have hsum : Summable fn :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by rwa [Nat.cofinite_eq_atTop])
  have hS := hsum.hasSum
  have hd : 0 < ‖A.a1 f0‖ := (norm_nonneg _).trans_lt (hlt 0)
  have h1 : HasSum (fun n => A.a1 (fn n)) (A.a1 (∑' n, fn n)) := hS.map A.a1 (AnnulusCarryBound.continuous_firstRestriction A)
  have h2 : HasSum (fun n => A.fa (fn n)) (A.fa (∑' n, fn n)) :=
    hS.map A.fa (AnnulusCarryBound.continuous_annulus_frob A (Fact.out : p.Prime).pos)
  refine ⟨_, hS, ?_, ?_⟩
  · have h3 := h1.mul_left (A.pw 1)
    have h4 : (fun n => A.fa (fn n)) = fun n => A.pw 1 * A.a1 (fn n) :=
      funext fun n => hX.eig _ _ (hfn n)
    rw [h4] at h2
    exact h2.unique h3
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendsto_atTop.1 ht (‖A.a1 f0‖ / 2) (by positivity)) |> Filter.eventually_atTop.2)
    obtain ⟨D, hD1, hD2, hD3⟩ := bound_seq hd hlt N
    refine lt_of_le_of_lt (AnnulusCarryBound.normHasSum (by linarith) h1 fun n => ?_) hD1
    by_cases hn : n < N
    · exact hD3 n hn
    · have h5 := hN n (not_lt.1 hn)
      rw [dist_zero_right] at h5
      exact ((AnnulusCarryBound.norm_firstRestriction_le A _).trans h5.le).trans hD2

theorem eq_first_of_hasSum_telescoping {R : Type} [NormedCommRing R] {Y : ℕ → R} {s : R}
    (h : HasSum (fun n => Y n - Y (n + 1)) s) (hY : Tendsto Y atTop (𝓝 0)) : s = Y 0 := by
  have h1 := h.tendsto_sum_nat
  have h2 : Tendsto (fun N => Y 0 - Y N) atTop (𝓝 (Y 0 - 0)) := tendsto_const_nhds.sub hY
  have e : (fun N => ∑ i ∈ Finset.range N, (Y i - Y (i + 1))) = fun N => Y 0 - Y N :=
    funext fun N => Finset.sum_range_sub' Y N
  rw [e] at h1
  rw [sub_zero] at h2
  exact tendsto_nhds_unique h1 h2

end TelescopingLimitBound
end
end PhiModuleTheory.C
end
section

open scoped BigOperators
open Filter Topology

namespace PhiModuleTheory.C
noncomputable section
namespace IteratedLimitSolution
open FrobeniusPowerSequence AnnulusSumBounds SuccessiveApproximationStep TelescopingLimitBound

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]
variable {A A' : AnnulusRings p F} {m : ℕ}

structure IterationStep (X : RootExtensionData A A' m) (c2 Cc : ℝ) (a : A'.B1) (B : ℝ) (y y' : A'.B1)
    (b : F × ℝ × A.B) : Prop where
  χ0 : 0 < b.2.1
  fx : IsTeichmullerSeries A b.1 b.2.2
  nx : ‖b.1‖ ≤ Real.exp (-b.2.1)
  c2 : c2 ≤ B * b.2.1 ^ m
  eq : Eqv A' 1 (max (max ‖y‖ (‖A.a1 b.2.2‖ * Cc)) (ExpIndexBound p (A'.ρ ^ p) B))
    (y - X.β1 (A.a1 b.2.2) * a) y'
  ny : ‖y'‖ ≤ ExpIndexBound p (A'.ρ ^ p) B

variable {X : RootExtensionData A A' m} {ω : ℤ →₀ F} {r : A'.B1} {c : ℤ → F} {k : ℤ → ℤ} {A0 A1 η : ℝ}

theorem x_lim {χ0 : ℝ} {χn : ℕ → ℝ} {xn : ℕ → F} (hχ0 : 0 < χ0) (hη : 0 < η) (hη1 : η < 1)
    (hx : ∀ n, ‖xn n‖ ≤ Real.exp (-χn n)) (hχ : ∀ n, 0 < χn n)
    (key : ∀ n, χ0 ^ m ≤ η ^ (n + 1) * χn n ^ m) :
    Tendsto (fun n => ‖xn n‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set T : ℝ := max 1 (1 - Real.log δ) with hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : Tendsto (fun n : ℕ => η ^ (n + 1) * T ^ m) atTop (𝓝 (0 * T ^ m)) :=
    ((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one hη.le hη1)).mul_const _
  rw [zero_mul] at h1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds (pow_pos hχ0 m)))
  refine ⟨N, fun n hn => ?_⟩
  have hlt : T < χn n := by
    by_contra hh
    have h2 : χn n ^ m ≤ T ^ m := pow_le_pow_left₀ (hχ n).le (not_lt.1 hh) m
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_pos hη (n + 1)).le
    exact absurd ((key n).trans h3) (not_le.2 (hN n hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine (hx n).trans_lt ?_
  have h4 : 1 - Real.log δ ≤ T := le_max_right _ _
  calc Real.exp (-χn n) < Real.exp (Real.log δ) := Real.exp_lt_exp.2 (by linarith)
    _ = δ := Real.exp_log hδ

theorem iter (D : Dat A A' m X ω r c k A0 A1 η) {c2 Cc : ℝ} {a : A'.B1}
    (hc2d : c2 = normalisedSecondConstant p m * A1 ^ (m + 1)) (hc2 : 0 < c2)
    (hCc : Cc = max ‖A'.a1 (A'.ds ω)‖ ‖r‖) (ha : a = A'.a1 (A'.ds ω) + r) {b0 : ℝ} (hb0 : 0 < b0)
    (hst : ∀ (B b : ℝ) (c' : F), 0 < B → B < b0 → 0 < b → ‖c'‖ ≤ Real.exp B →
      ∃ (x : F) (χ : ℝ) (L : Finset ℤ), 0 < χ ∧ ‖x‖ ≤ Real.exp (-χ) ∧
        normalisedSecondConstant p m * A1 ^ (m + 1) ≤ B * χ ^ m ∧ ∑ ε ∈ L, c ε * frob p ε x = c' ∧
        (∀ ε ∈ L, ‖c ε * frob p ε x‖ ≤ Real.exp B) ∧
        ∀ ε ∉ L, ‖c ε * frob p ε x‖ ≤ Real.exp b) :
    ∃ (f : A.B) (z : A'.B), f ≠ 0 ∧ A.fa f = A.pw 1 * A.a1 f ∧
      X.β1 (A.a1 f) * a = A'.a1 z - A'.pw 1 * A'.fa z := by
  obtain ⟨x0, χ0, f0, y1, M0, hχ0, hf0, hx0, hlt0, e0, hb1⟩ := start D hb0 (hc2d ▸ hc2.le)
  rw [← hc2d] at hlt0 hb1
  have hχm : 0 < χ0 ^ m := pow_pos hχ0 m
  have hη := D.η0
  have hη1 := D.η1
  obtain ⟨B1, hB1d⟩ : ∃ B1, B1 = η * (c2 / χ0 ^ m) := ⟨_, rfl⟩
  rw [← hB1d] at hb1
  have hB1 : 0 < B1 := by rw [hB1d]; positivity
  have hB1b : B1 < b0 := by
    have h1 : c2 / χ0 ^ m < b0 := (div_lt_iff₀ hχm).2 hlt0
    have h2 : 0 < c2 / χ0 ^ m := by positivity
    rw [hB1d]
    nlinarith
  have hBn : ∀ n : ℕ, 0 < η ^ n * B1 := fun n => mul_pos (pow_pos hη n) hB1
  have hBn2 : ∀ n : ℕ, η ^ n * B1 < b0 := fun n => by
    have h1 : η ^ n ≤ 1 := pow_le_one₀ hη.le hη1.le
    nlinarith
  have hs : ∀ (n : ℕ) (y : A'.B1), Bdd A' 1 (η ^ n * B1) y → ∃ (y' : A'.B1) (b : F × ℝ × A.B),
      Bdd A' 1 (η ^ (n + 1) * B1) y' ∧ IterationStep X c2 Cc a (η ^ n * B1) y y' b := by
    intro n y hy
    obtain ⟨x, χ, f, y', h1, h2, h3, h4, h5, h6, h7⟩ := step D hst (hBn n) (hBn2 n) hy
    rw [← ha, ← hCc] at h5
    rw [← hc2d] at h4
    refine ⟨y', (x, χ, f), ?_, h1, h2, h3, h4, h5, h7⟩
    have e : η ^ (n + 1) * B1 = η * (η ^ n * B1) := by ring
    rw [e]; exact h6
  have : Nonempty (F × ℝ × A.B) := ⟨(0, 0, 0)⟩
  obtain ⟨Y, b, hY0, -, hQ0⟩ := seq_ex (P := fun n y => Bdd A' 1 (η ^ n * B1) y)
    (Q := fun n y y' b => IterationStep X c2 Cc a (η ^ n * B1) y y' b) (a0 := y1)
    (by simpa using hb1) hs
  have hQ : ∀ n, IterationStep X c2 Cc a (η ^ n * B1) (Y n) (Y (n + 1)) (b n) := hQ0
  have key : ∀ n, χ0 ^ m ≤ η ^ (n + 1) * (b n).2.1 ^ m := by
    intro n
    have h := (hQ n).c2
    have e : η ^ n * B1 * (b n).2.1 ^ m = c2 * (η ^ (n + 1) * (b n).2.1 ^ m) / χ0 ^ m := by
      rw [hB1d]; field_simp; ring
    rw [e, le_div_iff₀ hχm] at h
    exact le_of_mul_le_mul_left h hc2
  have hχgt : ∀ n, χ0 < (b n).2.1 := by
    intro n
    have hp : 0 < (b n).2.1 ^ m := pow_pos (hQ n).χ0 m
    have h1 : η ^ (n + 1) < 1 := pow_lt_one₀ hη.le hη1 (Nat.succ_ne_zero n)
    have h2 : χ0 ^ m < (b n).2.1 ^ m := lt_of_le_of_lt (key n) (by nlinarith)
    exact lt_of_pow_lt_pow_left₀ m (hQ n).χ0.le h2
  have hxlt : ∀ n, ‖(b n).1‖ < ‖x0‖ := fun n => by
    rw [hx0]
    exact (hQ n).nx.trans_lt (Real.exp_lt_exp.2 (neg_lt_neg (hχgt n)))
  have hx01 : ‖x0‖ < 1 := by
    rw [hx0, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hlt : ∀ n, ‖A.a1 (b n).2.2‖ < ‖A.a1 f0‖ := fun n =>
    D.hX.lt _ _ _ _ hf0 (hQ n).fx (hxlt n) hx01
  have hxt := x_lim (xn := fun n => (b n).1) (χn := fun n => (b n).2.1) hχ0 hη hη1
    (fun n => (hQ n).nx) (fun n => (hQ n).χ0) key
  obtain ⟨hft, S, hS, hSe, hSn⟩ := lim_part (fn := fun n => (b n).2.2) (xn := fun n => (b n).1)
    D.hX (fun n => (hQ n).fx) hlt hxt
  have hρ : 0 < A'.ρ ^ p := pow_pos A'.ρ0 p
  have hρ1 : A'.ρ ^ p < 1 := pow_lt_one₀ A'.ρ0.le A'.ρ1 (Fact.out : p.Prime).ne_zero
  have hWl := W_lim (p := p) hρ hρ1 hη hη1 hB1
  have hYt : Tendsto Y atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact squeeze_zero_norm (fun n => (hQ n).ny) hWl
  have hnY : Tendsto (fun n => ‖Y n‖) atTop (𝓝 0) := by simpa using hYt.norm
  have ha1 : Tendsto (fun n => ‖A.a1 (b n).2.2‖ * Cc) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => A.a1 (b n).2.2) atTop (𝓝 0) := by
      have h := ((AnnulusCarryBound.continuous_firstRestriction A).tendsto 0).comp hft
      rw [map_zero] at h
      exact h
    simpa using h1.norm.mul_const Cc
  have hMt := (hnY.max ha1).max hWl
  simp only [max_self] at hMt
  obtain ⟨z, hz⟩ := D.hB.boundedSummation 1 _ (fun n => Y n - X.β1 (A.a1 (b n).2.2) * a) (fun n => Y (n + 1))
    hMt (fun n => (hQ n).eq)
  have h1 : HasSum (fun n => A.a1 (b n).2.2) (A.a1 S) := hS.map A.a1 (AnnulusCarryBound.continuous_firstRestriction A)
  have cβ : Continuous X.β1 :=
    AddMonoidHomClass.continuous_of_bound X.β1 1 (fun x => by simp [X.n1])
  have h2 : HasSum (fun n => X.β1 (A.a1 (b n).2.2) * a) (X.β1 (A.a1 S) * a) :=
    (h1.map X.β1 cβ).mul_right a
  have h3 : HasSum (fun n => Y n - Y (n + 1))
      ((A'.a1 z - A'.pw ((1 : ℕ) : ℤ) * A'.fa z) + X.β1 (A.a1 S) * a) := by
    have h := hz.add h2
    have e : (fun n => Y n - X.β1 (A.a1 (b n).2.2) * a - Y (n + 1) +
        X.β1 (A.a1 (b n).2.2) * a) = fun n => Y n - Y (n + 1) := funext fun n => by ring
    rwa [e] at h
  have h4 := eq_first_of_hasSum_telescoping h3 hYt
  obtain ⟨z0, hz0, -, -⟩ := e0
  rw [hY0] at h4
  rw [Nat.cast_one] at h4 hz0
  rw [← ha] at hz0
  refine ⟨f0 + S, -z0 - z, ?_, ?_, ?_⟩
  · intro h
    have h5 : A.a1 f0 = - A.a1 S := by
      have h6 := congrArg A.a1 h
      rw [map_add, map_zero] at h6
      exact eq_neg_of_add_eq_zero_left h6
    rw [h5, norm_neg] at hSn
    exact lt_irrefl _ hSn
  · rw [map_add, hSe, D.hX.eig _ _ hf0, map_add, mul_add]
  · simp only [map_add, map_sub, map_neg]
    linear_combination h4 - hz0

end IteratedLimitSolution

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]
variable (p F)

theorem tKey (_h1 : T.AnnulusIndexTheory p F) (h2 : T.BoundedElementsClosureTheorem p F) (h3 : T.TFx p F) (h4 : T.TProd p F)
    (h5 : T.AdditiveSeriesBoundsTheorem p F) (h6 : T.PhiModuleInitialReduction p F) : T.TKey p F := by
  intro A A' m X a
  have hm := X.hm
  have hX := h3 A
  obtain ⟨θ, η, hθ, hθ1, hη, hη1, hηh, hq⟩ := FrobeniusPowerSequence.consts (p := p) m hm
  rcases h6 A' (m + 1) θ a (Nat.succ_pos m) hθ hθ1 with
    ⟨b, hb⟩ | ⟨b, ω, r, i, s, A0, A1, hab, hw, hA0, hA1, hA10, hwb, hws, hr⟩
  · obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one F
    obtain ⟨f, hf⟩ := hX.ex x hx1
    obtain ⟨g, hg⟩ := hX.ex 0 (by simp)
    have hlt := hX.lt x 0 f g hf hg (by simpa using hx0) hx1
    have hne : f ≠ 0 := by
      rintro rfl
      rw [map_zero, norm_zero] at hlt
      exact absurd hlt (not_lt.2 (norm_nonneg _))
    have he := hX.eig x f hf
    exact ⟨f, X.β f * b, hne, he, by rw [hb]; exact TelescopingLimitBound.chg he b⟩
  · obtain ⟨c, k, hD, hb2, hb3⟩ := (h4 A A' m X).dec ω i hw
    have hA1p : 0 < A1 := lt_trans (mul_pos hθ hA0) hA1
    have hF := h5 m c A0 A1 s hm hA1p hA10 (hb2 A0 hwb) (hb3 s A1 hws)
    have hpos : 0 < η * θ ^ (m + 1) * ((m : ℝ) + 1 - m / p) := lt_of_lt_of_le one_pos hq
    have hqp : 0 < (m : ℝ) + 1 - m / p :=
      (mul_pos_iff_of_pos_left (mul_pos hη (pow_pos hθ _))).1 hpos
    have hem : m ≤ A'.e := by
      rw [X.he]
      exact Nat.le_mul_of_pos_left m A.he
    have D : AnnulusSumBounds.Dat A A' m X ω r c k A0 A1 η :=
      ⟨h2 A', hX, h4 A A' m X, hD, hF, hr, hη, hη1, hηh,
        FrobeniusPowerSequence.ineq_c hθ hη hq hqp.le hA0 hA1 hem, hA0⟩
    have hκ : 0 < amGmConstant m := by
      unfold amGmConstant
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    have hc2 : 0 < normalisedSecondConstant p m * A1 ^ (m + 1) := by
      unfold normalisedSecondConstant
      have := FrobeniusPowerSequence.p_pos (p := p)
      positivity
    obtain ⟨b0, hb0, hst⟩ := hF.step
    obtain ⟨f, z, hne, he, hz⟩ := IteratedLimitSolution.iter D rfl hc2 rfl rfl hb0 hst
    refine ⟨f, z + X.β f * b, hne, he, ?_⟩
    have e : a = (A'.a1 (A'.ds ω) + r) + (A'.a1 b - A'.pw ((m + 1 : ℕ) : ℤ) * A'.fa b) := by
      rw [← hab]; ring
    rw [e, mul_add, hz, TelescopingLimitBound.chg he b, map_add, map_add]
    ring

end
end PhiModuleTheory.C
end
