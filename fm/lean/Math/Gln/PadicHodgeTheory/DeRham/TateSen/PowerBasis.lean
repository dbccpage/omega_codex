import Gln.PadicHodgeTheory.DeRham.Cyclotomic.Fields
import Gln.PadicHodgeTheory.DeRham.TateSen.Matrices

noncomputable section

namespace DeRhamLocal.TraceAux

open Polynomial Filter Topology

theorem coeff_taylor_mem {A : Type} [CommRing A] (G : AddSubgroup A) (r : ℤ) {P : A[X]}
    (h : ∀ i, P.coeff i ∈ G) (n : ℕ) : (taylor (r : A) P).coeff n ∈ G := by
  rw [taylor_coeff, eval_eq_sum_range]
  refine G.sum_mem fun i _ => ?_
  rw [hasseDeriv_coeff]
  have : ((i + n).choose n : A) * P.coeff (i + n) * (r : A) ^ i
      = (((i + n).choose n : ℤ) * r ^ i) • P.coeff (i + n) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [this]
  exact G.zsmul_mem (h _) _

def span {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (K : Subalgebra k A) (E : A) (m : ℕ)
    (hE : E ^ (m + 1) ∈ K) : Subalgebra k A where
  carrier := {x | ∃ a : ℕ → A, (∀ i, a i ∈ K) ∧ x = ∑ i ∈ Finset.range (m + 1), E ^ i * a i}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun i => K.add_mem (ha i) (hb i), by simp [mul_add, Finset.sum_add_distrib]⟩
  mul_mem' := by
    have step : ∀ j, ∀ b : ℕ → A, (∀ i, b i ∈ K) → ∃ a : ℕ → A, (∀ i, a i ∈ K) ∧
        E ^ j * ∑ i ∈ Finset.range (m + 1), E ^ i * b i = ∑ i ∈ Finset.range (m + 1), E ^ i * a i := by
      intro j b hb
      induction j with
      | zero => exact ⟨b, hb, by simp⟩
      | succ j ih =>
        obtain ⟨a, ha, e⟩ := ih
        refine ⟨fun i => Nat.casesOn i (E ^ (m + 1) * a m) a, ?_, ?_⟩
        · rintro (_ | i)
          · exact K.mul_mem hE (ha m)
          · exact ha i
        · rw [pow_succ', mul_assoc, e, Finset.sum_range_succ, Finset.sum_range_succ', mul_add,
            Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => by simp only []; ring
          · change _ = E ^ 0 * (E ^ (m + 1) * a m)
            ring
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    choose c hc e using fun j => step j b hb
    refine ⟨fun i => ∑ j ∈ Finset.range (m + 1), a j * c j i,
      fun i => K.sum_mem fun j _ => K.mul_mem (ha j) (hc j i), ?_⟩
    rw [Finset.sum_mul]
    conv_rhs => simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_right_comm, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  algebraMap_mem' c := ⟨fun i => Nat.casesOn i (algebraMap k A c) 0, by
    rintro (_ | i)
    · exact K.algebraMap_mem c
    · exact K.zero_mem, by simp [Finset.sum_range_succ']⟩

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
def t (n : ℕ) : ℝ := ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem two_le_p : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
theorem q_pos : 0 < 𝐪 := inv_pos.2 (one_pos.trans one_lt_p)
theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ one_lt_p
theorem rad_pos : 0 < rad p := q_pos.trans inv_lt_rad

theorem den_ge (n : ℕ) : 1 ≤ ((p : ℝ) - 1) * (p : ℝ) ^ n :=
  one_le_mul_of_one_le_of_one_le (by linarith [two_le_p (p := p)]) (one_le_pow₀ one_lt_p.le)

theorem t_pos (n : ℕ) : 0 < t p n := by
  rw [t, norm_cyclotomicTeichmullerRobba_sub_one]; exact Real.rpow_pos_of_pos q_pos _

theorem t_lt_one (n : ℕ) : t p n < 1 := by
  rw [t, norm_cyclotomicTeichmullerRobba_sub_one]
  exact Real.rpow_lt_one q_pos.le q_lt_one (div_pos rad_pos (one_pos.trans_le (den_ge n)))

theorem q_le_t (n : ℕ) : 𝐪 ≤ t p n := by
  rw [t, norm_cyclotomicTeichmullerRobba_sub_one]
  conv_lhs => rw [← Real.rpow_one 𝐪]
  refine Real.rpow_le_rpow_of_exponent_ge q_pos q_lt_one.le ?_
  exact (div_le_self rad_pos.le (den_ge n)).trans rad_lt_one.le

theorem t_succ_pow (n : ℕ) : t p (n + 1) ^ p = t p n := by
  rw [t, t, norm_cyclotomicTeichmullerRobba_sub_one, norm_cyclotomicTeichmullerRobba_sub_one, ← Real.rpow_mul_natCast q_pos.le]
  congr 1
  have := one_lt_p (p := p)
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem t_eq_mul (n : ℕ) : t p n = t p (n + 1) ^ (p - 1) * t p (n + 1) := by
  rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le, t_succ_pow]

theorem t_pow_le (n : ℕ) : t p n ^ (p - 1) ≤ t p n :=
  pow_le_of_le_one (t_pos n).le (t_lt_one n).le (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)

theorem t_strictMono : StrictMono (t p) := strictMono_nat_of_lt_succ fun n => by
  rw [t_eq_mul n]
  exact mul_lt_of_lt_one_left (t_pos _) ((t_pow_le _).trans_lt (t_lt_one _))

theorem norm_cyclotomicTeichmullerRobba₃ (n : ℕ) : ‖CyclotomicTeichmullerRobba p (n + 1)‖ = 1 := by
  have h : ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ < ‖(1 : ExtendedRobbaField p)‖ := by rw [norm_one]; exact t_lt_one n
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le, norm_one] at this

theorem cyclotomicTeichmullerRobba_succ_pow₂ (n : ℕ) : CyclotomicTeichmullerRobba p (n + 1) ^ p = CyclotomicTeichmullerRobba p n := by
  rw [CyclotomicTeichmullerRobba, CyclotomicTeichmullerRobba, ← map_pow, EI_succ_pow_p_eq]

theorem cyclotomicTeichmullerRobba_mem_layerField₃ (n : ℕ) : CyclotomicTeichmullerRobba p n ∈ CyclotomicLayerField₂ p n :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))

theorem cyclotomicLevel_mono₂ {m n : ℕ} (h : m ≤ n) : CyclotomicLayerField₂ p (m + 1) ≤ CyclotomicLayerField₂ p (n + 1) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (cyclotomicLevel_le_succ _)

theorem zpow_inj (n : ℕ) {a b c d : ℤ} (h : 𝐪 ^ a * t p n ^ b = 𝐪 ^ c * t p n ^ d) : b = d := by
  by_contra ne
  rw [t, norm_cyclotomicTeichmullerRobba_sub_one, ← Real.rpow_mul_intCast q_pos.le, ← Real.rpow_mul_intCast q_pos.le,
    ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add q_pos, ← Real.rpow_add q_pos] at h
  have e := (Real.strictAnti_rpow_of_base_lt_one q_pos q_lt_one).injective h
  have hd : ((p : ℝ) - 1) * (p : ℝ) ^ n ≠ 0 := (one_pos.trans_le (den_ge n)).ne'
  have irr : Irrational (rad p * ((b - d : ℤ) : ℝ)) := rad_irrational.mul_intCast (sub_ne_zero.2 ne)
  refine irr.ne_int ((c - a) * ((p - 1) * p ^ n)) ?_
  push_cast
  set D := ((p : ℝ) - 1) * (p : ℝ) ^ n
  have : rad p = rad p / D * D := (div_mul_cancel₀ _ hd).symm
  rw [this]
  linear_combination D * e

theorem norm_term_le {n : ℕ} {b : ℕ → ExtendedRobbaField p} (h : ∀ i, b i ∈ CyclotomicLayerField₂ p (n + 1)) {i : ℕ} (lt : i < p) :
    ‖b i * (CyclotomicTeichmullerRobba p (n + 2) - 1) ^ i‖ ≤ ‖∑ i ∈ Finset.range p, b i * (CyclotomicTeichmullerRobba p (n + 2) - 1) ^ i‖ := by
  classical
  by_cases z : b i = 0
  · simp [z]
  have key : ∀ j, b j ≠ 0 → ∃ m l : ℤ, ‖b j * (CyclotomicTeichmullerRobba p (n + 2) - 1) ^ j‖ = 𝐪 ^ m * t p (n + 1) ^ (p * l + j) := by
    intro j hj
    obtain ⟨m, l, e⟩ := exists_norm_eq_of_mem_cyclotomicLayerField (h j) hj
    refine ⟨m, l, ?_⟩
    rw [norm_mul, norm_pow, e, zpow_add₀ (t_pos _).ne', zpow_mul, zpow_natCast, zpow_natCast, t_succ_pow,
      mul_assoc]
    rfl
  rw [← Finset.sum_filter_of_ne (p := fun j => b j ≠ 0) (fun j _ hj => left_ne_zero_of_mul hj)]
  have := IsUltrametricDist.nnnorm_sum_eq_sup_of_pairwise_ne
    (s := (Finset.range p).filter fun j => b j ≠ 0) (f := fun i => b i * (CyclotomicTeichmullerRobba p (n + 2) - 1) ^ i) (by
      intro j hj l hl ne e
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj hl
      obtain ⟨m, u, e₁⟩ := key j hj.2
      obtain ⟨m', u', e₂⟩ := key l hl.2
      have e' := congrArg NNReal.toReal e
      rw [coe_nnnorm, coe_nnnorm, e₁, e₂] at e'
      have := congrArg (· % (p : ℤ)) (zpow_inj _ e')
      simp only [Int.mul_add_emod_self_left] at this
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at this
      exact ne (by omega))
  rw [← coe_nnnorm, ← coe_nnnorm, this]
  exact_mod_cast Finset.le_sup (f := fun i => ‖b i * (CyclotomicTeichmullerRobba p (n + 2) - 1) ^ i‖₊) (by simp [lt, z])

theorem norm_coeff_le {n : ℕ} {a : ℕ → ExtendedRobbaField p} (h : ∀ i, a i ∈ CyclotomicLayerField₂ p (n + 1)) {i : ℕ} (lt : i < p) :
    ‖a i‖ * t p (n + 1) ^ (p - 1) ≤ ‖∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + 2) ^ i * a i‖ := by
  set P : (ExtendedRobbaField p)[X] := ∑ j ∈ Finset.range p, monomial j (a j) with hP
  have cf : ∀ j, P.coeff j = if j < p then a j else 0 := by
    intro j; simp [hP, coeff_monomial]
  have deg : P.natDegree < p := by
    have : P.natDegree ≤ p - 1 := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
      rw [cf, if_neg (by omega)]
    omega
  set Q := taylor ((1 : ℤ) : ExtendedRobbaField p) P with hQ
  have degQ : Q.natDegree < p := by rwa [hQ, natDegree_taylor]
  have memQ : ∀ j, Q.coeff j ∈ CyclotomicLayerField₂ p (n + 1) :=
    coeff_taylor_mem (CyclotomicLayerField₂ p (n + 1)).toSubring.toAddSubgroup 1 fun j => by
      rw [cf]; split_ifs
      · exact h j
      · exact zero_mem _
  have ev : ∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + 2) ^ i * a i
      = ∑ i ∈ Finset.range p, Q.coeff i * (CyclotomicTeichmullerRobba p (n + 2) - 1) ^ i := by
    rw [← eval_eq_sum_range' degQ, hQ, Int.cast_one, taylor_eval_sub, hP, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_monomial, mul_comm]
  set C := ‖∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + 2) ^ i * a i‖ with hC
  have tp : 0 ≤ t p (n + 1) ^ (p - 1) := pow_nonneg (t_pos _).le _
  let G : AddSubgroup (ExtendedRobbaField p) :=
    { carrier := {x | ‖x‖ * t p (n + 1) ^ (p - 1) ≤ C}
      zero_mem' := by simp [hC]
      neg_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max x y) tp).trans ?_
        rw [max_mul_of_nonneg _ _ tp]
        exact max_le hx hy }
  have inG : ∀ j, Q.coeff j ∈ G := by
    intro j
    by_cases hj : j < p
    · refine le_trans ?_ ((norm_term_le memQ hj).trans_eq (by rw [hC, ev]))
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (t_pos _).le (t_lt_one _).le (by omega)) (norm_nonneg _)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact G.zero_mem
  have := coeff_taylor_mem G (-1) inG i
  rw [hQ, taylor_taylor, ← Int.cast_add, neg_add_cancel, Int.cast_zero, taylor_zero, cf, if_pos lt] at this
  exact this

theorem isClosed_span (n : ℕ) : IsClosed {x : ExtendedRobbaField p | ∃ a : ℕ → ExtendedRobbaField p, (∀ i, a i ∈ CyclotomicLayerField₂ p (n + 1)) ∧
    x = ∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + 2) ^ i * a i} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 hx
  choose a ha e using hy
  have tp : 0 < t p (n + 1) ^ (p - 1) := pow_pos (t_pos _) _
  have cau : ∀ i, ∃ b ∈ CyclotomicLayerField₂ p (n + 1), i < p → Tendsto (fun j => a j i) atTop (𝓝 b) := by
    intro i
    by_cases lt : i < p
    · have : CauchySeq fun j => a j i := by
        refine Metric.cauchySeq_iff.2 fun ε pos => ?_
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 lim.cauchySeq _ (mul_pos pos tp)
        refine ⟨N, fun u hu v hv => ?_⟩
        have h1 := norm_coeff_le (a := fun i => a u i - a v i) (fun i => sub_mem (ha u i) (ha v i)) lt
        have h2 := hN u hu v hv
        rw [dist_eq_norm] at h2 ⊢
        simp only [mul_sub, Finset.sum_sub_distrib, ← e] at h1
        exact lt_of_mul_lt_mul_right (h1.trans_lt h2) tp.le
      obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete this
      exact ⟨b, (Subalgebra.isClosed_topologicalClosure _).mem_of_tendsto hb (.of_forall fun j => ha j i),
        fun _ => hb⟩
    · exact ⟨0, zero_mem _, fun h => absurd h lt⟩
  choose b hb tb using cau
  refine ⟨b, hb, tendsto_nhds_unique lim ?_⟩
  rw [funext e]
  exact tendsto_finsetSum _ fun i hi => (tb i (Finset.mem_range.1 hi)).const_mul _

theorem exists_sum_eq {n : ℕ} {x : ExtendedRobbaField p} (h : x ∈ CyclotomicLayerField₂ p (n + 2)) :
    ∃ a : ℕ → ExtendedRobbaField p, (∀ i, a i ∈ CyclotomicLayerField₂ p (n + 1)) ∧ x = ∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + 2) ^ i * a i := by
  have one := (Fact.out : p.Prime).one_lt
  have hp : p - 1 + 1 = p := by omega
  have hE : CyclotomicTeichmullerRobba p (n + 2) ^ (p - 1 + 1) ∈ CyclotomicLayerField₂ p (n + 1) := by rw [hp, cyclotomicTeichmullerRobba_succ_pow₂]; exact cyclotomicTeichmullerRobba_mem_layerField₃ _
  have mem : ∀ x, x ∈ span (CyclotomicLayerField₂ p (n + 1)) (CyclotomicTeichmullerRobba p (n + 2)) (p - 1) hE ↔ ∃ a : ℕ → ExtendedRobbaField p,
      (∀ i, a i ∈ CyclotomicLayerField₂ p (n + 1)) ∧ x = ∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + 2) ^ i * a i := by
    intro x
    change (∃ a : ℕ → ExtendedRobbaField p, _ ∧ x = ∑ i ∈ Finset.range (p - 1 + 1), CyclotomicTeichmullerRobba p (n + 2) ^ i * a i) ↔ _
    rw [hp]
  refine (mem x).1 (Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_) ?_ h)
  · rintro _ (rfl | rfl)
    · refine (mem _).2 ⟨fun i => if i = 1 then 1 else 0, fun i => ?_, by simp [one]⟩
      dsimp only
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · refine (mem _).2 ⟨fun _ => (CyclotomicTeichmullerRobba p (n + 1) - 1)⁻¹,
        fun _ => inv_mem_cyclotomicLayerField (sub_mem (cyclotomicTeichmullerRobba_mem_layerField₃ _) (one_mem _)), ?_⟩
      have h1 : CyclotomicTeichmullerRobba p (n + 1) - 1 ≠ 0 := norm_pos_iff.1 (t_pos n)
      have h2 := geom_sum_mul (CyclotomicTeichmullerRobba p (n + 2)) p
      rw [cyclotomicTeichmullerRobba_succ_pow₂] at h2
      rw [← Finset.sum_mul]
      refine inv_eq_of_mul_eq_one_left ?_
      rw [mul_right_comm, h2, mul_inv_cancel₀ h1]
  · convert isClosed_span (p := p) n using 1
    exact Set.ext mem

end DeRhamLocal.TraceAux
