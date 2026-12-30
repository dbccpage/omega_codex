import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Equidistribution
import Gln.GaussianModel.SteinbergRankThree.Line.PoleFrames

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations.Ideles (Place pnorm pnorm_pos one_lt_pnorm one_lt_pnorm')
open Maass Filter Topology Polynomial
variable {K : Type} [Field K] [NumberField K] {v : Place K} {r R : ℤ} {a b c : K} {N : ℕ} {D D' : Div v} {n n' : K →₀ ℕ}

namespace Embedding
variable {E : Type} [NormedField E] (F : Embedding v E)

@[simp] theorem zeros_zero : F.zeros 0 = 1 := by simp [zeros]
@[simp] theorem zeros_single (a j) : F.zeros (.single a j) = (X - C (F.pos a)) ^ j := by simp [zeros]
theorem zeros_add (n n') : F.zeros (n + n') = F.zeros n * F.zeros n' := Finsupp.prod_add_index' (by simp) (by simp [pow_add])

theorem zeros_sum {I : Type*} (s : Finset I) (n : I → K →₀ ℕ) : F.zeros (∑ i ∈ s, n i) = ∏ i ∈ s, F.zeros (n i) := by
  induction s using Finset.cons_induction <;> simp [zeros_add, *]

theorem zeros_nsmul (j : ℕ) (n) : F.zeros (j • n) = F.zeros n ^ j := by simpa using F.zeros_sum (.range j) fun _ => n
theorem monic_zeros (n) : (F.zeros n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
@[simp] theorem zeros_ne_zero (n) : F.zeros n ≠ 0 := (F.monic_zeros n).ne_zero

@[simp] theorem natDegree_zeros (n) : (F.zeros n).natDegree = n.degree := by
  induction n using Finsupp.induction_linear <;> simp [zeros_add, natDegree_mul, *]

theorem degree_zeros (n) : (F.zeros n).degree = (n.degree : ℕ) := by simp [degree_eq_natDegree]

@[simp] theorem rootMultiplicity_zeros (n a) : (F.zeros n).rootMultiplicity (F.pos a) = n a := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add => simp [zeros_add, rootMultiplicity_mul, *]
  | single b j =>
    obtain rfl | h := eq_or_ne a b
    · simp [rootMultiplicity_X_sub_C_pow]
    · simp [h, sub_eq_zero, F.pos_injective.eq_iff]

theorem zeros_dvd_iff {h : E[X]} : F.zeros n ∣ h ↔ ∀ a, (X - C (F.pos a)) ^ n a ∣ h := by
  refine ⟨fun d a => .trans (by simpa using pow_rootMultiplicity_dvd (F.zeros n) (F.pos a)) d, fun d => ?_⟩
  exact Finset.prod_dvd_of_coprime (fun a _ b _ z => (pairwise_coprime_X_sub_C F.pos_injective z).pow) fun a _ => d a

theorem zeros_dvd_zeros : F.zeros n ∣ F.zeros n' ↔ n ≤ n' := by simp [zeros_dvd_iff, ← le_rootMultiplicity_iff, Finsupp.le_def]

theorem zeros_sup_dvd {h : E[X]} : F.zeros (n ⊔ n') ∣ h ↔ F.zeros n ∣ h ∧ F.zeros n' ∣ h := by
  by_cases z : h = 0; · simp [z]
  simp [zeros_dvd_iff, ← le_rootMultiplicity_iff z, forall_and]

theorem isCoprime_zeros (h : ∀ a, n a = 0 ∨ n' a = 0) : IsCoprime (F.zeros n) (F.zeros n') :=
  .prod_left fun a x => .prod_right fun b y => (pairwise_coprime_X_sub_C F.pos_injective (by grind : a ≠ b)).pow

theorem eval_zeros (n) (x : E) : (F.zeros n).eval x = n.prod fun a j => (x - F.pos a) ^ j := by simp [zeros, Finsupp.prod, eval_prod]

theorem zeros_comp_add (n c) : (F.zeros n).comp (X + C (F.pos c)) = F.zeros (n.equivMapDomain (.subRight c)) := by
  rw [zeros, zeros, Finsupp.prod_equivMapDomain]; simp [Finsupp.prod, prod_comp, sub_sub_eq_add_sub]

end Embedding

open Classical in
theorem orders_apply : orders r N D a = if a ∈ disc v r then ⌊D (addr v a) * N⌋₊ else 0 := by
  rw [orders, dite_eq_left]; · rfl
  refine (finite_sites (hasCompactSupport_div D) r 0).subset fun a m => ?_
  obtain ⟨d, z⟩ := ite_ne_right_iff.1 m
  exact ⟨d, subset_tsupport D fun e => z (by rw [zero_add] at e; simp [e])⟩

theorem orders_of_mem (h : a ∈ disc v r) : orders r N D a = ⌊D (addr v a) * N⌋₊ := by simp [orders_apply, h]

theorem of_orders_ne_zero (h : orders r N D a ≠ 0) : a ∈ disc v r ∧ 0 < D (addr v a) := by
  classical
  rw [orders_apply, ite_ne_right_iff] at h
  exact ⟨h.1, Divisor.apply_pos.2 fun e => h.2 (by simp [e])⟩

theorem orders_le : (orders r N D a : ℝ) ≤ D (addr v a) * N := by
  have := mul_nonneg (D.nonneg (addr v a)) N.cast_nonneg
  rw [orders_apply]; split; exacts [Nat.floor_le this, by simpa]

theorem exists_orders_le (D : Div v) : ∃ C : ℕ, ∀ r N (g : Shift v) a, orders r N (g • D) a ≤ C * N := by
  obtain ⟨c, h⟩ := D.exists_apply_le
  exact ⟨⌈c⌉₊, fun r N g a => Nat.cast_le.1 (orders_le.trans (by grw [Divisor.translate_apply, h, Nat.cast_mul, ← Nat.le_ceil]))⟩

@[simp] theorem orders_zero : orders r N (0 : Div v) = 0 := by ext; simp [orders_apply]

@[gcongr] theorem orders_mono (l : r ≤ R) (h : D ≤ D') : orders r N D ≤ orders R N D' := fun a => by
  rw [orders_apply]; split
  · rw [orders_of_mem (disc_mono l ‹_›)]; gcongr; exact h _
  · exact zero_le

theorem orders_sup : orders r N (D ⊔ D') = orders r N D ⊔ orders r N D' := by
  ext a; by_cases h : a ∈ disc v r <;> simp [orders_apply, h, max_mul_of_nonneg, Nat.floor_mono.map_max]

theorem orders_inf : orders r N (D ⊓ D') = orders r N D ⊓ orders r N D' := by
  ext a; by_cases h : a ∈ disc v r <;> simp [orders_apply, h, min_mul_of_nonneg, Nat.floor_mono.map_min]

theorem add_orders_le : orders r N D + orders r N D' ≤ orders r N (D + D') := fun a => by
  by_cases h : a ∈ disc v r
  · rw [orders_of_mem h]; exact Nat.le_floor (by simpa [add_mul] using add_le_add (orders_le (D := D)) (orders_le (D := D')))
  · simp [orders_apply, h]

theorem orders_add_le : orders r N (D + D') a ≤ orders r N D a + orders r N D' a + 1 := by
  by_cases h : a ∈ disc v r
  · simp only [orders_of_mem h]; refine Nat.le_of_lt_succ ((Nat.floor_lt' (by simp)).2 ?_)
    push_cast [Divisor.add_apply]; linarith [Nat.lt_floor_add_one (D (addr v a) * N), Nat.lt_floor_add_one (D' (addr v a) * N)]
  · simp [orders_apply, h]

theorem orders_add (h : Disjoint D D') : orders r N (D + D') = orders r N D + orders r N D' := by
  ext a; obtain h | h := Divisor.disjoint_def.1 h (addr v a) <;> simp [orders_apply, h]

open Classical in
theorem filter_orders (l : r ≤ R) (h : c ∈ disc v R) :
    ((orders R N D).filter (· - c ∈ disc v r)).equivMapDomain (.subRight c) = orders r N (shift (-addr v c) • D) := by
  ext a; by_cases m : a ∈ disc v r
  · simp [orders_apply, m, add_mem h (disc_mono l m), add_comm a]
  · simp [orders_apply, m]

theorem exists_degree_orders_le (D : Div v) : ∃ C : ℕ, ∀ r N (g : Shift v), (orders r N (g • D)).degree ≤ C * pnorm v ^ r.toNat * N := by
  obtain ⟨B, b⟩ := exists_orders_le D
  obtain ⟨C, c⟩ := exists_card_sites_le (hasCompactSupport_div D)
  refine ⟨C * B, fun r N g => (Finset.sum_le_card_nsmul _ _ _ fun a _ => b r N g a).trans ?_⟩
  grw [smul_eq_mul, c r (shift.symm g⁻¹) 0 _ fun a m => ?_]
  · exact le_of_eq (by ring)
  · rw [sub_zero]; exact (of_orders_ne_zero (Finsupp.mem_support_iff.1 m)).imp_right fun p => subset_tsupport D p.ne'

theorem exists_degree_orders (D : Div v) {ε : ℝ} (h : 0 < ε) : ∃ n : ℕ, ∀ r : ℤ, n ≤ r → ∀ N ≥ n, ∀ g : Shift v,
    |((orders r N (g • D)).degree : ℕ) / ((pnorm v : ℝ) ^ r * N) - D.mass| ≤ ε := by
  have k := hasCompactSupport_div D
  obtain ⟨C, c⟩ := exists_card_sites_le k
  obtain ⟨R, s⟩ := eventually_atTop.1 (eventually_sum_sites (continuous_div D) k (half_pos h))
  obtain ⟨n, l⟩ := exists_nat_ge (C / (ε / 2))
  refine ⟨R.toNat + n + 1, fun r x N y => shift.surjective.forall.2 fun u => ?_⟩
  have s := s r (by omega) (-u)
  rw [sum_sites_eq (u := -u) k fun _ z => subset_tsupport D z, ← mass_div] at s
  set S := (finite_sites k r (-u)).toFinset
  have c := c r (-u) 0 S (by simp [S])
  have e : (orders r N (shift u • D)).degree = ∑ a ∈ S, ⌊D (-u + addr v a) * N⌋₊ := by
    refine (Finsupp.sum_of_support_subset (s := S) _ (fun a m => ?_) (fun _ j => j) (by simp)).trans (Finset.sum_congr rfl fun a m => ?_)
    · exact (Set.Finite.mem_toFinset _).2 ((of_orders_ne_zero (Finsupp.mem_support_iff.1 m)).imp_right fun p => subset_tsupport D p.ne')
    · exact orders_of_mem ((Set.Finite.mem_toFinset _).1 m).1
  have p : 0 < N := by omega
  have q := pnorm_pos v
  refine (abs_sub_le ..).trans ((add_le_add ?_ s).trans (add_halves ε).le)
  rw [e, ← mul_div_mul_right (∑ a ∈ S, D _) _ (Nat.cast_ne_zero.2 p.ne'), ← sub_div, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos (a := _ * _) (by positivity), div_le_iff₀ (by positivity)]
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ 1 fun a _ => Nat.abs_floor_sub_le (mul_nonneg (D.nonneg _) N.cast_nonneg), nsmul_one, c]
  rw [div_le_iff₀' (half_pos h)] at l
  grw [Nat.cast_mul, l, Nat.cast_pow, ← zpow_natCast, show n ≤ N by omega, mul_right_comm, show (r.toNat : ℤ) = r by omega, mul_assoc]

open Classical in
theorem exists_degree_filter_orders (D : Div v) {ε : ℝ} (h : 0 < ε) : ∃ n : ℕ, ∀ j ≥ n, ∀ N ≥ n, ∀ r : ℤ, j ≤ r → ∀ g : Shift v, ∀ c ∈ disc v r,
    |(((orders r N (g • D)).filter (· - c ∈ disc v j)).degree : ℕ) / ((pnorm v : ℝ) ^ j * N) - D.mass| ≤ ε := by
  refine (exists_degree_orders D h).imp fun n h j x N y r l g c m => ?_
  have := h j (by omega) N y (shift (-addr v c) * g)
  rwa [mul_smul, ← filter_orders l m, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain] at this

theorem tendsto_degree_orders_smul {σ : Scale} {r : σ → ℤ} (h : Tendsto r σ.𝒰 atTop) (g : σ → Shift v) (D : Div v) :
    Tendsto (fun i => ((orders (r i) (σ.N i) (g i • D)).degree : ℕ) / ((pnorm v : ℝ) ^ r i * σ.N i)) σ.𝒰 (𝓝 D.mass) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨n, k⟩ := exists_degree_orders D p
  filter_upwards [h.eventually_ge_atTop n, σ.tendsto_N.eventually_ge_atTop n] with i x y using k _ x _ y _

theorem tendsto_degree_orders {σ : Scale} {r : σ → ℤ} (h : Tendsto r σ.𝒰 atTop) (D : Div v) :
    Tendsto (fun i => ((orders (r i) (σ.N i) D).degree : ℕ) / ((pnorm v : ℝ) ^ r i * σ.N i)) σ.𝒰 (𝓝 D.mass) := by
  simpa using tendsto_degree_orders_smul h 1 D

end SteinbergRankThree.Line
