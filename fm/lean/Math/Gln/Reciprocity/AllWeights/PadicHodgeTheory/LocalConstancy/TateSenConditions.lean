import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.Decompletion

noncomputable section

open DeRhamLocal Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

namespace SenAux

open Filter Topology

section
variable {Λ : Type} [NormedCommRing Λ]

theorem cauchySeq_of_le {u v : ℕ → Λ} {c : ℝ} (one : 1 ≤ c) (hv : CauchySeq v) (le : ∀ m n, ‖u m - u n‖ ≤ c * ‖v m - v n‖) :
    CauchySeq u := by
  have pos : 0 < c := zero_lt_one.trans_le one
  rw [Metric.cauchySeq_iff] at hv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hv (ε / c) (div_pos hε pos)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h := hN m hm n hn
  rw [dist_eq_norm] at h ⊢
  exact (le m n).trans_lt ((lt_div_iff₀' pos).mp h)

theorem of_dense [CompleteSpace Λ] {T T₀ : Subring Λ} {S : Set Λ} {S₀ K : AddSubgroup Λ} (hT : (T : Set Λ) = closure S)
    (hT₀ : (T₀ : Set Λ) = closure S₀) (sub₀ : (S₀ : Set Λ) ⊆ S) (sub : (K : Set Λ) ⊆ S) (dec : ∀ x ∈ S, ∃ a ∈ S₀, ∃ b ∈ K, a + b = x)
    (orth : ∀ a ∈ S₀, ∀ b ∈ K, ‖a‖ ≤ ‖a + b‖) (mul : ∀ a ∈ S₀, ∀ b ∈ K, a * b ∈ K) {γ : Λ →+* Λ} (iso : ∀ m, ‖γ m‖ = ‖m‖)
    (map₀ : ∀ a ∈ S₀, γ a ∈ S₀) (map : ∀ b ∈ K, γ b ∈ K) {c : ℝ} (one : 1 ≤ c) (low : ∀ b ∈ K, ‖b‖ ≤ c * ‖γ b - b‖)
    (sol : ∀ b ∈ K, ∃ y ∈ K, γ y - y = b) : ∃ R, TateSen T T₀ γ R c ∧ Solvable T γ R := by
  have cont : Continuous γ := (AddMonoidHomClass.isometry_of_norm γ iso).continuous
  set K' := K.topologicalClosure with hK'
  have memT : ∀ {x}, x ∈ T ↔ x ∈ closure S := fun {x} => by rw [← hT]; rfl
  have memT₀ : ∀ {x}, x ∈ T₀ ↔ x ∈ closure (S₀ : Set Λ) := fun {x} => by rw [← hT₀]; rfl
  have memK : ∀ {x}, x ∈ K' ↔ x ∈ closure (K : Set Λ) := fun {x} => Iff.rfl
  have le₀ : T₀ ≤ T := fun x hx => memT.mpr (closure_mono sub₀ (memT₀.mp hx))
  have leK : ∀ x ∈ K', x ∈ T := fun x hx => memT.mpr (closure_mono sub (memK.mp hx))
  have orth' : ∀ a ∈ T₀, ∀ b ∈ K', ‖a‖ ≤ ‖a + b‖ := by
    intro a ha b hb
    obtain ⟨u, hu, lu⟩ := mem_closure_iff_seq_limit.mp (memT₀.mp ha)
    obtain ⟨v, hv, lv⟩ := mem_closure_iff_seq_limit.mp (memK.mp hb)
    exact le_of_tendsto_of_tendsto' lu.norm (lu.add lv).norm fun n => orth _ (hu n) _ (hv n)
  have mul' : ∀ a ∈ T₀, ∀ b ∈ K', a * b ∈ K' := by
    intro a ha b hb
    obtain ⟨u, hu, lu⟩ := mem_closure_iff_seq_limit.mp (memT₀.mp ha)
    obtain ⟨v, hv, lv⟩ := mem_closure_iff_seq_limit.mp (memK.mp hb)
    exact memK.mpr (mem_closure_iff_seq_limit.mpr ⟨_, fun n => mul _ (hu n) _ (hv n), lu.mul lv⟩)
  have map₀' : ∀ a ∈ T₀, γ a ∈ T₀ := fun a ha => memT₀.mpr (map_mem_closure cont (memT₀.mp ha) map₀)
  have map' : ∀ b ∈ K', γ b ∈ K' := fun b hb => memK.mpr (map_mem_closure cont (memK.mp hb) map)
  have low' : ∀ b ∈ K', ‖b‖ ≤ c * ‖γ b - b‖ := by
    intro b hb
    obtain ⟨v, hv, lv⟩ := mem_closure_iff_seq_limit.mp (memK.mp hb)
    exact le_of_tendsto_of_tendsto' lv.norm ((((cont.tendsto b).comp lv).sub lv).norm.const_mul c) fun n => low _ (hv n)
  have sol' : ∀ b ∈ K', ∃ y ∈ K', γ y - y = b := by
    intro b hb
    obtain ⟨v, hv, lv⟩ := mem_closure_iff_seq_limit.mp (memK.mp hb)
    choose u hu eu using fun n => sol _ (hv n)
    have cu : CauchySeq u := cauchySeq_of_le one lv.cauchySeq fun m n => by
      have h := low _ (sub_mem (hu m) (hu n))
      rwa [show γ (u m - u n) - (u m - u n) = v m - v n by rw [map_sub, ← eu m, ← eu n]; ring] at h
    obtain ⟨y, ly⟩ := cauchySeq_tendsto_of_complete cu
    refine ⟨y, memK.mpr (mem_closure_iff_seq_limit.mpr ⟨u, hu, ly⟩), ?_⟩
    exact tendsto_nhds_unique ((((cont.tendsto y).comp ly).sub ly).congr eu) lv
  have dec' : ∀ x, ∃ a, x ∈ T → a ∈ T₀ ∧ x - a ∈ K' := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨w, hw, lw⟩ := mem_closure_iff_seq_limit.mp (memT.mp hx)
      choose u hu v hv e using fun n => dec _ (hw n)
      have cu : CauchySeq u := cauchySeq_of_le le_rfl lw.cauchySeq fun m n => by
        have h := orth _ (sub_mem (hu m) (hu n)) _ (sub_mem (hv m) (hv n))
        rwa [show u m - u n + (v m - v n) = w m - w n by rw [← e m, ← e n]; ring, ← one_mul ‖w m - w n‖] at h
      obtain ⟨a, la⟩ := cauchySeq_tendsto_of_complete cu
      refine ⟨a, fun _ => ⟨memT₀.mpr (mem_closure_iff_seq_limit.mpr ⟨u, hu, la⟩),
        memK.mpr (mem_closure_iff_seq_limit.mpr ⟨v, hv, (lw.sub la).congr fun n => ?_⟩)⟩⟩
      rw [← e n]; ring
    · exact ⟨0, fun h => absurd h hx⟩
  choose R hR using dec'
  have uniq : ∀ x a, a ∈ T₀ → x - a ∈ K' → R x = a := by
    intro x a ha hb
    have hx : x ∈ T := by simpa using add_mem (leK _ hb) (le₀ ha)
    have h := orth' _ (sub_mem (hR x hx).1 ha) _ (sub_mem (hR x hx).2 hb)
    rw [show R x - a + (x - R x - (x - a)) = 0 by ring, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have ker : ∀ x ∈ T, R x = 0 → x ∈ K' := fun x hx h => by simpa [h] using (hR x hx).2
  have pm : ∀ a ∈ T₀, ∀ x ∈ T, R (a * x) = a * R x := fun a ha x hx =>
    uniq _ _ (mul_mem ha (hR x hx).1) (by rw [← mul_sub]; exact mul' _ ha _ (hR x hx).2)
  refine ⟨R, ⟨one, hT ▸ isClosed_closure, le₀, iso, fun x hx => ?_, fun x hx => (hR x hx).1,
    fun a ha => uniq _ _ ha (by simp), fun x hx y hy => ?_, fun a ha x hx => ⟨pm a ha x hx, ?_⟩, fun x hx => ?_,
    fun x hx => ?_, fun x hx h => low' x (ker x hx h)⟩, fun x hx h => ?_⟩
  · simpa using add_mem (leK _ (map' _ (hR x hx).2)) (le₀ (map₀' _ (hR x hx).1))
  · refine uniq _ _ (add_mem (hR x hx).1 (hR y hy).1) ?_
    rw [add_sub_add_comm]
    exact add_mem (hR x hx).2 (hR y hy).2
  · rw [mul_comm x, mul_comm (R x), pm a ha x hx]
  · exact uniq _ _ (map₀' _ (hR x hx).1) (by rw [← map_sub]; exact map' _ (hR x hx).2)
  · have h := orth' _ (hR x hx).1 _ (hR x hx).2
    rw [add_sub_cancel] at h
    exact h.trans (le_mul_of_one_le_left (norm_nonneg x) one)
  · obtain ⟨y, hy, e⟩ := sol' x (ker x hx h)
    exact ⟨y, leK y hy, uniq _ _ (zero_mem _) (by simpa using hy), e⟩

end

section
variable {B Λ : Type} [CommRing B] [CommRing Λ] [Algebra B Λ] {p : ℕ} {Y : ℕ → Λ}

theorem pow_add_level (pow : ∀ n, Y (n + 1) ^ p = Y n) (n k : ℕ) : Y (n + k) ^ p ^ k = Y n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, pow, ih]

theorem aeval_expand_level (pow : ∀ n, Y (n + 1) ^ p = Y n) (n k : ℕ) (P : B[X]) :
    aeval (Y (n + k)) (expand B (p ^ k) P) = aeval (Y n) P := by
  rw [expand_aeval, pow_add_level pow]

theorem aeval_expand_zero (pow : ∀ n, Y (n + 1) ^ p = Y n) (n : ℕ) (P : B[X]) :
    aeval (Y n) (expand B (p ^ n) P) = aeval (Y 0) P := by
  simpa using aeval_expand_level pow 0 n P

theorem coeff_expand_level (pos : 0 < p) {n : ℕ} (k : ℕ) {P : B[X]} (h : ∀ i, p ^ n ∣ i → P.coeff i = 0) (i : ℕ) (hi : p ^ (n + k) ∣ i) :
    (expand B (p ^ k) P).coeff i = 0 := by
  obtain ⟨j, rfl⟩ := hi
  rw [show p ^ (n + k) * j = p ^ n * j * p ^ k by ring, coeff_expand_mul (pow_pos pos k)]
  exact h _ (dvd_mul_right _ _)

variable (B) in
def perp (pos : 0 < p) (pow : ∀ n, Y (n + 1) ^ p = Y n) : AddSubgroup Λ where
  carrier := {x | ∃ (n : ℕ) (P : B[X]), (∀ i, p ^ n ∣ i → P.coeff i = 0) ∧ aeval (Y n) P = x}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨n, P, h, rfl⟩
    exact ⟨n, -P, fun i hi => by simp [h i hi], by simp⟩
  add_mem' := by
    rintro _ _ ⟨n, P, h, rfl⟩ ⟨m, Q, h', rfl⟩
    refine ⟨n + m, expand B (p ^ m) P + expand B (p ^ n) Q, fun i hi => ?_, ?_⟩
    · rw [coeff_add, coeff_expand_level pos m h i hi, coeff_expand_level pos n h' i (add_comm n m ▸ hi), add_zero]
    · rw [map_add, aeval_expand_level pow, add_comm n m, aeval_expand_level pow]

theorem exists_level (pow : ∀ n, Y (n + 1) ^ p = Y n) {x : Λ} (mem : x ∈ Algebra.adjoin B (Set.range Y)) :
    ∃ (n : ℕ) (P : B[X]), aeval (Y n) P = x := by
  induction mem using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact ⟨n, X, by simp⟩
  | algebraMap r => exact ⟨0, C r, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, P, rfl⟩ := hx
    obtain ⟨m, Q, rfl⟩ := hy
    refine ⟨n + m, expand B (p ^ m) P + expand B (p ^ n) Q, ?_⟩
    rw [map_add, aeval_expand_level pow, add_comm n m, aeval_expand_level pow]
  | mul x y _ _ hx hy =>
    obtain ⟨n, P, rfl⟩ := hx
    obtain ⟨m, Q, rfl⟩ := hy
    refine ⟨n + m, expand B (p ^ m) P * expand B (p ^ n) Q, ?_⟩
    rw [map_mul, aeval_expand_level pow, add_comm n m, aeval_expand_level pow]

theorem map_aeval {y : Λ} {γ : Λ →+* Λ} (lin : ∀ b, γ (algebraMap B Λ b) = algebraMap B Λ b) {e : B} (map : γ y = e • y) (P : B[X]) :
    γ (aeval y P) = aeval y (P.comp (C e * X)) := by
  have h := aeval_algHom_apply ({ γ with commutes' := lin } : Λ →ₐ[B] Λ) y P
  rw [aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def, ← map]
  exact h.symm

end

theorem norm_aeval_le {B Λ : Type} [NormedCommRing B] [NormedCommRing Λ] [NormOneClass Λ] [IsUltrametricDist Λ] [Algebra B Λ]
    (const : ∀ b, ‖algebraMap B Λ b‖ ≤ ‖b‖) {y : Λ} (le : ‖y‖ ≤ 1) {P : B[X]} {r : ℝ} (h : ∀ i, ‖P.coeff i‖ ≤ r) : ‖aeval y P‖ ≤ r := by
  have pos : 0 ≤ r := (norm_nonneg _).trans (h 0)
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos fun i _ => ?_
  rw [Algebra.smul_def]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans ((const _).trans (h i)))
  exact (norm_pow_le y i).trans (pow_le_one₀ (norm_nonneg y) le)

end SenAux

variable {B Λ : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedCommRing Λ] [NormOneClass Λ]
  [IsUltrametricDist Λ] [CompleteSpace Λ] [Algebra B Λ] (const : ∀ b, ‖algebraMap B Λ b‖ ≤ ‖b‖) {p : ℕ} [Fact p.Prime]

include const

omit [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] in
theorem exists_tateSen {Y : ℕ → Λ} (pow : ∀ n, Y (n + 1) ^ p = Y n) (ortho : ∀ n, Ortho B (Y n)) {γ : Λ →+* Λ} (iso : ∀ m, ‖γ m‖ = ‖m‖)
    (lin : ∀ b, γ (algebraMap B Λ b) = algebraMap B Λ b) {e : ℕ → B} (map : ∀ n, γ (Y n) = e n • Y n) {c : ℝ} (one : 1 ≤ c)
    (inv : ∀ n i : ℕ, ¬ p ^ n ∣ i → ∃ v, (e n ^ i - 1) * v = 1 ∧ ‖v‖ ≤ c) :
    ∃ R, TateSen (gen B (Set.range Y)) (gen B {Y 0}) γ R c ∧ Solvable (gen B (Set.range Y)) γ R := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have mem₀ : ∀ {a}, a ∈ (Algebra.adjoin B {Y 0}).toSubring.toAddSubgroup ↔ ∃ Q : B[X], aeval (Y 0) Q = a := fun {a} => by
    change a ∈ Algebra.adjoin B {Y 0} ↔ _
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    rfl
  have memS : ∀ n (P : B[X]), aeval (Y n) P ∈ Algebra.adjoin B (Set.range Y) := fun n P =>
    Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self n)) (aeval_mem_adjoin_singleton B (Y n))
  refine SenAux.of_dense (S := Algebra.adjoin B (Set.range Y)) (S₀ := (Algebra.adjoin B {Y 0}).toSubring.toAddSubgroup)
    (K := SenAux.perp B pos pow) rfl rfl ?_ ?_ ?_ ?_ ?_ iso ?_ ?_ one ?_ ?_
  · intro a ha
    obtain ⟨Q, rfl⟩ := mem₀.mp ha
    exact memS 0 Q
  · rintro _ ⟨n, P, -, rfl⟩
    exact memS n P
  · intro x hx
    obtain ⟨n, P, rfl⟩ := SenAux.exists_level pow hx
    refine ⟨_, mem₀.mpr ⟨contract (p ^ n) P, rfl⟩, _, ⟨n, P - expand B (p ^ n) (contract (p ^ n) P), ?_, rfl⟩, ?_⟩
    · rintro _ ⟨j, rfl⟩
      rw [mul_comm, coeff_sub, coeff_expand_mul (pow_pos pos n), coeff_contract (pow_pos pos n).ne', sub_self]
    · rw [map_sub, SenAux.aeval_expand_zero pow, add_sub_cancel]
  · rintro a ha _ ⟨n, P, h, rfl⟩
    obtain ⟨Q, rfl⟩ := mem₀.mp ha
    refine SenAux.norm_aeval_le const (ortho 0).1 fun i => ?_
    have k := (ortho n).2 (expand B (p ^ n) Q + P) (i * p ^ n)
    rwa [coeff_add, coeff_expand_mul (pow_pos pos n), h _ (dvd_mul_left _ _), add_zero, map_add, SenAux.aeval_expand_zero pow] at k
  · rintro a ha _ ⟨n, P, h, rfl⟩
    obtain ⟨Q, rfl⟩ := mem₀.mp ha
    refine ⟨n, expand B (p ^ n) Q * P, fun i hi => ?_, by rw [map_mul, SenAux.aeval_expand_zero pow]⟩
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_expand (pow_pos pos n)]
    split_ifs with d
    · rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx] at hi
      rw [h _ ((Nat.dvd_add_right d).mp hi), mul_zero]
    · exact zero_mul _
  · intro a ha
    obtain ⟨Q, rfl⟩ := mem₀.mp ha
    exact mem₀.mpr ⟨_, (SenAux.map_aeval lin (map 0) Q).symm⟩
  · rintro _ ⟨n, P, h, rfl⟩
    exact ⟨n, _, fun i hi => by rw [comp_C_mul_X_coeff, h i hi, zero_mul], (SenAux.map_aeval lin (map n) P).symm⟩
  · rintro _ ⟨n, P, h, rfl⟩
    have c0 : 0 ≤ c := zero_le_one.trans one
    refine SenAux.norm_aeval_le const (ortho n).1 fun i => ?_
    by_cases d : p ^ n ∣ i
    · rw [h i d, norm_zero]
      positivity
    · obtain ⟨v, hv, le⟩ := inv n i d
      have k := (ortho n).2 (P.comp (C (e n) * X) - P) i
      rw [coeff_sub, comp_C_mul_X_coeff, map_sub, ← SenAux.map_aeval lin (map n)] at k
      rw [show P.coeff i = v * (P.coeff i * e n ^ i - P.coeff i) by linear_combination (-P.coeff i) * hv]
      exact (norm_mul_le _ _).trans (mul_le_mul le k (norm_nonneg _) c0)
  · rintro _ ⟨n, P, h, rfl⟩
    have ex : ∀ i, ∃ v, ¬ p ^ n ∣ i → (e n ^ i - 1) * v = 1 := fun i => by
      by_cases d : p ^ n ∣ i
      · exact ⟨0, fun k => absurd d k⟩
      · obtain ⟨v, hv, -⟩ := inv n i d
        exact ⟨v, fun _ => hv⟩
    choose v hv using ex
    obtain ⟨Q, hQ⟩ : ∃ Q : B[X], ∀ i, Q.coeff i = P.coeff i * v i := by
      refine ⟨∑ j ∈ P.support, monomial j (P.coeff j * v j), fun i => ?_⟩
      rw [finsetSum_coeff, Finset.sum_eq_single i, coeff_monomial, if_pos rfl]
      · intro j _ ne
        rw [coeff_monomial, if_neg ne]
      · intro k
        rw [notMem_support_iff.mp k]
        simp
    refine ⟨_, ⟨n, Q, fun i hi => by rw [hQ, h i hi, zero_mul], rfl⟩, ?_⟩
    rw [SenAux.map_aeval lin (map n), ← map_sub]
    congr 1
    ext i
    rw [coeff_sub, comp_C_mul_X_coeff, hQ]
    by_cases d : p ^ n ∣ i
    · simp [h i d]
    · linear_combination P.coeff i * hv i d

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
