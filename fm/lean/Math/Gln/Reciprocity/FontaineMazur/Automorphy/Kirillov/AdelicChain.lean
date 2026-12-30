import Gln.Reciprocity.FontaineMazur.Automorphy.Kirillov.PeakFunction
import Gln.Reciprocity.FontaineMazur.Automorphy.Kirillov.SubgroupChain

noncomputable section

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.Kirillov

variable {K : Type} [Field K] [NumberField K] {n L M : ℕ} {ε : Adele K} {a : Fin n} {p y : G K n} {s t : Set (G K n)}

structure IsPart (M : ℕ) (ε : Adele K) : Prop where
  arch : ε.1 = 1
  finite : ∀ v : Place K, ‖(M : v.adicCompletion K)‖ < 1 ∧ at_ v ε = 1 ∨ ‖(M : v.adicCompletion K)‖ = 1 ∧ at_ v ε = 0

theorem exists_adele (x : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (f : ∀ v : Place K, v.adicCompletion K) (h : ∀ v, ‖f v‖ ≤ 1) :
    ∃ z : Adele K, z.1 = x ∧ ∀ v, at_ v z = f v :=
  ⟨(x, ⟨f, .of_forall fun v => Valued.toNormedField.norm_le_one_iff.1 (h v)⟩), rfl, fun _ => rfl⟩

private theorem ext {x z : Adele K} (h : x.1 = z.1) (h' : ∀ v, at_ v x = at_ v z) : x = z := Prod.ext h (AutomorphicRepresentationsGL.ext_ev h')

variable (K) in
theorem exists_isPart (M : ℕ) : ∃ ε : Adele K, IsPart M ε := by
  obtain ⟨ε, h1, h2⟩ := exists_adele (K := K) 1 (fun v => if ‖(M : v.adicCompletion K)‖ < 1 then 1 else 0)
    fun v => by split_ifs <;> simp
  exact ⟨ε, h1, fun v => by rcases (norm_nat_le v M).lt_or_eq with h | h <;> simp [h2, h]⟩

theorem IsPart.pow (h : IsPart M ε) {c : ℕ} (hc : c ≠ 0) : IsPart (M ^ c) ε :=
  ⟨h.arch, fun v => by
    simpa only [Nat.cast_pow, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) hc,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) hc] using h.finite v⟩

theorem IsPart.mul_self (h : IsPart M ε) : ε * ε = ε :=
  ext (by simp [h.arch]) fun v => by rcases h.finite v with h | h <;> simp [h.2]

theorem IsPart.norm_front_arch_le (h : IsPart M ε) (x : Fin n → Adele K) (b : Fin n) : ‖(front ε a x b).1‖ ≤ ‖(x b).1‖ := by
  unfold front; split_ifs <;> simp [h.arch]

theorem IsPart.norm_front_finite_le (h : IsPart M ε) (x : Fin n → Adele K) (b : Fin n) (v : Place K) :
    ‖at_ v (front ε a x b)‖ ≤ ‖at_ v (x b)‖ := by
  unfold front; rcases h.finite v with h | h <;> split_ifs <;> simp [h.2]

theorem IsPart.isBounded_aux_vector_of_isPart (h : IsPart M ε) {x : Fin n → Adele K} {b : Fin n} (hx : IsBounded L (x b)) :
    IsBounded L (front ε a x b) :=
  ⟨(h.norm_front_arch_le ..).trans hx.arch, fun v => by grw [h.norm_front_finite_le, hx.finite]⟩

section

variable {x : Matrix (Fin n) (Fin n) (Adele K)}

theorem entry_le (x : Matrix (Fin n) (Fin n) (Adele K)) (i j : Fin n) : ‖(x i j).1‖ ≤ archNorm x :=
  (Finset.single_le_sum (f := fun j => ‖(x i j).1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    ((le_abs_self _).trans (norm_le_pi_norm (fun i => ∑ j, ‖(x i j).1‖) i))

theorem le_of_entries {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, ‖(x i j).1‖ ≤ c) : archNorm x ≤ n * c :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (norm_sum_le_of_le _ fun j _ => (norm_norm _).trans_le (h i j)).trans (by simp)

theorem isBounded_entry (h : SizeLE M x) (i j : Fin n) : IsBounded M (x i j) :=
  ⟨(entry_le x i j).trans h.norm_le, fun v => by
    have := h.integral v i j
    rwa [Matrix.smul_apply, nsmul_eq_mul, map_mul, map_natCast, norm_mul] at this⟩

theorem sizeLE_of_entries (h : ∀ i j, IsBounded M (x i j)) : SizeLE (n * M) x :=
  ⟨fun v i j => by
    grw [Matrix.smul_apply, nsmul_eq_mul, map_mul, map_natCast, norm_mul, norm_nat_anti v (dvd_mul_left M n), (h i j).finite],
    (le_of_entries M.cast_nonneg fun i j => (h i j).arch).trans (by simp)⟩

theorem IsBounded.zero : IsBounded M (0 : Adele K) := ⟨by simp, by simp⟩

theorem IsBounded.neg {z : Adele K} (h : IsBounded M z) : IsBounded M (-z) := ⟨by simpa using h.1, by simpa using h.2⟩

theorem IsBounded.add {z z' : Adele K} (h : IsBounded M z) (h' : IsBounded M z') : IsBounded (2 * M) (z + z') :=
  ⟨(norm_add_le_of_le h.arch h'.arch).trans (by push_cast; linarith), fun v => by
    grw [norm_nat_anti v (dvd_mul_left M 2), map_add, IsUltrametricDist.norm_add_le_max, mul_max_of_nonneg _ _ (norm_nonneg _)]
    exact max_le (h.finite v) (h'.finite v)⟩

private theorem one_integral (v : Place K) (i j : Fin n) : ‖at_ v ((1 : Matrix (Fin n) (Fin n) (Adele K)) i j)‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

private theorem isBounded_one (hM : 0 < M) (i j : Fin n) : IsBounded M ((1 : Matrix (Fin n) (Fin n) (Adele K)) i j) := by
  refine IsBounded.mono (N := 1) ⟨?_, fun v => by simpa using one_integral v i j⟩ (one_dvd M) hM
  rw [Matrix.one_apply]; split_ifs <;> simp [Prod.norm_def, pi_norm_le_iff_of_nonneg]

private theorem sub_le_one {v : Place K} {z z' : v.adicCompletion K} (h : ‖z‖ ≤ 1) (h' : ‖z'‖ ≤ 1) : ‖z - z'‖ ≤ 1 :=
  sub_eq_add_neg z z' ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rwa [norm_neg]))

end

variable (K n) in
abbrev unip : Subgroup (G K n) := rowGroup n 1 0

private theorem upper_val (x : Fin n → Fin n → Adele K) (i j : Fin n) :
    (upper x).val i j = if i < j then x i j else (1 : Matrix (Fin n) (Fin n) (Adele K)) i j := rfl

theorem mem_unip : p ∈ unip K n ↔ ∃ x, upper x = p := by
  refine ⟨fun h => ⟨fun i j => p.val i j, Units.ext (Matrix.ext fun i j => ?_)⟩, ?_⟩
  · rw [upper_val]; exact ite_eq_left_iff.2 fun lt => by simpa using (h i (Nat.zero_le _) j (not_lt.1 lt)).symm
  · rintro ⟨x, rfl⟩ i - j h; rw [upper_val, if_neg h.not_gt]

def tube (s : Set (G K n)) : Set (G K n) := (unip K n : Set (G K n)) * s

theorem mem_tube : y ∈ tube s ↔ ∃ p ∈ unip K n, p * y ∈ s :=
  ⟨fun ⟨p, hp, z, hz, e⟩ => ⟨p⁻¹, inv_mem hp, by simpa [← e]⟩, fun ⟨p, hp, h⟩ => ⟨p⁻¹, inv_mem hp, _, h, by simp⟩⟩

theorem mem_tube' : y ∈ tube s ↔ ∃ x, upper x * y ∈ s := by simp [mem_tube, mem_unip]

theorem tube_mono (h : s ⊆ t) : tube s ⊆ tube t := Set.mul_subset_mul_left h

theorem mul_mem_tube (hy : y ∈ tube s) (h : ∀ z ∈ s, z * p ∈ t) : y * p ∈ tube t :=
  mem_tube.2 ((mem_tube.1 hy).imp fun _ k => ⟨k.1, mul_assoc _ y p ▸ h _ k.2⟩)

theorem mem_tube_of_mul (hy : y * p ∈ tube s) (h : ∀ z ∈ s, z * p⁻¹ ∈ t) : y ∈ tube t := by
  simpa using mul_mem_tube hy h

theorem unip_mul_mem_tube (hp : p ∈ unip K n) : p * y ∈ tube s ↔ y ∈ tube s := by
  simp only [mem_tube]
  exact ⟨fun ⟨q, hq, h⟩ => ⟨q * p, mul_mem hq hp, by rwa [mul_assoc]⟩,
    fun ⟨q, hq, h⟩ => ⟨q * p⁻¹, mul_mem hq (inv_mem hp), by simpa [mul_assoc]⟩⟩

theorem measurableSet_tube (hs : IsCompact s) : MeasurableSet (tube s) :=
  (isClosed_rowGroup.mul_right_of_isCompact hs).measurableSet

theorem IsPart.isBounded_offset (h : IsPart M ε) (hy : y ∈ rowGroup n ε (a + 1)) (hL : 0 < L)
    (mem : y ∈ tube (ball K n L)) (b : Fin n) : IsBounded (2 * L) (offset ε a y b) := by
  obtain ⟨p, hp, mem⟩ := mem_tube.1 mem
  rw [← offset_mul (rowGroup_one_le hp) hy]
  refine h.isBounded_aux_vector_of_isPart ?_
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (isBounded_entry mem.1 a b).add (isBounded_one hL a b).neg

theorem IsPart.isSmall_offset (h : IsPart M ε) (hy : y ∈ rowGroup n ε (a + 1)) (mem : y ∈ tube (near K n L))
    (b : Fin n) : IsSmall L (offset ε a y b) := by
  obtain ⟨p, hp, mem⟩ := mem_tube.1 mem
  rw [← offset_mul (rowGroup_one_le hp) hy]
  exact ⟨(mul_le_mul_of_nonneg_left ((h.norm_front_arch_le ..).trans (entry_le ..)) L.cast_nonneg).trans mem.2,
    fun v => (h.norm_front_finite_le ..).trans (mem.1.le v a b)⟩

theorem IsPart.exists_mul_mem_near (h : IsPart M ε) (hM : 2 ≤ M) (hy : y ∈ rowGroup n ε (a + 1))
    (small : ∀ b, IsSmall (n * M) (offset ε a y b)) : ∃ q ∈ rowGroup n ε a, q * y ∈ near K n M := by
  have n0 := a.pos
  have sm (b) := (small b).mono (dvd_mul_left M n) (by positivity)
  have unit (v) : ‖1 + at_ v (offset ε a y a)‖ = 1 := by
    have : ‖at_ v (offset ε a y a)‖ < ‖(1 : v.adicCompletion K)‖ := by
      rcases h.finite v with k | k
      · simpa using ((sm a).finite v).trans_lt k.1
      · simp [offset, front, k.2]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le, norm_one]
  obtain ⟨r, hr⟩ := (isUnit_one_sub_of_norm_lt_one (x := -(offset ε a y a).1) (by
    have : (2 : ℝ) ≤ M := mod_cast hM
    rw [norm_neg]; nlinarith [(sm a).arch])).exists_right_inv
  obtain ⟨t, t1, t2⟩ := exists_adele r (fun v => (1 + at_ v (offset ε a y a))⁻¹) fun v => by simp [unit]
  obtain ⟨q, hq, val, inv⟩ := exists_section h.mul_self hy (t := t) <| ext (by simpa [t1] using hr) fun v => by
    simpa [t2] using mul_inv_cancel₀ (norm_pos_iff.1 (one_pos.trans_eq (unit v).symm))
  have level (v i j) : ‖at_ v (((q * y).val - 1) i j)‖ ≤ ‖(M : v.adicCompletion K)‖ := by
    rw [val]; split_ifs; exacts [(sm j).finite v, by simp]
  refine ⟨q, hq, ⟨level, fun v i j => ?_⟩, ?_⟩
  · rw [inv, Matrix.sub_apply, map_sub, Matrix.smul_apply]
    refine sub_le_one (one_integral ..) ?_
    grw [smul_eq_mul, map_mul, norm_mul, t2, norm_inv, unit, level, norm_nat_le]; simp
  · have : displacement (q * y) ≤ n * (1 / (n * M : ℕ)) := le_of_entries (by positivity) fun i j => by
      rw [val, le_div_iff₀' (by positivity)]; split_ifs; exacts [(small j).arch, by simp]
    grw [this]; push_cast; exact le_of_eq (by field_simp)

theorem IsPart.exists_column (h : IsPart M ε) (lt : a.val + 1 < n) (hL : 0 < L) {u : Fin n → Adele K}
    (hu : ∀ b, IsBounded L (u b)) : ∃ z ∈ ball K n (n * (2 * L)), ∀ y ∈ rowGroup n ε (a + 1), ∃ x,
      y * z = upper x * y ∧ superSum x = y.val a ⬝ᵥ front ε a u := by
  obtain ⟨a', next⟩ : ∃ a' : Fin n, a'.val = a + 1 := ⟨⟨_, lt⟩, rfl⟩
  obtain ⟨z, val, inv, conj⟩ := Kirillov.exists_column (ε := ε) a' next u
  have bdd (i j) : IsBounded L ((z.val - 1) i j) := by
    rw [val]; split_ifs; exacts [h.isBounded_aux_vector_of_isPart (hu i), .zero]
  have size {x : Matrix (Fin n) (Fin n) (Adele K)} (k : ∀ i j, IsBounded L ((x - 1) i j)) : SizeLE (n * (2 * L)) x :=
    sizeLE_of_entries fun i j => by simpa using (k i j).add (isBounded_one hL i j)
  refine ⟨z, ⟨size bdd, size fun i j => inv ▸ (bdd i j).neg⟩, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := (mem_unip (p := y * z * y⁻¹)).1 fun i _ j le => by
    rw [sub_eq_zero.1 ((conj y hy i j (by omega)).trans (if_neg (by omega)))]
  refine ⟨x, by rw [hx, inv_mul_cancel_right], ?_⟩
  have entry (i j : Fin n) : (if j.val = i.val + 1 then x i j else 0) =
      if i = a ∧ j = a' then y.val a ⬝ᵥ front ε a u else 0 := by
    by_cases e : j.val = i.val + 1
    · rw [← conj y hy i j e.le, ← hx, Matrix.sub_apply, upper_val, if_pos e, if_pos (by omega),
        Matrix.one_apply_ne (by omega), sub_zero]
    · rw [if_neg e, if_neg (by omega)]
  simp [superSum, entry, ite_and]

theorem IsPart.hasLevel_inv_mul (h : IsPart M ε) {q z : G K n} (mem : z ∈ ball K n M)
    (val : ∀ i j, q.val i j = ε * z.val i j + (1 - ε) * (1 : Matrix (Fin n) (Fin n) (Adele K)) i j) :
    HasLevel M (q⁻¹ * z) ∧ displacement (q⁻¹ * z) = 0 := by
  have one {R : Type} [CommRing R] (f : Adele K →+* R) (e : f ε = 1) :
      Matrix.GeneralLinearGroup.map f (q⁻¹ * z) = Matrix.GeneralLinearGroup.map f 1 := by
    rw [map_mul, map_inv, map_one, inv_mul_eq_one]; exact Units.ext (Matrix.ext fun i j => by simp [val, e])
  have zero {R : Type} [CommRing R] (f : Adele K →+* R) (e : f ε = 0) :
      Matrix.GeneralLinearGroup.map f (q⁻¹ * z) = Matrix.GeneralLinearGroup.map f z := by
    rw [map_mul, map_inv, mul_eq_right, inv_eq_one]
    exact Units.ext (Matrix.ext fun i j => by simp [val, e, Matrix.one_apply, apply_ite f])
  have entry {R : Type} [CommRing R] {f : Adele K →+* R} {g g' : G K n}
      (e : Matrix.GeneralLinearGroup.map f g = Matrix.GeneralLinearGroup.map f g') (i j) :
      f (g.val i j) = f (g'.val i j) ∧ f ((g⁻¹).val i j) = f ((g'⁻¹).val i j) :=
    ⟨congrArg (fun g : GL (Fin n) R => g.val i j) e, congrArg (fun g : GL (Fin n) R => (g⁻¹).val i j) e⟩
  refine ⟨⟨fun v i j => ?_, fun v i j => ?_⟩, le_antisymm ?_ (norm_nonneg _)⟩
  · rw [Matrix.sub_apply, map_sub]
    rcases h.finite v with k | k
    · rw [(entry (one _ k.2) i j).1]; simp
    · rw [(entry (zero _ k.2) i j).1, k.1]
      exact sub_le_one (by simpa [k.1] using (isBounded_entry mem.1 i j).finite v) (one_integral ..)
  · rcases h.finite v with k | k
    · rw [(entry (one _ k.2) i j).2]; exact one_integral ..
    · rw [(entry (zero _ k.2) i j).2]; simpa [k.1] using (isBounded_entry mem.2 i j).finite v
  · exact (le_of_entries le_rfl fun i j =>
      norm_le_zero_iff.2 (sub_eq_zero.2 (entry (one (RingHom.fst _ _) h.arch) i j).1)).trans (by simp)

theorem IsPart.mem_tube_level (h : IsPart M ε) (hy : y ∈ rowGroup n ε 0) (mem : y ∈ tube (ball K n M)) :
    y ∈ tube {k | HasLevel M k ∧ displacement k = 0} := by
  obtain ⟨p, hp, mem⟩ := mem_tube.1 mem
  replace hy := mul_mem (rowGroup_one_le hp) hy
  rw [← unip_mul_mem_tube hp]
  generalize p * y = z at mem hy
  refine mem_tube.2 ⟨_, inv_mem (mem_unip.2 ⟨fun i j => ε * z.val i j, rfl⟩), h.hasLevel_inv_mul mem fun i j => ?_⟩
  rw [upper_val]; split_ifs with lt
  · simp [lt.ne]
  · rw [hy i (Nat.zero_le _) j (not_lt.1 lt)]; ring

theorem IsPart.smul_eq_zero (h : IsPart M ε) (arch : displacement y = 0)
    (finite : ∀ v : Place K, ‖(M : v.adicCompletion K)‖ < 1 → component v y = 1) : ε • (y.val - 1) = 0 := by
  refine Matrix.ext fun i j => ext (mul_eq_zero_of_right ε.1 (norm_le_zero_iff.1 ((entry_le _ i j).trans arch.le))) fun v => ?_
  rcases h.finite v with k | k
  · have : at_ v (y.val i j) = _ := congrArg (fun g : GL (Fin n) _ => g.val i j) (finite v k.1)
    simp [this, Matrix.one_apply]
  · simp [k.2]

theorem isBounded_mulVec (hy : y ∈ ball K n M) {u : Fin n → Adele K} (hu : ∀ b, IsBounded L (u b)) (b : Fin n) :
    IsBounded (M * L) (y.val.mulVec u b) := by
  refine ⟨?_, fun v => ?_⟩ <;> rw [Matrix.mulVec, dotProduct, Nat.cast_mul]
  · rw [Prod.fst_sum]
    refine (norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le (a₁ := (y.val b j).1) le_rfl (hu j).arch).trans ?_
    rw [← Finset.sum_mul]; gcongr
    exact (le_abs_self _).trans ((norm_le_pi_norm (fun i => ∑ j, ‖(y.val i j).1‖) b).trans hy.1.2)
  · rw [← norm_mul, map_sum, Finset.mul_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    grw [map_mul, mul_mul_mul_comm, norm_mul, norm_mul, norm_mul, (hu j).finite, (isBounded_entry hy.1 b j).finite, mul_one]

end FontaineMazurTheory.Automorphy.Kirillov
