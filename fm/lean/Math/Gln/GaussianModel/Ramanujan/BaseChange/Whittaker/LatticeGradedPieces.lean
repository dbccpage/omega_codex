import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.TorusConjugation

noncomputable section
namespace RamanujanBound.Change.Whittaker
open RamanujanBound.Lat Matrix
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  {n : ℕ} {a b : ℤ} {s t : K} {μ ν : Fin n → ℤ} {x : Fin n → K} {y : Above n → K} {A B : Lat O K n} {k : Fin n}

variable (O K) in
def ball (a : ℤ) : Submodule O K := O ∙ (unifUnit O K ^ a).1

theorem mem_ball : t ∈ ball O K a ↔ (unifUnit O K ^ (-a)).1 * t ∈ (algebraMap O K).range := by
  simp only [ball, Submodule.mem_span_singleton, RingHom.mem_range, _root_.zpow_neg, Units.eq_inv_mul_iff_mul_eq, Algebra.smul_def, Algebra.commutes]

theorem mem_ball_zero : t ∈ ball O K 0 ↔ ∃ c, algebraMap O K c = t := by simp [mem_ball]

theorem pow_mul_mem : (unifUnit O K ^ a).1 * t ∈ ball O K b ↔ t ∈ ball O K (b - a) := by
  rw [mem_ball, mem_ball, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_sub, neg_add_eq_sub]

theorem pow_mem : (unifUnit O K ^ a).1 ∈ ball O K b ↔ b ≤ a := by
  rw [mem_ball, ← Units.val_mul, ← _root_.zpow_add, zpow_mem_range]; omega

theorem ball_le : ball O K a ≤ ball O K b ↔ b ≤ a := (Submodule.span_singleton_le_iff_mem ..).trans pow_mem

theorem eq_of_ball (h : ∀ t, t ∈ ball O K a ↔ t ∈ ball O K b) : a = b := (ball_le.1 fun t => (h t).2).antisymm (ball_le.1 fun t => (h t).1)

theorem mul_mem_ball (p : s ∈ ball O K a) (q : t ∈ ball O K b) : s * t ∈ ball O K (a + b) := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 p
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (pow_mul_mem.2 (by simpa))

theorem mem_diag' : x ∈ (Lat.diag O K μ).sub ↔ ∀ i, x i ∈ ball O K (μ i) := by simp only [mem_diag, mem_ball]

theorem mem_std' : x ∈ (std O K n).sub ↔ ∀ i, x i ∈ ball O K 0 := by rw [← Lat.diag_zero, mem_diag']; rfl

theorem smul_mem_sub (p : t ∈ ball O K 0) (m : x ∈ A.sub) : t • x ∈ A.sub := by
  obtain ⟨c, rfl⟩ := mem_ball_zero.1 p
  simpa using A.sub.smul_mem c m

theorem smul_diag_le {g : GL (Fin n) K} : g • Lat.diag O K μ ≤ B ↔ ∀ k, (unifUnit O K ^ μ k).1 • g.1.col k ∈ B.sub := by
  rw [Lat.diag, ← mul_smul, le_def, sub_smul_std, Submodule.span_le, Set.range_subset_iff]
  refine forall_congr' fun k => iff_of_eq (congrArg (· ∈ B.sub) ?_)
  ext; simp [torus_val, mul_comm]

@[simp] theorem level_upper : (upper y • A).level = A.level := by
  obtain ⟨γ, e⟩ : ∃ γ, upper y = Matrix.SpecialLinearGroup.toGL γ := ⟨⟨(upper y).1, det_coe_upper y⟩, Units.ext rfl⟩
  rw [e, ← sl_smul, level_sl_smul]

theorem upper_fix : upper y • Lat.diag O K μ = Lat.diag O K μ ↔ ∀ p, y p ∈ ball O K (μ p.1.1 - μ p.1.2) := by
  refine Iff.trans (b := upper y • Lat.diag O K μ ≤ Lat.diag O K μ) ⟨le_of_eq, fun h => eq_of_level_le h (by simp)⟩ ?_
  simp only [smul_diag_le, mem_diag', Pi.smul_apply, smul_eq_mul, pow_mul_mem, col_apply, upper_apply]
  refine ⟨fun h p => by simpa [p.2] using h p.1.2 p.1.1, fun h j i => ?_⟩
  split_ifs with l e
  exacts [h ⟨(i, j), l⟩, by rw [e, sub_self]; exact mem_ball_zero.2 ⟨1, map_one _⟩, zero_mem _]

theorem exists_iwasawa (A : Lat O K n) : ∃ μ, ∃ y : Above n → K, upper y • Lat.diag O K μ = A :=
  Cusp.exists_diag (P := fun B => ∃ y : Above n → K, upper y • B = A) (A := A)
    (fun k x B ⟨y, e⟩ => ⟨umul y (uinv (entries (Cusp.column k x).1)), by simpa [upper_unipotentMul, upper_unipotentInv, Cusp.column, upper_unipotent, mul_smul]⟩) ⟨0, by simp⟩

def gr (A : Lat O K n) : Fin n → ℤ := (exists_iwasawa A).choose

theorem iwasawa (A : Lat O K n) : ∃ y : Above n → K, upper y • Lat.diag O K (gr A) = A := (exists_iwasawa A).choose_spec

theorem upper_smul_of_le (z : ∀ j, k < j → x j = 0) {i} (l : k ≤ i) : (upper y • x) i = x i := by
  rw [gl_smul, mulVec, dotProduct, Finset.sum_eq_single_of_mem i (by simp) fun j _ ne => by rw [upper_apply]; grind, upper_self, one_mul]

private def Piece (A : Lat O K n) (k : Fin n) (t : K) : Prop := ∃ x ∈ A.sub, (∀ j, k < j → x j = 0) ∧ x k = t

private theorem piece_upper : Piece (upper y • A) k t ↔ Piece A k t := by
  have (y : Above n → K) {A : Lat O K n} : Piece A k t → Piece (upper y • A) k t := fun ⟨x, m, z, e⟩ =>
    ⟨upper y • x, by simpa [mem_smul], fun j l => (upper_smul_of_le z l.le).trans (z j l), (upper_smul_of_le z le_rfl).trans e⟩
  exact ⟨fun h => by simpa [upper_unipotentInv] using this (uinv y) h, this y⟩

theorem single_mem_diag : Pi.single k t ∈ (Lat.diag O K μ).sub ↔ t ∈ ball O K (μ k) :=
  mem_diag'.trans ⟨fun h => by simpa using h k, fun m i => by by_cases e : i = k <;> simp [e, m]⟩

private theorem piece_diag : Piece (Lat.diag O K μ) k t ↔ t ∈ ball O K (μ k) :=
  ⟨fun ⟨_, m, _, e⟩ => e ▸ mem_diag'.1 m k, fun m => ⟨_, single_mem_diag.2 m, fun j l => by simp [l.ne'], by simp⟩⟩

theorem mem_gr : t ∈ ball O K (gr A k) ↔ ∃ x ∈ A.sub, (∀ j, k < j → x j = 0) ∧ x k = t := by
  obtain ⟨y, e⟩ := iwasawa A
  rw [← piece_diag, ← piece_upper (y := y), e, Piece]

@[simp] theorem gr_upper : gr (upper y • A) = gr A := funext fun _ => eq_of_ball fun _ => mem_gr.trans (piece_upper.trans mem_gr.symm)

@[simp] theorem gr_diag : gr (Lat.diag O K μ) = μ := funext fun _ => eq_of_ball fun _ => mem_gr.trans piece_diag

@[simp] theorem gr_std : gr (std O K n) = 0 := by rw [← Lat.diag_zero, gr_diag]

theorem sum_gr (A : Lat O K n) : ∑ i, gr A i = -A.level := by obtain ⟨μ, y, rfl⟩ := exists_iwasawa A; simp

theorem gr_anti (l : A ≤ B) : gr B ≤ gr A := fun _ => ball_le.1 fun _ m => let ⟨x, m, h⟩ := mem_gr.1 m; mem_gr.2 ⟨x, l m, h⟩

theorem torus_diag : torus (fun i => unifUnit O K ^ μ i) • Lat.diag O K ν = Lat.diag O K (μ + ν) := by
  simp [Lat.diag, ← mul_smul, ← map_mul, _root_.zpow_add, Pi.mul_def]

theorem gr_torus : gr (torus (fun i => unifUnit O K ^ μ i) • A) = μ + gr A := by
  obtain ⟨ν, y, rfl⟩ := exists_iwasawa A
  rw [← mul_smul, torus_upper]; simp [mul_smul, torus_diag]

@[simp] theorem gr_scale : gr (A.scale a) k = a + gr A k := by rw [scale_eq, gr_torus]; rfl

variable (K n) in
def flip : GL (Fin n) K :=
  have : (submatrix 1 Fin.rev id * submatrix 1 Fin.rev id : Matrix (Fin n) (Fin n) K) = 1 := by ext; simp [Matrix.mul_apply, Matrix.one_apply, Fin.rev_eq_iff]
  ⟨submatrix 1 Fin.rev id, submatrix 1 Fin.rev id, this, this⟩

@[simp] theorem flip_flip : flip K n • flip K n • A = A := inv_smul_smul (flip K n) A

theorem mem_flip : x ∈ (flip K n • A).sub ↔ x ∘ Fin.rev ∈ A.sub :=
  mem_smul.trans (iff_of_eq (congrArg _ (by ext; simp [flip, mulVec, dotProduct, Matrix.one_apply])))

def low (A : Lat O K n) (k : Fin n) : ℤ := gr (flip K n • A) k.rev

theorem mem_low : t ∈ ball O K (low A k) ↔ ∃ x ∈ A.sub, (∀ j < k, x j = 0) ∧ x k = t := mem_gr.trans
  ⟨fun ⟨_, m, z, e⟩ => ⟨_, mem_flip.1 m, fun _ l => z _ (by simpa), e⟩,
    fun ⟨x, m, z, e⟩ => ⟨x ∘ Fin.rev, by simpa [mem_flip, Function.comp_def], fun _ l => z _ (Fin.rev_lt_iff.1 l), by simpa⟩⟩

theorem sum_low (A : Lat O K n) : ∑ i, low A i = -A.level := by
  have p := level_smul (flip K n) A
  have q := level_smul (flip K n) (flip K n • A)
  rw [flip_flip] at q
  exact (Equiv.sum_comp Fin.revPerm (gr _)).trans (by rw [sum_gr]; omega)

@[simp] theorem low_diag : low (Lat.diag O K μ) = μ := funext fun k => eq_of_ball fun _ => mem_low.trans
  ⟨fun ⟨_, m, _, e⟩ => e ▸ mem_diag'.1 m k, fun m => ⟨_, single_mem_diag.2 m, fun j l => by simp [l.ne], by simp⟩⟩

@[simp] theorem low_scale : low (A.scale a) k = a + low A k := by simp [low, smul_scale]

theorem drop_mem (m : x ∈ A.sub) (h : ∀ i < k, Pi.single i (x i) ∈ A.sub) : (fun i => if i < k then 0 else x i) ∈ A.sub := by
  convert sub_mem m (sum_mem (t := .Iio k) fun i l => h i (Finset.mem_Iio.1 l)) using 1
  ext i; simp; grind

theorem split_step (p : 0 ≤ a) (h : ∀ i < k, ∀ x ∈ A.sub, Pi.single i ((unifUnit O K ^ a).1 * x i) ∈ A.sub) :
    (∀ x ∈ A.sub, x k ∈ ball O K (low A k - a)) ∧ ∀ t ∈ ball O K (gr A k + a), Pi.single k t ∈ A.sub := by
  have d (x m) := drop_mem (smul_mem_sub (pow_mem.2 p) m) fun i l => h i l x m
  refine ⟨fun x m => pow_mul_mem.1 (mem_low.2 ⟨_, d x m, by simp +contextual, by simp⟩), fun t m => ?_⟩
  obtain ⟨t, rfl⟩ := (unifUnit O K ^ a).mulLeft_bijective.2 t
  rw [pow_mul_mem, add_sub_cancel_right] at m
  obtain ⟨x, q, z, rfl⟩ := mem_gr.1 m
  convert d x q using 1
  ext i
  obtain l | rfl | l := lt_trichotomy i k
  exacts [by simp [l, l.ne], by simp, by simp [l.ne', z i l]]

theorem diag_le_of_single (h : ∀ k, ∀ t ∈ ball O K (μ k), Pi.single k t ∈ A.sub) : Lat.diag O K μ ≤ A := fun x m =>
  Finset.univ_sum_single x ▸ sum_mem fun k _ => h k _ (mem_diag'.1 m k)

theorem eq_diag (l : toLex (gr A) ≤ toLex (low A)) : Lat.diag O K (gr A) = A := by
  have (k : Fin n) : low A k = gr A k ∧ (∀ x ∈ A.sub, x k ∈ ball O K (low A k)) ∧ ∀ t ∈ ball O K (gr A k), Pi.single k t ∈ A.sub := by
    induction k using WellFoundedLT.induction with | ind k ih
    have := split_step (A := A) (k := k) le_rfl fun i l x m => by obtain ⟨e, p, q⟩ := ih i l; simpa using q _ (e ▸ p x m)
    rw [sub_zero, add_zero] at this
    exact ⟨le_antisymm ((ball_le (O := O) (K := K)).1 fun t m => by simpa using this.1 _ (this.2 t m))
      (not_lt.1 fun h => l.not_gt ⟨k, fun i l => (ih i l).1, h⟩), this⟩
  exact eq_of_level_le (diag_le_of_single fun k => (this k).2.2) (by simp [sum_gr])

variable (O K) in
theorem finite_grades [Finite (IsLocalRing.ResidueField O)] (μ ν : Fin n → ℤ) : {A : Lat O K n | gr A = μ ∧ low A = ν}.Finite := by
  have (r : ℕ) : ∃ a : ℕ, ∀ A : Lat O K n, gr A = μ → low A = ν → ∀ k : Fin n, k < r →
      (∀ x ∈ A.sub, x k ∈ ball O K (-a)) ∧ ∀ t ∈ ball O K a, Pi.single k t ∈ A.sub := by
    induction r with
    | zero => simp
    | succ r ih =>
      obtain ⟨a, ih⟩ := ih
      obtain ⟨b, h⟩ := Finite.exists_le fun k => (μ k).natAbs + (ν k).natAbs
      refine ⟨2 * a + b, ?_⟩
      rintro A rfl rfl k l
      specialize h k
      obtain ⟨p, q⟩ := split_step (A := A) (k := k) (a := 2 * a) (by omega) fun i l x m =>
        have ⟨p, q⟩ := ih A rfl rfl i (by omega); q _ (pow_mul_mem.2 (ball_le.2 (by omega) (p x m)))
      exact ⟨fun x m => ball_le.2 (by omega) (p x m), fun t m => q t (ball_le.2 (by omega) m)⟩
  obtain ⟨a, h⟩ := this n
  exact (Set.finite_Icc (Lat.diag O K fun _ => a) (Lat.diag O K fun _ => -a)).subset fun A ⟨p, q⟩ =>
    ⟨diag_le_of_single fun k => (h A p q k k.2).2, fun x m => mem_diag'.2 fun k => (h A p q k k.2).1 x m⟩

end RamanujanBound.Change.Whittaker
