import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.LatticeGradedPieces

noncomputable section
namespace RamanujanBound.Change.Whittaker
open RamanujanBound.Lat Finset IsLocalRing
variable {n j : ℕ} {S : Finset (Fin n)} {μ ν : Fin n → ℤ}

def ind (S : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ S then 1 else 0

def inversions (S : Finset (Fin n)) : Finset (Above n) := {p | p.1.1 ∈ S ∧ p.1.2 ∉ S}

def height (μ : Fin n → ℤ) : ℤ := ∑ i : Fin n, (n - 1 - 2 * i) * μ i

theorem height_add : height (μ + ν) = height μ + height ν := by simp [height, mul_add, sum_add_distrib]

@[simp] theorem sum_ind : ∑ i, ind S i = #S := by simp [ind]

theorem card_inversions : 2 * #(inversions S) = (#S * (n - #S) : ℕ) + height (ind S) := by
  let s (i k : Fin n) : ℤ := (if i < k then 1 else 0) - if k < i then 1 else 0
  have a : height (ind S) = ∑ i ∈ S, ∑ k, s i k := by
    simp only [height, ind, mul_ite, mul_one, mul_zero, Fintype.sum_ite_mem]
    refine sum_congr rfl fun i _ => ?_
    simp [s, filter_lt_eq_Ioi, filter_gt_eq_Iio]; omega
  have b : ∑ i ∈ S, ∑ k ∈ S, s i k = 0 := by simp only [s, sum_sub_distrib]; rw [sum_comm, sub_self]
  have c : ∑ i ∈ S, ∑ k ∈ Sᶜ, s i k = ∑ p ∈ S ×ˢ Sᶜ, (2 * (if p.1 < p.2 then 1 else 0) - 1) :=
    (sum_product' ..).symm.trans (sum_congr rfl fun p m => by rw [mem_product, mem_compl] at m; simp only [s]; grind)
  have d : #(inversions S) = #{p ∈ S ×ˢ Sᶜ | p.1 < p.2} := by rw [← card_subtype]; congr 1; ext; simp [inversions]
  simp only [a, ← sum_add_sum_compl S, sum_add_distrib, b, c, sum_sub_distrib, ← mul_sum, sum_boole, d]
  simp [card_compl]

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {A B : Lat O K n}

theorem algebraMap_mem_ball {c : O} : algebraMap O K c ∈ ball O K 1 ↔ residue O c = 0 := by
  simp only [ball, Submodule.mem_span_singleton, residue_eq_zero_iff, (irreducible_unif O).maximalIdeal_eq, Ideal.mem_span_singleton', zpow_one, unifUnit,
    Units.val_mk0, Algebra.smul_def, ← map_mul, (IsFractionRing.injective O K).eq_iff, Algebra.algebraMap_self_apply]

theorem exists_echelon (p : (std O K n).scale 1 ≤ B) (q : B ≤ std O K n) (e : gr B = ind S) :
    ∃ y : Above n → O, (∀ p ∉ inversions S, y p = 0) ∧ upper (algebraMap O K ∘ y) • Lat.diag O K (ind S) = B := by
  have key (k : ℕ) : ∀ x ∈ (std O K n).sub, (∀ j : Fin n, k ≤ j → j ∉ S → x j = 0) → ∃ z ∈ B.sub, (∀ j : Fin n, k ≤ j → z j = 0) ∧ ∀ j ∉ S, z j = x j := by
    induction k with
    | zero => exact fun x _ h => ⟨0, zero_mem _, by simp, fun j m => (h j (by simp) m).symm⟩
    | succ k ih =>
      intro x m h
      obtain ⟨z, a, b, c⟩ : ∃ z ∈ B.sub, (∀ j : Fin n, k < j → z j = 0) ∧ ∀ j ∉ S, j.1 = k → z j = x j := by
        by_cases! h : ∃ j ∉ S, j.1 = k
        · obtain ⟨j, s, rfl⟩ := h
          obtain ⟨z, a, b, c⟩ := (mem_gr (A := B) (k := j) (t := x j)).1 (by simpa [e, ind, s] using mem_std'.1 m j)
          exact ⟨z, a, b, fun i _ e => Fin.ext e ▸ c⟩
        · exact ⟨0, zero_mem _, by simp, fun j s e => (h j s e).elim⟩
      obtain ⟨w, a', b', c'⟩ := ih _ (sub_mem m (q a)) fun j l s => sub_eq_zero.2 <|
        l.eq_or_lt.elim (fun e => (c j s e.symm).symm) fun l => by rw [h j l s, b j l]
      exact ⟨z + w, add_mem a a', fun j l => by simp [b j l, b' j (by omega)], fun j s => by simp [c' j s]⟩
  choose z m a b using fun k : Fin n => key (k + 1) (Pi.single k 1) (Submodule.subset_span ⟨k, by simp⟩) fun j l _ => Pi.single_eq_of_ne (by omega) _
  choose y h using fun k => mem_std.1 (q (m k))
  refine ⟨fun p => if p ∈ inversions S then y p.1.2 p.1.1 else 0, by simp +contextual, eq_of_level_le (smul_diag_le.2 fun k => ?_) ?_⟩
  · by_cases s : k ∈ S
    · refine p (mem_scale.2 (mem_std.2 fun i => ?_))
      simp only [ind, s, ite_true, Pi.smul_apply, smul_eq_mul, zpow_neg, Units.inv_mul_cancel_left]
      rw [Function.comp_def, ← map_upper]; exact ⟨_, rfl⟩
    convert m k using 1
    ext i
    obtain l | rfl | l := lt_trichotomy i k
    · by_cases t : i ∈ S <;> simp [ind, s, upper_apply, l, inversions, t, h, b, l.ne]
    · simp [ind, s, b]
    · simp [upper_of_lt _ l, a k i l]
  · rw [level_upper, level_diag, ← e, sum_gr, neg_neg]

variable [Finite (ResidueField O)]

def cell (A : Lat O K n) (S : Finset (Fin n)) : Finset (Lat O K n) := {B ∈ Icc (A.scale 1) A | gr B = gr A + ind S}

theorem mem_cell : B ∈ cell A S ↔ A.scale 1 ≤ B ∧ B ≤ A ∧ gr B = gr A + ind S := by simp [cell, and_assoc]

theorem smul_mem_cell (y : Above n → K) : (upper y * torus fun i => unifUnit O K ^ μ i) • B ∈ cell (upper y • Lat.diag O K μ) S ↔ B ∈ cell (std O K n) S := by
  simp [mem_cell, Lat.diag, mul_smul, ← smul_scale, gr_torus]

theorem card_cell (A : Lat O K n) (S) : #(cell A S) = residues O ^ #(inversions S) := by
  obtain ⟨μ, y, rfl⟩ := exists_iwasawa A
  rw [← card_bijective _ (MulAction.bijective _) fun B => (smul_mem_cell y).symm]
  have key {y z : Above n → O} (a : ∀ p ∉ inversions S, y p = 0) (b : ∀ p ∉ inversions S, z p = 0) :
      upper (algebraMap O K ∘ y) • Lat.diag O K (ind S) = upper (algebraMap O K ∘ z) • Lat.diag O K (ind S) ↔ ∀ p ∈ inversions S, residue O (y p) = residue O (z p) := by
    have : algebraMap O K ∘ y = umul (algebraMap O K ∘ z) (algebraMap O K ∘ (y - z)) := funext fun p => by
      rw [unipotentMul_apply, sum_eq_zero fun k _ => by by_cases s : k ∈ S <;> simp +contextual [a, b, inversions, s]]; simp
    rw [this, upper_unipotentMul, mul_smul, smul_left_cancel_iff, upper_fix]
    refine forall_congr' fun p => ?_
    by_cases m : p ∈ inversions S
    · have := (mem_filter.1 m).2
      rw [show ind S p.1.1 - ind S p.1.2 = 1 by simp [ind, this], Function.comp, algebraMap_mem_ball]; simp [m, sub_eq_zero]
    · simp [m, a, b]
  choose s h using residue_surjective (R := O)
  let e (r : inversions S → ResidueField O) (p) := if m : p ∈ inversions S then s (r ⟨p, m⟩) else 0
  have z (r) : ∀ p ∉ inversions S, e r p = 0 := by simp +contextual [e]
  rw [← Nat.card_eq_finsetCard, ← Nat.card_eq_finsetCard, residues, ← Nat.card_fun]
  have m (r) : upper (algebraMap O K ∘ e r) • Lat.diag O K (ind S) ∈ cell (std O K n) S := by
    rw [← Lat.diag_zero, ← (upper_fix (y := algebraMap O K ∘ e r) (μ := 0)).2 fun p => mem_ball_zero.2 ⟨_, rfl⟩]
    simp only [mem_cell, ← smul_scale, Lat.smul_le_smul, scale_diag, diag_le_diag, gr_upper, gr_diag, zero_add, Pi.le_def, ind, Pi.zero_apply]
    refine ⟨fun i => ?_, fun i => ?_, trivial⟩ <;> split_ifs <;> simp
  refine (Nat.card_eq_of_bijective (fun r => (⟨_, m r⟩ : cell (std O K n) S)) ⟨fun r r' p => ?_, fun ⟨B, m⟩ => ?_⟩).symm
  · exact funext fun q => by simpa [e, h] using (key (z r) (z r')).1 (Subtype.ext_iff.1 p) q q.2
  · obtain ⟨p, q, g⟩ := mem_cell.1 m
    obtain ⟨y, a, rfl⟩ := exists_echelon p q (by simpa using g)
    have := (key (z fun p => residue O (y p)) a).2 (by simp +contextual [e, h])
    exact ⟨fun p => residue O (y p), Subtype.mk_eq_mk.2 this⟩

theorem exists_cell (m : B ∈ cell (Lat.diag O K μ) S) : ∃ y : Above n → K, upper y • Lat.diag O K μ = Lat.diag O K μ ∧ upper y • Lat.diag O K (μ + ind S) = B := by
  obtain ⟨B, rfl⟩ := MulAction.surjective (torus fun i => unifUnit O K ^ μ i) B
  obtain ⟨p, q, g⟩ := mem_cell.1 ((smul_mem_cell (μ := μ) (B := B) (S := S) 0).1 (by simpa using m))
  obtain ⟨y, -, rfl⟩ := exists_echelon p q (by simpa using g)
  obtain ⟨z, e⟩ : ∃ z, _ = upper z * _ := ⟨_, torus_upper (fun i => unifUnit O K ^ μ i) (algebraMap O K ∘ y)⟩
  refine ⟨z, ?_, by rw [← torus_diag, ← mul_smul, ← e, mul_smul]⟩
  rw [Lat.diag, ← mul_smul, ← e, mul_smul, ← Lat.diag_zero, (upper_fix (y := algebraMap O K ∘ y) (μ := 0)).2 fun p => mem_ball_zero.2 ⟨_, rfl⟩]

theorem sum_by_ind {X : Type} {s : Finset X} (d : X → Fin n → ℤ) (h : ∀ x ∈ s, (∀ i, 0 ≤ d x i ∧ d x i ≤ 1) ∧ ∑ i, d x i = j) (f : X → ℂ) :
    ∑ x ∈ s, f x = ∑ S ∈ powersetCard j univ, ∑ x ∈ s with d x = ind S, f x := by
  rw [← sum_image (g := ind) (f := fun ν => ∑ x ∈ s with d x = ν, f x) fun S _ T _ e => by ext i; have := congrFun e i; simp only [ind] at this; grind,
    sum_fiberwise_of_maps_to]
  intro x m
  have : ind {i | d x i = 1} = d x := funext fun i => by have := (h x m).1 i; simp only [ind]; grind
  exact mem_image.2 ⟨_, mem_powersetCard_univ.2 (by zify; rw [← sum_ind, this, (h x m).2]), this⟩

theorem sum_cells (f : Lat O K n → ℂ) : ∑ B ∈ down j A, f B = ∑ S ∈ powersetCard j univ, ∑ B ∈ cell A S, f B := by
  rw [sum_by_ind (j := j) (fun B => gr B - gr A) fun B m => ?_]
  · refine sum_congr rfl fun S m => sum_congr (ext fun B => ?_) fun _ _ => rfl
    simp only [mem_filter, down, mem_between, mem_cell, sub_eq_iff_eq_add', and_assoc, and_congr_right_iff, and_iff_right_iff_imp]
    intro _ _ e
    have := sum_gr B
    simp only [e, Pi.add_apply, sum_add_distrib, sum_gr, sum_ind, mem_powersetCard_univ.1 m] at this
    omega
  · obtain ⟨p, q, e⟩ := mem_between.1 m
    exact ⟨fun i => ⟨sub_nonneg.2 (gr_anti q i), by simpa using gr_anti p i⟩, by simp [sum_gr, e]⟩

theorem card_up_low_eq_residues_pow_inversions (B : Lat O K n) (S) : #{A ∈ up #S B | low B = low A + ind S} = residues O ^ #(inversions S) := by
  let T : Finset (Fin n) := {i | i.rev ∉ S}
  have : #(inversions S) = #(inversions T) := card_bijective (fun p => ⟨(p.1.2.rev, p.1.1.rev), Fin.rev_lt_rev.2 p.2⟩)
    (Function.Involutive.bijective fun _ => by simp) (by simp [inversions, T, and_comm])
  rw [this, ← card_cell (flip K n • B.scale (-1))]
  refine card_bijective _ (MulAction.bijective (flip K n)) fun A => ?_
  have : gr (flip K n • A) = gr (flip K n • B.scale (-1)) + ind T ↔ low B = low A + ind S := by
    rw [funext_iff, funext_iff, Fin.rev_surjective.forall]
    exact forall_congr' fun i => by by_cases s : i ∈ S <;> simp [smul_scale, low, ind, T, s] <;> omega
  rw [mem_cell, this, mem_filter, mem_up, ← smul_scale, Lat.smul_le_smul, Lat.smul_le_smul, scale_scale, neg_add_cancel, scale_zero, scale_le_iff]
  simp only [and_assoc, and_congr_right_iff, and_iff_right_iff_imp]
  intro _ _ e
  have := sum_low B
  simp only [e, Pi.add_apply, sum_add_distrib, sum_low, sum_ind] at this
  omega

theorem card_down (A : Lat O K n) : #(down j A) = ∑ S ∈ powersetCard j (univ : Finset (Fin n)), (residues O : ℂ) ^ #(inversions S) := by
  simpa [card_cell] using sum_cells (A := A) (j := j) 1

end RamanujanBound.Change.Whittaker
