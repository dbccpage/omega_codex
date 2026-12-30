import Gln.GaussianModel.Ramanujan.Automorphic.AdelicGroups
import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Level

noncomputable section
namespace RamanujanBound.Cusp
open RamanujanBound.Statement Matrix
variable {n : ℕ} {k : Fin n}

section
variable {R S : Type} [CommRing R] [CommRing S]

def cut (k : Fin n) (x : Fin n → R) (i : Fin n) : R := if i < k then x i else 0

def column (k : Fin n) (x : Fin n → R) : GL (Fin n) R := unipotent k fun i j => if j = k then x i else 0

theorem column_val (x : Fin n → R) : (column k x).1 = 1 + vecMulVec (cut k x) (Pi.single k 1) := by
  ext i j
  by_cases h : j = k <;> simp [column, unipotent_apply, one_apply, vecMulVec_apply, cut, h]

theorem column_add (x y : Fin n → R) : column k (x + y) = column k x * column k y := by
  simp only [column, ← unipotent_add, Pi.add_def, ite_add_zero]

theorem map_column (f : R →+* S) (x : Fin n → R) : GeneralLinearGroup.map f (column k x) = column k fun i => f (x i) := by
  simp only [column, map_unipotent, apply_ite f, map_zero]

theorem column_smul (x y : Fin n → R) : column k x • y = y + y k • cut k x := by
  change (column k x).1 *ᵥ y = _
  ext i
  simp [column_val, add_mulVec, vecMulVec_mulVec, mul_comm]

theorem det_column (x : Fin n → R) : (column k x).1.det = 1 := by
  rw [column_val, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp [cut]

theorem mul_column {h : GL (Fin n) R} {Y} (e : h.1 = 1 + Y) (z : ∀ i j, k ≤ i → Y i j = 0) (x) :
    h * column k x = column k (x + Y *ᵥ cut k x) * h := by
  have p : cut k (x + Y *ᵥ cut k x) = cut k x + Y *ᵥ cut k x := funext fun i => by
    obtain l | l := lt_or_ge i k <;> simp [cut, mulVec, dotProduct, l, z, not_lt.2]
  have q : Pi.single k 1 ᵥ* Y = 0 := funext fun j => by simp [z]
  refine Units.ext ?_
  simp only [Units.val_mul, column_val, e, p, add_mul, mul_add, one_mul, mul_one, mul_vecMulVec, vecMulVec_mul, q, add_vecMulVec, vecMulVec_zero]
  abel

end

open RamanujanBound.Lat
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]

theorem mem_column_smul {A : Lat O K n} {x y : Fin n → K} : y ∈ (column k x • A).sub ↔ ∃ z ∈ A.sub, z + z k • cut k x = y := by
  simp only [← column_smul]; rfl

theorem level_column {A : Lat O K n} {x : Fin n → K} : (column k x • A).level = A.level := by
  obtain ⟨γ, e⟩ : ∃ γ : SpecialLinearGroup (Fin n) K, γ.toGL = column k x := ⟨⟨_, det_column x⟩, Units.ext rfl⟩
  rw [← e, ← sl_smul, level_sl_smul]

theorem exists_generator (A : Lat O K n) (k : Fin n) : ∃ y ∈ A.sub, y k ≠ 0 ∧ ∀ x ∈ A.sub, ∃ c : O, x k = c • y k := by
  have : A.sub.map (LinearMap.proj k) ≠ ⊥ := fun z => by
    have : Submodule.span K (A.sub : Set (Fin n → K)) ≤ LinearMap.ker (LinearMap.proj k) := Submodule.span_le.2 fun x m => z.le ⟨x, m, rfl⟩
    simpa using @this 1 (by simp [A.isLattice.span_eq_top])
  obtain ⟨t, e⟩ := (FractionalIdeal.isPrincipal (R := O) (K := K)
    ⟨A.sub.map (LinearMap.proj k), FractionalIdeal.isFractional_of_fg (A.isLattice.fg.map _)⟩).principal
  have e : A.sub.map (LinearMap.proj k) = _ := e
  obtain ⟨y, m, rfl⟩ := e.ge (Submodule.mem_span_singleton_self t)
  exact ⟨y, m, by simpa [e] using this, fun x m => (Submodule.mem_span_singleton.1 (e.le ⟨x, m, rfl⟩)).imp fun _ => .symm⟩

theorem exists_diag {P : Lat O K n → Prop} (step : ∀ k (x : Fin n → K) A, P A → P (column k x • A)) {A} (h : P A) : ∃ μ, P (Lat.diag O K μ) := by
  have (k) (l : k ≤ n) : ∃ A, P A ∧ ∀ i : Fin n, k ≤ i → ∀ x ∈ A.sub, Pi.single i (x i) ∈ A.sub := by
    induction l using Nat.decreasingInduction with
    | self => exact ⟨A, h, fun i l => absurd i.2 l.not_gt⟩
    | of_succ k l ih =>
      lift k to Fin n using l
      obtain ⟨A, h, s⟩ := ih
      obtain ⟨y, m, ne, gen⟩ := exists_generator A k
      refine ⟨_, step k (-(y k)⁻¹ • y) A h, ?_⟩
      simp only [mem_column_smul]
      rintro i l _ ⟨x, m', rfl⟩
      obtain rfl | l := (Fin.le_def.2 l).eq_or_lt
      · obtain ⟨c, e⟩ := gen x m'
        refine ⟨_, A.sub.smul_mem c (sub_mem m (sum_mem fun j (p : j ∈ Finset.Ioi k) => s j (Finset.mem_Ioi.1 p) y m)), funext fun j => ?_⟩
        obtain l | rfl | l := lt_trichotomy j k
        · simp [cut, Finset.sum_pi_single, l, l.ne, l.not_gt, ne]
        · simp [cut, Finset.sum_pi_single, e]
        · simp [cut, Finset.sum_pi_single, l, l.ne', l.not_gt]
      · exact ⟨_, s i l x m', by simp [cut, l.ne, l.not_gt]⟩
  obtain ⟨A, h, s⟩ := this 0 n.zero_le
  choose y m ne gen using exists_generator A
  choose u μ e using fun i => exists_unit_mul O (.mk0 _ (ne i))
  refine ⟨μ, (Lat.ext ?_ : Lat.diag O K μ = A) ▸ h⟩
  rw [← torus_unit_smul u, Lat.diag, ← mul_smul, ← map_mul, sub_smul_std]
  have : (torus fun i => Units.mk0 _ (ne i)).1.col = fun i => Pi.single i (y i i) := funext fun i => by simp [torus_val]
  simp only [Pi.mul_def, ← e, this]
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => s i (Nat.zero_le _) _ (m i))) fun x m => ?_
  choose c e using fun i => gen i x m
  exact (Submodule.mem_span_range_iff_exists_fun O).2 ⟨c, by simp only [← Pi.single_smul, ← e, Finset.univ_sum_single]⟩

theorem exists_extreme [Finite (IsLocalRing.ResidueField O)] {w : Lat O K (n + 1) → ℂ} (ne : w ≠ 0)
    (h : ∀ k : Fin n, ∃ χ : K → Circle, χ ≠ 1 ∧ ∀ x A, w (column k.succ x • A) = χ (x k.castSucc) * w A) :
    ∃ A B, B ∈ up 1 A ∧ w B ≠ 0 ∧ ∀ C : Lat O K (n + 1), C.scale 1 ≤ A → B.level < C.level → w C = 0 := by
  choose χ nt h using h
  have keep (k) (x : Fin (n + 1) → K) (A) (p : w A ≠ 0) : w (column k x • A) ≠ 0 := by
    cases k using Fin.cases with
    | zero => rwa [show column 0 x = 1 by ext; simp [column_val, vecMulVec_apply, cut], one_smul]
    | succ k => simpa [h]
  have gap (k : Fin n) : ∃ c, ∀ μ, w (Lat.diag O K μ) ≠ 0 → μ k.succ + c ≤ μ k.castSucc := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (nt k)
    obtain ⟨c, u, e⟩ : ∃ (c : ℤ) (u : O), t = algebraMap O K u * (unifUnit O K ^ c).1 := by
      by_cases z : t = 0
      · exact ⟨0, 0, by simpa⟩
      · exact let ⟨u, c, e⟩ := exists_unit_mul O (.mk0 t z); ⟨c, u, congrArg Units.val e⟩
    refine ⟨c, fun μ p => not_lt.1 fun l => ht (Circle.coe_eq_one.1 ((mul_eq_right₀ p).1 ?_))⟩
    suffices column k.succ (Pi.single k.castSucc t) • Lat.diag O K μ = Lat.diag O K μ by simpa [h] using congrArg w this
    refine eq_of_level_le (fun y q => ?_) level_column.ge
    obtain ⟨x, m, rfl⟩ := mem_column_smul.1 q
    refine add_mem m (mem_diag.2 fun i => ?_)
    obtain rfl | ne := eq_or_ne i k.castSucc
    · convert mul_mem (mul_mem (mem_diag.1 m k.succ) ⟨u, rfl⟩) (zpow_mem_range.2 (sub_nonneg.2 l.le)) using 1
      simp [cut, e, _root_.zpow_sub, _root_.zpow_add]
      field_simp
    · simp [cut, ne]
  obtain ⟨A, p⟩ := Function.ne_iff.1 ne
  obtain ⟨ν, p⟩ := exists_diag keep p
  let P (C : Lat O K (n + 1)) := w C ≠ 0 ∧ ∀ x ∈ C.sub, (unifUnit O K ^ (-ν (.last n))).1 * x (.last n) ∈ (algebraMap O K).range
  have normal {C} (p : P C) : ∃ μ, w (Lat.diag O K μ) ≠ 0 ∧ ν (.last n) ≤ μ (.last n) ∧ (Lat.diag O K μ).level = C.level := by
    obtain ⟨μ, p, e⟩ := exists_diag (P := fun D => P D ∧ D.level = C.level) (fun k x D p => ⟨⟨keep k x D p.1.1, by
      intro y q
      obtain ⟨y, m, rfl⟩ := mem_column_smul.1 q
      simpa [cut, k.le_last.not_gt] using p.1.2 y m⟩, level_column.trans p.2⟩) ⟨p, rfl⟩
    have := p.2 (fun i => (unifUnit O K ^ μ i).1) (mem_diag.2 fun i => by rw [← Units.val_mul, ← _root_.zpow_add, zpow_mem_range]; omega)
    rw [← Units.val_mul, ← _root_.zpow_add, zpow_mem_range] at this
    exact ⟨μ, p.1, by omega, e⟩
  have low (i) : ∃ c, ∀ μ, w (Lat.diag O K μ) ≠ 0 → ν (.last n) ≤ μ (.last n) → c ≤ μ i := by
    induction i using Fin.reverseInduction with
    | last => exact ⟨_, fun _ _ l => l⟩
    | cast k ih => exact let ⟨c, h⟩ := ih; let ⟨d, g⟩ := gap k; ⟨c + d, fun μ p l => by linarith [h μ p l, g μ p]⟩
  choose c low using low
  obtain ⟨_, ⟨B, b, rfl⟩, max⟩ := Int.exists_greatest_of_bdd (P := fun l => ∃ C, P C ∧ C.level = l) ⟨-∑ i, c i, by
    rintro _ ⟨C, p, rfl⟩
    obtain ⟨μ, p, l, e⟩ := normal p
    simpa [← e] using Finset.sum_le_sum fun i _ => low i μ p l⟩ ⟨_, _, ⟨p, fun x m => mem_diag.1 m _⟩, rfl⟩
  obtain ⟨μ, p, l, e⟩ := normal b
  refine ⟨Lat.diag O K fun i => μ i + if i = .last n then 1 else 0, _, ?_, p, fun C s lt => by_contra fun z =>
    (e ▸ lt).not_ge (max _ ⟨C, ⟨z, fun x m => ?_⟩, rfl⟩)⟩
  · simp [mem_up, scale_diag, Pi.le_def, Finset.sum_add_distrib]; grind
  · rw [scale_le_iff, scale_diag] at s
    convert mul_mem (zpow_mem_range.2 (sub_nonneg.2 l)) (mem_diag.1 (s m) (.last n)) using 1
    rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
    congr 3
    simp; omega

end RamanujanBound.Cusp
