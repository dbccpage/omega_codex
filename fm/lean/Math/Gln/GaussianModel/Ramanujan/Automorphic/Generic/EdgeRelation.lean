import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.IntermediateLattices
import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Eigenform
import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.LatticePairOrbits
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
namespace RamanujanBound.Cusp
open RamanujanBound.Lat Finset
open scoped Classical MatrixGroups InnerProductSpace
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Finite (IsLocalRing.ResidueField O)] {n j : ℕ} {A B C D : Lat O K n} {α : Fin n → ℂ}

theorem card_out (e : B ∈ up 1 A) (m : C ∈ up (j + 1) B) :
    #{D ∈ up 1 B | ¬D.scale 1 ≤ A ∧ D ≤ C} = if C.scale 1 ≤ A then 0 else residues O ^ j := by
  split_ifs with h
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun D _ p => p.1 ((scale_le_scale.2 p.2).trans h))
  obtain ⟨ab, ba, lb⟩ := mem_up.1 e
  obtain ⟨bc, cb, lc⟩ := mem_up.1 m
  have : {D ∈ up 1 B | ¬D.scale 1 ≤ A ∧ D ≤ C} = between B C (B.level + 1) \ between B (C ⊓ A.scale (-1)) (B.level + 1) := by
    ext D
    have := fun l : D ≤ C => l.trans (scale_le_iff.1 cb)
    simp only [mem_filter, mem_sdiff, up, mem_between, le_inf_iff, scale_le_iff, Nat.cast_one]
    tauto
  have p := level_sup_add_inf C (A.scale (-1))
  have q := level_strictMono (right_lt_sup.2 (mt scale_le_iff.2 h))
  have r := level_mono (sup_le (scale_le_iff.1 cb) (scale_le_scale.2 ab))
  rw [level_scale] at p q r
  rw [this, card_sdiff_of_subset (by exact filter_subset_filter _ (Icc_subset_Icc_right inf_le_left)), card_lines bc cb lc rfl,
    card_lines (le_inf bc (scale_le_iff.1 ba)) ((scale_le_scale.2 inf_le_left).trans cb) (d := j) (by omega) rfl, sum_range_succ]
  omega

theorem card_in (m : C ∈ up j B) (e : D ∈ up 1 B) :
    #{A ∈ down 1 B | ¬D.scale 1 ≤ A ∧ C.scale 1 ≤ A} = if D ≤ C then 0 else residues O ^ (n - j - 1) := by
  split_ifs with h
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun A _ p => p.1 ((scale_le_scale.2 h).trans p.2))
  obtain ⟨bd, db, ld⟩ := mem_up.1 e
  obtain ⟨bc, cb, lc⟩ := mem_up.1 m
  have : {A ∈ down 1 B | ¬D.scale 1 ≤ A ∧ C.scale 1 ≤ A} = between (C.scale 1) B (B.level - 1) \ between ((D ⊔ C).scale 1) B (B.level - 1) := by
    ext A
    have := fun l : C.scale 1 ≤ A => (scale_le_scale.2 bc).trans l
    simp only [mem_filter, mem_sdiff, down, mem_between, scale_sup, sup_le_iff, Nat.cast_one]
    tauto
  have s : (D ⊔ C).scale 1 ≤ B := scale_sup.trans_le (sup_le db cb)
  have p := level_sup_add_inf D C
  have q := level_strictMono (inf_lt_left.2 h)
  have r := level_mono (le_inf bd bc)
  have t := level_mono s
  rw [level_scale] at t
  rw [this, card_sdiff_of_subset (by exact filter_subset_filter _ (Icc_subset_Icc_left (scale_le_scale.2 le_sup_right))),
    card_hyperplanes cb (scale_le_scale.2 bc) (d := n - j - 1 + 1) (by rw [level_scale]; omega) rfl,
    card_hyperplanes s (scale_le_scale.2 (bc.trans le_sup_right)) (d := n - j - 1) (by rw [level_scale]; omega) rfl, sum_range_succ]
  omega

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {f : Lat O K n → V}

def edgeSum (f : Lat O K n → V) (j : ℕ) (A B : Lat O K n) : V := ∑ C ∈ up j B with C.scale 1 ≤ A, f C

theorem edgeSum_out (e : D ∈ up 1 B) : edgeSum f j B D = ∑ C ∈ up (j + 1) B with D ≤ C, f C := by
  refine sum_congr (Finset.ext fun C => ?_) fun _ _ => rfl
  obtain ⟨bd, -, l⟩ := mem_up.1 e
  simp only [mem_filter, mem_up]
  exact ⟨fun ⟨⟨p, _, r⟩, s⟩ => ⟨⟨bd.trans p, s, by omega⟩, p⟩, fun ⟨⟨_, q, r⟩, s⟩ => ⟨⟨s, q.trans bd, by omega⟩, q⟩⟩

theorem sum_edgeSum_card {s : Finset (Lat O K n)} (h : s ⊆ up 1 B) :
    ∑ D ∈ s, edgeSum f j B D = ∑ C ∈ up (j + 1) B, #{D ∈ s | D ≤ C} • f C := by
  rw [sum_congr rfl fun D m => edgeSum_out (h m)]
  simp only [← sum_const, sum_filter]
  exact sum_comm

theorem sum_edgeSum (h : IsEigen α f) :
    ∑ D ∈ up 1 B, edgeSum f j B D = ((∑ i ∈ range (j + 1), (residues O : ℂ) ^ i) * heckeValue (residues O) α (j + 1)) • f B := by
  rw [sum_edgeSum_card subset_rfl, mul_smul, ← h, smul_sum]
  refine sum_congr rfl fun C m => ?_
  obtain ⟨bc, cb, lc⟩ := mem_up.1 m
  have : {D ∈ up 1 B | D ≤ C} = between B C (B.level + 1) := by
    ext D
    have := fun l : D ≤ C => l.trans (scale_le_iff.1 cb)
    simp only [mem_filter, up, mem_between, Nat.cast_one]
    tauto
  rw [this, card_lines bc cb lc rfl]
  norm_cast

theorem sum_straight (h : IsEigen α f) (e : B ∈ up 1 A) : ∑ D ∈ up 1 B with ¬D.scale 1 ≤ A, edgeSum f j B D =
    (residues O : ℂ) ^ j • (heckeValue (residues O) α (j + 1) • f B - edgeSum f (j + 1) A B) := by
  rw [sum_edgeSum_card (filter_subset ..), ← h, edgeSum, sum_filter, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun C m => ?_
  rw [filter_filter, card_out e m]
  split_ifs <;> simp [← Nat.cast_smul_eq_nsmul ℂ]

theorem edgeSum_zero (e : B ∈ up 1 A) : edgeSum f 0 A B = f B := by simp [edgeSum, sum_filter, (mem_up.1 e).2.1]

def edgeCoeff (q n : ℕ) (a : ℂ) (j : ℕ) : ℂ := (-a⁻¹) ^ j / (√(q : ℝ) : ℝ) ^ (j * (n - j))

@[simp] theorem edgeCoeff_zero {q a} : edgeCoeff q n a 0 = 1 := by simp [edgeCoeff]

def edgeVector (f : Lat O K n → V) (a : ℂ) (A B : Lat O K n) : V := ∑ j ∈ range n, edgeCoeff (residues O) n a j • edgeSum f j A B

theorem exists_step {q : ℕ} (pos : 0 < q) {a : ℂ} (ne : a ≠ 0) :
    ∃ l ≠ 0, ∀ j ∈ range n, edgeCoeff q n a j * (q : ℂ) ^ j = -l * edgeCoeff q n a (j + 1) := by
  have s : ((√(q : ℝ) : ℝ) : ℂ) ≠ 0 := by simpa using pos.ne'
  have e : (q : ℂ) = (√(q : ℝ) : ℝ) ^ 2 := by norm_cast; simp
  refine ⟨(√(q : ℝ) : ℝ) ^ (n - 1) * a, by positivity, fun j m => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 m)
  rw [edgeCoeff, edgeCoeff, e, show j + k + 1 - j = k + 1 by omega, show j + k + 1 - (j + 1) = k by omega, Nat.add_sub_cancel, pow_succ _ j]
  field_simp
  ring

theorem sum_edgeCoeff {q : ℕ} (pos : 0 < q) {a x : ℂ} {i} (ne : a ≠ 0) (e : x * α i = a) :
    ∑ j ∈ range n, x ^ (j + 1) * (edgeCoeff q n a (j + 1) * heckeValue q α (j + 1)) = -1 := by
  have s : ((√(q : ℝ) : ℝ) : ℂ) ≠ 0 := by simpa using pos.ne'
  have := (sum_esym α (x * -a⁻¹)).trans (prod_eq_zero (mem_univ i) (by rw [mul_right_comm, e]; simp [ne]))
  rw [sum_range_succ', add_eq_zero_iff_eq_neg] at this
  refine (sum_congr rfl fun j _ => ?_).trans (this.trans (by simp [esym]))
  rw [edgeCoeff, heckeValue, mul_pow]
  field_simp

theorem edgeVector_eigen (h : IsEigen α f) {i} (ne : α i ≠ 0) : ∃ l : ℂ, l ≠ 0 ∧ ∀ A B, B ∈ up 1 A →
    ∑ D ∈ up 1 B with ¬D.scale 1 ≤ A, edgeVector f (α i) B D = l • edgeVector f (α i) A B := by
  obtain ⟨l, z, step⟩ := exists_step (n := n) (one_lt_residues O).le ne
  refine ⟨l, z, fun A B e => ?_⟩
  have root := sum_edgeCoeff (one_lt_residues O).le ne (one_mul _)
  have shift := (sum_range_succ (fun j => edgeCoeff (residues O) n (α i) j • edgeSum f j A B) n).symm.trans (sum_range_succ' ..)
  rw [edgeSum_out (j := n) e, up_of_lt n.lt_succ_self, edgeSum_zero e] at shift
  simp only [one_pow, one_mul, filter_empty, sum_empty, smul_zero, add_zero] at root shift
  simp only [edgeVector]
  rw [sum_comm, shift, sum_congr rfl fun j m => by rw [← smul_sum, sum_straight h e, smul_smul, step j m, mul_smul, smul_sub, smul_smul],
    ← smul_sum, sum_sub_distrib, ← sum_smul, root, edgeCoeff_zero]
  module

theorem sum_edgeVector (h : IsEigen α f) {i k} (ne : α i ≠ 0) (e : α k = residues O * α i) : ∑ D ∈ up 1 B, edgeVector f (α i) B D = 0 := by
  have lt := one_lt_residues O
  have z : (residues O : ℂ) ≠ 0 := by norm_cast; omega
  obtain ⟨l, -, step⟩ := exists_step (n := n) lt.le ne
  have root := congr(-l * residues O * ($(sum_edgeCoeff lt.le ne (one_mul _)) - $(sum_edgeCoeff lt.le ne ((inv_mul_eq_iff_eq_mul₀ z).2 e))))
  rw [sub_self, mul_zero, ← sum_sub_distrib, mul_sum] at root
  simp only [edgeVector]
  rw [sum_comm]
  simp only [← smul_sum, sum_edgeSum h, smul_smul, ← sum_smul]
  refine smul_eq_zero_of_left (eq_zero_of_ne_zero_of_mul_right_eq_zero (x := (residues O : ℂ) - 1) (sub_ne_zero.2 (mod_cast lt.ne')) ?_) _
  refine (sum_mul ..).trans ((sum_congr rfl fun j m => ?_).trans root)
  have g := geom_sum_mul (residues O : ℂ) (j + 1)
  rw [eq_div_of_mul_eq (pow_ne_zero _ z) (step j m), mul_assoc, mul_right_comm (∑ _ ∈ _, _), g, inv_pow]
  field_simp
  ring

end

theorem edgeVector_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f : Lat O K n → H} (h : IsEigen α f)
    (inv : ∀ (γ : SL(n, K)) A B, ⟪f (γ • A), f (γ • B)⟫_ℂ = ⟪f A, f B⟫_ℂ) {i k} (ne : α i ≠ 0) (e : α k = residues O * α i)
    (m : B ∈ up 1 A) : edgeVector f (α i) A B = 0 := by
  obtain ⟨l, z, eigen⟩ := edgeVector_eigen h ne
  have total B := sum_edgeVector (B := B) h ne e
  have same {j A A' B} (m : B ∈ up 1 A) (m' : B ∈ up 1 A') :
      ⟪edgeSum f j A' B, edgeVector f (α i) A' B⟫_ℂ = ⟪edgeSum f j A B, edgeVector f (α i) A B⟫_ℂ := by
    obtain ⟨γ, rfl, fixed⟩ := exists_sl_pair m m' (by rw [mem_up] at m m'; omega)
    have (j : ℕ) : edgeSum f j (γ • A) (γ • B) = edgeSum (fun C => f (γ • C)) j A B :=
      (sum_equiv (MulAction.toPerm γ) (by simp [sl_smul, ← smul_scale]) fun _ _ => rfl).symm
    rw [fixed] at this
    simp only [edgeVector, this]
    simp only [edgeSum, sum_inner, inner_sum, inner_smul_right, inv]
  have expand : ∀ x, ⟪edgeVector f (α i) A B, x⟫_ℂ = _ := fun x => sum_inner ..
  generalize edgeVector f (α i) = F at *
  let X j B := ∑ C ∈ up j B, ∑ D ∈ up 1 B with D ≤ C, ⟪f C, F B D⟫_ℂ
  have back {j A B} (x : X j B = 0) (m : B ∈ up 1 A) : ⟪edgeSum f j A B, F A B⟫_ℂ = 0 := by
    have : ∑ A ∈ down 1 B, l * ⟪edgeSum f j A B, F A B⟫_ℂ = -(residues O : ℂ) ^ (n - j - 1) * X j B := calc
      _ = ∑ A ∈ down 1 B, ∑ C ∈ up j B, ∑ D ∈ up 1 B, if ¬D.scale 1 ≤ A ∧ C.scale 1 ≤ A then ⟪f C, F B D⟫_ℂ else 0 :=
        sum_congr rfl fun A m => by
          rw [← inner_smul_right, ← eigen A B (mem_down.1 m), edgeSum, sum_inner, sum_filter]
          exact sum_congr rfl fun C _ => by rw [inner_sum, sum_filter]; split_ifs <;> simp [*]
      _ = _ := sum_comm.trans <| (sum_congr rfl fun C m => by
          have := congr((residues O : ℂ) ^ (n - j - 1) * ⟪f C, $(total B)⟫_ℂ)
          rw [inner_zero_right, mul_zero, inner_sum, mul_sum] at this
          rw [sum_comm, ← sub_eq_zero, sum_filter, mul_sum, ← sum_sub_distrib]
          refine (sum_congr rfl fun D e => ?_).trans this
          rw [← sum_filter, sum_const, card_in m e]
          split_ifs <;> simp).trans (mul_sum ..).symm
    rw [sum_congr rfl fun A' m' => congrArg (l * ·) (same m (mem_down.1 m')), x] at this
    simpa [z, ne_empty_of_mem (mem_down.2 m)] using this
  have zero (j) : ∀ B, X j B = 0 := by
    induction j with
    | zero =>
      refine fun B => sum_eq_zero fun C c => sum_eq_zero fun D d => ?_
      rw [mem_filter, mem_up] at d
      have := level_mono d.2
      have := mem_up.1 c
      omega
    | succ j ih =>
      refine fun B => .trans ?_ (sum_eq_zero fun D => back (A := B) (ih D))
      rw [sum_congr rfl fun D m => by rw [edgeSum_out m, sum_inner]]
      simp only [X, sum_filter]
      exact sum_comm
  exact inner_self_eq_zero.1 ((expand _).trans (sum_eq_zero fun j _ => by rw [inner_smul_left, back (zero j B) m, mul_zero]))

end RamanujanBound.Cusp
