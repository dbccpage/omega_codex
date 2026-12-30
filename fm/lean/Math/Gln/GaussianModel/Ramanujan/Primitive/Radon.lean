import Gln.GaussianModel.Ramanujan.Primitive.CyclicLatticeQuotients

noncomputable section

namespace RamanujanBound.Primitive

open Finset RamanujanBound.Lat
open scoped Classical

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Finite (IsLocalRing.ResidueField O)] {n j : ℕ} {A B W : Lat O K n} {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem mem_down_iff : W ∈ down j A ↔ A.scale 1 ≤ W ∧ W ≤ A ∧ W.level = A.level - j := mem_between

theorem down_nonempty (h : j ≤ n) (A : Lat O K n) : (down j A).Nonempty := card_pos.1 (card_down_eq_qBinom.trans_gt (qBinom_pos _ h))

def boundary (D : Lat O K n → Lat O K n → M) (a b : ℂ) (W A : Lat O K n) : M :=
  a • ∑ B ∈ down 1 A with W ≤ B, D B A + b • ∑ A' ∈ up 1 A with A'.scale 1 ≤ W, D A A'

def outside (F : Lat O K n → M) (W A : Lat O K n) : M := ∑ A' ∈ up 1 A with ¬A'.scale 1 ≤ W, F A'

theorem card_through (m : W ∈ down j A) : #{B ∈ down 1 A | W ≤ B} = ∑ i ∈ range j, residues O ^ i := by
  obtain ⟨s, l, e⟩ := mem_down_iff.1 m
  rw [← card_hyperplanes l s (d := j) (by omega) rfl]
  congr 1; ext; simp only [mem_filter, mem_down_iff, mem_between]; grind

theorem sum_outside (F : Lat O K n → M) (m : W ∈ down (j + 1) A) :
    ∑ B ∈ down 1 A with W ≤ B, outside F B A = residues O ^ j • outside F W A := by
  unfold outside
  rw [sum_comm' (t' := {A' ∈ up 1 A | ¬A'.scale 1 ≤ W}) (s' := fun A' => {B ∈ {B ∈ down 1 A | W ≤ B} | ¬A'.scale 1 ≤ B}), smul_sum]
  swap
  · intro B A'; simp only [mem_filter]; grind
  refine sum_congr rfl fun A' m' => ?_
  obtain ⟨u, out⟩ := mem_filter.1 m'
  obtain ⟨s, l, e⟩ := mem_down_iff.1 m
  obtain ⟨l', s', e'⟩ := mem_up.1 u
  have w : W ⊔ A'.scale 1 ∈ down j A := by
    have a := level_strictMono (left_lt_sup.2 out)
    have b := level_sup_add_inf W (A'.scale 1)
    have c := level_mono (le_inf s (scale_le_scale.2 l'))
    simp only [level_scale] at b c
    exact mem_down_iff.2 ⟨s.trans le_sup_left, sup_le l s', by omega⟩
  have := card_filter_add_card_filter_not (s := {B ∈ down 1 A | W ≤ B}) (A'.scale 1 ≤ ·)
  rw [card_through m, filter_filter, filter_congr fun _ _ => sup_le_iff.symm, card_through w, sum_range_succ, add_right_inj] at this
  rw [sum_const, this]

theorem sum_through (t : Lat O K n → M) (C : Lat O K n) : ∑ W ∈ down j A with W ≤ C, ∑ B ∈ down 1 A with W ≤ B, t B =
    ∑ B ∈ down 1 A, #(between (A.scale 1) (C ⊓ B) (A.level - j)) • t B := by
  simp only [← sum_const]
  refine sum_comm' fun W B => ?_
  simp only [mem_filter, mem_down_iff, mem_between, le_inf_iff]; grind

theorem exists_sum_boundary (D : Lat O K n → Lat O K n → M) (a b : ℂ) (j : ℕ) : ∃ x y : ℂ, ∀ A : Lat O K n,
    ∑ W ∈ down j A, boundary D a b W A = x • ∑ B ∈ down 1 A, D B A + y • ∑ A' ∈ up 1 A, D A A' := by
  have count (l : ℤ) : ∃ N, ∀ A B : Lat O K n, A ≤ B → B.scale 1 ≤ A → B.level + 1 = A.level + n → #(between A B (A.level + l)) = N := by
    rcases lt_or_ge l 0 with h | h
    · exact ⟨0, fun A B _ _ _ => by rw [between_eq_empty (by omega)]; rfl⟩
    · exact ⟨_, fun A B l' s e => card_between_eq_qBinom l' s (d := n - 1) (j := l.toNat) (by have := level_mono l'; omega) (by omega)⟩
  obtain ⟨x, hx⟩ := count (n - j)
  obtain ⟨y, hy⟩ := count (n - 1 - j)
  refine ⟨a * x, b * y, fun A => ?_⟩
  simp only [boundary, sum_add_distrib, ← smul_sum, mul_smul, sum_filter, Nat.cast_smul_eq_nsmul]
  congr 2 <;> rw [sum_comm, smul_sum] <;> refine sum_congr rfl fun B m => ?_ <;> rw [← sum_filter, sum_const]
  · obtain ⟨s, l, e⟩ := mem_down_iff.1 m
    rw [← hx _ _ s (scale_le_scale.2 l) (by simp [e])]
    congr 2; ext; simp only [mem_filter, mem_down_iff, mem_between, level_scale]; grind
  · obtain ⟨l, s, e⟩ := mem_up.1 m
    have l : A.scale 1 ≤ B.scale 1 := scale_le_scale.2 l
    rw [← hy _ _ s l (by simp [e])]
    congr 2; ext; simp only [mem_filter, mem_down_iff, mem_between, level_scale]; grind

theorem eq_zero_of_nsmul {N : ℕ} (h : 0 < N) {x : M} (e : N • x = 0) : x = 0 := by
  simpa [← Nat.cast_smul_eq_nsmul ℂ, h.ne'] using e

theorem radon {t : Lat O K n → M} (hj : j + 1 < n) (e : ∀ W ∈ down (j + 1) A, ∑ B ∈ down 1 A with W ≤ B, t B = 0) (m : B ∈ down 1 A) :
    t B = 0 := by
  obtain ⟨d, hd⟩ := Nat.le.dest hj
  have key (C) := (sum_through t C).symm.trans (sum_eq_zero fun W m => e W (mem_filter.1 m).1)
  have count {C} {i k : ℕ} (m : C ∈ down i A) (h : i + k = n) :
      #(between (A.scale 1) C (A.level - (j + 1 : ℕ))) = qBinom (residues O) k (d + 1) := by
    obtain ⟨s, l, e⟩ := mem_down_iff.1 m
    exact card_between_eq_qBinom s (scale_le_scale.2 l) (by simp; omega) (by simp; omega)
  have total : ∑ B ∈ down 1 A, t B = 0 := eq_zero_of_nsmul (qBinom_pos (residues O) (n := d + j + 1) (k := d + 1) (by omega)) <| by
    rw [← key A, smul_sum]
    exact sum_congr rfl fun C m => by rw [inf_eq_right.2 (mem_down_iff.1 m).2.1, count m (k := d + j + 1) (by omega)]
  have other (C) (m' : C ∈ (down 1 A).erase B) : B ⊓ C ∈ down 2 A := by
    obtain ⟨s, l, e⟩ := mem_down_iff.1 m
    obtain ⟨s', l', e'⟩ := mem_down_iff.1 (mem_of_mem_erase m')
    have := level_strictMono (left_lt_sup.2 fun h : C ≤ B => ne_of_mem_erase m' (eq_of_level_le h (by omega)))
    have := level_sup_add_inf B C
    have := level_mono (sup_le l l')
    exact mem_down_iff.2 ⟨le_inf s s', inf_le_left.trans l, by omega⟩
  have := key B
  rw [← add_sum_erase _ _ m] at this total
  rw [inf_idem, count m (k := d + j + 1) (by omega), sum_congr rfl fun C m => by rw [count (other C m) (k := d + j) (by omega)],
    ← smul_sum, qBinom_succ', add_smul, add_assoc, ← smul_add, total, smul_zero, add_zero] at this
  exact eq_zero_of_nsmul (mul_pos (pow_pos (zero_lt_one.trans (one_lt_residues O)) _) (qBinom_pos _ (by omega))) this

theorem exists_eq_add_outside {D : Lat O K n → Lat O K n → M} {a b : ℂ} {z : M} (hj : j + 1 < n) (ha : a ≠ 0)
    (e : ∀ W ∈ down (j + 1) A, boundary D a b W A = z) :
    ∃ s, ∀ B ∈ down 1 A, D B A = s + (b / (a * residues O ^ j) : ℂ) • outside (D A) B A := by
  have q := Nat.ne_zero_of_lt (one_lt_residues O)
  obtain ⟨N, ne, hN⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∑ i ∈ range (j + 1), residues O ^ i = N := ⟨_, by simp [sum_range_succ'], rfl⟩
  refine ⟨(a * N : ℂ)⁻¹ • (z - b • ∑ A' ∈ up 1 A, D A A'), fun B m => sub_eq_zero.1 ?_⟩
  refine radon (t := fun B => D B A - (_ + (_ : ℂ) • outside (D A) B A)) hj (fun W m => ?_) m
  rw [sum_sub_distrib, sum_add_distrib, ← smul_sum (f := fun B => outside _ B A), sum_outside _ m, sum_const, card_through m, hN, ← e W m,
    ← sum_filter_add_sum_filter_not (up 1 A) (·.scale 1 ≤ W), boundary, outside]
  match_scalars <;> field_simp <;> ring

end RamanujanBound.Primitive
