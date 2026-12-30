import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.Pieri
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.LatticeBlocks

noncomputable section
namespace RamanujanBound.Change.Whittaker
open RamanujanBound.Lat Finset IsLocalRing Constant
open scoped Classical
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  {a b i k : ℕ} {L : Lat O K (a + b)} {A : Lat O K a} {B : Lat O K b} {m m' : GL (Fin a) K × GL (Fin b) K}

theorem levi_congr (p : m.1 • std O K a = m'.1 • std O K a) (q : m.2 • std O K b = m'.2 • std O K b) : levi m • std O K (a + b) = levi m' • std O K (a + b) :=
  smul_left_cancel (radical (0 : Fin a × Fin b → K)) (ext_append fun _ _ => by rw [mem_glued, mem_glued, p, q])

variable [Finite (ResidueField O)]

def fibre (A : Lat O K a) (B : Lat O K b) : Finset (Lat O K (a + b)) := {L ∈ Icc ((std O K _).scale 1) (std O K _) | part L = A ∧ quot L = B}

theorem blocks_le (h : L ∈ Icc ((std O K _).scale 1) (std O K _)) :
    part L ∈ Icc ((std O K _).scale 1) (std O K _) ∧ quot L ∈ Icc ((std O K _).scale 1) (std O K _) := by
  simp only [mem_Icc, ← Lat.diag_zero, scale_diag, Lat.le_def, SetLike.le_def, mem_diag', mem_part, mem_quot, Fin.forall_fin_add] at h ⊢
  exact ⟨⟨fun u m => h.1 (by simpa using m), fun u m => by simpa using h.2 m⟩, fun v m => ⟨0, h.1 (by simpa using m)⟩, fun v ⟨u, m⟩ => by simpa using (h.2 m).2⟩

theorem card_fibre (p : A ∈ down i (std O K a)) (q : B ∈ down k (std O K b)) : #(fibre A B) = residues O ^ (i * (b - k)) := by
  have const {A' B'} (p' : A' ∈ down i (std O K a)) (q' : B' ∈ down k (std O K b)) : #(fibre A B) = #(fibre A' B') := by
    obtain ⟨g, rfl, e⟩ := exists_smul_pair (mem_down.1 p) (mem_down.1 p')
    obtain ⟨h, rfl, f⟩ := exists_smul_pair (mem_down.1 q) (mem_down.1 q')
    have : levi (g, h) • std O K (a + b) = std O K _ := (levi_congr (m' := 1) (by simpa) (by simpa)).trans (by simp)
    refine card_bijective _ (MulAction.bijective (levi (g, h))) fun L => ?_
    conv_rhs => rw [fibre, ← this, ← smul_scale]
    simp [fibre]
  have li := le_of_mem_up (mem_down.1 p)
  have lk := le_of_mem_up (mem_down.1 q)
  obtain ⟨S, -, rfl⟩ := exists_subset_card_eq (li.trans (card_fin a).ge)
  obtain ⟨T, -, rfl⟩ := exists_subset_card_eq (lk.trans (card_fin b).ge)
  obtain ⟨U, l, r⟩ : ∃ U : Finset (Fin (a + b)), (∀ i, ind U (.castAdd b i) = ind S i) ∧ ∀ i, ind U (.natAdd a i) = ind T i :=
    ⟨univ.filter (Fin.append (· ∈ S) (· ∈ T)), by simp [ind]⟩
  have mem (L) : L ∈ cell (std O K _) U ↔ L ∈ Icc ((std O K _).scale 1) (std O K _) ∧ part L ∈ cell (std O K a) S ∧ quot L ∈ cell (std O K b) T := by
    have := blocks_le (L := L)
    simp only [mem_cell, mem_Icc, gr_std, zero_add, funext_iff, Fin.forall_fin_add, l, r, gr_part, gr_quot] at this ⊢
    tauto
  have sub {n S} {A : Lat O K n} (m : A ∈ cell (std O K n) S) : A ∈ down #S (std O K n) := by
    obtain ⟨p, q, e⟩ := mem_cell.1 m
    exact mem_between.2 ⟨p, q, by have := sum_gr A; simp [e] at this ⊢; omega⟩
  have inv : #(inversions U) = #(inversions S) + #(inversions T) + #S * (b - #T) := by
    have c : #U = #S + #T := by zify; simp only [← sum_ind, Fin.sum_univ_add, l, r]
    have h : height (ind U) = (height (ind S) + b * #S) + (height (ind T) - a * #T) := by
      simp only [height, Fin.sum_univ_add, l, r, ← sum_ind, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      congr! 2 <;> simp <;> ring
    have u := card_inversions (S := U)
    have s := card_inversions (S := S)
    have t := card_inversions (S := T)
    rw [c] at u
    zify [li, lk, add_le_add li lk] at u s t ⊢
    linarith
  have := card_eq_sum_card_fiberwise (f := fun L => (part L, quot L)) (s := cell (std O K _) U) fun L m => mem_coe.2 (mem_product.2 ((mem L).1 m).2)
  rw [sum_const_nat (m := #(fibre A B)) fun x m => ?_] at this
  · simpa [card_cell, inv, pow_add, show residues O ≠ 0 from (one_lt_residues O).ne_bot] using this.symm
  rw [mem_product] at m
  rw [const (sub m.1) (sub m.2)]
  congr 1; ext L; simp only [fibre, mem_filter, mem, Prod.ext_iff]; grind

theorem step_split (F : Lat O K a → Lat O K b → ℂ) (j) : step O j (fun L => F (part L) (quot L)) (std O K _) = ∑ p ∈ HasAntidiagonal.antidiagonal j,
    step O p.1 (fun A => step O p.2 (fun B => (root O ^ (b * A.level - a * B.level))⁻¹ * F A B) (std O K b)) (std O K a) := by
  simp only [step_eq, mul_sum, ← sum_product' (down _ (std O K a))]
  rw [sum_sigma', ← sum_fiberwise_of_maps_to (s := down j _) (g := fun L => (⟨((-(part L).level).toNat, (-(quot L).level).toNat), part L, quot L⟩ : (_ : ℕ × ℕ) × Lat O K a × Lat O K b))]
  · refine sum_congr rfl fun ⟨⟨i, k⟩, A, B⟩ m => ?_
    obtain ⟨rfl, p, q⟩ : i + k = j ∧ A ∈ down i _ ∧ B ∈ down k _ := by simpa using m
    have e := (mem_between.1 p).2.2
    have f := (mem_between.1 q).2.2
    rw [sum_congr (s₂ := fibre A B) (g := fun _ => (root O ^ ((i + k) * (a + b - (i + k))))⁻¹ * F A B) (ext fun L => ?_) (by simp +contextual [fibre])]
    · have li := le_of_mem_up (mem_down.1 p)
      have lk := le_of_mem_up (mem_down.1 q)
      simp only [sum_const, card_fibre p q, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, e, f, level_std]
      simp only [← root_sq, ← zpow_natCast, ← zpow_neg, ← zpow_mul, ← zpow_add₀ root_ne]
      congr 2; push_cast [li, lk, add_le_add li lk]; ring
    by_cases h : part L = A ∧ quot L = B
    · simp [fibre, down, mem_between, level_split L, h, e, f, add_comm]
    · simp [fibre, h]
  intro L m
  obtain ⟨p, q, e⟩ := mem_between.1 m
  obtain ⟨p, q⟩ := (blocks_le (mem_Icc.2 ⟨p, q⟩)).imp mem_Icc.1 mem_Icc.1
  have r := level_mono p.2
  have s := level_mono q.2
  rw [level_split L] at e
  rw [level_std] at e r s
  simp [down, mem_between, p, q]; omega

end RamanujanBound.Change.Whittaker
