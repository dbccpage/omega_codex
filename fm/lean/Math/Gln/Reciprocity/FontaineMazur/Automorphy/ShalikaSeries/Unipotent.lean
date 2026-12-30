import Gln.Reciprocity.FontaineMazur.Automorphy.Adeles

noncomputable section

open Matrix

namespace FontaineMazurTheory.Automorphy

variable {R S : Type} [CommRing R] [CommRing S] {n k : ℕ} {x y : Fin n → Fin n → R} {g h : GL (Fin n) R}

theorem upper_apply (x : Fin n → Fin n → R) (i j : Fin n) :
    (upper x).val i j = if i < j then x i j else if i = j then 1 else 0 := rfl

theorem upper_congr (h : ∀ i j, i < j → x i j = y i j) : upper x = upper y := by
  ext i j; simp only [upper_apply]; split_ifs with k <;> simp [h i j, k]

@[simp] theorem upper_zero : upper (0 : Fin n → Fin n → R) = 1 := by
  ext i j; simp only [upper_apply, Units.val_one, one_apply, Pi.zero_apply]; grind

@[simp] theorem det_upper (x : Fin n → Fin n → R) : (upper x).val.det = 1 := by
  rw [det_of_upperTriangular fun i j (h : j < i) => by simp [upper_apply, h.not_gt, h.ne']]; simp [upper_apply]

theorem map_upper (f : R →+* S) (x : Fin n → Fin n → R) :
    GeneralLinearGroup.map f (upper x) = upper fun i j => f (x i j) := by
  ext i j; simp [GeneralLinearGroup.map_apply, upper_apply, apply_ite f]

theorem val_upper_of (h : ∀ i j, j ≤ i → x i j = 0) : (upper x).val = 1 + of x := by
  ext i j; simp only [upper_apply, Matrix.add_apply, one_apply, of_apply]; have := h i j; grind

private theorem row_mul {i j : Fin n} (hg : ∀ l ≤ i, g.val i l = if i = l then 1 else 0)
    (hh : ∀ l, i < l → h.val l j = 0) : (g * h).val i j = h.val i j := by
  rw [Units.val_mul, mul_apply, Fintype.sum_eq_single i, hg i le_rfl, if_pos rfl, one_mul]
  intro l ne
  rcases ne.lt_or_gt with lt | lt
  · simp [hg l lt.le, ne.symm]
  · simp [hh l lt]

variable (n R) in
def rowGroup (k : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | ∀ i : Fin n, k ≤ i → ∀ j ≤ i, g.val i j = if i = j then 1 else 0}
  one_mem' _ _ _ _ := one_apply
  mul_mem' {g h} hg hh i hi j hj :=
    (row_mul (hg i hi) fun l lt => (hh l (by omega) j (by omega)).trans (if_neg (by omega))).trans (hh i hi j hj)
  inv_mem' {g} hg i := by
    induction i using WellFoundedGT.induction with | _ i ih => ?_
    intro hi j hj
    rw [← row_mul (h := g⁻¹) (hg i hi) fun l lt => (ih l lt (by omega) j (by omega)).trans (if_neg (by omega)),
      mul_inv_cancel]
    exact one_apply

theorem mem_rowGroup : g ∈ rowGroup R n k ↔ ∀ i : Fin n, k ≤ i → ∀ j ≤ i, g.val i j = if i = j then 1 else 0 := .rfl

theorem rowGroup_mono : Monotone (rowGroup R n) := fun _ _ le _ h i hi => h i (le.trans hi)

theorem map_mem_rowGroup (f : R →+* S) (hg : g ∈ rowGroup R n k) : GeneralLinearGroup.map f g ∈ rowGroup S n k :=
  fun i hi j hj => by simp [GeneralLinearGroup.map_apply, hg i hi j hj]

theorem upper_mem (x : Fin n → Fin n → R) : upper x ∈ unipotent n R := Subgroup.subset_closure ⟨x, rfl⟩

private theorem upper_val_aux (hg : g ∈ rowGroup R n 0) : upper g.val = g := by
  ext i j
  exact ite_eq_left_iff.2 fun h => (hg i i.val.zero_le j (not_lt.1 h)).symm

theorem rowGroup_zero : rowGroup R n 0 = unipotent n R :=
  le_antisymm (fun _ h => upper_val_aux h ▸ upper_mem _)
    ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun _ _ _ _ hj => if_neg hj.not_gt))

theorem unipotent_le_rowGroup : unipotent n R ≤ rowGroup R n k := rowGroup_zero.ge.trans (rowGroup_mono k.zero_le)

theorem mem_unipotent : g ∈ unipotent n R ↔ ∀ i j, j ≤ i → g.val i j = if i = j then 1 else 0 := by
  simp [← rowGroup_zero, mem_rowGroup]

theorem upper_val (hg : g ∈ unipotent n R) : upper g.val = g := upper_val_aux (unipotent_le_rowGroup hg)

theorem mem_unipotent_iff_exists : g ∈ unipotent n R ↔ ∃ x, upper x = g :=
  ⟨fun h => ⟨_, upper_val h⟩, fun ⟨x, h⟩ => h ▸ upper_mem x⟩

theorem map_mem_unipotent (f : R →+* S) (hg : g ∈ unipotent n R) : GeneralLinearGroup.map f g ∈ unipotent n S :=
  rowGroup_zero.le (map_mem_rowGroup f (unipotent_le_rowGroup hg))

theorem upper_mul_upper_apply (x y : Fin n → Fin n → R) {i j : Fin n} (h : i < j) :
    (upper x * upper y).val i j = x i j + y i j + ∑ l ∈ Finset.Ioo i j, x i l * y l j := by
  have entry (l : Fin n) : (upper x).val i l * (upper y).val l j = (if l = j then x i j else 0) + (if l = i then y i j else 0) +
      if l ∈ Finset.Ioo i j then x i l * y l j else 0 := by
    simp only [upper_apply, Finset.mem_Ioo]
    split_ifs <;> first | omega | (subst_vars; simp)
  simp only [Units.val_mul, mul_apply, entry, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_mem, Finset.univ_inter]

theorem upper_mul_upper (x y : Fin n → Fin n → R) :
    upper x * upper y = upper fun i j => x i j + y i j + ∑ l ∈ Finset.Ioo i j, x i l * y l j :=
  (upper_val (mul_mem (upper_mem x) (upper_mem y))).symm.trans (upper_congr fun _ _ => upper_mul_upper_apply x y)

theorem upper_mul_upper_of (h : ∀ i l j, i < l → l < j → x i l * y l j = 0) : upper x * upper y = upper (x + y) :=
  (upper_mul_upper x y).trans <| upper_congr fun i j _ =>
    add_eq_left.2 (Finset.sum_eq_zero fun l hl => h i l j (Finset.mem_Ioo.1 hl).1 (Finset.mem_Ioo.1 hl).2)

theorem superSum_congr (h : ∀ i j : Fin n, j.val = i.val + 1 → x i j = y i j) : superSum x = superSum y :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ite_congr rfl (h i j) fun _ => rfl

theorem superSum_add (x y : Fin n → Fin n → R) : superSum (x + y) = superSum x + superSum y := by
  simp only [superSum, Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]

theorem map_superSum (f : R →+* S) (x : Fin n → Fin n → R) : f (superSum x) = superSum fun i j => f (x i j) := by
  simp [superSum, apply_ite f]

@[simp] theorem superSum_upper (x : Fin n → Fin n → R) : superSum (upper x).val = superSum x :=
  superSum_congr fun _ _ _ => if_pos (by omega)

theorem superSum_mul (hg : g ∈ unipotent n R) (hh : h ∈ unipotent n R) :
    superSum (g * h).val = superSum g.val + superSum h.val := by
  obtain ⟨x, rfl⟩ := mem_unipotent_iff_exists.1 hg
  obtain ⟨y, rfl⟩ := mem_unipotent_iff_exists.1 hh
  simp only [upper_mul_upper, superSum_upper, ← superSum_add x y]
  exact superSum_congr fun i j e => add_eq_left.2 (Finset.sum_eq_zero fun l hl => by
    rw [Finset.mem_Ioo] at hl; omega)

@[simp] theorem superSum_one : superSum (1 : GL (Fin n) R).val = 0 := by
  rw [← upper_zero, superSum_upper]; simp [superSum]

theorem superSum_inv (hg : g ∈ unipotent n R) : superSum (g⁻¹).val = -superSum g.val :=
  eq_neg_of_add_eq_zero_left (by rw [← superSum_mul (inv_mem hg) hg, inv_mul_cancel, superSum_one])

theorem lastRow_mul (g h : GL (Fin n) R) : lastRow (g * h) = lastRow g ᵥ* h.val := rfl

theorem lastRow_eq_iff : lastRow g = lastRow 1 ↔ g ∈ rowGroup R n (n - 1) := by
  refine ⟨fun h i hi j _ => ?_, fun h => funext fun j => h _ le_rfl j (Fin.le_def.2 (Nat.le_sub_one_of_lt j.2))⟩
  rw [show i = ⟨n - 1, Nat.sub_one_lt_of_lt j.2⟩ from Fin.ext (by dsimp only; omega)]
  exact congrFun h j

theorem lastRow_unipotent_mul (hg : g ∈ unipotent n R) (h : GL (Fin n) R) : lastRow (g * h) = lastRow h := by
  rw [lastRow_mul, lastRow_eq_iff.2 (unipotent_le_rowGroup hg), ← lastRow_mul, one_mul]

def cornerBlock (k : ℕ) (x : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j => if i.val < k ∧ k ≤ j.val then x i j else 0

theorem val_radical (k : ℕ) (x : Fin n → Fin n → R) : (radical k x).val = 1 + cornerBlock k x :=
  val_upper_of fun _ _ _ => if_neg (by omega)

theorem radical_mem (k : ℕ) (x : Fin n → Fin n → R) : radical k x ∈ unipotent n R := upper_mem _

@[simp] theorem radical_zero (k : ℕ) : radical k (0 : Fin n → Fin n → R) = 1 :=
  (upper_congr (by simp)).trans upper_zero

theorem radical_add (k : ℕ) (x y : Fin n → Fin n → R) : radical k (x + y) = radical k x * radical k y :=
  ((upper_mul_upper_of fun i l j _ _ => by split_ifs <;> first | omega | simp).trans
    (upper_congr fun i j _ => by simp only [Pi.add_apply, ite_add_zero])).symm

theorem map_radical (f : R →+* S) (k : ℕ) (x : Fin n → Fin n → R) :
    GeneralLinearGroup.map f (radical k x) = radical k fun i j => f (x i j) := by
  simp [radical, map_upper, apply_ite f]

variable (n R) in
def parabolic (k : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | g.val.BlockTriangular fun i => decide (k ≤ i.val)}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' {g} hg := by
    have := g.invertible
    simpa using blockTriangular_inv_of_blockTriangular hg

theorem mem_parabolic : g ∈ parabolic R n k ↔ ∀ i j : Fin n, j < k → k ≤ i → g.val i j = 0 := by
  simp [parabolic, BlockTriangular, Bool.lt_iff]

theorem map_mem_parabolic (f : R →+* S) (hg : g ∈ parabolic R n k) : GeneralLinearGroup.map f g ∈ parabolic S n k :=
  mem_parabolic.2 fun i j hj hi => by simp [GeneralLinearGroup.map_apply, mem_parabolic.1 hg i j hj hi]

theorem rowGroup_le_parabolic : rowGroup R n k ≤ parabolic R n k := fun _ h =>
  mem_parabolic.2 fun i j _ hi => (h i hi j (by omega)).trans (if_neg (by omega))

theorem levi_mem_parabolic {l : ℕ} (m : GL (Fin k) R × GL (Fin l) R) : levi m ∈ parabolic R (k + l) k := by
  refine mem_parabolic.2 fun i j hj hi => ?_
  induction i using Fin.addCases with | left i => exact absurd i.2 hi.not_gt | right i => ?_
  induction j using Fin.addCases with | right j => simp at hj | left j => simp [levi]

theorem conj_radical (hg : g ∈ parabolic R n k) (x : Fin n → Fin n → R) :
    g * radical k x * g⁻¹ = radical k fun i j => (g.val * cornerBlock k x * (g⁻¹).val) i j := by
  refine Units.ext ?_
  simp only [Units.val_mul, val_radical, mul_add, add_mul, mul_one, Units.mul_inv, add_right_inj]
  ext i j
  refine (ite_eq_left_iff.2 fun out => ?_).symm
  simp only [mul_apply, Finset.sum_mul]
  refine (Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_).symm
  by_cases h : a.val < k ∧ k ≤ b.val
  · by_cases hi : k ≤ i.val
    · simp [mem_parabolic.1 hg i a h.1 hi]
    · rw [mem_parabolic.1 (inv_mem hg) b j (by omega) h.2, mul_zero]
  · simp only [cornerBlock, of_apply, if_neg h, mul_zero, zero_mul]

variable [TopologicalSpace R] [IsTopologicalRing R]

@[fun_prop] theorem continuous_upper : Continuous (upper : (Fin n → Fin n → R) → _) := by
  have h : Continuous fun x : Fin n → Fin n → R => (upper x).val :=
    continuous_matrix fun i j => by simp only [upper_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨h, h.matrix_adjugate.congr fun x => by simp [inv_def]⟩

@[fun_prop] theorem continuous_cornerBlock (k : ℕ) : Continuous (cornerBlock k : (Fin n → Fin n → R) → _) :=
  continuous_matrix fun i j => by simp only [cornerBlock, of_apply]; split_ifs <;> fun_prop

@[fun_prop] theorem continuous_radical (k : ℕ) : Continuous (radical k : (Fin n → Fin n → R) → _) :=
  continuous_upper.comp (continuous_cornerBlock k)

@[fun_prop] theorem continuous_superSum : Continuous (superSum : (Fin n → Fin n → R) → _) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by split_ifs <;> fun_prop

@[fun_prop] theorem continuous_lastRow : Continuous (lastRow : GL (Fin n) R → _) :=
  continuous_pi fun _ => Units.continuous_val.matrix_elem _ _

theorem isClosed_unipotent [T2Space R] : IsClosed (unipotent n R : Set (GL (Fin n) R)) := by
  rw [show (unipotent n R : Set (GL (Fin n) R)) = {g | upper g.val = g} from
    Set.ext fun g => ⟨upper_val, fun h => h ▸ upper_mem _⟩]
  exact isClosed_eq (continuous_upper.comp (Units.continuous_val (M := Matrix (Fin n) (Fin n) R))) continuous_id

end FontaineMazurTheory.Automorphy
