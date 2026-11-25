/-
Driver B certificates (specs/SPEC_reasoning_upgrade.md §5), on this package's
own chain-complex model.

Coefficients are GF(2), modelled as `Bool` with parity. Cells are `Nat` ids. A
`Complex` assigns every cell its boundary as an indicator on cells. A chain with
explicit finite support is a `List Cell`; both `IndOf` and `bdOf` interpret a
support list modulo 2 (parity of occurrences), so duplicate entries cancel
consistently across both operations. Attaching a capping cell `c` with boundary
`ω` is the one new event of the reasoning upgrade.

These theorems certify the construction's contracts: B2 (the cap's boundary is
exactly ω, so ω is a boundary afterwards), B5 (no other cell changes), and B3
(if `ωl` is a cycle avoiding `c`, attaching `c` with `IndOf ωl` preserves the
cycle property and gives `∂(∂ c) = 0` on any duplicate-free support `s`
representing the installed cap boundary `(attach K c (IndOf ωl)).bd c`, and in
particular on `reduceSupport ωl`). They do not model Python `lift.py`
bit-for-bit and are not about the sealed `Derivation` package.
-/
namespace AlphaEngine.Lift

abbrev Cell := Nat
/-- A chain as an indicator on cells (GF(2) coefficients). -/
abbrev Ind := Cell → Bool
/-- A chain with explicit finite support. -/
abbrev Support := List Cell

structure Complex where
  bd : Cell → Ind

/-- Number of times cell `i` appears in support list `l`. -/
def countIn (l : Support) (i : Cell) : Nat :=
  match l with
  | [] => 0
  | a :: t => (if a = i then 1 else 0) + countIn t i

theorem countIn_nil (i : Cell) : countIn [] i = 0 := rfl

theorem countIn_cons (a : Cell) (t : Support) (i : Cell) :
    countIn (a :: t) i = (if a = i then 1 else 0) + countIn t i := rfl

theorem countIn_of_not_mem {l : Support} {i : Cell} (h : i ∉ l) : countIn l i = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : a ≠ i := fun hai => h (List.mem_cons.mpr (Or.inl hai.symm))
    have ht : i ∉ t := fun hm => h (List.mem_cons.mpr (Or.inr hm))
    rw [countIn_cons, if_neg ha, ih ht]

theorem countIn_nodup {s : Support} (hn : s.Nodup) (i : Cell) :
    countIn s i = if i ∈ s then 1 else 0 := by
  induction s with
  | nil => simp [countIn]
  | cons a t ih =>
    have hnot : a ∉ t := (List.nodup_cons.mp hn).1
    have ht : t.Nodup := (List.nodup_cons.mp hn).2
    by_cases hia : i = a
    · subst hia
      rw [countIn_cons, if_pos rfl, countIn_of_not_mem hnot, if_pos (List.mem_cons_self)]
    · have hai : a ≠ i := fun h => hia h.symm
      rw [countIn_cons, if_neg hai, ih ht]
      simp [List.mem_cons, hia]

/-- The GF(2) indicator of a support list, defined by occurrence-count parity
    to match `bdOf`. -/
def IndOf (l : Support) : Ind := fun i => countIn l i % 2 == 1

theorem nodup_indOf_eq_mem {s : Support} (hn : s.Nodup) (i : Cell) :
    IndOf s i = decide (i ∈ s) := by
  unfold IndOf
  rw [countIn_nodup hn i]
  cases hd : decide (i ∈ s)
  · have hm : i ∉ s := of_decide_eq_false hd
    rw [if_neg hm]
    rfl
  · have hm : i ∈ s := of_decide_eq_true hd
    rw [if_pos hm]
    rfl

/-- Remove duplicate entries while preserving membership. -/
def dedup : Support → Support
  | [] => []
  | a :: t => if a ∈ t then dedup t else a :: dedup t

theorem mem_dedup {l : Support} {i : Cell} : i ∈ dedup l ↔ i ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    by_cases ha : a ∈ t
    · simp only [dedup, if_pos ha, ih, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h
        rcases h with rfl | h
        · exact ha
        · exact h
    · simp only [dedup, if_neg ha, List.mem_cons, ih]

theorem nodup_dedup (l : Support) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    by_cases ha : a ∈ t
    · simp only [dedup, if_pos ha]
      exact ih
    · simp only [dedup, if_neg ha, List.nodup_cons]
      exact ⟨fun hm => ha (mem_dedup.mp hm), ih⟩

/-- Canonical duplicate-free support containing exactly the odd-parity cells of `l`. -/
def reduceSupport (l : Support) : Support :=
  (dedup l).filter (fun i => IndOf l i)

theorem nodup_reduceSupport (l : Support) : (reduceSupport l).Nodup :=
  (nodup_dedup l).filter _

theorem mem_reduceSupport_iff {l : Support} {i : Cell} :
    i ∈ reduceSupport l ↔ IndOf l i = true := by
  unfold reduceSupport
  rw [List.mem_filter, mem_dedup]
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨?_, h⟩
    by_cases hm : i ∈ l
    · exact hm
    · have hc : countIn l i = 0 := countIn_of_not_mem hm
      simp [IndOf, hc] at h

/-- Sum, at cell `j`, of the boundaries of the members of `l`. -/
def bsum (K : Complex) (l : Support) (j : Cell) : Nat :=
  (l.map (fun i => if K.bd i j then 1 else 0)).sum

theorem bsum_nil (K : Complex) (j : Cell) : bsum K [] j = 0 := rfl

theorem bsum_cons (K : Complex) (a : Cell) (t : Support) (j : Cell) :
    bsum K (a :: t) j = (if K.bd a j then 1 else 0) + bsum K t j := rfl

/-- ∂ of a supported chain at `j`, as parity. -/
def bdOf (K : Complex) (l : Support) (j : Cell) : Bool := bsum K l j % 2 == 1

/-- Weighted boundary sum grouped over a duplicate-free ambient support `S`. -/
def bsumOver (K : Complex) (l : Support) (j : Cell) (S : Support) : Nat :=
  (S.map (fun i => countIn l i * (if K.bd i j then 1 else 0))).sum

theorem bsumOver_nil (K : Complex) (j : Cell) (S : Support) :
    bsumOver K [] j S = 0 := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    simp only [bsumOver, List.map_cons, List.sum_cons] at ih ⊢
    rw [countIn_nil, Nat.zero_mul, Nat.zero_add]
    exact ih

theorem bsumOver_congr_count (K : Complex) (l₁ l₂ : Support) (j : Cell) (S : Support)
    (h : ∀ i ∈ S, countIn l₁ i = countIn l₂ i) :
    bsumOver K l₁ j S = bsumOver K l₂ j S := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    simp only [bsumOver, List.map_cons, List.sum_cons] at ih ⊢
    rw [h x (List.mem_cons_self)]
    have hxs : ∀ i ∈ xs, countIn l₁ i = countIn l₂ i := fun i hi =>
      h i (List.mem_cons.mpr (Or.inr hi))
    rw [ih hxs]

theorem bsumOver_cons_mem (K : Complex) (a : Cell) (t : Support) (j : Cell) (S : Support)
    (hn : S.Nodup) (ha : a ∈ S) :
    bsumOver K (a :: t) j S = (if K.bd a j then 1 else 0) + bsumOver K t j S := by
  induction S with
  | nil => cases ha
  | cons x xs ih =>
    have hx_not : x ∉ xs := (List.nodup_cons.mp hn).1
    have hxs_nodup : xs.Nodup := (List.nodup_cons.mp hn).2
    simp only [bsumOver, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hax : a = x
    · subst hax
      have hcongr : bsumOver K (a :: t) j xs = bsumOver K t j xs := by
        apply bsumOver_congr_count
        intro i hi
        have hai : a ≠ i := fun h => hx_not (h ▸ hi)
        rw [countIn_cons, if_neg hai, Nat.zero_add]
      simp only [bsumOver] at hcongr
      rw [countIn_cons, if_pos rfl, Nat.add_mul, Nat.one_mul, hcongr]
      omega
    · have hmem : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hm
        · exact absurd rfl hax
        · exact hm
      have hih := ih hxs_nodup hmem
      rw [countIn_cons, if_neg hax, Nat.zero_add, hih]
      omega

theorem bsum_eq_bsumOver (K : Complex) (l : Support) (j : Cell) (S : Support)
    (hn : S.Nodup) (hsub : ∀ x ∈ l, x ∈ S) :
    bsum K l j = bsumOver K l j S := by
  induction l with
  | nil => rw [bsum_nil, bsumOver_nil]
  | cons a t ih =>
    have ha : a ∈ S := hsub a (List.mem_cons_self)
    have ht : ∀ x ∈ t, x ∈ S := fun x hx => hsub x (List.mem_cons.mpr (Or.inr hx))
    rw [bsum_cons, ih ht, bsumOver_cons_mem K a t j S hn ha]

theorem bsumOver_mod2_eq (K : Complex) (l : Support) (j : Cell) (S : Support) :
    bsumOver K l j S % 2 = (S.map (fun i => if IndOf l i && K.bd i j then 1 else 0)).sum % 2 := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    simp only [bsumOver, List.map_cons, List.sum_cons] at ih ⊢
    have hhead : (countIn l x * (if K.bd x j then 1 else 0)) % 2 =
        (if IndOf l x && K.bd x j then 1 else 0) := by
      unfold IndOf
      cases hbd : K.bd x j
      · simp
      · simp only [Bool.and_true, ite_true, Nat.mul_one]
        cases hp : (countIn l x % 2 == 1)
        · have hne : countIn l x % 2 ≠ 1 := by
            intro heq
            rw [heq] at hp
            exact Bool.noConfusion hp
          have h0 : countIn l x % 2 = 0 := by omega
          simp [h0]
        · have h1 : countIn l x % 2 = 1 := beq_iff_eq.mp hp
          simp [h1]
    rw [Nat.add_mod, hhead, ih]
    omega

theorem bdOf_eq_of_indOf_eq (K : Complex) (l₁ l₂ : Support)
    (hind : ∀ i, IndOf l₁ i = IndOf l₂ i) (j : Cell) :
    bdOf K l₁ j = bdOf K l₂ j := by
  let U := dedup (l₁ ++ l₂)
  have hU : U.Nodup := nodup_dedup (l₁ ++ l₂)
  have hsub1 : ∀ x ∈ l₁, x ∈ U := fun x hx =>
    mem_dedup.mpr (List.mem_append.mpr (Or.inl hx))
  have hsub2 : ∀ x ∈ l₂, x ∈ U := fun x hx =>
    mem_dedup.mpr (List.mem_append.mpr (Or.inr hx))
  unfold bdOf
  rw [bsum_eq_bsumOver K l₁ j U hU hsub1, bsum_eq_bsumOver K l₂ j U hU hsub2]
  rw [bsumOver_mod2_eq K l₁ j U, bsumOver_mod2_eq K l₂ j U]
  have hmap : U.map (fun i => if IndOf l₁ i && K.bd i j then 1 else 0) =
      U.map (fun i => if IndOf l₂ i && K.bd i j then 1 else 0) := by
    congr 1
    funext i
    rw [hind i]
  rw [hmap]

theorem indOf_reduceSupport (l : Support) (i : Cell) :
    IndOf (reduceSupport l) i = IndOf l i := by
  rw [nodup_indOf_eq_mem (nodup_reduceSupport l) i]
  cases h : IndOf l i
  · simp [mem_reduceSupport_iff, h]
  · simp [mem_reduceSupport_iff, h]

theorem bdOf_reduceSupport (K : Complex) (l : Support) (j : Cell) :
    bdOf K (reduceSupport l) j = bdOf K l j :=
  bdOf_eq_of_indOf_eq K (reduceSupport l) l (indOf_reduceSupport l) j

/-- `l` is a cycle: its boundary vanishes everywhere. -/
def IsCycle (K : Complex) (l : Support) : Prop := ∀ j, bdOf K l j = false

/-- The lift event: attach cell `c` with boundary indicator `ω`. -/
def attach (K : Complex) (c : Cell) (ω : Ind) : Complex :=
  ⟨fun i => if i = c then ω else K.bd i⟩

/-- B2: the cap's boundary is exactly ω. -/
theorem attach_bd_self (K : Complex) (c : Cell) (ω : Ind) :
    (attach K c ω).bd c = ω := by
  simp [attach]

/-- B2, the exactness witness: after attachment some cell bounds ω. -/
theorem omega_is_boundary_after_attach (K : Complex) (c : Cell) (ω : Ind) :
    ∃ i, (attach K c ω).bd i = ω :=
  ⟨c, attach_bd_self K c ω⟩

/-- B5: attaching `c` changes no other cell's boundary. -/
theorem attach_bd_other (K : Complex) (c i : Cell) (ω : Ind) (h : i ≠ c) :
    (attach K c ω).bd i = K.bd i := by
  simp [attach, h]

/-- The boundary sum over a support that avoids the fresh cell is unchanged. -/
theorem bsum_attach_of_not_mem (K : Complex) (c : Cell) (ω : Ind) (l : Support)
    (h : c ∉ l) (j : Cell) : bsum (attach K c ω) l j = bsum K l j := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : a ≠ c := fun hac => h (List.mem_cons.mpr (Or.inl hac.symm))
    have ht : c ∉ t := fun hm => h (List.mem_cons.mpr (Or.inr hm))
    rw [bsum_cons, bsum_cons, attach_bd_other K c a ω ha, ih ht]

/-- Preservation of `IsCycle` on the original support list `ωl` when `c ∉ ωl`. -/
theorem d2_zero_new_cell (K : Complex) (c : Cell) (ωl : Support)
    (hfresh : c ∉ ωl) (hcyc : IsCycle K ωl) :
    IsCycle (attach K c (IndOf ωl)) ωl := by
  intro j
  have h := hcyc j
  simp only [bdOf] at h ⊢
  rw [bsum_attach_of_not_mem K c (IndOf ωl) ωl hfresh j]
  exact h

/-- B3 (general duplicate-free support representation): if `ωl` is a cycle in `K`
    avoiding `c`, then any duplicate-free support `s` representing the installed
    cap boundary `(attach K c (IndOf ωl)).bd c` is a cycle in `attach K c (IndOf ωl)`
    (so `∂'(∂' c) = 0`). -/
theorem d2_zero_new_cell_any_rep (K : Complex) (c : Cell) (ωl s : Support)
    (hfresh : c ∉ ωl) (hcyc : IsCycle K ωl)
    (hnodup : s.Nodup)
    (hrep : ∀ i, i ∈ s ↔ (attach K c (IndOf ωl)).bd c i = true) :
    IsCycle (attach K c (IndOf ωl)) s := by
  have hind : ∀ i, IndOf s i = IndOf ωl i := by
    intro i
    rw [nodup_indOf_eq_mem hnodup i]
    have hbd : (attach K c (IndOf ωl)).bd c i = IndOf ωl i := by
      rw [attach_bd_self]
    have hm := hrep i
    rw [hbd] at hm
    cases hi : IndOf ωl i
    · simp [hm, hi]
    · simp [hm, hi]
  intro j
  rw [bdOf_eq_of_indOf_eq (attach K c (IndOf ωl)) s ωl hind j]
  exact d2_zero_new_cell K c ωl hfresh hcyc j

/-- B3 (canonical reduced support): `reduceSupport ωl` is duplicate-free, matches
    the installed cap boundary `(attach K c (IndOf ωl)).bd c`, avoids `c`, and is a
    cycle in `attach K c (IndOf ωl)`. -/
theorem d2_zero_new_cell_reduced (K : Complex) (c : Cell) (ωl : Support)
    (hfresh : c ∉ ωl) (hcyc : IsCycle K ωl) :
    (reduceSupport ωl).Nodup ∧
    (∀ i, i ∈ reduceSupport ωl ↔ (attach K c (IndOf ωl)).bd c i = true) ∧
    c ∉ reduceSupport ωl ∧
    IsCycle (attach K c (IndOf ωl)) (reduceSupport ωl) := by
  have hnodup := nodup_reduceSupport ωl
  have hrep : ∀ i, i ∈ reduceSupport ωl ↔ (attach K c (IndOf ωl)).bd c i = true := by
    intro i
    rw [attach_bd_self]
    exact mem_reduceSupport_iff
  have hcnot : c ∉ reduceSupport ωl := by
    intro hm
    have hind : IndOf ωl c = true := mem_reduceSupport_iff.mp hm
    have hcount : countIn ωl c = 0 := countIn_of_not_mem hfresh
    simp [IndOf, hcount] at hind
  exact ⟨hnodup, hrep, hcnot, d2_zero_new_cell_any_rep K c ωl (reduceSupport ωl) hfresh hcyc hnodup hrep⟩

/-- Duplicate-cell regression witness (`∂ 0 = {1}`, `ωl = [0, 0]`, `c = 2`). -/
def dupRegressionComplex : Complex :=
  ⟨fun i j => decide (i = 0 ∧ j = 1)⟩

theorem dupRegression_cycle : IsCycle dupRegressionComplex [0, 0] := by
  intro j
  simp only [bdOf, bsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    dupRegressionComplex]
  by_cases hj : j = 1 <;> simp [hj]

theorem dupRegression_indOf_zero : IndOf [0, 0] 0 = false := rfl

theorem dupRegression_attached_empty :
    ∀ i, (attach dupRegressionComplex 2 (IndOf [0, 0])).bd 2 i = false := by
  intro i
  rw [attach_bd_self]
  unfold IndOf
  cases i with
  | zero => rfl
  | succ n =>
    rw [countIn, countIn, countIn]
    have hne : (0 : Nat) ≠ n + 1 := Nat.zero_ne_add_one n
    rw [if_neg hne]
    rfl

theorem dupRegression_reduced_nil : reduceSupport [0, 0] = [] := by
  decide

theorem dupRegression_d2_zero :
    IsCycle (attach dupRegressionComplex 2 (IndOf [0, 0])) (reduceSupport [0, 0]) :=
  (d2_zero_new_cell_reduced dupRegressionComplex 2 [0, 0] (by decide) dupRegression_cycle).2.2.2

/-- Negative control: naive membership indicator `decide (i ∈ [0, 0])` installs `{0}`
    on cap `2`, producing nonzero second boundary at cell `1`. -/
theorem dupRegression_naive_mem_fails :
    bdOf (attach dupRegressionComplex 2 (fun i => decide (i ∈ ([0, 0] : Support)))) [0] 1 = true ∧
    (attach dupRegressionComplex 2 (fun i => decide (i ∈ ([0, 0] : Support)))).bd 2 0 = true := by
  decide

/-- Events are (cell, boundary) pairs; replay folds `attach`. -/
abbrev Event := Cell × Ind

def replay : Complex → List Event → Complex
  | K, [] => K
  | K, (c, ω) :: es => replay (attach K c ω) es

/-- B4: the enlarged complex is the replay of the single lift event. -/
theorem replay_single (K : Complex) (c : Cell) (ω : Ind) :
    replay K [(c, ω)] = attach K c ω := rfl

theorem replay_nil (K : Complex) : replay K [] = K := rfl

end AlphaEngine.Lift
