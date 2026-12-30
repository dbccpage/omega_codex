import Gln.Reciprocity.FontaineMazur.Zeros.Koszul.LinearSystems

noncomputable section

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros.Koszul

variable {α : Type} {a b : α} {T : Finset α} {x : Finset α → ℚ} {Δ : Finset (Finset α)} {m : ℤ}

open Classical in
def sign (a : α) (T : Finset α) : ℚ := ∏ b ∈ T, if WellOrderingRel b a then -1 else 1

theorem sign_mul_self (a : α) (T : Finset α) : sign a T * sign a T = 1 := by
  rw [sign, ← prod_mul_distrib]
  exact prod_eq_one fun b _ => by split_ifs <;> simp

@[simp] theorem sign_ne_zero : sign a T ≠ 0 := left_ne_zero_of_mul_eq_one (sign_mul_self a T)

def cells (Δ : Finset (Finset α)) (m : ℤ) : Finset (Finset α) := Δ.filter fun T => #T = m

@[simp] theorem mem_cells : T ∈ cells Δ m ↔ T ∈ Δ ∧ #T = m := mem_filter

theorem disjoint_cells {Δ' : Finset (Finset α)} {m' : ℤ} (ne : m ≠ m') : Disjoint (cells Δ m) (cells Δ' m') := by
  simp only [disjoint_left, mem_cells]; grind

variable [DecidableEq α]

def contract (a : α) : (Finset α → ℚ) →ₗ[ℚ] Finset α → ℚ :=
  .pi fun T => (if a ∈ T then 0 else sign a T) • .proj (insert a T)

def wedge (a : α) : (Finset α → ℚ) →ₗ[ℚ] Finset α → ℚ :=
  .pi fun T => (if a ∈ T then sign a (T.erase a) else 0) • .proj (T.erase a)

theorem contract_apply : contract a x T = (if a ∈ T then 0 else sign a T) * x (insert a T) := rfl

theorem wedge_apply : wedge a x T = (if a ∈ T then sign a (T.erase a) else 0) * x (T.erase a) := rfl

theorem contract_ne_zero : contract a x T ≠ 0 ↔ a ∉ T ∧ x (insert a T) ≠ 0 := by simp [contract_apply]

theorem wedge_ne_zero : wedge a x T ≠ 0 ↔ a ∈ T ∧ x (T.erase a) ≠ 0 := by simp [wedge_apply]

theorem contract_eq_zero : contract a x = 0 ↔ ∀ T, x T ≠ 0 → a ∉ T :=
  ⟨fun h T ne mem => contract_ne_zero.2 ⟨notMem_erase a T, by rwa [insert_erase mem]⟩ (congrFun h _),
    fun h => funext fun _ => by_contra fun ne => h _ (contract_ne_zero.1 ne).2 (mem_insert_self ..)⟩

theorem contract_wedge (h : ∀ T, x T ≠ 0 → a ∉ T) : contract a (wedge a x) = x := by
  ext T
  by_cases mem : a ∈ T
  · simp [contract_apply, mem, not_imp_not.1 (h T) mem]
  · simp [contract_apply, wedge_apply, mem, ← mul_assoc, sign_mul_self]

theorem contract_contract (a b : α) (x) : contract a (contract b x) = -contract b (contract a x) := by
  ext T
  simp only [contract_apply, Pi.neg_apply, mem_insert, insert_comm b a]
  by_cases h : a = b ∨ a ∈ T ∨ b ∈ T
  · rcases h with h | h | h <;> simp [h]
  · push Not at h
    simp only [h.1, h.1.symm, h.2, or_self, if_false, sign, prod_insert h.2.1, prod_insert h.2.2]
    rcases trichotomous_of WellOrderingRel a b with lt | eq | lt
    · rw [if_pos lt, if_neg (asymm lt)]; ring
    · exact (h.1 eq).elim
    · rw [if_pos lt, if_neg (asymm lt)]; ring

variable [Fintype α]

def boundary : (Finset α → ℚ) →ₗ[ℚ] Finset α → ℚ := ∑ a, contract a

theorem boundary_eq (x : Finset α → ℚ) : boundary x = ∑ a, contract a x := LinearMap.sum_apply ..

theorem boundary_contract (a : α) (x) : boundary (contract a x) = -contract a (boundary x) := by
  rw [boundary_eq, boundary_eq, map_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun b _ => contract_contract b a x

theorem boundary_boundary (x : Finset α → ℚ) : boundary (boundary x) = 0 := by
  have : boundary (∑ a, contract a x) = -∑ a, contract a (boundary x) := by simp [boundary_contract]
  rw [← boundary_eq, ← boundary_eq] at this
  exact self_eq_neg.1 this

theorem boundary_of_meets {u : Finset α} (meets : ∀ T, x T ≠ 0 → ∃ a ∈ u, a ∈ T) (out : ∀ a ∈ u, a ∉ T) :
    boundary x T = ∑ a ∈ u, contract a x T := by
  rw [boundary_eq, Finset.sum_apply]
  refine (sum_subset (subset_univ u) fun a _ ha => by_contra fun ne => ?_).symm
  have := meets _ (contract_ne_zero.1 ne).2
  grind

def cycles (Δ : Finset (Finset α)) (m : ℤ) : Submodule ℚ (Finset α → ℚ) := supp (cells Δ m) ⊓ LinearMap.ker boundary

theorem mem_cycles : x ∈ cycles Δ m ↔ (∀ T, x T ≠ 0 → T ∈ Δ ∧ #T = m) ∧ boundary x = 0 := by
  simp only [cycles, Submodule.mem_inf, mem_supp, mem_cells, LinearMap.mem_ker]

theorem cycles_le : cycles Δ m ≤ supp (cells Δ m) := inf_le_left

theorem contract_mem (h : x ∈ cycles Δ m) : contract a x ∈ cycles (Δ.memberSubfamily a) (m - 1) := by
  rw [mem_cycles] at h ⊢
  refine ⟨fun T ne => ?_, by simp [boundary_contract, h.2]⟩
  obtain ⟨out, ne⟩ := contract_ne_zero.1 ne
  have := h.1 _ ne
  rw [card_insert_of_notMem out] at this
  exact ⟨mem_memberSubfamily.2 ⟨this.1, out⟩, by omega⟩

theorem mem_of_contract (h : x ∈ cycles Δ m) (zero : contract a x = 0) : x ∈ cycles (Δ.nonMemberSubfamily a) m := by
  rw [mem_cycles] at h ⊢
  exact ⟨fun T ne => ⟨mem_nonMemberSubfamily.2 ⟨(h.1 T ne).1, contract_eq_zero.1 zero T ne⟩, (h.1 T ne).2⟩, h.2⟩

variable {Λ : DepthSpace} {G : Ground Λ} {ι : Type} [Countable ι] {o : ι} {V : Finset α → G.Sub} {e : ℝ}

theorem carries_contract (a : α) : Carries (contract a) (cells Δ m) (cells univ (m - 1)) V fun T => V (insert a T) := by
  intro x hx T ne
  obtain ⟨out, ne⟩ := contract_ne_zero.1 ne
  have := (mem_cells.1 (mem_supp.1 hx _ ne)).2
  rw [card_insert_of_notMem out] at this
  exact ⟨mem_cells.2 ⟨mem_univ _, by omega⟩, _, ne, le_rfl⟩

theorem carries_boundary (lower : IsLowerSet (Δ : Set (Finset α))) (anti : Antitone V) :
    Carries boundary (cells Δ (m + 1)) (cells Δ m) V V := by
  intro x hx T ne
  rw [boundary_eq, Finset.sum_apply] at ne
  obtain ⟨a, -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨out, ne⟩ := contract_ne_zero.1 ne
  have := mem_cells.1 (mem_supp.1 hx _ ne)
  rw [card_insert_of_notMem out] at this
  exact ⟨mem_cells.2 ⟨lower (subset_insert a T) this.1, by omega⟩, _, ne, anti (subset_insert a T)⟩

namespace Coords

variable (c : Coords (Finset α) G o) (h : Off o V)
include h

theorem cycles_le_add (a : α) : c.count e V (cycles Δ m) ≤ c.count e V (cycles (Δ.nonMemberSubfamily a) m) +
    c.count e (fun T => V (insert a T)) (cycles (Δ.memberSubfamily a) (m - 1)) :=
  c.count_le_of_map h (h.comp _) (carries_contract a) (disjoint_cells (by omega)) cycles_le (fun _ => mem_of_contract)
    fun _ => contract_mem

theorem chains_le (lower : IsLowerSet (Δ : Set (Finset α))) (anti : Antitone V) :
    ∑ T ∈ cells Δ (m + 1), sections ⊥ (V T) e ≤ c.count e V (cycles Δ (m + 1)) + c.count e V (cycles Δ m) := by
  rw [← c.count_supp h]
  exact c.count_le_of_map h h (carries_boundary lower anti) (disjoint_cells (by omega)) le_rfl (fun _ hx zero => ⟨hx, zero⟩)
    fun x hx => ⟨(carries_boundary lower anti).mem hx, boundary_boundary x⟩

theorem link_le (lower : IsLowerSet (Δ : Set (Finset α))) (anti : Antitone V) (a : α) :
    c.count e (fun T => V (insert a T)) (cycles (Δ.memberSubfamily a) m) +
      ∑ T ∈ cells (Δ.nonMemberSubfamily a) (m + 1), sections ⊥ (V T) e ≤
    c.count e V (cycles Δ (m + 1)) + c.count e V (cycles (Δ.nonMemberSubfamily a) m) := by
  let K := LinearMap.ker (boundary ∘ₗ contract a)
  have carries : Carries (wedge a) (cells (Δ.memberSubfamily a) m) (cells (Δ.filter (a ∈ ·)) (m + 1))
      (fun T => V (insert a T)) V := fun x hx T ne => by
    obtain ⟨mem, ne⟩ := wedge_ne_zero.1 ne
    have := mem_cells.1 (mem_supp.1 hx _ ne)
    rw [mem_memberSubfamily, insert_erase mem] at this
    exact ⟨mem_cells.2 ⟨mem_filter.2 ⟨this.1.1, mem⟩, by have := card_erase_add_one mem; omega⟩, _, ne,
      by simp [insert_erase mem]⟩
  have back : ∀ x ∈ cycles (Δ.memberSubfamily a) m, contract a (wedge a x) = x := fun x hx =>
    contract_wedge fun T ne => (mem_memberSubfamily.1 ((mem_cycles.1 hx).1 T ne).1).2
  have h₁ := c.count_le_of_map (e := e) (N := ⊥) (K' := supp (cells (Δ.filter (a ∈ ·)) (m + 1)) ⊓ K) (h.comp _) h carries
    (disjoint_cells (by omega)) cycles_le (fun x hx zero => by rw [← back x hx, zero]; simp)
    fun x hx => ⟨carries.mem hx.1, by simpa [K, back x hx] using hx.2⟩
  rw [count_bot, zero_add] at h₁
  rw [← c.count_supp h]
  refine (add_le_add h₁ le_rfl).trans <| (c.add_le_count h ?_).trans <|
    (c.count_mono (K' := supp (cells Δ (m + 1)) ⊓ K) h ?_).trans ?_
  · exact eq_bot_mono (inf_le_inf_right _ inf_le_left) (supp_inf_supp (by simp +contextual [disjoint_left]))
  · refine sup_le (inf_le_inf_right _ (supp_mono fun T => by simp +contextual))
      (le_inf (supp_mono fun T => by simp +contextual) fun x hx => ?_)
    simp [K, contract_eq_zero.2 fun T ne => (mem_nonMemberSubfamily.1 (mem_cells.1 (mem_supp.1 hx T ne)).1).2]
  · exact c.count_le_of_map h h (carries_boundary lower anti) (disjoint_cells (by omega)) inf_le_left
      (fun _ hx zero => ⟨hx.1, zero⟩) fun x hx => mem_of_contract
        ⟨(carries_boundary lower anti).mem hx.1, boundary_boundary x⟩ (by simpa [K, boundary_contract] using hx.2)

theorem cycles_le_inf (ne : a ≠ b) (apart : ∀ T ∈ Δ, a ∈ T → b ∉ T) : c.count e V (cycles Δ m) ≤
    c.count e (fun T => V (insert a T) ⊓ V (insert b T)) (cycles (Δ.memberSubfamily a) (m - 1)) +
      ∑ T ∈ cells ((Δ.nonMemberSubfamily a).nonMemberSubfamily b) m, sections ⊥ (V T) e := by
  rw [← c.count_supp h]
  let s : Finset (Finset α) := {T | a ∈ T ∨ b ∈ T}
  refine (c.count_le_add (s := s) h ?_ (cycles_le.trans (supp_mono fun T => ?_))).trans (add_le_add ?_ le_rfl)
  · simp [s, disjoint_left]; grind
  · simp [s]; grind
  have meets : ∀ x ∈ supp s, ∀ T, x T ≠ 0 → a ∈ T ∨ b ∈ T := fun x hx T ne => (mem_filter.1 (mem_supp.1 hx T ne)).2
  have agree : ∀ x ∈ cycles Δ m ⊓ supp s, contract a x = (-contract b) x := fun x hx => funext fun T => by
    have mem := mem_cycles.1 hx.1
    by_cases out : a ∉ T ∧ b ∉ T
    · have := boundary_of_meets (u := {a, b}) (T := T) (x := x) (by simpa using meets x hx.2) (by simpa using out)
      rw [mem.2, sum_pair ne] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    · have zero : ∀ d, d = a ∨ d = b → contract d x T = 0 := fun d hd => by_contra fun ne => by
        obtain ⟨new, ne⟩ := contract_ne_zero.1 ne
        have := apart _ (mem.1 _ ne).1
        clear * - this hd out new
        grind
      simp [zero]
  have := c.count_le_of_agree (e := e) (N := ⊥) h (h.comp _) (h.comp _) (carries_contract a) (g := -contract b)
    (fun x hx T ne => carries_contract b x hx T (by simpa using ne)) (disjoint_cells (by omega))
    (inf_le_left.trans cycles_le) agree (fun x hx zero => funext fun T => by_contra fun ne => (meets x hx.2 T ne).elim
      (contract_eq_zero.1 zero T ne) (contract_eq_zero.1 (by simpa [agree x hx] using zero) T ne))
    fun _ hx => contract_mem hx.1
  simpa using this

theorem cycles_le_jets {S : G.Sub} (hS : G.IsSupportedOnFactors {o}ᶜ S) (fin : S.FinDeg) (le : ∀ T ∈ Δ, a ∈ T → V T ≤ S) :
    c.count e V (cycles Δ m) ≤ ∑ T ∈ cells (Δ.nonMemberSubfamily a) m, sections ⊥ (V T ⊓ S) e + sections S
      ((c.total V ⊓ c.sub (supp (cells (Δ.nonMemberSubfamily a) m)) ⊔ S) ⊓ (c.sub (LinearMap.ker boundary) ⊔ S)) e / c.unit := by
  have const : Off o fun _ : Finset α => S := ⟨fun _ => hS, fun _ => fin⟩
  have inside : cycles Δ m ≤ supp (Δ.filter (a ∈ ·) ∪ cells (Δ.nonMemberSubfamily a) m) :=
    cycles_le.trans (supp_mono fun T => by simp; grind)
  have h₁ := c.count_le_add (e := e) (h.inf const) (by simp +contextual [disjoint_left]) inside
  have zero : cycles Δ m ⊓ supp (Δ.filter (a ∈ ·)) = ⊥ := eq_bot_iff.2 fun x hx => funext fun T => by_contra fun ne => by
    have has := fun T ne => (mem_filter.1 (mem_supp.1 hx.2 T ne)).2
    have := boundary_of_meets (u := {a}) (T := T.erase a) (x := x) (by simpa using has) (by simp)
    rw [(mem_cycles.1 hx.1).2, sum_singleton] at this
    exact contract_ne_zero.2 ⟨notMem_erase a T, by rwa [insert_erase (has T ne)]⟩ this.symm
  rw [zero, count_bot, zero_add, c.count_supp (h.inf const)] at h₁
  refine le_trans ?_ (add_le_add h₁ le_rfl)
  rw [count, count, ← add_div]
  refine div_le_div_of_nonneg_right ((sections_le_add (c.finDeg h _) ⟨le_inf le_sup_right le_sup_right, fin,
    ((c.finDeg h _).sup fin).inf ((c.degGE _).1.sup fin)⟩ (le_inf ?_ ?_)).trans
      (add_le_add (sections_mono ((c.finDeg h _).inf fin) ?_) le_rfl)) c.unit_pos.le
  · refine (inf_le_inf_left _ (c.sub_mono inside)).trans ?_
    rw [c.total_inf_supp h, sup_union, ← c.total_inf_supp h, ← c.total_inf_supp h, sup_comm]
    exact sup_le_sup_left (c.total_le h (by simpa using le)) _
  · exact inf_le_right.trans ((c.sub_mono inf_le_right).trans le_sup_left)
  · have : S ≤ c.total fun _ => S := Finset.le_inf fun _ _ => le_sup_left
    rw [c.total_inf h const]
    order

end Coords

end FontaineMazurTheory.Zeros.Koszul
