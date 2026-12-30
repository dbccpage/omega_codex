import Gln.Reciprocity.FontaineMazur.Zeros.Koszul.Cycles

noncomputable section

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros.Koszul

def Alternates (w : ℤ → ℝ) : Prop := ∀ r, w r + w (r + 1) = if r = 0 then 1 else 0

def more (r : ℤ) : ℝ := if 0 < r then -(-1) ^ r else 0

def fewer (r : ℤ) : ℝ := if r ≤ 0 then (-1) ^ r else 0

theorem alternates_more : Alternates more := fun r => by
  simp only [more, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  split_ifs <;> first | omega | simp [*]

theorem alternates_fewer : Alternates fewer := fun r => by
  simp only [fewer, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  split_ifs <;> first | omega | simp [*]

variable {ι : Type} [DecidableEq ι] {L L' T : Finset (ι × Bool)} {a : ι × Bool} {j : ι} {w : ℤ → ℝ} {m : ℤ}

def faces (L : Finset (ι × Bool)) : Finset (Finset (ι × Bool)) :=
  L.powerset.filter fun T => ∀ a ∈ T, ∀ b ∈ T, a.1 = b.1 → a = b

def away (L : Finset (ι × Bool)) (j : ι) : Finset (ι × Bool) := L.filter (·.1 ≠ j)

@[simp] theorem mem_away : a ∈ away L j ↔ a ∈ L ∧ a.1 ≠ j := mem_filter

theorem away_subset : away L j ⊆ L := filter_subset ..

theorem away_product (J : Finset ι) : away (J ×ˢ univ) j = J.erase j ×ˢ univ := by ext; simp [-Fintype.univ_bool, and_comm]

theorem erase_both (L : Finset (ι × Bool)) (j : ι) : (L.erase (j, true)).erase (j, false) = away L j := by
  ext ⟨l, _ | _⟩ <;> simp [and_comm]

theorem away_erase (L : Finset (ι × Bool)) (b : Bool) : away (L.erase (j, b)) j = away L j := by ext; simp; grind

theorem mem_faces : T ∈ faces L ↔ T ⊆ L ∧ ∀ a ∈ T, ∀ b ∈ T, a.1 = b.1 → a = b := by rw [faces, mem_filter, mem_powerset]

@[simp] theorem faces_empty : faces (∅ : Finset (ι × Bool)) = {∅} := by ext; simp +contextual [mem_faces]

theorem empty_mem_faces : ∅ ∈ faces L := by simp [mem_faces]

theorem faces_mono (h : L ⊆ L') : faces L ⊆ faces L' := filter_subset_filter _ (powerset_mono.2 h)

theorem isLowerSet_faces : IsLowerSet (faces L : Set (Finset (ι × Bool))) := fun _ _ le h =>
  mem_faces.2 ⟨le.trans (mem_faces.1 h).1, fun a ha b hb => (mem_faces.1 h).2 a (le ha) b (le hb)⟩

theorem nonMember_faces : (faces L).nonMemberSubfamily a = faces (L.erase a) := by
  ext; simp only [mem_nonMemberSubfamily, mem_faces, subset_erase]; tauto

theorem member_faces (h : a ∈ L) : (faces L).memberSubfamily a = faces (away L a.1) := by
  ext; simp only [mem_memberSubfamily, mem_faces, subset_iff, mem_away, forall_mem_insert]; grind

theorem insert_mem_faces (h : a ∈ L) (hT : T ∈ faces (away L a.1)) : insert a T ∈ faces L ∧ a ∉ T :=
  mem_memberSubfamily.1 (member_faces h ▸ hT)

def weighted (w : ℤ → ℝ) (m : ℤ) (L : Finset (ι × Bool)) (f : Finset (ι × Bool) → ℝ) : ℝ := ∑ T ∈ faces L, w (#T - m) * f T

variable {f g : Finset (ι × Bool) → ℝ}

theorem weighted_congr (h : ∀ T ∈ faces L, f T = g T) : weighted w m L f = weighted w m L g :=
  sum_congr rfl fun T mem => by rw [h T mem]

theorem weighted_add : weighted w m L f + weighted w m L g = weighted w m L fun T => f T + g T := by
  simp only [weighted, mul_add, sum_add_distrib]

theorem weighted_sub : weighted w m L f - weighted w m L g = weighted w m L fun T => f T - g T := by
  simp only [weighted, mul_sub, sum_sub_distrib]

theorem weighted_mul (r : ℝ) : (weighted w m L fun T => r * f T) = r * weighted w m L f := by
  simp only [weighted, mul_sum, mul_left_comm]

theorem weighted_letter (h : a ∈ L) :
    weighted w m L f = weighted w m (L.erase a) f + weighted w (m - 1) (away L a.1) fun T => f (insert a T) := by
  rw [weighted, ← sum_filter_not_add_sum_filter _ (a ∈ ·), ← image_insert_memberSubfamily, member_faces h, sum_image]
  · refine congrArg₂ _ (sum_congr nonMember_faces fun _ _ => rfl) (sum_congr rfl fun T mem => ?_)
    rw [card_insert_of_notMem (insert_mem_faces h mem).2]
    congr 2; omega
  · exact fun T hT T' hT' eq => by rw [← erase_insert (insert_mem_faces h hT).2, eq, erase_insert (insert_mem_faces h hT').2]

theorem weighted_vertex (h : ∀ b, (j, b) ∈ L) : weighted w m L f =
    weighted w m (away L j) f + weighted w (m - 1) (away L j) fun T => f (insert (j, true) T) + f (insert (j, false) T) := by
  rw [weighted_letter (h true), weighted_letter (a := (j, false)) (by simp [h]), erase_both, away_erase, ← weighted_add]
  ring

theorem Alternates.weighted (hw : Alternates w) (m L) (f : Finset (ι × Bool) → ℝ) :
    weighted w m L f + weighted w (m - 1) L f = ∑ T ∈ cells (faces L) m, f T := by
  rw [Koszul.weighted, Koszul.weighted, ← sum_add_distrib, cells, sum_filter]
  exact sum_congr rfl fun T _ => by rw [← add_mul, ← sub_add, hw]; simp [sub_eq_zero]

namespace Coords

variable [Fintype ι] {Λ : DepthSpace} {G : Ground Λ} {o : ι} {V V' : Finset (ι × Bool) → G.Sub} {e : ℝ}
  (c : Coords (Finset (ι × Bool)) G o)

def excess (w : ℤ → ℝ) (e : ℝ) (m : ℤ) (L : Finset (ι × Bool)) (V : Finset (ι × Bool) → G.Sub) : ℝ :=
  c.count e V (cycles (faces L) m) - weighted w m L fun T => sections ⊥ (V T) e

theorem excess_congr (eq : ∀ T ∈ faces L, V T = V' T) : c.excess w e m L V = c.excess w e m L V' :=
  congrArg₂ (· - ·) (c.count_congr cycles_le fun T h => eq T (mem_cells.1 h).1) (weighted_congr fun T h => by rw [eq T h])

variable (h : Off o V)
include h

theorem excess_nonpos (hw : Alternates w) (zero : ∀ T ∈ faces L, w (#T - (m - 1)) = 0 ∨ V T = ⊥) : c.excess w e m L V ≤ 0 := by
  have h₁ := c.count_mono (e := e) h (cycles_le (Δ := faces L) (m := m))
  have h₂ : (weighted w (m - 1) L fun T => sections ⊥ (V T) e) = 0 :=
    sum_eq_zero fun T mem => by rcases zero T mem with h | h <;> simp [h]
  rwa [c.count_supp h, ← hw.weighted, h₂, add_zero, ← sub_nonpos] at h₁

theorem excess_le_add (ha : a ∈ L) :
    c.excess w e m L V ≤ c.excess w e m (L.erase a) V + c.excess w e (m - 1) (away L a.1) fun T => V (insert a T) := by
  have := c.cycles_le_add (e := e) (Δ := faces L) (m := m) h a
  rw [nonMember_faces, member_faces ha] at this
  simp only [excess, weighted_letter ha]
  linarith

theorem excess_link_le (hw : Alternates w) (anti : Antitone V) (ha : a ∈ L) :
    (c.excess w e m (away L a.1) fun T => V (insert a T)) ≤ c.excess w e m (L.erase a) V + c.excess w e (m + 1) L V := by
  have := c.link_le (e := e) (Δ := faces L) (m := m) h isLowerSet_faces anti a
  rw [nonMember_faces, member_faces ha, ← hw.weighted, add_sub_cancel_right] at this
  simp only [excess, weighted_letter ha, add_sub_cancel_right]
  linarith

theorem excess_le_inf (hw : Alternates w) (hj : ∀ b, (j, b) ∈ L)
    (meet : ∀ T ∈ faces (away L j), V (insert (j, true) T) ⊓ V (insert (j, false) T) = V' T)
    (sum : ∀ T ∈ faces (away L j), sections ⊥ (V (insert (j, true) T)) e + sections ⊥ (V (insert (j, false) T)) e =
      sections ⊥ (V T) e + sections ⊥ (V' T) e) : c.excess w e m L V ≤ c.excess w e (m - 1) (away L j) V' := by
  have := c.cycles_le_inf (e := e) (Δ := faces L) (m := m) (a := (j, true)) (b := (j, false)) h (by simp)
    fun T mem ha hb => by simpa using (mem_faces.1 mem).2 _ ha _ hb rfl
  rw [nonMember_faces, nonMember_faces, member_faces (hj _), erase_both, ← hw.weighted,
    c.count_congr cycles_le fun T h => meet T (mem_cells.1 h).1] at this
  rw [excess, excess, weighted_vertex hj, weighted_congr sum, ← weighted_add]
  linarith

theorem excess_jets (hw : Alternates w) (ha : a ∈ L) (erase : L.erase a = L') (alone : away L a.1 = L') {S : G.Sub}
    (hS : G.IsSupportedOnFactors {o}ᶜ S) (fin : S.FinDeg) (eq : ∀ T ∈ faces L', V T = V' T ∧ V (insert a T) = V' T ⊓ S)
    (le : sections S ((c.total V' ⊓ c.sub (supp (cells (faces L') m)) ⊔ S) ⊓ (c.sub (LinearMap.ker boundary) ⊔ S)) e ≤
      c.unit * weighted w m L' fun T => sections ⊥ (V' T) e - sections ⊥ (V' T ⊓ S) e) : c.excess w e m L V ≤ 0 := by
  have := c.cycles_le_jets (e := e) (Δ := faces L) (m := m) (a := a) h hS fin fun T mem has => by
    rw [← insert_erase has, (eq _ _).2]
    · exact inf_le_right
    · rw [← erase, ← nonMember_faces]; exact mem_nonMemberSubfamily.2 ⟨isLowerSet_faces (erase_subset ..) mem, by simp⟩
  rw [nonMember_faces, erase, sum_congr rfl fun T mem => by rw [(eq T (mem_cells.1 mem).1).1], ← hw.weighted,
    c.total_congr le_rfl fun T mem => (eq T (mem_cells.1 mem).1).1] at this
  rw [← div_le_iff₀' c.unit_pos, ← weighted_sub] at le
  rw [excess, weighted_letter ha, erase, alone, weighted_congr fun T mem => congrArg (sections ⊥ · e) (eq T mem).1,
    weighted_congr fun T mem => congrArg (sections ⊥ · e) (eq T mem).2]
  linarith

theorem euler_nonneg (anti : Antitone V) (above : c.excess more e (m + 1) L V ≤ 0) (below : c.excess fewer e m L V ≤ 0) :
    0 ≤ weighted ((-1) ^ ·) m L fun T => sections ⊥ (V T) e := by
  have := c.chains_le (e := e) (Δ := faces L) (m := m) h isLowerSet_faces anti
  have eq : ∀ f, weighted ((-1) ^ ·) m L f = weighted fewer m L f - weighted more m L f := fun f => by
    simp only [weighted, ← sum_sub_distrib, more, fewer]
    exact sum_congr rfl fun T _ => by split_ifs <;> first | omega | simp
  rw [← alternates_more.weighted, add_sub_cancel_right] at this
  rw [excess] at above below
  rw [eq]; linarith

end Coords

end FontaineMazurTheory.Zeros.Koszul
