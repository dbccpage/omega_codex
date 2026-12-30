import Gln.GaussianModel.SteinbergForms.Definite.Cells.LatticeChains

noncomputable section

namespace SteinbergForms.Definite.Cells

open scoped MatrixGroups symmDiff

variable [Base] {x : SL(n, ℚ_[ℓ])} {A B N W : Lat} {j : ℤ} {σ : Set Lat}

def fixed (x : SL(n, ℚ_[ℓ])) : Set (Set Lat) := {σ | IsCell σ ∧ ∀ A ∈ σ, move x A = A}

def vertex (N : Lat) : Set Lat := .range (shift · N)

def sign (σ : Set Lat) : ℤ := (-1) ^ (types σ).card

theorem fixed_inv (x : SL(n, ℚ_[ℓ])) : fixed x⁻¹ = fixed x := Set.ext fun _ => and_congr_right' <| forall₂_congr fun A _ => by
  rw [← (move x).injective.eq_iff, move_move, mul_inv_cancel, move_one, eq_comm]

theorem mem_vertex (N : Lat) : N ∈ vertex N := ⟨0, shift_zero N⟩

theorem shift_mem_vertex : shift j A ∈ vertex N ↔ A ∈ vertex N :=
  ⟨fun ⟨k, e⟩ => ⟨k + -j, by simpa using congrArg (shift (-j)) e⟩, fun ⟨k, e⟩ => ⟨k + j, by simp [← e]⟩⟩

theorem IsCell.shift_iff (h : IsCell σ) : shift j A ∈ σ ↔ A ∈ σ := ⟨fun p => by simpa using h.shift_mem p (-j), (h.shift_mem · j)⟩

theorem vertex_eq (x k) : vertex (move x (std k)) = chain {res k} x := by
  ext; simp [vertex, chain, shift_move, shift_std, eq_comm (b := res k), res_eq (k := k)]

theorem IsFull.types_vertex (p : IsFull N) : types (vertex N) = {res (deg N)} := by
  obtain ⟨k, x, rfl⟩ := p
  simp [vertex_eq]

theorem IsFull.vertex_mem (p : IsFull N) (e : move x N = N) : vertex N ∈ fixed x := by
  refine ⟨?_, Set.forall_mem_range.2 fun j => by rw [← shift_move, e]⟩
  obtain ⟨k, x, rfl⟩ := p
  exact vertex_eq x k ▸ isCell_chain (by simp) x

theorem sign_toggle (h : IsCell σ) (c : IsCell (σ ∆ vertex N)) : sign (σ ∆ vertex N) = -sign σ := by
  wlog z : N ∉ σ
  · have := this (N := N) c (by simpa) (by simp [Set.mem_symmDiff, mem_vertex, not_not.1 z])
    rw [symmDiff_symmDiff_cancel_right] at this; omega
  have e : σ ∆ vertex N = σ ∪ vertex N := (Set.disjoint_right.2 (by rintro _ ⟨j, rfl⟩; exact h.shift_iff.not.2 z)).symmDiff_eq_sup
  rw [e] at c ⊢
  have p : N ∈ σ ∪ vertex N := .inr (mem_vertex N)
  have t : types (σ ∪ vertex N) = types σ ∪ types (vertex N) := by ext; simp [mem_types, or_and_right, exists_or]
  rw [sign, t, (c.full p).types_vertex, Finset.union_singleton, Finset.card_insert_of_notMem, pow_succ, mul_neg_one, sign]
  intro r
  obtain ⟨A, q, e⟩ := mem_types.1 r
  obtain ⟨j, rfl⟩ := c.eq_shift (.inl q) p e
  exact z (h.shift_mem q j)

theorem toggle_mem (h : σ ∈ fixed x) (full : IsFull N) (e : move x N = N) (total : ∀ A ∈ σ, A ≤ N ∨ N ≤ A) (p : A ∈ σ ∆ vertex N) :
    σ ∆ vertex N ∈ fixed x := by
  have v := full.vertex_mem e
  have t {A B} (p : A ∈ σ) (q : B ∈ vertex N) : A ≤ B ∨ B ≤ A := by
    obtain ⟨j, rfl⟩ := q
    obtain ⟨A, rfl⟩ := (shift j).surjective A
    simpa using total A (h.1.shift_iff.1 p)
  refine ⟨⟨⟨A, p⟩, fun p => p.elim (h.1.full ·.1) (v.1.full ·.1), ?_, fun p j => ?_⟩, fun _ p => p.elim (h.2 _ ·.1) (v.2 _ ·.1)⟩
  · rintro A B (⟨p, -⟩ | ⟨p, -⟩) (⟨q, -⟩ | ⟨q, -⟩)
    exacts [h.1.total p q, t p q, (t q p).symm, v.1.total p q]
  · rwa [Set.mem_symmDiff, shift_mem_vertex, h.1.shift_iff]

def towards (W : Lat) (σ : Set Lat) : Set Lat := σ ∆ vertex (sSup {A ∈ σ | ¬W ≤ A} ⊔ W)

theorem towards_spec (full : IsFull W) (e : move x W = W) (h : σ ∈ fixed x) (ne : σ ≠ vertex W) :
    towards W σ ∈ fixed x ∧ towards W σ ≠ vertex W ∧ towards W (towards W σ) = σ := by
  obtain ⟨A, last⟩ : ∃ A, IsGreatest {A ∈ σ | ¬W ≤ A} A := by
    obtain ⟨B, p⟩ := h.1.nonempty
    obtain ⟨j, le⟩ := full.exists_le (h.1.full p)
    obtain ⟨k, -, lt⟩ := exists_window (deg W - n) (deg B)
    refine h.1.exists_last (h.1.shift_mem p k) (fun c => ?_) (h.1.shift_mem p j) le
    have := full.deg_le ((h.1.full p).shift k) c
    rw [(h.1.full p).deg_shift] at this; omega
  have ⟨p, z⟩ := last.1
  have f := h.1.full p
  have d := f.deg_shift 1
  have pos := n_pos
  have up {B} (q : B ∈ σ) (lt : deg A < deg B) : W ≤ B := by_contra fun c => lt.not_ge ((h.1.full q).deg_le f (last.2 ⟨q, c⟩))
  have w := up (h.1.shift_mem p 1) (by omega)
  have le := sup_le (le_shift zero_le_one A) w
  have g := f.between (f.shift 1) le_sup_left le
  have l := f.deg_lt g (left_lt_sup.2 z)
  have r := g.deg_lt (f.shift 1) <| le.lt_of_not_ge fun c => ne <| by
    obtain rfl := w.antisymm (f.nakayama c)
    refine Set.ext fun B => ⟨fun q => ?_, fun ⟨j, e⟩ => e ▸ h.1.shift_mem (h.1.shift_mem p 1) j⟩
    obtain ⟨j, u, v⟩ := exists_window (deg A + 1) (deg B)
    rw [← (h.1.full q).deg_shift] at u v
    rw [← shift_mem_vertex (j := j), (up (h.1.shift_mem q j) u).antisymm (h.1.le_of_deg (h.1.shift_mem q j) (h.1.shift_mem p 1) (by omega))]
    exact mem_vertex _
  have out : A ∉ vertex (A ⊔ W) := fun ⟨j, e⟩ => by
    have := (congrArg deg e).symm.trans (g.deg_shift j)
    have := Int.le_of_dvd (b := -(n * j)) (by omega) (dvd_mul_right _ _).neg_right; omega
  have mem : A ∈ σ ∆ vertex (A ⊔ W) := .inl ⟨p, out⟩
  rw [show towards W σ = σ ∆ vertex (A ⊔ W) by rw [towards, last.csSup_eq]]
  refine ⟨toggle_mem h g (by rw [map_sup, e, h.2 A p]) (fun B q => ?_) mem, fun c => ?_, ?_⟩
  · exact (le_or_gt (deg B) (deg A)).imp (le_sup_of_le_left ∘ h.1.le_of_deg q p) fun c => sup_le (h.1.le_of_deg p q c.le) (up q c)
  · rw [c] at mem
    exact out (by rwa [sup_eq_right.2 (((full.vertex_mem e).1.total mem (mem_vertex W)).resolve_right z)])
  rw [towards, IsGreatest.csSup_eq (a := A), symmDiff_symmDiff_cancel_right]
  refine ⟨⟨mem, z⟩, ?_⟩
  rintro B ⟨⟨q, -⟩ | ⟨⟨j, rfl⟩, -⟩, c⟩
  · exact last.2 ⟨q, c⟩
  have : ¬0 ≤ j := fun s => c (le_sup_right.trans (le_shift s _))
  exact ((shift j).monotone le).trans ((shift_shift ..).trans_le (shift_le (by omega) A))

theorem sum_sign (full : IsFull W) (e : move x W = W) (h : (fixed x).Finite) : ∑ σ ∈ h.toFinset, sign σ = -1 := by
  classical
  have mem {σ} : σ ∈ h.toFinset.erase (vertex W) ↔ σ ≠ vertex W ∧ σ ∈ fixed x := by simp
  have t {σ} (p) := towards_spec full e ((@mem σ).1 p).2 (mem.1 p).1
  rw [← Finset.add_sum_erase _ _ (h.mem_toFinset.2 (full.vertex_mem e)), Finset.sum_involution (fun σ _ => towards W σ)]
  · simp [sign, full.types_vertex]
  · exact fun σ p => add_eq_zero_iff_eq_neg'.2 (sign_toggle (mem.1 p).2.1 (t p).1.1)
  · intro σ p z c
    have := (congrArg sign c).symm.trans (sign_toggle (mem.1 p).2.1 (t p).1.1); omega
  · exact fun σ p => mem.2 ⟨(t p).2.1, (t p).1⟩
  · exact fun σ p => (t p).2.2

end SteinbergForms.Definite.Cells
