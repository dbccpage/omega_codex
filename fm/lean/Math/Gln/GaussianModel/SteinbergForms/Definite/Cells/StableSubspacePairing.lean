import Gln.GaussianModel.SteinbergForms.Definite.Cells.VertexInvolution

noncomputable section

namespace SteinbergForms.Definite.Cells

open scoped MatrixGroups symmDiff

section

variable {L : Type} [Lattice L] {A B N W : L} {σ τ : Set L}

structure Free (W : L) (σ : Set L) (N : L) : Prop where
  total : ∀ A ∈ σ, A ≤ N ∨ N ≤ A
  below : ∃ A ∈ σ, A < N ∧ N ≤ A ⊔ W
  above : ∃ B ∈ σ, N < B ∧ W ⊓ B ≤ N

theorem free_map (e : L ≃o L) (h : e W = W) : Free W (e '' σ) (e N) ↔ Free W σ N := by
  have d {W N : L} {σ} : Free W σ N ↔ _ ∧ _ ∧ _ := ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  nth_rw 1 [← h]
  simp only [d, Set.forall_mem_image, Set.exists_mem_image, ← e.map_sup, ← e.map_inf, e.le_iff_le, e.lt_iff_lt]

variable [IsModularLattice L]

theorem eq_parts (l : A ≤ N) (r : N ≤ A ⊔ W) : N = A ⊔ W ⊓ N := by rw [← sup_inf_assoc_of_le W l, inf_eq_right.2 r]

theorem not_both (l : A < N) (r : N ≤ A ⊔ W) : ¬W ⊓ N ≤ A := fun h => l.ne' ((eq_parts l.le r).trans (sup_eq_left.2 h))

theorem Free.comparable {N'} (p : Free W σ N) (q : Free W σ N') : N ≤ N' ∨ N' ≤ N := by
  obtain ⟨⟨A, a, l, r⟩, B, b, u, v⟩ := And.intro p.below q.above
  refine (q.total A a).elim (fun s => (p.total B b).elim (fun t => .inr (u.le.trans t)) fun t => .inl ?_) fun s => .inr (s.trans l.le)
  exact (eq_parts l.le r).trans_le (sup_le s ((inf_le_inf_left _ t).trans v))

theorem Free.core (h : Free W σ N) : Free W {A ∈ σ | ¬Free W σ A} N := by
  obtain ⟨t, ⟨A, a, l, r⟩, B, b, u, v⟩ := h
  refine ⟨fun _ p => t _ p.1, ⟨A, ⟨a, fun ⟨_, _, C, c, p, q⟩ => ?_⟩, l, r⟩, B, ⟨b, fun ⟨_, ⟨C, c, p, q⟩, _⟩ => ?_⟩, u, v⟩
  · exact (t C c).elim (fun s => not_both p (s.trans r) q) fun s => not_both l r ((inf_le_inf_left _ s).trans q)
  · exact (t C c).elim (fun s => not_both u (q.trans (sup_le_sup_right s _)) v) fun s => not_both p q (v.trans s)

theorem free_toggle (h : ∀ A ∈ τ, Free W σ A) : Free W (σ ∆ τ) = Free W σ := by
  have mem {A} (p : A ∈ σ) (q : ¬Free W σ A) : A ∈ σ ∆ τ := .inl ⟨p, mt (h A) q⟩
  have k {N} (p : Free W σ N) : Free W (σ ∆ τ) N :=
    ⟨fun A q => q.elim (p.total A ·.1) fun q => (h A q.1).comparable p, p.core.below.imp fun _ => .imp_left (·.elim mem), p.core.above.imp fun _ => .imp_left (·.elim mem)⟩
  refine funext fun N => propext ⟨fun p => ⟨fun A q => ?_, ?_, ?_⟩, k⟩
  · exact (em _).elim (fun f => (k f).comparable p) fun f => p.total A (mem q f)
  · obtain ⟨A, q | q, l, r⟩ := p.below
    · exact ⟨A, q.1, l, r⟩
    · exact (h A q.1).below.imp fun _ => .imp_right fun c => ⟨c.1.trans l, r.trans (sup_le c.2 le_sup_right)⟩
  · obtain ⟨A, q | q, l, r⟩ := p.above
    · exact ⟨A, q.1, l, r⟩
    · exact (h A q.1).above.imp fun _ => .imp_right fun c => ⟨l.trans c.1, (le_inf inf_le_left c.2).trans r⟩

end

variable [Base] {x y : SL(n, ℚ_[ℓ])} {N W : Lat} {σ : Set Lat}

structure IsProper (W : Lat) : Prop where
  smul (c : ℚ_[ℓ]) : ∀ a ∈ W, c • a ∈ W
  ne_bot : W ≠ ⊥
  ne_top : W ≠ ⊤

def first (W : Lat) (σ : Set Lat) : Set Lat := {N | Free W σ N ∧ ∀ A, Free W σ A → res (deg N) ≤ res (deg A)}

theorem first_move (e : move y W = W) : first W (move y '' σ) = move y '' first W σ := Set.ext <| (move y).surjective.forall.2 fun N => by
  rw [(move y).injective.mem_set_image]
  exact and_congr (free_map _ e) ((move y).surjective.forall.trans (by simp only [free_map _ e, deg_move]))

namespace IsProper

variable (w : IsProper W)
include w

theorem shift_eq (j) : shift j W = W := SetLike.ext fun a =>
  ⟨fun h => inv_smul_smul₀ (zpow_ne_zero j ell_ne) a ▸ w.smul _ _ (mem_shift.1 h), fun h => mem_shift.2 (w.smul _ a h)⟩

theorem exists_free (h : IsCell σ) : ∃ N, Free W σ N := by
  obtain ⟨C, c⟩ := h.nonempty
  obtain ⟨a, p, z⟩ := W.ne_bot_iff.1 w.ne_bot
  obtain ⟨t, u, v⟩ := (h.full c).exists_primitive z
  obtain ⟨A, ⟨p, z⟩, last⟩ := h.exists_last (W := W ⊓ C) (h.shift_mem c (-1)) (fun s => v (s ⟨w.smul t a p, u⟩)) c inf_le_right
  have f := h.full p
  have lt {B} (q : B ∈ σ) (s : ¬B ≤ A ⊔ W) : A ≤ B := (h.total p q).resolve_right (mt le_sup_of_le_left s)
  have out : ¬shift 1 A ≤ A ⊔ W := fun s => w.ne_top <| eq_top_iff.2 fun a _ => by
    obtain ⟨k, p⟩ := exists_subset_std (isCompact_singleton (x := a))
    obtain ⟨j, q⟩ := (isFull_std k).exists_le (f.shift 1)
    exact (w.shift_eq j).le ((shift j).monotone (f.nakayama s) (q (p rfl)))
  obtain ⟨B, ⟨q, s⟩, least⟩ := h.exists_least (P := (¬· ≤ A ⊔ W)) (h.shift_mem p 1) out fun B q s => f.deg_le (h.full q) (lt q s)
  have top : A ⊔ W ⊓ B ≤ B := sup_le (lt q s) inf_le_right
  have le : A ⊔ W ⊓ B ≤ A ⊔ W := sup_le_sup_left inf_le_left _
  refine ⟨A ⊔ W ⊓ B, fun E e => ?_, ⟨A, p, left_lt_sup.2 fun r => s ?_, le⟩, B, q, top.lt_of_not_ge fun r => s (r.trans le), le_sup_right⟩
  · refine (h.total e p).elim (.inl <| le_sup_of_le_left ·) fun l => or_iff_not_imp_right.2 fun r => ?_
    have r := mt top.trans r
    exact (eq_parts l (by_contra fun c => r (least ⟨e, c⟩))).trans_le (sup_le_sup_left (inf_le_inf_left _ ((h.total e q).resolve_right r)) _)
  · exact le_sup_of_le_left (last ⟨q, fun c => z ((le_inf inf_le_left c).trans r)⟩)

theorem isCell_free (h : IsCell σ) : IsCell {N | Free W σ N} where
  nonempty := w.exists_free h
  full := fun ⟨_, ⟨_, p, l, _⟩, _, q, r, _⟩ => (h.full p).between (h.full q) l.le r.le
  total := Free.comparable
  shift_mem p j := by
    have e : shift j '' σ = σ := Set.ext ((shift j).surjective.forall.2 fun _ => (shift j).injective.mem_set_image.trans h.shift_iff.symm)
    have := (free_map _ (w.shift_eq j)).2 p
    rwa [e] at this

theorem toggle (e : move x W = W) (h : σ ∈ fixed x) : σ ∆ first W σ ∈ fixed x ∧ sign (σ ∆ first W σ) = -sign σ := by
  have c := w.isCell_free h.1
  obtain ⟨N, p, t⟩ := mem_types.1 (Finset.min'_mem _ c.types_nonempty)
  have least (A) (q : Free W σ A) := t.trans_le (Finset.min'_le _ _ (mem_types.2 ⟨A, q, rfl⟩))
  have v : first W σ = vertex N := Set.ext fun A => ⟨fun q => c.eq_shift p q.1 ((least A q.1).antisymm (q.2 N p)), by
    rintro ⟨j, rfl⟩
    exact ⟨c.shift_mem p j, by rwa [(c.full p).deg_shift, res_add]⟩⟩
  obtain ⟨⟨A, a, l, r⟩, B, b, u, s⟩ := And.intro (Free.core p).below (Free.above p)
  have d : N = A ⊔ W ⊓ B := ((eq_parts l.le r).trans_le (by gcongr)).antisymm (sup_le l.le s)
  have k := toggle_mem h (c.full p) (by rw [d, map_sup, map_inf, e, h.2 A a.1, h.2 B b]) (Free.total p) (.inl ⟨a.1, fun q => a.2 (v.ge q).1⟩)
  exact v ▸ ⟨k, sign_toggle h.1 k.1⟩

end IsProper

theorem involutive_toggle (W : Lat) : Function.Involutive fun σ => σ ∆ first W σ := fun σ => by
  have : first W (σ ∆ first W σ) = first W σ := by rw [first, free_toggle (τ := first W σ) fun _ h => h.1]; rfl
  simp [this]

end SteinbergForms.Definite.Cells
