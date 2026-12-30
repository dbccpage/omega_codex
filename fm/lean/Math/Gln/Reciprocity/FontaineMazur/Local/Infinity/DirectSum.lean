import Gln.Reciprocity.FontaineMazur.Local.Infinity.BoxFamily

noncomputable section

open Real FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open FontaineMazurTheory.Local.Lattice (levels RealDigits)

namespace FontaineMazurTheory.Local.Infinity.Family

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {M : ℕ → ℕ} [∀ k, NeZero (M k)] [levels.Moderate fun k => ZMod (M k)]
  {H : Subgroup Gal(Ω/ℚ)} (F F' : Family T M H) {x : ℕ → Pt K}

omit [levels.Moderate fun k => ZMod (M k)] in
theorem far_both (h : ∀ k, max (F.start k) (F'.start k) ≤ (x k).u) : F.IsFar x ∧ F'.IsFar x :=
  forall_and.1 fun k => max_le_iff.1 (h k)

theorem group_both (h : ∀ k, max (F.start k) (F'.start k) ≤ (x k).u) {β : ℕ → G.points.Pairing} (E : Model β) :
    (E.group fun k => G.points.sum (F.point k (x k)) (F'.point k (x k))) = E.prod (E.group (F.box x)) (E.group (F'.box x)) :=
  E.group_sum_of_arrow (F.sharp (far_both F F' h).1).1.self (F'.sharp (far_both F F' h).2).1.self

@[reducible] def sum : Family T M H where
  ι := F.ι ⊕ F'.ι
  ρ g := .fromBlocks (F.ρ g) 0 0 (F'.ρ g)
  bound R := by
    rintro (i | i) (j | j)
    exacts [F.bound R i j, ⟨0, by simp⟩, ⟨0, by simp⟩, F'.bound R i j]
  V k := F.V k × F'.V k
  A k := F.A k × F'.A k
  adic k := (F.adic k).prodMap (F'.adic k)
  coord := Sum.elim (fun i k => (F.coord i k).comp (.fst _ _)) fun i k => (F'.coord i k).comp (.snd _ _)
  act γ k := (F.act γ k).prodMap (F'.act γ k)
  act_one k := by rw [F.act_one, F'.act_one]; rfl
  onto E a := by
    obtain ⟨z, e, c⟩ := F.onto E (E.fst a)
    obtain ⟨z', e', c'⟩ := F'.onto E (E.snd a)
    exact ⟨E.pair z z', by simp [e, e', c, c']⟩
  level k := F.level k ⊓ F'.level k
  start k := max (F.start k) (F'.start k)
  point k x := G.points.sum (F.point k x) (F'.point k x)
  regular := (F.regular.mono (fun _ => inf_le_left) fun _ => le_rfl).sum (F'.regular.mono (fun _ => inf_le_right) fun _ => le_rfl)
  sharp h := sharp_sum (F.sharp (far_both F F' h).1) (F'.sharp (far_both F F' h).2)
  dim_eq h _ _ E := by
    obtain ⟨a, b⟩ := far_both F F' h
    have := (F.sharp a).1; have := (F'.sharp b).1
    rw [group_both F F' h, E.dim_prod, F.dim_eq a, F'.dim_eq b, Nat.card_sum, Nat.cast_add, add_mul]
  flat h h' mem le _ _ E := by
    rw [group_both F F' h, group_both F F' h']
    rintro p ⟨a, b⟩
    obtain ⟨z, m, e, c⟩ := F.flat (far_both F F' h).1 (far_both F F' h').1 mem le E _ a
    obtain ⟨z', m', e', c'⟩ := F'.flat (far_both F F' h).2 (far_both F F' h').2 mem le E _ b
    exact ⟨E.pair z z', by simpa using ⟨m, m'⟩, by simp [e, e', c, c', comb]⟩
  misses h deep E := by
    rw [group_both F F' h]
    rintro p ⟨a, b⟩ zero
    exact E.prod_ext ((F.misses (far_both F F' h).1 deep E _ a (zero.imp (by simp +contextual) (by simp +contextual))).trans (map_zero _).symm)
      ((F'.misses (far_both F F' h).2 deep E _ b (zero.imp (by simp +contextual) (by simp +contextual))).trans (map_zero _).symm)

variable {F F'} in
theorem IsNested.sum {q : ℕ → ℝ} (h : F.IsNested q) (h' : F'.IsNested q) (pos : ∀ k, 0 ≤ q k) : (F.sum F').IsNested q := fun x far => by
  obtain ⟨Z, w⟩ := h x (far_both F F' far).1
  obtain ⟨Z', w'⟩ := h' x (far_both F F' far).2
  have := w.levelsIsCrude; have := w'.levelsIsCrude
  refine ⟨_, w.levelsIsCrude.sum w'.levelsIsCrude, fun deep => (injects_sum w.levelsIsCrude w'.levelsIsCrude).2 ⟨w.injects deep, w'.injects deep⟩, fun E p m => ?_, fun E p m => ?_⟩
  · obtain ⟨a, b⟩ := (group_both F F' (x := fun k => x k * .central (q k)) (fun k => (far k).trans (le_add_of_nonneg_right (pos k))) E).le m
    exact (E.group_sum (Z := Z) (W := Z')).ge ⟨w.le E a, w'.le E b⟩
  obtain ⟨a, b⟩ := (group_both F F' far E).le m
  obtain ⟨z, m, e, c⟩ := w.scaled E _ a
  obtain ⟨z', m', e', c'⟩ := w'.scaled E _ b
  exact ⟨E.pair z z', (E.group_sum (Z := Z) (W := Z')).ge (by simpa using ⟨m, m'⟩), by simp [e, e', c, c', comb]⟩

end FontaineMazurTheory.Local.Infinity.Family
