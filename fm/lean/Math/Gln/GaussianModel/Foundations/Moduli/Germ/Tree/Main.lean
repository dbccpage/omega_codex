import Gln.GaussianModel.Foundations.Moduli.Germ.Tree.Quotient

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Tree
open Set
variable {α β : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {B : α} {N a c : ℝ}
  {lies : Set (Fin 4) → α → Prop} {x : Fin 4 → ℝ → α} {u : Fin 4 → Fin 4 → ℝ → α} {i j : Fin 4} {q : α → β} (p : 0 < N)
include p

theorem side_pos (i) : 0 < side N i := p.trans_le (le_side p i)
theorem side_le (i) : side N i ≤ 4 * N := mul_le_mul_of_nonneg_right (by exact_mod_cast i.2) p.le
theorem side_add (l : j < i) : side N j + N ≤ side N i := by
  have : (j.1 : ℝ) + 1 ≤ i.1 := by exact_mod_cast l
  unfold side; nlinarith

variable (h : IsCube (8 * N) lies x u)
include h

theorem corank_side (i) : latticeCorank (x i (side N i)) = side N i / (8 * N) := h.corank_x_eq i (side_pos p i).le (by linarith [side_le p i])

theorem side_le_sup (l : j < i) (m : c ∈ Icc 0 N) : x i (side N i) ≤ u i j c ⊔ x j (side N j) := by
  have := h.x_below l.ne' (add_nonneg m.1 (side_pos p j).le) le_rfl m.1 (side_pos p j).le (by simp) (by linarith [side_le p j, m.2])
  rw [x_zero h (by positivity), inf_top_eq] at this
  exact (h.anti_x i (by linarith [side_add p l, m.2])).trans this

theorem stable_floor (n : i ≠ j) : Stable N lies x u i j (({i}ᶜ : Finset _).sup fun k => x k (side N k)) :=
  Finset.sup_induction (stable_other h p n (h.lat _).bot) (fun _ s _ s' => (s.lattice h p n s').1)
    fun k m => stable_x h p n (by simpa using m) (side_pos p k).le (side_le p k)

theorem le_floor (n : i ≠ j) (l : side N j ≤ a) : x j a ≤ ({i}ᶜ : Finset _).sup fun k => x k (side N k) :=
  have := p
  Finset.le_sup_of_le (b := j) (by simpa using n.symm) (h.anti_x j l)

variable (Q : IsQuot lies (fun i => x i (side N i)) q)
include Q

theorem corank_x_eq (i) (m : a ∈ Icc 0 N) : latticeCorank (q (x i a)) = a / side N i := by
  rw [Q.corank_quotient_eq_div (s := {i}) (lies_x h (by simp)), Finset.sup_singleton, sup_eq_left.2 (h.anti_x i (m.2.trans (le_side p i))), corank_side p h,
    h.corank_x_eq i m.1 (by linarith [m.2]), div_div_div_cancel_right₀ (by positivity)]

theorem corank_pair₂ (n : i ≠ j) (o : lies {i, j} B) :
    latticeCorank (q B) = latticeCorank (B ⊔ (x i (side N i) ⊔ x j (side N j))) * (8 * N) ^ 2 / (side N i * side N j) := by
  rw [Q.corank_quotient_eq_div (s := {i, j}) (by simpa), Q.corank_finset_sup, Finset.prod_pair n, corank_side p h, corank_side p h, Finset.sup_insert, Finset.sup_singleton]
  field_simp

theorem corank_u_eq (l : j < i) (m : c ∈ Icc 0 N) : latticeCorank (q (u i j c)) = c / side N i := by
  have a := side_le_sup p h l m
  have b := side_pos p j
  rw [corank_pair₂ p h Q l.ne' (h.on_u l.ne' c), sup_left_comm, sup_eq_right.2 a, h.corank_u_eq l.ne' b.le m.1 (by linarith [side_le p j, m.2])]
  field_simp

theorem isLat_stable (n : i ≠ j) : Flag.IsLat (· ∈ q '' {B | Stable N lies x u i j B}) where
  bot := ⟨_, stable_other h p n (h.lat _).bot, Q.map_bot⟩
  top := ⟨_, stable_other h p n (h.lat _).top, Q.map_top⟩
  sup := by rintro _ _ ⟨B, s, rfl⟩ ⟨B', s', rfl⟩; exact ⟨_, (Stable.lattice h p n s s').1, Q.map_sup ..⟩
  inf := by
    rintro _ _ ⟨B, s, rfl⟩ ⟨B', s', rfl⟩
    have f := stable_floor p h n
    have t := ((Stable.lattice h p n s f).1.lattice h p n (Stable.lattice h p n s' f).1).2
    simp only [sup_assoc, sup_eq_left.2 (le_floor p h n (side_le p j))] at t
    exact ⟨_, t, Q.map_inf (by simpa using s.off) (by simpa using s'.off)⟩

theorem free_stable (l : j < i) (m : c ∈ Icc 0 N) : Free (q (u i j c)) (· ∈ q '' {B | Stable N lies x u i j B}) := by
  rintro _ ⟨B, s, rfl⟩
  have t := (Stable.lattice h p l.ne' s (stable_floor p h l.ne')).1
  have e := t.eq h p l.ne' m
  have f := latticeCorank_sup h.1 (h.on_x i (side N i)) t.off
  have a := side_le_sup p h l m
  have b := le_floor p h l.ne' le_rfl
  have := side_pos p i
  rw [sup_assoc B, sup_eq_left.2 (le_floor p h l.ne' (side_le p j))] at e
  rw [← corank_sup_eq_mul_iff, corank_u_eq p h Q l m, ← Q.map_sup, Q.latticeCorank_map, Q.latticeCorank_map, ← mul_div_assoc]; congr 1
  rw [sup_compl _ {i}, Finset.sup_singleton, sup_left_comm B, f, sup_left_comm, sup_assoc, sup_eq_right.2 (by order), e, corank_side p h]
  field_simp

theorem inf_stable (l : j < i) (m : c ∈ Icc 0 N) (s : Stable N lies x u i j B) : q (u i j c) ⊓ q B ≤ q (u i j c ⊓ (B ⊔ x j (4 * N))) := by
  refine (inf_le_inf_left _ (Q.mono le_sup_left)).trans
    (Q.inf_le (i := i) ((side_le_sup p h l m).trans (sup_le_sup_left (le_floor p h l.ne' le_rfl) _)) (eq_of_le_of_rk_le le_inf_sup ?_).symm)
  have f := stable_floor p h l.ne'
  have a := s.eq h p l.ne' m; have b := f.eq h p l.ne' m
  have d := (s.lattice h p l.ne' f).1.eq h p l.ne' m; have e := (s.lattice h p l.ne' f).2.eq h p l.ne' m
  have g := le_floor p h l.ne' (side_le p j)
  generalize ({i}ᶜ : Finset _).sup (fun k => x k (side N k)) = Z, x j (4 * N) = F, u i j c = U, c / (8 * N) = r at *
  rw [sup_eq_left.2 g] at b e; rw [sup_eq_left.2 (le_inf le_sup_right g)] at e; rw [sup_right_comm B] at d
  have k := rk_sup_add_inf (U ⊓ (B ⊔ F)) (U ⊓ Z)
  have k' := congrArg (r * ·) (corank_modular₂ (B ⊔ F) Z)
  rw [← inf_inf_distrib_left] at k; simp only [latticeCorank] at a b d e k'
  linarith [rk_sup_add_inf U Z, rk_sup_add_inf U (B ⊔ F), rk_sup_add_inf U (B ⊔ F ⊔ Z), rk_sup_add_inf U ((B ⊔ F) ⊓ Z), rk_sup_add_inf (B ⊔ F) Z]

theorem triangle {k} (l : j < i) (l' : k < i) (n : k ≠ j) : Below N (fun a => q (u i j a)) (fun a => q (u i k a)) fun a => q (u k j a) := by
  intro a b a' b' ha hb ha' hb' e le
  refine (inf_stable p h Q l ⟨ha, by linarith⟩ (stable_u h p l.ne' l'.ne l.ne n ⟨hb, by linarith⟩)).trans ?_
  have t := h.triangle (b := 4 * N) l.ne' n l'.ne' (by positivity) ha hb ha' hb' e (by linarith)
  have f k : x k (4 * N) ≤ Finset.univ.sup fun k => x k (side N k) := Finset.le_sup_of_le (Finset.mem_univ k) (h.anti_x k (side_le p k))
  have := f j; have := f k
  rw [← Q.map_sup, Q.le_iff]; order

theorem isFamily [CompleteSpace β] :
    IsFamily N (fun S Y => Y ∈ closure (q '' {X | lies S X})) fun i j a => q (if i = j then x i a else u i j a) := by
  have on {i j S} (m : i ∈ S) (m' : j ∈ S) a : q (if i = j then x i a else u i j a) ∈ closure (q '' {X | lies S X}) :=
    subset_closure (mem_image_of_mem _ (by split; exacts [lies_x h m, lies_u h ‹_› m m']))
  have anti i j : Antitone fun a => q (if i = j then x i a else u i j a) := fun a b l => Q.mono (by split; exacts [h.anti_x i l, h.anti_u ‹_› l])
  have r {i j a} (l : j ≤ i) (m : a ∈ Icc 0 N) : latticeCorank (q (if i = j then x i a else u i j a)) = a / side N i := by
    split; exacts [corank_x_eq p h Q i m, corank_u_eq p h Q (by order) m]
  refine ⟨Q.isLegs, fun _ => on (by simp) (by simp), fun _ => anti .., fun l a b => r l ⟨a, b⟩, fun f le => ?_, fun {i j} l => ?_, fun {i j k} l l' => ?_,
    fun {i j a b c} l ha hb hc le => ?_⟩
  · refine isLaw p Q.isLegs.rk_top (fun _ => anti _ _) (fun i _ => r (le i)) fun i => ?_
    obtain e | l := (le i).eq_or_lt
    · exact ⟨_, Q.isLegs.lat {i}ᶜ, fun k l c => on (S := {i}ᶜ) l.ne ((le k).trans_lt l).ne _,
        fun c B m => Q.isLegs.indep (on (S := {i}) rfl e _) m disjoint_compl_right⟩
    refine ⟨_, isLat_stable p h Q l.ne', fun k l' c => mem_image_of_mem _ ?_, fun c => ?_⟩
    · split
      exacts [stable_x h p l.ne' l'.ne c.2.1 (by linarith [c.2.2]), stable_u h p l.ne' l'.ne ((le k).trans_lt l').ne ‹_› c.2]
    · rw [ite_eq_right l.ne']; exact free_stable p h Q l c.2
  · simp only [l.ne', ite_true, ite_false]
    constructor <;> intro a b a' b' ha hb ha' hb' e le <;> simp only [← Q.map_sup]
    · refine (inf_stable p h Q l ⟨ha, by linarith⟩ (stable_x h p l.ne' l.ne hb (by linarith))).trans (Q.mono ?_)
      rw [sup_eq_left.2 (h.anti_x j (by linarith))]; exact h.u_below l.ne' ha hb ha' hb' e (by linarith)
    · refine (Q.inf_le (i := i) (le_sup_of_le_left (h.anti_x i (by linarith [le_side p i]))) ?_).trans (Q.mono (h.x_below l.ne' ha hb ha' hb' e (by linarith)))
      exact Free.inf_sup (P := lies {i}ᶜ) (fun _ o => h.indep (h.on_x i a) o disjoint_compl_right) (h.lat _) (lies_x h l.ne) (Q.lies_sup (by simp))
  · simp only [l.ne', l'.ne', (l.trans l').ne', ite_false]
    exact ⟨h.symm k j ▸ triangle p h Q l' (l.trans l') l.ne, triangle p h Q (l.trans l') l' l.ne'⟩
  · simp only [l.ne', ite_true, ite_false]
    refine (latticeCorank_anti (B := q (x i a ⊓ x j b ⊔ u i j c)) (Q.map_sup .. ▸ sup_le_sup_right (Q.mono.map_inf_le ..) _)).trans ?_
    rw [corank_pair₂ p h Q l.ne' ((h.lat _).sup ((h.lat _).inf (lies_x h (by simp)) (lies_x h (by simp))) (h.on_u l.ne' c))]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).1 ((latticeCorank_anti le_sup_left).trans (h.orders l.ne' ha hb hc (by linarith))))
      (mul_pos (side_pos p i) (side_pos p j)).le

instance : Trees where
  out {_ _} _ _ _ _ _ _ _ _ _ _ _ _ q p h e s r := by
    subst e
    exact ⟨_, isFamily p h ⟨h.1, fun i => h.on_x .., fun i => corank_side p h i ▸ div_pos (side_pos p i) (by positivity), s, r⟩⟩

end GaussianFoundations.Moduli.Germ.Tree
