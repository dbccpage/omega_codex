import Gln.GaussianModel.Varieties.Relation.JetUpperBound

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked MulOpposite Asymptotics Omega
open RamanujanBound (IsHard)
variable {S : Blocks} {F R T α β : Type} [OpField F] [Fintype α] [Fintype β]

theorem Omega.sol_eq_markedSolutionSubmodule (y : Marked F F S.Mark F) (W : Problem S F α) : y.sol W.conds = markedSolutionSubmodule y.top (y.act <| op ·) y.mark W := by ext; simp [mem_conds, mem_markedSolutionSubmodule]

omit [Fintype α] in
theorem Omega.countable_graph {A B I : Set (T × (α → F))} (a : A.Countable) (b : B.Countable) (i : I.Countable) : (graph A B I).Countable :=
  ((a.image _).union (b.image _)).union (i.image _)

theorem Omega.iso_graph [DecidableEq α] (A B I : Problem S F α) : Iso (A ∪ I) (.fromCols 1 0) (graph A B I ∪ Problem.ker (.fromRows 0 (1 : Matrix α α F))) ∧
    Iso (B ∪ I) (.fromCols 0 1) (graph A B I ∪ Problem.ker (.fromRows (1 : Matrix α α F) 0)) := by
  have cols (y : Marked F F S.Mark F) (P Q : Matrix α α F) (r) : y.mat (.fromCols P Q) r = Sum.elim (y.mat P r) (y.mat Q r) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have rows (y : Marked F F S.Mark F) (P Q : Matrix α α F) (r) : y.mat (.fromRows P Q) r = y.mat P (r ∘ .inl) + y.mat Q (r ∘ .inr) := by ext; simp
  have zero (y : Marked F F S.Mark F) (r) : y.mat (0 : Matrix α α F) r = 0 := by ext; simp
  have mem {y : Marked F F S.Mark F} (z : y.mark .zero = ⊥) (P Q : Matrix α α F) (r) : r ∈ y.sol (Problem.conds (graph A B I ∪ Problem.ker (.fromRows P Q))) ↔
      (r ∘ .inl ∈ y.sol A.conds ∧ r ∘ .inr ∈ y.sol B.conds ∧ r ∘ .inl + r ∘ .inr ∈ y.sol I.conds) ∧ y.mat P (r ∘ .inl) + y.mat Q (r ∘ .inr) = 0 := by
    rw [Marked.sol_ker _ _ _ z, Submodule.mem_inf, ← rows]; simp only [sol_eq_markedSolutionSubmodule]; rw [mem_graph (by simp)]; rfl
  have both (y : Marked F F S.Mark F) (A : Problem S F α) : y.sol (Problem.conds (A ∪ I)) = y.sol A.conds ⊓ y.sol I.conds := by rw [Problem.conds, Set.image_union, sol_union]; rfl
  constructor <;> refine fun y z => ⟨by simp +contextual [both, mem z, cols, zero, ← Sum.elim_zero_zero, Sum.elim_eq_iff, -mat_apply], ?_⟩
  · refine (realDim_map_eq₂ (g := .funLeft F F (Sum.inl : α → α ⊕ α)) fun r m e => funext (Sum.rec (congrFun e) (congrFun (f := r ∘ .inr) (g := 0) ?_))).ge.trans
      (realModuleDim_mono (Submodule.map_le_iff_le_comap.2 fun r m => show r ∘ .inl ∈ y.sol (Problem.conds (A ∪ I)) from ?_)) <;> obtain ⟨h, e⟩ := (mem z ..).1 m <;> simp [zero] at e <;> simp [e, both] at h ⊢; tauto
  · refine (realDim_map_eq₂ (g := .funLeft F F (Sum.inr : α → α ⊕ α)) fun r m e => funext (Sum.rec (congrFun (f := r ∘ .inl) (g := 0) ?_) (congrFun e))).ge.trans
      (realModuleDim_mono (Submodule.map_le_iff_le_comap.2 fun r m => show r ∘ .inr ∈ y.sol (Problem.conds (B ∪ I)) from ?_)) <;> obtain ⟨h, e⟩ := (mem z ..).1 m <;> simp [zero] at e <;> simp [e, both] at h ⊢; tauto

namespace Germs
variable [Algebra Qbar F] [OpField R] [Algebra Qbar R] (γ : Germs F R) {μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ} {A B I W : Problem S F α} {b₀ a : ℕ} {b : S.ι → ℝ}

theorem gap_one [DecidableEq α] : γ.gap A 1 B b = γ.dim A b + γ.dim B b - 2 * γ.dim (A ∪ B) b := by
  rw [gap, show B.comap 1 = B by rw [Problem.comap, funext Matrix.one_mulVec]; exact Set.image_id _, γ.dim_union_ker_one, add_zero]

variable (S F α) in
def _root_.GaussianVarieties.Omega.divisible [DecidableEq α] (c : ℝ) : Problem S F α := .range fun p : S.ι × α => (corner S c p.1, Pi.single p.2 1)

theorem dim_shift [DecidableEq α] (W : Problem S F α) : γ.dim (W.shift a ∪ (W ∪ divisible S F α a)) b = γ.dim (W.shift a) b ∧
    ((∀ w ∈ W, w.1 = .zero) → γ.dim (W ∪ divisible S F α a) b = γ.dim (W.shift a) b) := by
  have x := (γ.approx W).shift a
  have y := (γ.approx W).union (.range (x := fun _ (p : S.ι × α) => Pi.single p.2 1) (corner S a ·.1) fun _ _ => HasGerm.one.single ..)
  have key (P : Problem S R α) (i g) : (P.shift a).sol (γ.un S i) g ≤ Problem.sol (P ∪ divisible S R α a) (γ.un S i) g ∧
      ((∀ w ∈ P, w.1 = .zero) → Problem.sol (P ∪ divisible S R α a) (γ.un S i) g ≤ (P.shift a).sol (γ.un S i) g) := by
    have e (k) := have h := (raw_cornered_eq_shift_and_divisor (S := S) (m := .zero) (γ.pos i) a).2 k; (mark_mono (γ.pos i) h.le).antisymm (mark_mono (γ.pos i) h.ge)
    obtain rfl := Subsingleton.elim ‹DecidableEq α› fun _ _ => Classical.propDecidable _
    simp only [SetLike.le_def, Problem.mem_sol, Problem.shift, divisible, Set.mem_union, or_imp, forall_and (α := S.Mark × _), Set.forall_mem_image, Set.forall_mem_range, e]
    exact ⟨fun _ h => ⟨h.1, fun w m => mem_baseChange.2 fun l => shift_le (m := w.1) (γ.pos i) (S.exponents (Pi.single 0 a)) (mem_baseChange.1 (h.2.1 m) l), h.2.2⟩,
      fun z _ h => ⟨h.1, fun w m =>
      Submodule.baseChange_mono R (by simp [z w m, Blocks.Mark.map_zero (γ.un_pos_blocks S i)]) (h.2.1 w m), h.2.2⟩⟩
  exact ⟨tendsto_nhds_unique ((x.union y).dim b) ((x.dim b).congr fun k => congrArg (fun A : Submodule R _ => rdim R A / _) (Problem.sol_union.trans (inf_of_le_left (key ..).1)).symm),
    fun z => tendsto_nhds_unique (y.dim b) ((x.dim b).congr fun k => congrArg (fun A : Submodule R _ => rdim R A / _)
      ((key ..).1.antisymm ((key ..).2 (Set.forall_mem_image.2 fun w m => z w m.1))))⟩

variable {γ}

theorem Test.shift (t : γ.Test (a + b₀) μ) (l : S.room ≤ b₀) : γ.Test b₀ fun _ _ W => μ (W.shift a) := by
  classical
  obtain ⟨grid, C, pos, high, h⟩ := t
  obtain ⟨grid, rfl⟩ := (Equiv.addRight fun _ : S.ι => (a : ℝ)).finsetCongr.surjective grid
  replace high (b) (m : b ∈ grid) (k) : b₀ ≤ b k := by simpa [add_comm] using high _ (Finset.mem_map_of_mem _ m) k
  have eq {α β : Type} [Fintype α] [Fintype β] (W : Problem S F α) (W' : Problem S F β) (g) {b} (m : b ∈ grid) :=
    γ.shift_eq W W' g b S.divides_room (fun k => (Nat.cast_le.2 l).trans (high b m k)) a
  have sum (f : _ → ℝ) : ∑ b ∈ (Equiv.addRight fun _ : S.ι => (a : ℝ)).finsetCongr grid, f b = ∑ b ∈ grid, f (b · + a) := Finset.sum_map ..
  simp only [sum] at h
  refine ⟨grid, C * 3, by positivity, high, fun {α} _ W => ⟨(h _).1.trans ?_, fun g W' => ?_⟩⟩
  · rw [Finset.sum_congr rfl fun b m => (eq W W 1 m).1]; exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => γ.dim_nonneg)
  have zero : μ (W.shift a ∪ .ker g ∪ .ker (1 : Matrix α α F)) = 0 := by simpa using (h (W.shift a ∪ .ker g ∪ .ker (1 : Matrix α α F))).1
  refine le_trans (b := _) ?_ ((add_le_add ((h (W.shift a)).2 g (W'.shift a)) ((h (W.shift a ∪ .ker g)).2 1 (.shift a (W ∪ .ker g)))).trans ?_)
  · exact le_of_eq_of_le (congrArg _ (by rw [zero]; ring)) (abs_add_le ..)
  rw [← mul_add, ← Finset.sum_add_distrib, mul_assoc, Finset.mul_sum _ _ 3]; gcongr with b m
  obtain ⟨-, x, y, z, u⟩ := eq W W' g m
  obtain ⟨p, q, -⟩ := eq (W ∪ .ker g) W 1 m
  have null {V} (s : V ⊆ W.shift a ∪ .ker g ∪ .shift a (W ∪ .ker g)) (o : V = W.shift a ∪ .ker g ∨ V = Problem.shift a (W ∪ .ker g)) :=
    abs_nonpos_iff.1 <| (γ.abs_defect_sub (a := (b · + a)) s).trans_eq <| Finset.sum_eq_zero fun T _ => by
      have k (V) := γ.shift_eq V W' g (b · + T.card) S.divides_room (fun k => le_add_of_le_of_nonneg ((Nat.cast_le.2 l).trans (high b m k)) (by simp)) a
      obtain rfl | rfl := o <;> simp only [add_right_comm _ (a : ℝ), k, sub_self]
  have one := (γ.defect_le (W := W.shift a ∪ .ker g ∪ .ker (1 : Matrix α α F)) (a := (b · + a))).trans_eq (c := 0) (by simp)
  rw [gap_one]
  linarith [null Set.subset_union_left (.inl rfl), null Set.subset_union_right (.inr rfl), (eq W' W' 1 m).2.1, γ.gap_nonneg W g W' b, γ.defect_nonneg (W := W) (a := b),
    γ.defect_nonneg (W := W') (a := b)]

theorem RegularFrom.shift (h : γ.RegularFrom S.room W) (a) : γ.RegularFrom (a + S.room) (W.shift a) := ⟨(h.1.image _).union (Set.countable_range _), fun b l => by
  have le (k) : S.room ≤ b k - a := le_sub_iff_add_le'.2 (mod_cast l k)
  simpa [h.2 _ le] using (γ.shift_eq W W 0 _ S.divides_room le a).2.1⟩

variable [IsHard (lin F)] [γ.HasSections] [NeZero b₀] [DecidableEq α]

theorem Test.modulo (t : γ.Test b₀ μ) {l : Filter T} {ρ} {A B I : T → Problem S F α} (count : ∀ᶠ i in l, (A i).Countable ∧ (B i).Countable ∧ (I i).Countable)
    (a : Omega.Small b₀ l ρ (γ.defect <| A ·)) (b : Omega.Small b₀ l ρ (γ.defect <| B ·)) (meet : Omega.Small b₀ l ρ fun i => γ.dim (B i ∪ I i))
    (left : Omega.Small b₀ l ρ fun i b => γ.dim (A i) b - γ.dim (graph (A i) (B i) (I i)) b)
    (right : Omega.Small b₀ l ρ fun i b => γ.dim (B i) b + γ.dim (A i ∪ I i) b - γ.dim (graph (A i) (B i) (I i)) b) :
    (Omega.Small b₀ l ρ fun i => γ.defect (A i ∪ I i)) ∧ (fun i => μ (A i) - μ (A i ∪ I i) - μ (B i)) =o[l] ρ := by
  let G (i) : Problem S F (α ⊕ α) := graph (A i) (B i) (I i)
  have facts : ∀ᶠ i in l, ∀ b : S.ι → ℝ, (∀ k, b₀ ≤ b k) → (γ.dim (A i ∪ I i ∪ .ker (.fromCols 1 (0 : Matrix α α F))) b = 0 ∧
      γ.gap (A i ∪ I i) (.fromCols 1 0) (G i ∪ .ker (.fromRows 0 (1 : Matrix α α F))) b = 0) ∧ γ.dim (A i ∪ I i) b = γ.dim (G i ∪ .ker (.fromRows 0 (1 : Matrix α α F))) b ∧
      γ.dim (B i ∪ I i) b = γ.dim (G i ∪ .ker (.fromRows (1 : Matrix α α F) 0)) b := count.mono fun i ⟨x, y, z⟩ b l => by
    have p := (iso_graph (A i) (B i) (I i)).1.gap γ (x.union z) ((countable_graph x y z).union (Set.countable_range _)) (pos_of_high l)
    have q := (iso_graph (A i) (B i) (I i)).2.gap γ (y.union z) ((countable_graph x y z).union (Set.countable_range _)) (pos_of_high l)
    exact ⟨p, by simpa [p.1, sub_eq_zero] using (γ.abs_dim_le_gap ..).trans p.2.le, by simpa [q.1, sub_eq_zero] using (γ.abs_dim_le_gap ..).trans q.2.le⟩
  have one := t.near (W := G) (W' := A) (g := fun _ => .fromRows 1 0) (meet.le' (facts.mono fun i h b l => (h b l).2.2.ge)) ((meet.add left).le' (facts.mono fun i h b l => by
    rw [gap, ← (h b l).2.2, (Set.union_eq_left (s := G i)).2 (by rintro _ ⟨w, m, rfl⟩; exact .inl (.inl ⟨w, m, by simp [Prod.map]⟩))]; linarith))
  have two := t.exact (W := G) (g := fun _ => .fromRows 0 1) (one.1.2 a) b (right.le' (facts.mono fun i h b l => by
    rw [gap, ← (h b l).2.1, (Set.union_eq_left (s := G i)).2 (by rintro _ ⟨w, m, rfl⟩; exact .inl (.inr ⟨w, m, by simp [Prod.map]⟩))]; linarith))
  have three := t.near (meet.le' (facts.mono fun i h b l => (h b l).1.1.trans_le γ.dim_nonneg)) (meet.le' (facts.mono fun i h b l => (h b l).1.2.trans_le γ.dim_nonneg))
  exact ⟨three.1.2 two.1, ((two.2.sub (one.2 (one.1.2 a))).sub (three.2 (three.1.2 two.1))).congr_left fun _ => by ring⟩

end Germs
end GaussianVarieties
