import Gln.GaussianModel.Foundations.Lines.Frame

namespace GaussianFoundations.Lines
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {ι : Sort*} {S T : Set Λ} {i : Λ} {X Y C K : L}

theorem Lies.mono' (h : Lies S X) (l : S ⊆ T) : Lies T X := fun i hi => h i fun m => hi (l m)
theorem lies_univ (X : L) : Lies Set.univ X := fun _ h => (h trivial).elim
theorem Free.lies (h : Free i X) : Lies {i}ᶜ X := fun j hj => by simp_all
theorem free_of_lies (h : Lies {i}ᶜ X) : Free i X := h i (by simp)
theorem lies_sSup {s : Set L} (h : ∀ X ∈ s, Lies S X) : Lies S (sSup s) := fun i hi => Legs.free_sSup fun X m => h X m i hi
theorem lies_sInf {s : Set L} (h : ∀ X ∈ s, Lies S X) : Lies S (sInf s) := fun i hi => Legs.free_sInf fun X m => h X m i hi
theorem lies_iSup {X : ι → L} (h : ∀ n, Lies S (X n)) : Lies S (⨆ n, X n) := lies_sSup (Set.forall_mem_range.2 h)
theorem lies_iInf {X : ι → L} (h : ∀ n, Lies S (X n)) : Lies S (⨅ n, X n) := lies_sInf (Set.forall_mem_range.2 h)
@[simp] theorem lies_bot : Lies S (⊥ : L) := by simpa using lies_sSup (S := S) (s := (∅ : Set L)) (by simp)
@[simp] theorem lies_top : Lies S (⊤ : L) := by simpa using lies_sInf (S := S) (s := (∅ : Set L)) (by simp)
theorem Lies.sup (h : Lies S X) (k : Lies S Y) : Lies S (X ⊔ Y) := sSup_pair (a := X) ▸ lies_sSup (by simp [h, k])
theorem Lies.inf (h : Lies S X) (k : Lies S Y) : Lies S (X ⊓ Y) := sInf_pair (a := X) ▸ lies_sInf (by simp [h, k])
theorem lies_proj (hC : Lies S C) (hK : Lies S K) (hX : Lies S X) : Lies S (proj C K X) := (hX.sup hK).inf hC
theorem lies_total {u v : ℝ → L} {t} (hu : ∀ s, Lies S (u s)) (hv : ∀ s, Lies S (v s)) : Lies S (total u v t) :=
  lies_iSup fun _ => (hu _).inf (hv _)
theorem lies_ite {p : Prop} [Decidable p] (h : p → Lies S X) (k : ¬p → Lies S Y) : Lies S (if p then X else Y) := by
  split_ifs with c
  exacts [h c, k c]
theorem lies_finsetSup {ι : Type*} {s : Finset ι} {X : ι → L} (h : ∀ n ∈ s, Lies S (X n)) : Lies S (s.sup X) :=
  Finset.sup_induction lies_bot (fun _ a _ b => a.sup b) h
theorem lies_finsetInf {ι : Type*} {s : Finset ι} {X : ι → L} (h : ∀ n ∈ s, Lies S (X n)) : Lies S (s.inf X) :=
  Finset.inf_induction lies_top (fun _ a _ b => a.inf b) h

section
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r : N} (A : Line L r) {k l : Fin 8}
theorem Line.lies_diag (h : k ≠ l) (c : ℝ) : Lies {(r, k), (r, l)} (A.diag k l c) := (A.isGraph h).lies c
theorem Line.lies_rem {S c} {X : L} (h : Lies S (proj ((A.tripod k).deg c) (A.diag k l c) X)) : Lies S (A.rem k l c X) := h
end

macro "leg_sets" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible exact Set.Subset.rfl
  | with_reducible exact Ne.symm ‹_›
  | ((try with_reducible refine Set.Subset.antisymm_iff.2 ?_)
     simp [Set.insert_subset_iff] <;> first | with_reducible assumption | grind)
  | grind)

syntax "lies_atom" : tactic
syntax "lies_rule" : tactic
syntax "legs_step" : tactic

macro_rules | `(tactic| lies_atom) => `(tactic| first
  | assumption | apply Graded.lies_deg | apply Graded.lies_x | apply Tripod.lies_m | apply Line.Point.lies | apply Line.lies_diag
  | (apply Tripod.IsGraph.lies; assumption) | (apply Free.lies; assumption)
  | solve_by_elim (maxDepth := 3) (transparency := .reducible) -exfalso -symm -intro -constructor only [*])

macro_rules | `(tactic| lies_rule) => `(tactic| first
  | apply Lies.inf | apply Lies.sup | apply lies_bot | apply lies_top | apply lies_iSup | apply lies_iInf | apply lies_proj
  | apply lies_total | apply Line.lies_rem | apply lies_ite | apply lies_finsetSup | apply lies_finsetInf | apply lies_univ
  | apply lies_sSup | apply lies_sInf)

macro_rules | `(tactic| legs_step) => `(tactic| first
  | ((with_reducible apply Lies.mono')
     focus ((with_reducible lies_atom) <;> first | with_reducible assumption | positivity | leg_sets)
     leg_sets)
  | with_reducible lies_rule
  | with_reducible apply free_of_lies
  | ((with_reducible first | show _ ⊆ (_ : Set _) | show Disjoint (_ : Set _) _ | show _ = _ | show ¬_ | show _ ∈ (_ : Set _)); leg_sets))

macro "legs" : tactic => `(tactic| focus ((repeat' (intros; first | with_reducible assumption | legs_step)); done))

theorem Lies.mono (h : Lies S X) (l : S ⊆ T := by legs) : Lies T X := h.mono' l
theorem Lies.free (h : Lies S X) (l : i ∉ S := by legs) : Free i X := h i l

theorem Lies.inter {U : Set Λ} (h : Lies S X) (k : Lies T X) (l : S ∩ T ⊆ U := by grind) : Lies U X := fun i hi => by
  by_cases m : i ∈ S
  exacts [k i fun n => hi (l ⟨m, n⟩), h i m]

namespace IsGround
variable {P : L → Prop} (h : IsGround P)
include h
protected theorem iSup {X : ι → L} (k : ∀ n, P (X n)) : P (⨆ n, X n) := h.sSup (Set.forall_mem_range.2 k)
protected theorem iInf {X : ι → L} (k : ∀ n, P (X n)) : P (⨅ n, X n) := h.sInf (Set.forall_mem_range.2 k)
protected theorem bot : P ⊥ := by simpa using h.sSup (s := ∅) (by simp)
protected theorem top : P ⊤ := by simpa using h.sInf (s := ∅) (by simp)
protected theorem sup (a : P X) (b : P Y) : P (X ⊔ Y) := sSup_pair (a := X) ▸ h.sSup (by simp [a, b])
protected theorem inf (a : P X) (b : P Y) : P (X ⊓ Y) := sInf_pair (a := X) ▸ h.sInf (by simp [a, b])
protected theorem proj (a : P C) (b : P K) (c : P X) : P (proj C K X) := h.inf (h.sup c b) a
protected theorem total {u v : ℝ → L} (a : ∀ s, P (u s)) (b : ∀ s, P (v s)) (t) : P (total u v t) :=
  h.iSup fun _ => h.inf (a _) (b _)
end IsGround

end GaussianFoundations.Lines
