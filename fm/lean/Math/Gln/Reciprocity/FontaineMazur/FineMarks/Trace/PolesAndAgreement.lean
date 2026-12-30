import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.Defs
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Group

noncomputable section

open Function FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine

variable {I : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} {A B R : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
  [∀ i, AddCommGroup (R i)] [∀ i, Finite (R i)] {ι : ∀ i, A i →+ B i} {e d : I → ℝ}

theorem Scale.Small.isApproxSubgroupOn_of_upTo {x : ∀ i, (P i).Point (B i)} (small : S.Small e)
    (h : ∀ i, IsCrudeSubgroupUpTo (e i) (d i) (ι i) (x i)) : S.IsCrudeSubgroupOn ι x :=
  ⟨⟨small.mono fun i => (h i).zero⟩, ⟨small.mono fun i => (h i).self⟩, ⟨small.mono fun i => (h i).neg⟩⟩

namespace Elements

variable (E : Elements S β) [S.Moderate A] [S.Moderate R]

theorem le_dim_groupOn {x : ∀ i, (P i).Point (B i)} (small : S.Small e)
    (h : ∀ i, IsCrudeSubgroupUpTo (e i) (d i) (ι i) (x i)) (inj : ∀ i, Injective (ι i)) :
    E.value d ≤ E.dim (E.groupOn x ι) := by
  rw [E.dim_groupOn (small.isApproxSubgroupOn_of_upTo h) inj]
  exact E.value_le_of_le small fun i => by linarith [(h i).large.trans ((β i).inner_le_pair _ _)]

section

variable (X L : AddSubgroup (E.El fun i => A i × R i)) (w w' : E.El R →+ E.El R)

abbrev agreeing : AddSubgroup (E.El fun i => A i × R i) := X ⊓ L.comap (E.both E.fst (w.comp E.snd))

variable [E.IsDef X] [E.IsDef L] [E.IsDefHom w] [E.IsDefHom w']

theorem dim_le_add_pole : E.dim X ≤ E.entropy R + E.dim (X ⊓ E.snd.ker) := by
  linarith [E.dim_map_add X E.snd, E.dim_le (X.map E.snd)]

theorem dim_agreeing_add_le : E.dim (E.agreeing X L w) + E.dim (E.agreeing X L w') + E.rank (w - w') ≤
    2 * E.entropy R + 2 * E.dim (X ⊓ E.snd.ker) + E.dim (L ⊓ E.fst.ker) := by
  have a := E.dim_sup_add_dim_inf (E.agreeing X L w) (E.agreeing X L w')
  have b := E.dim_mono (X := E.agreeing X L w ⊔ E.agreeing X L w') (X' := X) (sup_le inf_le_left inf_le_left)
  obtain ⟨Y, _, eq⟩ : ∃ Y, E.IsDef Y ∧ E.agreeing X L w ⊓ E.agreeing X L w' = Y := ⟨_, inferInstance, rfl⟩
  have c := E.dim_mono (X := Y ⊓ E.snd.ker) (X' := X ⊓ E.snd.ker) (inf_le_inf_right _ (eq ▸ inf_le_left.trans inf_le_left))
  have d := E.dim_le_of_injOn ((Y.map E.snd).map (w - w')) (L ⊓ E.fst.ker) (E.map fun _ => .inr _ _)
    (by subst eq; rintro _ ⟨_, ⟨y, h, rfl⟩, rfl⟩; simpa using L.sub_mem h.1.2 h.2.2) (by simp)
  rw [eq] at a
  linarith [E.dim_le_add_pole X, E.dim_map_add Y E.snd, E.dim_map_add (Y.map E.snd) (w - w'),
    E.dim_mono (X := Y.map E.snd ⊓ (w - w').ker) inf_le_right, E.rank_add_dim_ker (w - w')]

theorem dim_agreeing (u : E.El R →+ E.El A) (l : E.El A →+ E.El R) [E.IsDefHom u] [E.IsDefHom l]
    (hu : ∀ f z, E.pair f z ∈ X ↔ u z = f) (hl : L = E.graph l) :
    E.dim (E.agreeing X L w) = E.entropy R - E.rank (l.comp u - w) := by
  rw [← E.dim_eq_of_bijOn (l.comp u - w).ker (E.agreeing X L w) (E.both u (.id _)) (by simp [hu, hl, sub_eq_zero])
    (by simp) (by simp +contextual [E.forall_pair, hu, hl, sub_eq_zero])]
  linarith [E.rank_add_dim_ker (l.comp u - w)]

end

variable {x : ∀ i, (P i).Point (B i × R i)} {l : ∀ i, (P i).Point (A i × R i)}

theorem value_vectorPole (hx : S.IsCrudeSubgroupOn (fun i => (ι i).prodMap (.id (R i))) x) (inj : ∀ i, Injective (ι i)) :
    (E.value fun i => vectorPole (β i) (ι i) (x i)) =
      E.dim (E.groupOn x (fun i => (ι i).prodMap (.id (R i))) ⊓ E.snd.ker) := by
  rw [← snd_map, E.dim_groupOn_inf_ker hx fun i => (inj i).prodMap injective_id]
  unfold vectorPole
  congr! 4
  ext ⟨a, b⟩; simp [AddSubgroup.mem_prod]

theorem value_formPole (hl : S.IsCrudeSubgroup₂ l) : (E.value fun i => formPole (β i) (l i)) = E.dim (E.group l ⊓ E.fst.ker) := by
  refine (E.dim_group_inf_range l fun _ => .inr _ _).symm.trans ?_
  congr 2
  exact E.range_map_eq_ker (by simp [eq_comm])

theorem value_agreement (hx : S.IsCrudeSubgroupOn (fun i => (ι i).prodMap (.id (R i))) x) (inj : ∀ i, Injective (ι i))
    (hl : S.IsCrudeSubgroup₂ l) {θ : ∀ i, R i → R i} (hθ : S.IsCrudeSubgroup₂ fun i => (P i).noise fun z : R i × R i => z.2 - θ i z.1)
    {w : E.El R →+ E.El R} [E.IsDefHom w]
    (eq : (E.group fun i => (P i).noise fun z : R i × R i => z.2 - θ i z.1) = E.graph w) :
    (E.value fun i => agreement (β i) (ι i) (x i) (l i) (θ i)) =
      E.dim (E.agreeing (E.groupOn x fun i => (ι i).prodMap (.id (R i))) (E.group l) w) := by
  have crude := (hx.sum ((hl.sum hθ).on fun _ => .id _)).of_range (fun i => triangle (R i) (ι i))
    fun i v => ⟨((v.1, v.2.1), (v.1, v.2.2), v.2), rfl⟩
  have tri (i) : triangle (R i) (ι i) =
    ((ι i).prodMap (.fst _ _)).prod (((AddMonoidHom.id _).prodMap (.snd _ _)).prod (.snd _ _)) := rfl
  refine (E.dim_groupOn crude fun i a b h => Prod.ext congr($h.2.1.1) congr($h.2.2)).symm.trans <|
    E.dim_eq_of_bijOn _ _ (E.both E.fst (E.fst.comp E.snd)) ?_ ?_ ?_ <;>
    simp only [mem_groupOn, E.group_sum_of_arrow hx.self (hl.sum hθ).self, E.group_sum_of_arrow hl.self hθ.self, eq, tri]
  · simp +contextual [E.forall_pair]
  · simp only [E.forall_pair]; intro f z r h k
    obtain ⟨rfl, rfl⟩ : f = 0 ∧ z = 0 := by simpa using k
    simpa [eq_comm] using (E.mem_prod.1 (E.mem_prod.1 h).2).2
  · exact E.forall_pair.2 fun f z h => ⟨E.pair f (E.pair z (w z)), by simpa using h⟩

end Elements

end FontaineMazurTheory.Fine
