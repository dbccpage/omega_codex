import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Hom
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Defs

noncomputable section
namespace FormsAsCovers.Summit.Counted
open Grand Grand.Limit FormsAsCovers.Graph Filter

variable {P P' : Type} {d d' : ℕ} [Meets d P] [Meets d' P'] {W : Counted P} {W' : Counted P'} {Q : W.Atlas → Prop}

theorem exists_countableUnitData_of_eventually (h : ∀ᶠ A in W.models, Q A) : ∃ D : W.CountableUnitData, ∀ A : W.Atlas, A.Obeys D → Q A := by
  obtain ⟨S, sub, count, le⟩ := mem_countableGenerate_iff.1 h
  have := count.to_subtype
  choose D e using fun s : S => sub s.2
  refine ⟨⟨fun B => ⋃ s, (D s).units B, ⋃ s, (D s).first, fun B => ⋃ s, (D s).later B, Set.countable_iUnion (D · |>.countable.1),
    fun B => ⟨Set.countable_iUnion fun s => ((D s).countable.2 B).1, Set.countable_iUnion fun s => ((D s).countable.2 B).2⟩⟩, fun A k => le fun s m => (e ⟨s, m⟩).le ?_⟩
  exact ⟨fun _ _ i => k.units _ _ (Set.mem_iUnion.2 ⟨_, i⟩), fun n => (k.first n).mono fun _ i => Set.mem_iUnion.2 ⟨_, i⟩,
    fun l => (k.later l).mono fun _ i => Set.mem_iUnion.2 ⟨_, i⟩⟩

theorem exists_atlas (h : ∀ᶠ A in W.models, Q A) (s : ℕ → Finset W.E) : ∃ A, Q A ∧ ∀ n, ∀ ψ ∈ s n, ψ ∈ (A.piece n).V := by
  classical
  obtain ⟨⟨D, h⟩, t, count, dense⟩ := And.intro (exists_countableUnitData_of_eventually h) W.separable
  choose u le using fun B => Set.countable_iff_exists_subset_range.1 (count.union (D.countable.2 B).1)
  obtain ⟨f, one, two⟩ := exists_seq_of_forall_finset_exists (fun y : ℕ × W.Piece => y.2.Narrows D.first ∧ ∀ i ≤ y.1, ∀ ψ ∈ s i, ψ ∈ y.2.V)
    (fun x y => x.1 < y.1 ∧ x.2.V ≤ y.2.V ∧ y.2.Narrows (x.2.own ∪ D.later x.2) ∧ ∀ i ≤ y.1, u x.2 i ∈ y.2.V) fun l _ => by
      obtain ⟨n, big⟩ := (l.eventually_all.2 fun x _ => eventually_gt_atTop x.1).exists
      choose b span using fun B : W.Piece => B.fg
      obtain ⟨B, mem, k⟩ := Source.exists_piece ((Finset.Iic n).biUnion s ∪ l.biUnion fun x => b x.2 ∪ (Finset.Iic n).image (u x.2))
        (D.countable.1.union (l.countable_toSet.biUnion fun x _ => x.2.countable_auxSet.union (D.countable.2 x.2).2))
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_image] at mem
      exact ⟨(n, B), ⟨k.mono Set.subset_union_left, fun i a ψ m => mem ψ (.inl ⟨i, a, m⟩)⟩, fun x m => ⟨big x m,
        span x.2 ▸ Submodule.span_le.2 fun ψ i => mem ψ (.inr ⟨x, m, .inl i⟩), k.mono fun _ i => .inr (Set.mem_biUnion m i),
        fun i a => mem _ (.inr ⟨x, m, .inr ⟨i, a, rfl⟩⟩)⟩⟩
  have big : ∀ n, n ≤ (f n).1 := StrictMono.id_le fun _ _ l => (two _ _ l).1
  have has (m) {ψ} (i : ψ ∈ t ∪ D.units (f m).2) : ∃ n, ψ ∈ (f n).2.V :=
    let ⟨i, e⟩ := le _ i; ⟨m + i + 1, e ▸ (two m _ (by omega)).2.2.2 i (le_trans (by omega) (big _))⟩
  refine ⟨⟨(f · |>.2), monotone_nat_of_le_succ fun n => (two _ _ n.lt_succ_self).2.1, fun {m n} l => ?_, fun ψ ε p => ?_⟩,
    h _ ⟨fun m _ i => has m (.inr i), (one · |>.1), fun l => (two _ _ l).2.2.1.mono Set.subset_union_right⟩, fun n => (one n).2 n (big n)⟩
  · obtain rfl | l := l.eq_or_lt
    · exact (f m).2.chart.axioms.narrow
    exact ((f m).2.tendsto_base (B := (f n).2) (f := id) (.id _) (fun _ => rfl) (fun _ i => (two _ _ l).2.1 i) (fun δ p => ⟨δ, p, by simp⟩)
      ((two _ _ l).2.2.1.mono (by simp))).congr fun _ => Set.image_id _
  · obtain ⟨χ, m, l⟩ := dense ψ ε p
    exact (has 0 (.inl m)).imp fun _ i => ⟨χ, i, l⟩

instance : W.models.NeBot := ⟨fun e => (exists_atlas (W := W) (Q := fun _ => False) (by simp [e]) fun _ => ∅).choose_spec.1⟩

variable (W) in
def aligned : Filter W.Atlas where
  sets := {U | ∃ s : ℕ → Finset W.E, ∀ᶠ A in W.models, (∀ n, ∀ ψ ∈ s n, ψ ∈ (A.piece n).V) → A ∈ U}
  univ_sets := ⟨fun _ => ∅, by simp⟩
  sets_of_superset h l := h.imp fun _ h => h.mono fun _ h k => l (h k)
  inter_sets := by
    classical
    exact fun ⟨s, a⟩ ⟨t, b⟩ => ⟨s ⊔ t, (a.and b).mono fun _ h k =>
      ⟨h.1 fun n _ m => k n _ (Finset.mem_union_left _ m), h.2 fun n _ m => k n _ (Finset.mem_union_right _ m)⟩⟩

theorem aligned_le : W.aligned ≤ W.models := fun _ h => ⟨fun _ => ∅, Eventually.mono h fun _ m _ => m⟩

instance : W.aligned.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨s, h⟩ => (exists_atlas h s).imp fun _ k => k.1 k.2

theorem Atlas.eventually_maps (A : W.Atlas) (f : W.Hom W'.toSource) : ∀ᶠ B in W'.aligned, ∀ n, f.Maps (A.piece n) (B.piece n) := by
  choose s S count h using fun n => f.exists_maps (A.piece n)
  exact ⟨s, (W'.eventually_narrows (Set.countable_iUnion count)).mono fun B k l n => h n _ (l n) ((k n).mono (Set.subset_iUnion S n))⟩

def Atlas.hom {A : W.Atlas} {B : W'.Atlas} {f : W.Hom W'.toSource} (h : ∀ n, f.Maps (A.piece n) (B.piece n)) {pull : (P → ℝ) → P' → ℝ} (k : IsPull pull)
    (val : ∀ ψ, (W'.val · (f.exp ψ)) = pull (W.val · ψ)) (le : ∃ C > 0, ∀ p, pull weak p ≤ C * weak p) : A.model.Hom B.model pull where
  isPull := k
  change := f.change
  exp n := (h n).exp
  maps n := (h n).chart
  val _ ψ := val ψ
  weak := le

theorem eventually_symmetric (f : W.Hom W.toSource) : ∀ᶠ A in W.models, ∀ m, ∀ᶠ n in atTop, f.Maps (A.piece m) (A.piece n) := by
  choose s S count h using f.exists_maps
  refine (CountableUnitData.eventually (W := W) ⟨(s ·), ∅, S, by simp [count, Finset.countable_toSet]⟩).mono fun A k m => ?_
  filter_upwards [eventually_gt_atTop m, (s (A.piece m)).eventually_all.2 fun ψ i =>
    (eventually_atTop (p := fun n => ψ ∈ (A.piece n).V)).2 ((k.units m ψ i).imp fun _ i _ l => A.mono l i)] with n l mem
  exact h _ _ mem (k.later l)

end FormsAsCovers.Summit.Counted
