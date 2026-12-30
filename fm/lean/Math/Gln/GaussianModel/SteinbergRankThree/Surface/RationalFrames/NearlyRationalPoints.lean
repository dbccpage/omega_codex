import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Defs
namespace SteinbergRankThree.Surface.Var.RationalField
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {Φ : Type} [Group Φ]
  [TopologicalSpace Φ] {R : v.RationalField Φ} {φ : Φ} {x x' : P} (h : R.Moves φ x x')
include h

theorem Moves.frequently {ι : Type} [Finite ι] {A : Ω.Sub ι} {Y} {ε : ℝ} (a : R.field A) (y : v.Values A Y) (p : 0 < ε) :
    ∃ᶠ z in S.generic, (∃ g : G, g • x = z) ∧ ∃ C, R.const C ∧ dist (Y z) C ≤ ε := frequently_iff.2 fun m => by
  obtain ⟨_, -, o⟩ := exists_on (R.act φ A)
  obtain ⟨Y', y', -⟩ := v.exists_values (R.field_le (R.act.mem φ a)) o
  obtain ⟨g, C, c, s, -, d, -⟩ := h ι A Y Y' a y y' _ m ε p
  exact ⟨_, s, ⟨g, rfl⟩, C, c, d⟩

theorem Moves.dense : ∃ᶠ z in S.generic, ∃ g : G, g • x = z :=
  (h.frequently (ι := Unit) R.field.top (v.values_const v.const.top) one_pos).mono fun _ => And.left

theorem Moves.points : ∃ l ≤ S.generic, l.NeBot ∧ ∀ {ι : Type} [Finite ι] {A : Ω.Sub ι} {Y}, R.field A → v.Values A Y → NearlyIn R.const l Y := by
  let s := {u : Set P | ∃ (ι : Type) (_ : Finite ι) (A : Ω.Sub ι) (Y : _), R.field A ∧ v.Values A Y ∧ ∃ ε > 0,
    ∀ᶠ z in S.generic, ∀ C, R.const C → dist (Y z) C ≤ ε → z ∈ u}
  have g {u} (m : u ∈ S.generic) : u ∈ s :=
    ⟨Unit, _, _, _, R.field.top, v.values_const v.const.top, 1, one_pos, mem_of_superset m fun _ z _ _ _ => z⟩
  suffices i : ∀ {u u'}, u ∈ s → u' ∈ s → u ∩ u' ∈ s from
    ⟨⟨s, g univ_mem, fun ⟨ι, _, A, Y, a, y, ε, p, k⟩ l => ⟨ι, _, A, Y, a, y, ε, p, k.mono fun _ k C c d => l (k C c d)⟩, i⟩, fun _ => g,
      forall_mem_nonempty_iff_neBot.1 fun u ⟨ι, _, A, Y, a, y, ε, p, k⟩ =>
        ((h.frequently a y p).and_eventually k).exists.imp fun _ ⟨⟨_, C, c, d⟩, k⟩ => k C c d,
      fun a y ε p => ⟨_, _, _, _, a, y, ε, p, .of_forall fun _ C c d => ⟨C, c, d⟩⟩⟩
  rintro _ _ ⟨ι, _, A, Y, a, y, ε, p, k⟩ ⟨κ, _, B, Z, b, z, δ, q, l⟩
  refine ⟨_, inferInstance, A.prod B, _, R.field.toClass.prod a b, y.prod z, _, lt_min p q, ?_⟩
  filter_upwards [k, l] with u k l C c d
  rw [le_min_iff] at d
  exact ⟨k (C.map .fst) (R.const.map c) (by simpa using (dist_map_le .fst _ _).trans d.1),
    l (C.map .snd) (R.const.map c) (by simpa using (dist_map_le .snd _ _).trans d.2)⟩

end SteinbergRankThree.Surface.Var.RationalField
