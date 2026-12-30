import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.LocalTransfer

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {c c' : Loc v} {X X' : Matrix (Fin n) (Fin n) (Loc v)}

local notation "o" => algebraMap (v.adicCompletionIntegers E) (Loc v)

theorem basic_ne : basic c X ≠ 0 ↔ (∀ i j, ‖X i j‖ ≤ 1) ∧ ‖disc c X‖ = 1 := by rw [basic, ite_ne_right_iff, and_iff_left one_ne_zero]

theorem basic_eq_one (h : basic c X ≠ 0) : basic c X = 1 := ite_eq_left (basic_ne.1 h)

theorem basic_congr (h : basic c X ≠ 0 ↔ basic c' X' ≠ 0) : basic c X = basic c' X' := by
  by_cases z : basic c X = 0
  · rw [z, (not_iff_not.1 h).1 z]
  · rw [basic_eq_one z, basic_eq_one (h.1 z)]

theorem norm_basic : ‖basic c X‖ ≤ 1 := by unfold basic; split_ifs <;> simp

theorem compact_basic : HasCompactSupport (basic (n := n) c) :=
  .intro (isCompact_closedBall 0 1).matrix fun _ => not_imp_comm.1 fun h i j => mem_closedBall_zero_iff.2 ((basic_ne.1 h).1 i j)

theorem exists_integer {x : Loc v} (l : ‖x‖ ≤ 1) : ∃ y, o y = x := ⟨⟨x, mem_integers.2 l⟩, rfl⟩

theorem exists_integers (l : ∀ i j, ‖X i j‖ ≤ 1) : ∃ Y : Matrix (Fin n) (Fin n) _, Y.map o = X := ⟨fun i j => ⟨_, mem_integers.2 (l i j)⟩, rfl⟩

theorem norm_integer (x) : ‖o x‖ ≤ 1 := mem_integers.1 x.2

theorem norm_eq_one {x} : ‖o x‖ = 1 ↔ IsUnit x := by
  rw [← not_iff_not, Cusp.isUnit_iff_norm]; exact (norm_integer x).lt_iff_ne.symm

def Whole (g : Matrix (Fin n) (Fin n) (Quad c)) : Prop := ∀ i j, ‖(g i j).re‖ ≤ 1 ∧ ‖(g i j).im‖ ≤ 1

theorem Whole.move {g : Matrix (Fin n) (Fin n) (Quad c)} (w : Whole g) (l : ‖c‖ ≤ 1) (h : ∀ i j, ‖X i j‖ ≤ 1) :
    (∀ i j, ‖move g X i j‖ ≤ 1) ∧ ‖disc c (move g X)‖ ≤ ‖disc c X‖ := by
  obtain ⟨c, rfl⟩ := exists_integer l
  obtain ⟨X, rfl⟩ := exists_integers h
  obtain ⟨g, rfl⟩ : ∃ g' : Matrix (Fin n) (Fin n) (Quad c), g'.map (quadMap o rfl) = g :=
    ⟨fun i j => ⟨⟨_, mem_integers.2 (w i j).1⟩, _, mem_integers.2 (w i j).2⟩, rfl⟩
  rw [← map_move, ← map_disc, ← map_disc, disc_move, map_mul, norm_mul]
  exact ⟨fun _ _ => norm_integer _, mul_le_of_le_one_left (norm_nonneg _) (norm_integer _)⟩

theorem basic_move {g : GL (Fin n) (Quad c)} (l : ‖c‖ ≤ 1) (w : Whole g.1) (w' : Whole g⁻¹.1) : basic c (move g.1 X) = basic c X := by
  have key {g : GL (Fin n) (Quad c)} {X} (w : Whole g.1) (w' : Whole g⁻¹.1) (h : basic c X ≠ 0) : basic c (move g.1 X) ≠ 0 := by
    rw [basic_ne] at h ⊢
    have a := w.move l h.1
    have b := (w'.move l a.1).2
    rw [move_inv_move] at b
    exact ⟨a.1, (a.2.antisymm b).trans h.2⟩
  exact basic_congr ⟨fun h => by simpa only [move_inv_move] using key w' w h, key w w'⟩

theorem basic_form (l : ‖c‖ ≤ 1) {t : Fin n → Loc v} (u : ∀ i, ‖t i‖ = 1) (y) : basic c (form c y t) ≠ 0 ↔ ∀ i, ‖y i‖ ≤ 1 := by
  obtain ⟨c, rfl⟩ := exists_integer l
  choose s e using fun i => exists_integer (u i).le
  obtain rfl := funext e
  replace u (i) := norm_eq_one.1 (u i)
  refine basic_ne.trans ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨X, e⟩ := exists_integers h.1
    obtain ⟨z, t, rfl⟩ := Cell.exists_form (c := c) (X := X) fun k l => by
      rw [← norm_eq_one, map_disc, ← submatrix_map, e, form, minor_move, ← diagonal_map (map_zero _), submatrix_map, ← map_disc, norm_eq_one]
      exact cell_diagonal.2 u k l
    rw [map_form] at e
    rw [(form_injective (fun i => (u i).map o) e.symm).1]
    exact fun _ => norm_integer _
  · choose z e using fun i => exists_integer (h i)
    obtain rfl := funext e
    rw [← map_form, ← map_disc, norm_eq_one]
    exact ⟨fun _ _ => norm_integer _, (cell_form.2 u).disc⟩

theorem basic_coe {g : GL (Fin n) (Loc v)} : basic 0 g.1 ≠ 0 ↔ g ∈ maximalCompact n v := by
  rw [basic_ne, disc_zero]
  constructor
  · rintro ⟨l, u⟩
    obtain ⟨X, e⟩ := exists_integers l
    exact ⟨GeneralLinearGroup.mk'' X (norm_eq_one.1 (by rwa [RingHom.map_det, RingHom.mapMatrix_apply, e])), Units.ext e⟩
  · rintro ⟨g, rfl⟩
    exact ⟨fun _ _ => norm_integer _, (congrArg _ (RingHom.map_det o g.1)).symm.trans (norm_eq_one.2 g.det.isUnit)⟩

theorem basic_long {g : GL (Fin n) (Loc v)} : basic 0 g.1 ≠ 0 ↔ long * g ∈ maximalCompact n v :=
  basic_coe.trans (mul_mem_cancel_left (show long ∈ maximalCompact n v from ⟨long, map_long _⟩)).symm

end RamanujanBound.Change.Compare
