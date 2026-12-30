import Gln.GaussianModel.Ramanujan.Pigeonhole.Basic

noncomputable section
namespace RamanujanBound
open GaussianFoundations Lin.Sub Finset

variable {L : Lin} [Ranked L] {ι : Type} [Fintype ι]

variable (L ι) in
structure Grading where
  piece : ι → Flag.Map (L.Sub ι) (L.Sub Unit)
  grades : Flag.Grades univ (fun _ => 1) piece
  piece_diag (i X) : piece i (diag X) = X i
  mem (P : Class L) (i) {X} : P X → P (piece i X)

namespace Pigeon
variable [LinearOrder ι]

def pieceAt (i : ι) (X : L.Sub ι) : L.Sub Unit := (X ⊓ axes (Set.Ici i)).map (.pull fun _ => i)

theorem rk_pieceAt (i : ι) (X : L.Sub ι) : rk (pieceAt i X) = rk (X ⊓ axes (Set.Ici i)) - rk (X ⊓ axes (Set.Ioi i)) := by
  rw [← rk_exact (.pull fun _ : Unit => i) (X ⊓ axes (Set.Ici i)), eq_sub_iff_add_eq']; congr 2
  ext x; simp [funext_iff]; grind

omit [Ranked L] in
theorem pieceAt_diag (i : ι) (X : ι → L.Sub Unit) : pieceAt i (diag X) = X i := by
  refine le_antisymm (map_le_iff.2 fun x h => by simpa using mem_diag.1 h.1 i) fun x h =>
    Lin.Sub.mem_map.2 ⟨Pi.single i (x ()), ⟨mem_diag.2 fun j => ?_, mem_axes.2 (by grind)⟩, by simp⟩
  by_cases e : j = i <;> simp [e, h]

theorem sum_pieceAt (X : L.Sub ι) (s : Finset ι) (u : IsUpperSet (s : Set ι)) : ∑ i ∈ s, rk (pieceAt i X) = rk (X ⊓ axes s) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s l ih =>
    have e : (s : Set ι) = Set.Ioi a := Set.ext fun b => ⟨l b, fun h : a < b => by simpa [h.ne'] using u h.le (by simp)⟩
    rw [sum_insert fun h => (l a h).false, ih (e ▸ isUpperSet_Ioi a), rk_pieceAt, coe_insert, e]; simp

def gradingOfOrder : Grading L ι where
  piece i := .ofQuot (pieceAt i) (fun _ _ _ => by unfold pieceAt; gcongr)
    (by convert pieceAt_diag (L := L) i fun _ => ⊤; ext; simp) _ _ one_pos fun X => (one_mul _).trans (rk_pieceAt i X)
  grades := ⟨by simp, fun X => by
    change ∑ i, 1 * rk (pieceAt i X) = _
    simpa using sum_pieceAt X univ (by simpa using isUpperSet_univ)⟩
  piece_diag := pieceAt_diag
  mem P _ _ h := P.map (P.inf h (axes_mem ..))

end Pigeon

namespace Grading
variable (G : Grading L ι) (y : GaussianFoundations.Flag (L.Sub ι))

theorem piece_axes (i) (A : Set ι) [DecidablePred (· ∈ A)] : G.piece i (axes A) = if i ∈ A then ⊤ else ⊥ := by
  rw [axes_eq_diag, G.piece_diag]

@[simp] theorem map_piece_obs (i) (f : ι → ℝ) : (obs f).map (G.piece i) = .const (f i) := by ext1; simp [piece_axes, Flag.const_apply]

def level (i : ι) : ℝ := (y.map (G.piece i)).mean

theorem sum_level : ∑ i, G.level y i = y.mean := by simpa [level] using G.grades.mean y

theorem pair_obs_le_sum_level (f : ι → ℝ) : y.pair (obs f) ≤ ∑ i, f i * G.level y i := by simpa [level] using G.grades.pair_le y (obs f)

theorem meanOn_le (A : Finset ι) : y.meanOn (axes A) ≤ ∑ i ∈ A, G.level y i := by
  classical simpa [level, piece_axes, apply_ite] using G.grades.meanOn_le y (axes A)

variable {y} {c : ℝ}

theorem le_level (h : .const c ≤ y) (i) : c ≤ G.level y i := by simpa [level] using Flag.mean_mono (Flag.map_mono (G.piece i) h)
theorem level_le (h : y ≤ .const c) (i) : G.level y i ≤ c := by simpa [level] using Flag.mean_mono (Flag.map_mono (G.piece i) h)

end Grading

variable (L) in
theorem exists_grading (f : ι → ℝ) : ∃ G : Grading L ι, ∀ y : GaussianFoundations.Flag _, y.pair (obs f) = ∑ i, f i * G.level y i := by
  let o : LinearOrder ι := .lift' (fun i => toLex (f i, Fintype.equivFin ι i)) fun i j h => by simp_all
  have m : Monotone f := fun i j h => Prod.Lex.monotone_fst _ _ h
  refine ⟨Pigeon.gradingOfOrder, fun y => ?_⟩
  rw [← Pigeon.gradingOfOrder.grades.pair_eq y (obs f) fun s t => ?_]
  · simp [Grading.level]
  · have := Pigeon.sum_pieceAt (y s) {i | t ≤ f i} fun i j l => by simpa using (le_trans · (m l))
    simp only [coe_filter, mem_univ, true_and] at this
    rw [observable_apply, ← this, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [Grading.piece_axes]; split <;> simp_all <;> rfl

instance : Nonempty (Grading L ι) := ⟨(exists_grading L 0).choose⟩

@[simp] theorem rk_diag (X : ι → L.Sub Unit) : rk (diag X) = ∑ i, rk (X i) := by
  obtain ⟨G⟩ : Nonempty (Grading L ι) := inferInstance
  simp [← G.grades.rk_eq (diag X), G.piece_diag]

theorem norm_observable_sq (f : ι → ℝ) : ‖obs (L := L) f‖ ^ 2 = ∑ i, f i ^ 2 := by
  obtain ⟨G, h⟩ := exists_grading L f
  rw [← Flag.pair_self, h]; simp [Grading.level, sq]

theorem mean_observable (f : ι → ℝ) : (obs (L := L) f).mean = ∑ i, f i := by
  obtain ⟨G, -⟩ := exists_grading L f
  simp [← G.sum_level, Grading.level]

end RamanujanBound
