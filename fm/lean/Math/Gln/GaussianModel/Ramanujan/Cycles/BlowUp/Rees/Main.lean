import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.Rees.ExceptionalDivisors

namespace RamanujanBound.Variety
open Blowing
variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective] {ι : Type} {z : ι → X.Point}

omit [IsAlgClosed k] in
theorem Crossing.of_disjoint (h : ∀ i, X.SmoothAlong (z i).ideal) (s : ∀ i, (X.cut (z i).ideal).SmoothAlong ⊥)
    (d : ∀ i j y, z i ≤ y → z j ≤ y → i = j) : Crossing z := fun y _ => by
  by_cases! n : ∀ i, ¬ z i ≤ y
  · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp [Smoothness.Independent, n]⟩
  obtain ⟨i, l⟩ := n
  obtain ⟨c, t, ind, e⟩ := (s i).exists_independent l (h i y l)
  refine ⟨Fin c, inferInstance, fun _ => i, _, ind, fun j => ⟨l, e.mem _ (by simp)⟩, fun j l' => ?_⟩
  obtain rfl := d i j y l l'
  simpa [Ideal.ofList, Set.range] using e.span

theorem Crossing.nonempty_blowUp [IsDomain X.A] [Fintype ι] (c : Crossing z) (h : ∀ i, X.SmoothAlong (z i).ideal) (n : ∀ i, (z i).ideal ≠ ⊥) :
    Nonempty (BlowUp z) := by
  classical
  obtain ⟨R⟩ := nonempty_rees z
  replace c (i x) (l : z i ≤ x) : ∃ y, x ≤ y ∧ Nonempty (Equations k (fun i => (z i).ideal) y.ideal) := by
    obtain ⟨y, le, m⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ => True) x trivial
    obtain ⟨σ, _, b, s, ind, mem, span⟩ := c y fun _ => m.2 trivial
    exact ⟨y, le, ⟨σ, b, s, h i y (l.trans le), ind, fun j => (mem j).2, span⟩⟩
  exact ⟨{
    W := R.W, map := R.map, form := R.f, exceptional := R.exceptional, injective := R.injective, surjective := R.surjective n, dim := R.dim n
    degrees g := ⟨(R.e g).1, -(R.e g).2, R.e.injective (by ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply])⟩
    ample := R.ample, smooth := R.smooth c, smooth_cut := R.smooth_cut c, integral := R.integral c n, lift := R.lift
    flat := flatOn_of_lifts _ fun _ => R.isRees.smooth_away, flat_centre := R.flat_centre c, conical := R.conical c }⟩

end RamanujanBound.Variety
