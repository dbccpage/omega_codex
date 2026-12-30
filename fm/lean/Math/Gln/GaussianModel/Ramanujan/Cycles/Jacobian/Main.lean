import Gln.GaussianModel.Ramanujan.Cycles.Jacobian.HyperplaneClass

namespace RamanujanBound.Variety

variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective] {B : Type*} [AddCommGroup B] [IsAddTorsionFree B]

theorem IsAdditive.point_eq (hk : ∀ u : kˣ, IsOfFinOrder u) {x y y' : X.Point} {l : X.Mod → B} (hl : IsAdditive (Set.Ici x) l)
    (hy : x ≤ y) (hy' : x ≤ y') (my : IsMax y) (my' : IsMax y') : l y.sheaf = l y'.sheaf := by
  induction x using WellFoundedGT.induction generalizing y y' with | _ x ih
  obtain d | d | d : x.dim = 0 ∨ x.dim = 1 ∨ 2 ≤ x.dim := by omega
  · rw [Point.dim_eq_zero] at d
    rw [d.eq_of_ge hy, d.eq_of_ge hy']
  · exact Jacobian.curve hk hl d hy my hy' my'
  refine Jacobian.connected d (S := {z | ∀ w, z ≤ w → IsMax w → l y.sheaf = l w.sheaf}) (fun z xz w zw => ?_) hy hy' my my'
    (fun w h _ => by rw [my.eq_of_le h]) y' le_rfl my'
  obtain ⟨v, wv, mv⟩ := w.exists_isMax
  exact ⟨fun H u wu => H u (zw.trans wu), fun H u zu mu => (H v wv mv).trans (ih z xz (hl.mono fun _ => xz.le.trans) (zw.trans wv) zu mv mu)⟩

end RamanujanBound.Variety
