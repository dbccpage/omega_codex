import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology

variable {L : Lin} [World L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {A : Posn → L.Sub ι}

theorem IsRat.scale (r : IsRat Θ Θ.field A) (a b) : IsRat Θ Θ.field (scale Θ a b A) := by
  obtain ⟨κ, _, X, B, f, x, y, e⟩ := r
  refine ⟨κ, ‹_›, _, _, f, Θ.tr_mem a x, Θ.tr_mem b y, fun t => ?_⟩
  have z := Θ.tr_mem (t + b - a) y
  rw [Square.scale, e, (Θ.tr a).map_map f (Class.inf _ x z), (Θ.tr a).map_inf x z, Θ.tr_tr _ _ y, Θ.tr_tr _ _ y, sub_add_cancel, add_comm]

theorem IsRat.mirror (r : IsRat Θ Θ.field A) : IsRat Θ Θ.field (mirror Θ A) := by
  obtain ⟨κ, _, X, B, f, x, y, e⟩ := r
  refine ⟨κ, ‹_›, _, _, f, y, x, fun t => ?_⟩
  have z := Θ.tr_mem (-t) y
  rw [Square.mirror, e, (Θ.tr t).map_map f (Class.inf _ x z), (Θ.tr t).map_inf x z, Θ.tr_tr_neg _ y, inf_comm]

theorem mirror_mirror (m : ∀ t, Θ.field (A t)) : mirror Θ (mirror Θ A) = A := funext fun t => by simp [mirror, Θ.tr_tr_neg _ (m _)]

variable [Sheaves L] [Places L] {Q : Square Θ}

private theorem move (f : Q.IsFn₂ A) {u v : Posn → Posn} (c : Tendsto v (cocompact Posn) (cocompact Posn))
    (h : ∀ R : Posn → L.Sub ι, IsRat Θ Θ.field R → IsRat Θ Θ.field fun t => Θ.tr (u t) (R (v t))) : Q.IsFn₂ fun t => Θ.tr (u t) (A (v t)) := by
  refine ⟨.of_near (f.sites.imp fun _ h => ⟨h.1, fun _ => Θ.on_tr _ (f.mem _) (h.2 _)⟩) fun ε e => ?_, fun _ => Θ.tr_mem _ (f.mem _)⟩
  obtain ⟨R, r, near⟩ := f.exists_rat e
  exact ⟨_, (h R r).isFn, (c.eventually near).mono fun t => ((Θ.tr _).dist_eq (f.mem _) ((r.isFn₂ (Q := Q)).mem _)).trans_le⟩

protected theorem IsFn₂.scale (f : Q.IsFn₂ A) (a b) : Q.IsFn₂ (scale Θ a b A) :=
  move f (by simpa only [add_sub_assoc] using Posn.tendsto_add_cocompact (b - a)) fun _ r => r.scale a b

protected theorem IsFn₂.mirror (f : Q.IsFn₂ A) : Q.IsFn₂ (mirror Θ A) := move f Posn.tendsto_neg_cocompact fun _ r => r.mirror

end RankTwoForms.Square
