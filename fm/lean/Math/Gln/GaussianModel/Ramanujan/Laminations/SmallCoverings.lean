import Gln.GaussianModel.Ramanujan.Variety.ZariskiCovering

namespace RamanujanBound.Variety.Covering

variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {Γ Γ' : Type} [Group Γ] [Group Γ'] {C : X.Covering Γ}

def Piece.Around (T : C.Piece) (y : X.Point) (γ : Γ) : Prop := ∀ x ∈ C.Z, x ≤ y → ∀ δ, δ * C.move x y = γ → (x, δ) ∈ T.pts

variable (C) in
class Small : Prop where
  out (y : X.Point) (γ : Γ) : ∃ T : C.Piece, T.Around y γ

theorem Piece.Around.mem {T : C.Piece} {y γ} (h : T.Around y γ) (z : y ∈ C.Z) : (y, γ) ∈ T.pts :=
  h y z le_rfl γ (by rw [C.move_self z, mul_one])

theorem Piece.Around.of_le {T : C.Piece} {x y γ} (h : T.Around y (γ * C.move x y)) (l : x ≤ y) : T.Around x γ :=
  fun w z m δ e => h w z (m.trans l) δ (by rw [← e, mul_assoc, C.move_mul z m l])

theorem Piece.Around.smul {T : C.Piece} {y γ} (h : T.Around y γ) (δ : Γ) : (δ • T).Around y (δ * γ) :=
  fun x z l ε e => Piece.mem_smul.2 (h x z l _ (by rw [mul_assoc, e, inv_mul_cancel_left]))

theorem Piece.Around.comap {T : C.Piece} {f : Map Y X} {y γ} (h : T.Around (f.pt y) γ) : (T.comap f).Around y γ :=
  fun _ z l δ e => h _ (f.le_pt.2 z) (f.pt_mono l) δ e

instance [h : C.Small] (f : Map Y X) : (C.comap f).Small := ⟨fun y γ => let ⟨_, a⟩ := h.out (f.pt y) γ; ⟨_, a.comap⟩⟩

instance {C' : X.Covering Γ'} [h : C.Small] [h' : C'.Small] : (C.inf C').Small where
  out y γ := by
    obtain ⟨T, a⟩ := h.out y γ.1
    obtain ⟨T', a'⟩ := h'.out y γ.2
    refine ⟨⟨{p | (p.1, p.2.1) ∈ T.pts ∧ (p.1, p.2.2) ∈ T'.pts}, fun m => sup_le (α := Ideal X.A) (T.mem_Z m.1) (T'.mem_Z m.2), ?_,
      fun m l => ⟨T.spec m.1 l, T'.spec m.2 l⟩, fun m n => Prod.ext (T.unique m.1 n.1) (T'.unique m.2 n.2)⟩, fun x z l δ e =>
      ⟨a x (le_sup_left.trans (α := Ideal X.A) z) l _ (congrArg Prod.fst e), a' x (le_sup_right.trans (α := Ideal X.A) z) l _ (congrArg Prod.snd e)⟩⟩
    convert T.closed.inter T'.closed using 1
    ext; simp

end RamanujanBound.Variety.Covering
