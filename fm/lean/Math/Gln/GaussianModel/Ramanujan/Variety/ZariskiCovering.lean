import Gln.GaussianModel.Ramanujan.Variety.Points.Topology

noncomputable section
namespace RamanujanBound.Variety
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {Γ : Type} [Group Γ]

variable (X Γ) in
structure Covering where
  I : Ideal X.A
  [homog : X.Homog I]
  move : X.Point → X.Point → Γ
  move_mul {x y z : X.Point} : x ∈ X.zeros I → x ≤ y → y ≤ z → move x y * move y z = move x z

attribute [instance] Covering.homog

namespace Covering
variable (C : X.Covering Γ)

abbrev Z : Set X.Point := X.zeros C.I

theorem move_self {x : X.Point} (h : x ∈ C.Z) : C.move x x = 1 := by simpa using C.move_mul h le_rfl le_rfl

@[simps] def comap (f : Map Y X) : Y.Covering Γ where
  I := C.I.map f.ring
  move x y := C.move (f.pt x) (f.pt y)
  move_mul h a b := C.move_mul (f.le_pt.2 h) (f.pt_mono a) (f.pt_mono b)

@[simps] def inf {Γ' : Type} [Group Γ'] (C' : X.Covering Γ') : X.Covering (Γ × Γ') where
  I := C.I ⊔ C'.I
  move x y := (C.move x y, C'.move x y)
  move_mul h a b := Prod.ext (C.move_mul (le_sup_left.trans (α := Ideal X.A) h) a b) (C'.move_mul (le_sup_right.trans (α := Ideal X.A) h) a b)

@[ext] structure Piece where
  pts : Set (X.Point × Γ)
  mem_Z {x γ} : (x, γ) ∈ pts → x ∈ C.Z
  closed : IsClosed {x | ∃ γ, (x, γ) ∈ pts}
  spec {x y γ} : (x, γ) ∈ pts → x ≤ y → (y, γ * C.move x y) ∈ pts
  unique {x γ δ} : (x, γ) ∈ pts → (x, δ) ∈ pts → γ = δ

namespace Piece
variable {C}

def base (T : C.Piece) : Set X.Point := {x | ∃ γ, (x, γ) ∈ T.pts}

instance : PartialOrder C.Piece := .lift pts fun _ _ => Piece.ext

theorem isClosed_inter [IsNoetherianRing X.A] (T U : C.Piece) : IsClosed {x | ∃ γ, (x, γ) ∈ T.pts ∩ U.pts} := by
  obtain ⟨t, ht⟩ := exists_finset_generic (T.closed.inter U.closed)
  convert (t.finite_toSet.inter_of_left {x | ∃ γ, (x, γ) ∈ T.pts ∩ U.pts}).isClosed_biUnion fun x _ => isClosed_Ici (a := x)
  refine Set.Subset.antisymm (fun y ⟨γ, a, b⟩ => ?_) (Set.iUnion₂_subset fun x ⟨_, γ, a, b⟩ y l => ⟨_, T.spec a l, U.spec b l⟩)
  obtain ⟨x, hx, l⟩ := (ht y).1 ⟨⟨γ, a⟩, γ, b⟩
  obtain ⟨⟨δ, c⟩, ε, d⟩ := (ht x).2 ⟨x, hx, le_rfl⟩
  obtain rfl := mul_right_cancel ((T.unique (T.spec c l) a).trans (U.unique b (U.spec d l)))
  exact Set.mem_biUnion (x := x) ⟨hx, δ, c, d⟩ l

instance [IsNoetherianRing X.A] : SemilatticeInf C.Piece where
  inf T U := ⟨T.pts ∩ U.pts, fun h => T.mem_Z h.1, T.isClosed_inter U, fun h l => ⟨T.spec h.1 l, U.spec h.2 l⟩, fun h h' => T.unique h.1 h'.1⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

instance : OrderBot C.Piece where
  bot := ⟨∅, by simp, by simp, by simp, by simp⟩
  bot_le _ := Set.empty_subset _

instance instSMul : SMul Γ C.Piece where
  smul δ T :=
    { pts := {p | (p.1, δ⁻¹ * p.2) ∈ T.pts}
      mem_Z := T.mem_Z
      closed := by convert T.closed using 3 with x; exact ((mul_left_surjective δ⁻¹).exists (p := fun γ => (x, γ) ∈ T.pts)).symm
      spec h l := by simpa [mul_assoc] using T.spec h l
      unique h h' := by simpa using T.unique h h' }

@[simp] theorem mem_smul {δ γ : Γ} {x : X.Point} {T : C.Piece} : (x, γ) ∈ (δ • T).pts ↔ (x, δ⁻¹ * γ) ∈ T.pts := .rfl

instance instMulAction : MulAction Γ C.Piece where
  one_smul T := by ext ⟨x, γ⟩; simp
  mul_smul a b T := by ext ⟨x, γ⟩; simp [mul_assoc]

def comap (T : C.Piece) (f : Map Y X) : (C.comap f).Piece where
  pts := {p | (f.pt p.1, p.2) ∈ T.pts}
  mem_Z h := f.le_pt.1 (T.mem_Z h)
  closed := T.closed.preimage f.continuous_pt
  spec h l := T.spec h (f.pt_mono l)
  unique := T.unique

end Piece

def closure (x : X.Point) (h : x ∈ C.Z) (γ : Γ) : C.Piece where
  pts := {p | x ≤ p.1 ∧ p.2 = γ * C.move x p.1}
  mem_Z m := le_trans (α := Ideal X.A) h m.1
  closed := by convert isClosed_Ici (a := x); ext; simp
  spec m l := ⟨m.1.trans l, by obtain ⟨a, e⟩ := m; dsimp only at a e ⊢; rw [e, mul_assoc, C.move_mul h a l]⟩
  unique m m' := m.2.trans m'.2.symm

structure Compact where
  piece : C.Piece
  V : X.Mod
  [finite : Module.Finite X.A V]
  supp_le : X.supp V ⊆ piece.base

attribute [instance] Compact.finite

end Covering
end RamanujanBound.Variety
