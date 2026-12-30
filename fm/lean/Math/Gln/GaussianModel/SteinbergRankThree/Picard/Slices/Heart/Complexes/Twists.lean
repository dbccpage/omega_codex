import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.PositiveTwists

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits Triangles

variable {ι 𝒜 : Type} [Fintype ι] [DecidableEq ι] [SmallCategory 𝒜] [Abelian 𝒜] {P Y : ModuleCochainComplex₂ ι 𝒜} {W a b c : ι → ℕ} {k : ι}

theorem up_injective (a : ι → ℕ) : Function.Injective (up (𝒜 := 𝒜) a) := (up_equivalence a).1.1

def move (a : ι → ℤ) (E : Cls (Der ι 𝒜)) : Cls (Der ι 𝒜) := ((up_equivalence fun k => (-a k).toNat).1.2 (up (fun k => (a k).toNat) E)).choose

theorem up_move (a : ι → ℤ) (E : Cls (Der ι 𝒜)) : up (fun k => (-a k).toNat) (move a E) = up (fun k => (a k).toNat) E :=
  ((up_equivalence _).1.2 _).choose_spec

theorem up_move_eq {a : ι → ℤ} {E : Cls (Der ι 𝒜)} (c : ι → ℕ) (h : ∀ k, b k + a k = c k) : up b (move a E) = up c E := by
  apply up_injective fun k => (-a k).toNat
  rw [up_up, add_comm, ← up_up, up_move, up_up, up_up]
  exact congr(up $(funext fun k => by have := h k; simp only [Pi.add_apply]; omega) E)

instance : AddAction (ι → ℤ) (Cls (Der ι 𝒜)) where
  vadd := move
  zero_vadd _ := up_injective 0 (up_move_eq _ (by simp))
  add_vadd a b E := up_injective (fun k => (-a k).toNat + (-b k).toNat) <|
    (up_move_eq (fun k => (a k).toNat + (b k).toNat) fun k => by simp only [Pi.add_apply]; omega).trans
      ((up_move_eq (a := a) (fun k => (a k).toNat + (-b k).toNat) fun k => by omega).trans (up_move_eq (a := b) _ fun k => by omega)).symm

theorem vadd_eq_move (a : ι → ℤ) (E : Cls (Der ι 𝒜)) : a +ᵥ E = move a E := rfl

theorem natCast_vadd (E : Cls (Der ι 𝒜)) : (fun k => (a k : ℤ)) +ᵥ E = up a E := up_zero.symm.trans (up_move_eq _ (by simp))

theorem single_vadd (E : Cls (Der ι 𝒜)) : (Pi.single k 1 : ι → ℤ) +ᵥ E = up (Pi.single k 1) E :=
  up_zero.symm.trans (up_move_eq _ (by simp [Pi.single_apply]))

theorem vadd_cls (h : ∀ n, Reg (a + 1) (Y.X n)) : (fun k => (a k : ℤ)) +ᵥ cls (loc.obj Y) = cls (loc.obj ((twist a).obj Y)) := (natCast_vadd _).trans (up_cls h)

theorem tri_vadd {A E Q : Cls (Der ι 𝒜)} (a : ι → ℤ) (h : Tri A E Q) : Tri (a +ᵥ A) (a +ᵥ E) (a +ᵥ Q) :=
  (up_equivalence fun k => (-a k).toNat).2 _ _ _ (by simpa only [vadd_eq_move, up_move] using tri_up h)

theorem shift_vadd (a : ι → ℤ) (E : Cls (Der ι 𝒜)) : shift (a +ᵥ E) = a +ᵥ shift E :=
  up_injective (fun k => (-a k).toNat) (by simp only [vadd_eq_move, up_move, up_shift])

theorem vadd_zero (a : ι → ℤ) : a +ᵥ (zero : Cls (Der ι 𝒜)) = zero := by
  obtain ⟨t, m, u, v, w⟩ := tri_vadd a (tri_zero (-a +ᵥ (zero : Cls (Der ι 𝒜))))
  rw [vadd_neg_vadd] at v w
  exact u.symm.trans (cls_eq.2 ⟨(t.isZero₁_of_isZero₂₃ m ((isZero_zero _).of_iso (cls_eq.1 v).some) ((isZero_zero _).of_iso (cls_eq.1 w).some)).isoZero⟩)

theorem euler (k : ι) (E : Cls (Der ι 𝒜)) : ∃ D, Tri E D E ∧ Tri ((-Pi.single k 1 : ι → ℤ) +ᵥ E) D ((Pi.single k 1 : ι → ℤ) +ᵥ E) := by
  obtain ⟨P, p, e⟩ := exists_isReg ((-Pi.single k 1 : ι → ℤ) +ᵥ E)
  obtain rfl := eq_neg_vadd_iff.1 e
  rw [neg_vadd_vadd, single_vadd, single_vadd, p.up, (p.twist _).up, ← (p.cones k).1]
  exact ⟨_, tri_of_mem (Pretriangulated.binaryBiproductTriangle_distinguished _ _), tri_cone _⟩

end SteinbergRankThree.Picard.Slices.Cubes
