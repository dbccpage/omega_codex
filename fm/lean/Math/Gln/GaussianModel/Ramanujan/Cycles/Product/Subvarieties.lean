import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

noncomputable section
namespace RamanujanBound.Variety.Point
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Variety k} (x : X.Point) (y : Y.Point) {z : (X.prod Y).Point}

omit [IsAlgClosed k] in
private theorem le_iff : x.ideal.map (X.fst Y).ring ⊔ y.ideal.map (X.snd Y).ring ≤ z.ideal ↔ x ≤ (X.fst Y).pt z ∧ y ≤ (X.snd Y).pt z :=
  sup_le_iff.trans (and_congr (X.fst Y).le_pt.symm (X.snd Y).le_pt.symm)

def prod : (X.prod Y).Point where
  ideal := x.ideal.map (X.fst Y).ring ⊔ y.ideal.map (X.snd Y).ring
  isPrime := by
    have := Dim.isDomain_tensor (k := k) (X.A ⧸ x.ideal) (Y.A ⧸ y.ideal)
    have := RingHom.ker_isPrime (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k x.ideal) (Ideal.Quotient.mkₐ k y.ideal))
    rwa [Algebra.TensorProduct.map_ker _ _ (Ideal.Quotient.mkₐ_surjective k _) (Ideal.Quotient.mkₐ_surjective k _),
      show RingHom.ker (Ideal.Quotient.mkₐ k x.ideal) = _ from Ideal.mk_ker, show RingHom.ker (Ideal.Quotient.mkₐ k y.ideal) = _ from Ideal.mk_ker] at this
  relevant l := have ⟨z, a, b⟩ := exists_pt_prod X Y x y; z.relevant (l.trans ((le_iff x y).2 ⟨a.ge, b.ge⟩))

variable {x y} in
theorem prod_le : x.prod y ≤ z ↔ x ≤ (X.fst Y).pt z ∧ y ≤ (X.snd Y).pt z := le_iff x y

@[simp] theorem fst_prod : (X.fst Y).pt (x.prod y) = x :=
  have ⟨_, a, b⟩ := exists_pt_prod X Y x y
  le_antisymm ((Map.pt_mono _ (prod_le.2 ⟨a.ge, b.ge⟩)).trans a.le) (prod_le.1 le_rfl).1

@[simp] theorem snd_prod : (X.snd Y).pt (x.prod y) = y :=
  have ⟨_, a, b⟩ := exists_pt_prod X Y x y
  le_antisymm ((Map.pt_mono _ (prod_le.2 ⟨a.ge, b.ge⟩)).trans b.le) (prod_le.1 le_rfl).2

variable [X.Projective] [Y.Projective]

@[simp] theorem dim_prod : (x.prod y).dim = x.dim + y.dim := by
  obtain ⟨w, l, a, b, e⟩ := exists_le_prod X Y (x.fst_prod y).ge (x.snd_prod y).ge
  rwa [← l.antisymm (prod_le.2 ⟨a.ge, b.ge⟩)]

variable {x y} in
theorem isMax_prod : IsMax (x.prod y) ↔ IsMax x ∧ IsMax y := by simp only [← dim_eq_zero, dim_prod, Nat.add_eq_zero_iff]

theorem prod_pt (h : IsMax z) : ((X.fst Y).pt z).prod ((X.snd Y).pt z) = z := by
  obtain ⟨v, rfl⟩ := exists_coords h
  refine (isMax_prod.2 ?_).eq_of_le (prod_le.2 ⟨le_rfl, le_rfl⟩)
  simp only [← Coords.pt_map, Coords.isMax_pt, and_self]

end RamanujanBound.Variety.Point
