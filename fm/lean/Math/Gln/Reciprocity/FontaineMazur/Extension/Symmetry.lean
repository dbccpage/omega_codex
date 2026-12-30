import Gln.Reciprocity.FontaineMazur.Extension.Defs

noncomputable section

namespace FontaineMazurTheory

namespace IndexRelabelling

theorem ext_even_odd {f g : ℕ ↪ ℕ} (h : ∀ n, f (2 * n) = g (2 * n)) (h' : ∀ n, f (2 * n + 1) = g (2 * n + 1)) :
    f = g := by
  ext n
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  exacts [h k, h' k]

variable (f g f' g' : ℕ ↪ ℕ)

def sides : ℕ ↪ ℕ := join (f.trans even) (g.trans odd) fun _ _ => by simp; omega

@[simp] theorem sides_even (n : ℕ) : sides f g (2 * n) = 2 * f n := join_even ..

@[simp] theorem sides_odd (n : ℕ) : sides f g (2 * n + 1) = 2 * g n + 1 := join_odd ..

@[simp] theorem even_trans_sides : even.trans (sides f g) = f.trans even := even_trans_join ..

@[simp] theorem odd_trans_sides : odd.trans (sides f g) = g.trans odd := odd_trans_join ..

@[simp] theorem sides_trans_sides : (sides f g).trans (sides f' g') = sides (f.trans f') (g.trans g') :=
  ext_even_odd (by simp) (by simp)

@[simp] theorem sides_refl : sides (.refl ℕ) (.refl ℕ) = .refl ℕ := ext_even_odd (by simp) (by simp)

end IndexRelabelling

namespace Ground

variable {Λ : DepthSpace} (G : Ground Λ)

@[simp] theorem rename_sides_left (f g S) :
    (G.rename (IndexRelabelling.sides f g)).sub (G.tensor.left S) = G.tensor.left ((G.rename f).sub S) := by
  simp only [left_eq, rename_rename_sub, IndexRelabelling.even_trans_sides]

@[simp] theorem rename_sides_right (f g S) :
    (G.rename (IndexRelabelling.sides f g)).sub (G.tensor.right S) = G.tensor.right ((G.rename g).sub S) := by
  simp only [right_eq, rename_rename_sub, IndexRelabelling.odd_trans_sides]

@[simp] theorem rename_sides_lat (f g Y Z) : (G.rename (IndexRelabelling.sides f g)).lat (G.tensor.lat Y Z) =
    G.tensor.lat ((G.rename f).lat Y) ((G.rename g).lat Z) := G.lat_natural (by simp) (by simp) Y Z

@[ext] structure Symmetry where
  map : Embedding G.toBundle G.toBundle
  wide : Embedding G.toBundle G.toBundle
  wide_left : ∀ S, wide.sub (G.tensor.left S) = G.tensor.left (map.sub S)
  wide_lat : ∀ Y, wide.lat (G.tensor.lat Y G.o) = G.tensor.lat (map.lat Y) G.o
  wide_right : ∀ S, wide.sub (G.tensor.right S) = G.tensor.right S
  wide_rename : ∀ f S, wide.sub ((G.rename (IndexRelabelling.sides (.refl ℕ) f)).sub S) =
    (G.rename (IndexRelabelling.sides (.refl ℕ) f)).sub (wide.sub S)

namespace Symmetry

variable {G}

attribute [simp] wide_left wide_lat wide_right

instance instMonoid : Monoid G.Symmetry where
  one := ⟨.refl _, .refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  mul σ τ := ⟨τ.map.trans σ.map, τ.wide.trans σ.wide, by simp, by simp, by simp, by simp [wide_rename]⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem one_map : (1 : G.Symmetry).map = .refl _ := rfl

@[simp] theorem one_wide : (1 : G.Symmetry).wide = .refl _ := rfl

@[simp] theorem mul_map (σ τ : G.Symmetry) : (σ * τ).map = τ.map.trans σ.map := rfl

@[simp] theorem mul_wide (σ τ : G.Symmetry) : (σ * τ).wide = τ.wide.trans σ.wide := rfl

@[simps] def rename (f : ℕ ↪ ℕ) : G.Symmetry where
  map := G.rename f
  wide := G.rename (IndexRelabelling.sides f (.refl ℕ))
  wide_left := by simp
  wide_lat := by simp
  wide_right := by simp
  wide_rename g S := by simp only [rename_rename_sub, IndexRelabelling.sides_trans_sides]; rfl

@[simp] theorem rename_refl : (rename (.refl ℕ) : G.Symmetry) = 1 := Symmetry.ext (by simp) (by simp)

theorem rename_trans (f g : ℕ ↪ ℕ) : (rename (f.trans g) : G.Symmetry) = rename g * rename f :=
  Symmetry.ext (G.rename_trans f g) (by simp only [rename_wide, mul_wide, ← G.rename_trans, IndexRelabelling.sides_trans_sides]; rfl)

end Symmetry

end Ground

end FontaineMazurTheory
