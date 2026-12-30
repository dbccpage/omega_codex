import Gln.Reciprocity.FontaineMazur.Ground.Embedding

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

namespace IndexRelabelling

@[simps] def even : ℕ ↪ ℕ := ⟨fun n => 2 * n, fun _ _ h => by simpa using h⟩

@[simps] def odd : ℕ ↪ ℕ := ⟨fun n => 2 * n + 1, fun _ _ h => by simpa using h⟩

def join (f g : ℕ ↪ ℕ) (h : ∀ m n, f m ≠ g n) : ℕ ↪ ℕ where
  toFun n := if n % 2 = 0 then f (n / 2) else g (n / 2)
  inj' m n e := by
    dsimp only at e
    split_ifs at e
    · have := f.injective e; omega
    · exact (h _ _ e).elim
    · exact (h _ _ e.symm).elim
    · have := g.injective e; omega

variable (f g : ℕ ↪ ℕ) (h : ∀ m n, f m ≠ g n)

theorem join_apply (n : ℕ) : join f g h n = if n % 2 = 0 then f (n / 2) else g (n / 2) := rfl

@[simp] theorem join_even (n : ℕ) : join f g h (2 * n) = f n := by simp [join_apply]

@[simp] theorem join_odd (n : ℕ) : join f g h (2 * n + 1) = g n := by
  simp [join_apply]; omega

@[simp] theorem even_trans_join : even.trans (join f g h) = f := by ext; simp

@[simp] theorem odd_trans_join : odd.trans (join f g h) = g := by ext; simp

end IndexRelabelling

open IndexRelabelling in
structure Ground (Λ : DepthSpace) extends Bundle Λ where
  isNeutral : toBundle.IsNeutral
  dim_eq : toBundle.dim = 1
  rename : (ℕ ↪ ℕ) → Embedding toBundle toBundle
  rename_refl : rename (.refl ℕ) = .refl _
  rename_trans : ∀ f g, rename (f.trans g) = (rename f).trans (rename g)
  tensor : Tensor toBundle toBundle toBundle
  left_eq : tensor.left = (rename even).sub
  right_eq : tensor.right = (rename odd).sub
  lat_unit : ∀ Y, tensor.lat Y toBundle.o = (rename even).lat Y
  lat_natural : ∀ {f g h : ℕ ↪ ℕ}, even.trans h = f.trans even → odd.trans h = g.trans odd →
    ∀ Y Z, (rename h).lat (tensor.lat Y Z) = tensor.lat ((rename f).lat Y) ((rename g).lat Z)
  lat_comm : ∀ {h : ℕ ↪ ℕ}, even.trans h = odd → odd.trans h = even →
    ∀ Y Z, (rename h).lat (tensor.lat Y Z) = tensor.lat Z Y
  lat_assoc : ∀ {h : ℕ ↪ ℕ}, (even.trans even).trans h = even →
    (odd.trans even).trans h = even.trans odd → odd.trans h = odd.trans odd →
    ∀ X Y Z, (rename h).lat (tensor.lat (tensor.lat X Y) Z) = tensor.lat X (tensor.lat Y Z)
  exists_constants : ∀ n : ℕ, 0 < n →
    ∃ c : BoundedLatticeHom (Submodule ℚ (Fin n → ℚ)) toBundle.Sub,
      ∀ V, val (c V) = (Module.finrank ℚ V : ℝ) / n ∧ Bundle.Sub.DegGE (c V) 0

namespace Ground

attribute [instance] isNeutral
attribute [simp] dim_eq rename_refl

variable {Λ : DepthSpace} (G : Ground Λ) (f g : ℕ ↪ ℕ) (h : ∀ m n, f m ≠ g n) (S : G.Sub) (Y : G.Lat)

instance : Coe (Ground Λ) (Bundle Λ) := ⟨toBundle⟩

theorem rename_rename_sub : (G.rename g).sub ((G.rename f).sub S) = (G.rename (f.trans g)).sub S := by
  rw [G.rename_trans]; rfl

theorem rename_rename_lat : (G.rename g).lat ((G.rename f).lat Y) = (G.rename (f.trans g)).lat Y := by
  rw [G.rename_trans]; rfl

theorem unit_lat : G.tensor.lat G.o Y = (G.rename IndexRelabelling.odd).lat Y := by
  have ne : ∀ m n, IndexRelabelling.odd m ≠ IndexRelabelling.even n := fun m n => by simp; omega
  rw [← G.lat_comm (h := IndexRelabelling.join _ _ ne) (by simp) (by simp), G.lat_unit, rename_rename_lat,
    IndexRelabelling.even_trans_join]

def tensorOn : Tensor G.toBundle G.toBundle G.toBundle := G.tensor.map (G.rename (IndexRelabelling.join f g h))

@[simp] theorem tensorOn_left : (G.tensorOn f g h).left S = (G.rename f).sub S := by
  simp [tensorOn, left_eq, rename_rename_sub]

@[simp] theorem tensorOn_right : (G.tensorOn f g h).right S = (G.rename g).sub S := by
  simp [tensorOn, right_eq, rename_rename_sub]

@[simp] theorem tensorOn_lat_o : (G.tensorOn f g h).lat Y G.o = (G.rename f).lat Y := by
  simp [tensorOn, lat_unit, rename_rename_lat]

@[simp] theorem tensorOn_o_lat : (G.tensorOn f g h).lat G.o Y = (G.rename g).lat Y := by
  simp [tensorOn, unit_lat, rename_rename_lat]

end Ground

end FontaineMazurTheory
