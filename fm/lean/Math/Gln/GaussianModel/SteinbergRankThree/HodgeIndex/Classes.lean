import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.Main

noncomputable section

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] (V : Variety Ω) {X Y : Sys Ω}

@[irreducible] def classes : Classes V.toPolarised := V.nonempty_classes.some

def Cl : Type := V.classes.Cl

instance : NormedAddCommGroup V.Cl := V.classes.group
instance : InnerProductSpace ℝ V.Cl := V.classes.space
instance : CompleteSpace V.Cl := V.classes.complete
instance : LorentzAxis V.Cl := V.classes.lorentz

def cls (X : Sys Ω) : V.Cl := V.classes.cls X

def chern (X : Sys Ω) : V.Cl := X.rank • V.cls X

variable {V}

theorem cls_of_not (x : ¬V.Finite X) : V.cls X = 0 := V.classes.junk x
theorem cls_mul (x : V.Finite X) (y : V.Finite Y) : V.cls (X * Y) = V.cls X + V.cls Y := V.classes.mul x y
theorem hasVolume (x : V.Finite X) : V.HasVolume X (V.cls X ⬝ V.cls X) := V.classes.volume x
theorem dense_cls : Dense (Submodule.span ℝ (Set.range V.cls) : Set V.Cl) := V.classes.dense
theorem axis_eq : ∃ X, ∃ t > (0 : ℝ), axis = t • V.cls X := V.classes.axis_eq
theorem cls_dot_nonneg (X Y) : 0 ≤ V.cls X ⬝ V.cls Y := V.classes.nonneg X Y

def Nef (ξ : V.Cl) : Prop := ξ ∈ closure {ξ | ∃ X, ∃ t ≥ (0 : ℝ), t • V.cls X = ξ}

theorem nef_cls (X : Sys Ω) : Nef (V.cls X) := subset_closure ⟨X, 1, zero_le_one, one_smul ..⟩

theorem ext_dot {a b : V.Cl} (h : ∀ X, a ⬝ V.cls X = b ⬝ V.cls X) : a = b := by
  have : form a = form b := ContinuousLinearMap.ext_on dense_cls (by rintro _ ⟨X, rfl⟩; exact h X)
  exact sub_eq_zero.1 (eq_zero_of_dot fun c => by rw [sub_dot, dot, dot, this, sub_self])

instance : PartialOrder V.Cl where
  le a b := ∀ X, a ⬝ V.cls X ≤ b ⬝ V.cls X
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k X := (h X).trans (k X)
  le_antisymm _ _ h k := ext_dot fun X => (h X).antisymm (k X)

theorem le_iff {a b : V.Cl} : a ≤ b ↔ ∀ X, a ⬝ V.cls X ≤ b ⬝ V.cls X := Iff.rfl

instance : IsOrderedAddMonoid V.Cl where
  add_le_add_left a b h c X := by simpa using h X

instance : IsOrderedModule ℝ V.Cl := .of_smul_nonneg fun t p a h X => by simpa using mul_nonneg p (by simpa using h X)

instance : OrderClosedTopology V.Cl := ⟨by
  simp only [le_iff, Set.ofPred_forall]
  exact isClosed_iInter fun X => isClosed_le (by fun_prop) (by fun_prop)⟩

structure PreHom (V : Variety Ω) (V' : Variety Ω') where
  emb : PartialFieldEmb V.field Ω'
  const {ι : Type} [Finite ι] {K : Ω.Sub ι} : V.const K → V'.const (emb K)
  field {ι : Type} [Finite ι] {A : Ω.Sub ι} : V.field A → V'.field (emb A)
  bounded : ∀ ε > 0, ∃ C, ∀ X w, 0 < w → V.Width X w → ∃ G, V'.Width G (C * w) ∧ Sys.Covers V'.const ε G (X.map emb.toPPoint)

structure Hom (V : Variety Ω) (V' : Variety Ω') extends PreHom V V' where
  big : ∃ X, V.Finite X ∧ 0 < V'.cls (X.map emb.toPPoint) ⬝ V'.cls (X.map emb.toPPoint)

end SteinbergRankThree.Hodge.Variety
