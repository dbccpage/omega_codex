import Gln.GaussianModel.RationalPoints.Statement.Points
import Gln.GaussianModel.Foundations.Classes.Transport

noncomputable section
namespace GaussianFoundations
open Lin.Sub Points
variable {k : Type} [Field k] {ι κ μ : Type} {V V' : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] {L L' : Lin}

namespace Points

theorem act_apply [Fintype ι] (f : Matrix κ ι k) (x : ι → V) (a : κ) : act f x a = ∑ i, f a i • x i := finsum_eq_sum_of_fintype _
theorem act_eq [Fintype ι] (f : Matrix κ ι k) (x : ι → V) : act f x = fun a => ∑ i, f a i • x i := funext (act_apply f x)
theorem act_eq_mulVec [Fintype ι] (f : Matrix κ ι k) (x : ι → k) : act f x = f.mulVec x := act_eq f x

theorem act_mul [Finite ι] [Fintype κ] (g : Matrix μ κ k) (f : Matrix κ ι k) (x : ι → V) : act (g * f) x = act g (act f x) := by
  have := Fintype.ofFinite ι
  ext; simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

@[simp] theorem act_diagonal [DecidableEq ι] (d : ι → k) (x : ι → V) : act (.diagonal d) x = fun i => d i • x i := by
  ext a; rw [act, finsum_eq_single _ a fun i h => by simp [h.symm]]; simp

@[simp] theorem act_one [DecidableEq ι] (x : ι → V) : act (1 : Matrix ι ι k) x = x := by
  rw [← Matrix.diagonal_one, act_diagonal]; simp

@[simp] theorem zero_act (x : ι → V) : act (0 : Matrix κ ι k) x = 0 := by ext; simp [act]
@[simp] theorem act_zero (f : Matrix κ ι k) : act f (0 : ι → V) = 0 := by ext; simp [act]
@[simp] theorem act_fun_zero (f : Matrix κ ι k) : act f (fun _ => (0 : V)) = 0 := act_zero f

section
variable [Finite ι] (f g : Matrix κ ι k) (x y : ι → V) (c : k)

variable (V) in
def actₗ : Matrix κ ι k →ₗ[k] (ι → V) →ₗ[k] κ → V :=
  have := Fintype.ofFinite ι
  .mk₂ k act (by intros; ext; simp [act_apply, add_smul, Finset.sum_add_distrib]) (by intros; ext; simp [act_apply, mul_smul, Finset.smul_sum])
    (by intros; ext; simp [act_apply, Finset.sum_add_distrib]) (by intro c _ _; ext; simp [act_apply, Finset.smul_sum, smul_comm c])

@[simp] theorem actₗ_apply : actₗ V f x = act f x := rfl
theorem coe_actₗ : ⇑(actₗ V f) = act f := rfl
@[simp] theorem act_add : act f (x + y) = act f x + act f y := map_add (actₗ V f) x y
@[simp] theorem act_sub : act f (x - y) = act f x - act f y := map_sub (actₗ V f) x y
@[simp] theorem act_neg : act f (-x) = -act f x := map_neg (actₗ V f) x
@[simp] theorem act_smul : act f (c • x) = c • act f x := map_smul (actₗ V f) c x
theorem act_sum {β : Type*} (s : Finset β) (x : β → ι → V) : act f (∑ a ∈ s, x a) = ∑ a ∈ s, act f (x a) := map_sum (actₗ V f) x s
@[simp] theorem add_act : act (f + g) x = act f x + act g x := (actₗ V).map_add₂ f g x
@[simp] theorem sub_act : act (f - g) x = act f x - act g x := (actₗ V).map_sub₂ f g x
@[simp] theorem neg_act : act (-f) x = -act f x := (actₗ V).map_neg₂ f x
@[simp] theorem smul_act : act (c • f) x = c • act f x := (actₗ V).map_smul₂ c f x
theorem sum_act {β : Type*} (s : Finset β) (f : β → Matrix κ ι k) : act (∑ a ∈ s, f a) x = ∑ a ∈ s, act (f a) x := (actₗ V).map_sum₂ s f x

theorem act_natural (g : V →ₗ[k] V') (a : κ) : act f (fun i => g (x i)) a = g (act f x a) := by
  have := Fintype.ofFinite ι
  simp [act_apply]

end

variable (k) in
class Linear (L : Lin) [Module k L.M] : Prop where
  graph (a : k) : ∃ G : L.Sub (Unit ⊕ Unit), IsGraph G (a • ·)
  smul_mem {ι : Type} [Finite ι] (a : k) {X : L.Sub ι} {x : ι → L.M} : x ∈ X → a • x ∈ X

theorem IsGraph.unique {G G' : L.Sub (Unit ⊕ Unit)} {f} (h : IsGraph G f) (h' : IsGraph G' f) : G = G' := ext fun x => (h x).trans (h' x).symm

theorem IsGraph.mem_of_indep [Tensor L] [Finite ι] {G : L.Sub (Unit ⊕ Unit)} {f} (h : IsGraph G f) {X : L.Sub ι} (i : Indep G X) {x}
    (hx : x ∈ X) : (fun i => f (x i)) ∈ X := by
  have e : G.map .fst = ⊤ := top_unique fun y _ => ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, by simp⟩
  have m := map_tens i .fst
  obtain ⟨y, hy, e⟩ := (SetLike.ext_iff.1 m fun p => x p.2).1 (by simpa [e] using hx)
  have e j : y (.inl (), j) = x j := by simpa using congrFun e ((), j)
  have hy := mem_tens.1 hy
  convert hy.2 (.inr ()) using 2 with j
  rw [← e, ← (h _).1 (hy.1 j)]

instance [World L] [Module k L.M] [Scalars k L] : Linear k L where
  graph a := (Scalars.graph a).imp fun _ h => h.1
  smul_mem a X _ hx := let ⟨_, h, _, o⟩ := Scalars.graph (L := L) a
    h.mem_of_indep ⟨∅, o, let ⟨S, h⟩ := Sited.exists_fixed X; ⟨S, by simp, h⟩⟩ hx

variable [Module k L.M] [Linear k L]

variable (L) in
def scalar (a : k) : L.Sub (Unit ⊕ Unit) := (Linear.graph a).choose

theorem isGraph_scalar (a : k) : IsGraph (scalar L a) (a • ·) := (Linear.graph a).choose_spec
@[simp] theorem mem_scalar {a : k} {x} : x ∈ scalar L a ↔ x (.inr ()) = a • x (.inl ()) := isGraph_scalar a x
theorem isGraph_smul_iff {a : k} {G : L.Sub (Unit ⊕ Unit)} : IsGraph G (a • ·) ↔ G = scalar L a :=
  ⟨fun h => h.unique (isGraph_scalar a), fun h => h ▸ isGraph_scalar a⟩

end Points

variable [Module k L.M] [Linear k L] [Module k L'.M] [Linear k L'] [Finite ι] [Finite κ] [Finite μ]

namespace Lin.Map

def ofScalar (a : k) : L.Map Unit Unit := ⟨(a • ·), scalar L a, fun x y => by simp [Sub.Rel, funext_iff, Unique.forall_iff, eq_comm]⟩

@[simp] theorem ofScalar_apply (a : k) (x : Unit → L.M) : ofScalar a x = a • x := rfl
@[simp] theorem graph_ofScalar (a : k) : (ofScalar a).graph = scalar L a := by ext; simp [mem_graph, funext_iff, Unique.forall_iff, eq_comm]

def ofMatrix (f : Matrix κ ι k) : L.Map ι κ :=
  ((ofMat (.pull (·, ()))).comp ((matrix fun a i => ofScalar (f a i)).comp (ofMat (.pull Prod.fst)))).copy (act f) fun x => by
    have := Fintype.ofFinite ι
    simp [act_eq]

@[simp] theorem ofMatrix_apply (f : Matrix κ ι k) (x : ι → L.M) : ofMatrix f x = act f x := rfl

theorem ofMatrix_eq (f : Matrix κ ι k) :
    ofMatrix (L := L) f = (ofMat (.pull (·, ()))).comp ((matrix fun a i => ofScalar (f a i)).comp (ofMat (.pull Prod.fst))) := by
  have := Fintype.ofFinite ι
  ext; simp [act_eq]

end Lin.Map

namespace Lin.Sub

theorem smul_mem (X : L.Sub ι) (a : k) {x} (h : x ∈ X) : a • x ∈ X := Linear.smul_mem a h

variable (k) in
def toSubmodule (X : L.Sub ι) : Submodule k (ι → L.M) := ⟨X.group.toAddSubmonoid, fun a _ => X.smul_mem a⟩

@[simp] theorem mem_toSubmodule {X : L.Sub ι} {x} : x ∈ X.toSubmodule k ↔ x ∈ X := .rfl

def scalarMap₂ (f : Matrix κ ι k) (X : L.Sub ι) : L.Sub κ :=
  ⟨X.group.map (actₗ L.M f).toAddMonoidHom, by convert ((Map.ofMatrix f).image X).isSub; ext; simp⟩

def scalarComap (f : Matrix κ ι k) (Y : L.Sub κ) : L.Sub ι :=
  ⟨Y.group.comap (actₗ L.M f).toAddMonoidHom, by convert ((Map.ofMatrix f).preimage Y).isSub; ext; simp⟩

abbrev scalarKer (f : Matrix κ ι k) : L.Sub ι := scalarComap f ⊥

variable {f : Matrix κ ι k} {X X' : L.Sub ι} {Y Y' : L.Sub κ}

@[simp] theorem mem_scalarMap {y} : y ∈ X.scalarMap₂ f ↔ ∃ x ∈ X, act f x = y := .rfl
@[simp] theorem mem_scalarComap {x} : x ∈ Y.scalarComap f ↔ act f x ∈ Y := .rfl
theorem coe_scalarMap : (X.scalarMap₂ f : Set (κ → L.M)) = act f '' X := rfl
theorem coe_scalarComap : (Y.scalarComap f : Set (ι → L.M)) = act f ⁻¹' Y := rfl
theorem scalarMap_le_iff_le_scalarComap : X.scalarMap₂ f ≤ Y ↔ X ≤ Y.scalarComap f := by simp [SetLike.le_def]

variable (f)

theorem scalarMap_galoisConnection : GaloisConnection (scalarMap₂ (L := L) f) (scalarComap f) := fun _ _ => scalarMap_le_iff_le_scalarComap
@[gcongr] theorem scalarMap₂_mono (h : X ≤ X') : X.scalarMap₂ f ≤ X'.scalarMap₂ f := (scalarMap_galoisConnection f).monotone_l h
@[gcongr] theorem scalarComap_mono (h : Y ≤ Y') : Y.scalarComap f ≤ Y'.scalarComap f := (scalarMap_galoisConnection f).monotone_u h

variable (X X' Y Y')

@[simp] theorem _root_.GaussianFoundations.Lin.Map.image_ofMatrix : (Map.ofMatrix f).image X = X.scalarMap₂ f := by ext; simp
@[simp] theorem _root_.GaussianFoundations.Lin.Map.preimage_ofMatrix : (Map.ofMatrix f).preimage Y = Y.scalarComap f := by ext; simp
theorem scalarMap_sup : (X ⊔ X').scalarMap₂ f = X.scalarMap₂ f ⊔ X'.scalarMap₂ f := (scalarMap_galoisConnection f).l_sup
theorem scalarComap_inf : (Y ⊓ Y').scalarComap f = Y.scalarComap f ⊓ Y'.scalarComap f := rfl
@[simp] theorem scalarMap_bot : (⊥ : L.Sub ι).scalarMap₂ f = ⊥ := (scalarMap_galoisConnection f).l_bot
@[simp] theorem scalarComap_top : (⊤ : L.Sub κ).scalarComap f = ⊤ := rfl
@[simp] theorem scalarMap_one [DecidableEq ι] : X.scalarMap₂ (1 : Matrix ι ι k) = X := by ext; simp
@[simp] theorem scalarComap_one [DecidableEq ι] : X.scalarComap (1 : Matrix ι ι k) = X := by ext; simp
theorem scalarMap_inf_scalarComap : (X ⊓ Y.scalarComap f).scalarMap₂ f = X.scalarMap₂ f ⊓ Y := by simpa using (Map.ofMatrix f).image_inf_preimage X Y
theorem scalarMap_scalarComap : (Y.scalarComap f).scalarMap₂ f = scalarMap₂ f ⊤ ⊓ Y := by simp [← scalarMap_inf_scalarComap]
theorem scalarComap_scalarMap : (X.scalarMap₂ f).scalarComap f = X ⊔ scalarKer f := by simpa using (Map.ofMatrix f).preimage_image X

theorem scalarMap_scalarMap {κ : Type} [Fintype κ] (f : Matrix κ ι k) (g : Matrix μ κ k) (X : L.Sub ι) : (X.scalarMap₂ f).scalarMap₂ g = X.scalarMap₂ (g * f) := by
  ext; simp [act_mul]
theorem scalarComap_scalarComap {κ : Type} [Fintype κ] (f : Matrix κ ι k) (g : Matrix μ κ k) (X : L.Sub μ) : (X.scalarComap g).scalarComap f = X.scalarComap (g * f) := by
  ext; simp [act_mul]

end Lin.Sub

variable (k) in
class Class.HasScalars (P : Class L) : Prop where
  mem (a : k) : P (scalar L a)

namespace Class
variable (P : Class L) {f : Matrix κ ι k} {X : L.Sub ι} {Y : L.Sub κ}

theorem HasScalars.mono {P Q : Class L} (h : P.HasScalars k) (l : P ≤ Q) : Q.HasScalars k := ⟨fun a => l (h.mem a)⟩
instance : (⊤ : Class L).HasScalars k := ⟨fun _ => trivial⟩

variable [P.HasScalars k]

protected theorem scalar (a : k) : P (scalar L a) := HasScalars.mem a
@[simp] theorem hasMap_ofScalar (a : k) : P.HasMap (.ofScalar a) := by simpa [HasMap] using P.scalar a
@[simp] theorem hasMap_ofMatrix (f : Matrix κ ι k) : P.HasMap (.ofMatrix f) := by
  rw [Lin.Map.ofMatrix_eq]; exact .comp (.ofMat _) (.comp (.matrix fun _ _ => P.hasMap_ofScalar _) (.ofMat _))
protected theorem kmap (h : P X) : P (X.scalarMap₂ f) := by simpa using (P.hasMap_ofMatrix f).image h
protected theorem kcomap (h : P Y) : P (Y.scalarComap f) := by simpa using (P.hasMap_ofMatrix f).preimage h

end Class

syntax "in_class_step" : tactic

macro_rules | `(tactic| in_class_step) => `(tactic| first | exact Class.scalar _ _ | apply Class.kmap | apply Class.kcomap)

macro_rules | `(tactic| in_class) => `(tactic| repeat' with_reducible first
  | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap
  | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens
  | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro)
  | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | in_class_step | solve_by_elim (maxDepth := 2))

variable (k) in
class Lax.KeepsScalars (φ : Lax L L') : Prop where
  le_scalarComap {ι κ : Type} [Finite ι] [Finite κ] {f : Matrix κ ι k} {X : L.Sub ι} {Y : L.Sub κ} : X ≤ Y.scalarComap f → φ X ≤ (φ Y).scalarComap f

namespace Lax
variable (φ : Lax L L') [φ.KeepsScalars k]

theorem le_scalarComap {f : Matrix κ ι k} {X : L.Sub ι} {Y : L.Sub κ} (h : X ≤ Y.scalarComap f) : φ X ≤ (φ Y).scalarComap f := KeepsScalars.le_scalarComap h
theorem scalarMap_map_le (X : L.Sub ι) (f : Matrix κ ι k) : (φ X).scalarMap₂ f ≤ φ (X.scalarMap₂ f) := scalarMap_le_iff_le_scalarComap.2 (φ.le_scalarComap (scalarMap_le_iff_le_scalarComap.1 le_rfl))
theorem kcomap_le (Y : L.Sub κ) (f : Matrix κ ι k) : φ (Y.scalarComap f) ≤ (φ Y).scalarComap f := φ.le_scalarComap le_rfl

@[simp] theorem map_scalar (a : k) : φ (scalar L a) = scalar L' a := by
  refine le_antisymm (fun x h => ?_) fun x h => ?_
  · have := φ.le_scalarComap (f := .of fun (_ : Unit) => Sum.elim (fun _ => a) fun _ => -1) (Y := ⊥) (fun y hy => by
      simp_all [act_eq, funext_iff]) h
    simp [act_eq, funext_iff, add_neg_eq_zero] at this; simp [this]
  · have := φ.le_scalarComap (f := .of fun i (_ : Unit) => Sum.elim (fun _ => 1) (fun _ => a) i) (X := ⊤) (Y := scalar L a)
      (fun y _ => by simp [act_eq]) (x := fun _ => x (.inl ())) (by simp)
    convert mem_scalarComap.1 this; ext (_ | _) <;> simp_all [act_eq]

end Lax

namespace Hom
variable (φ : Hom L L')

private theorem onMap_of_graph (h : ∀ a : k, φ (scalar L a) = scalar L' a) (f : Matrix κ ι k) : φ.onMap (.ofMatrix f) = .ofMatrix f := by
  have e (a : k) : φ.onMap (.ofScalar a) = .ofScalar a := Lin.Map.graph_injective (by simp only [← map_graph, Lin.Map.graph_ofScalar, h])
  simp [Lin.Map.ofMatrix_eq, e]

theorem keepsScalars (h : ∀ a : k, φ (scalar L a) = scalar L' a) : φ.KeepsScalars k :=
  ⟨fun l => (φ.mono l).trans (by rw [← Lin.Map.preimage_ofMatrix, map_preimage, φ.onMap_of_graph h, Lin.Map.preimage_ofMatrix])⟩

theorem keepsScalars_iff : φ.KeepsScalars k ↔ ∀ (a : k) {G}, IsGraph G (a • ·) → IsGraph (φ G) (a • ·) := by
  simp only [isGraph_smul_iff]
  exact ⟨by rintro _ a _ rfl; simp, fun h => φ.keepsScalars fun a => h a rfl⟩

variable [φ.KeepsScalars k] (f : Matrix κ ι k)

@[simp] theorem onMap_ofMatrix : φ.onMap (.ofMatrix f) = .ofMatrix f := φ.onMap_of_graph φ.map_scalar f
@[simp] theorem map_scalarMap (X : L.Sub ι) : φ (X.scalarMap₂ f) = (φ X).scalarMap₂ f := by simp only [← Lin.Map.image_ofMatrix, map_image, onMap_ofMatrix]
@[simp] theorem map_kcomap (Y : L.Sub κ) : φ (Y.scalarComap f) = (φ Y).scalarComap f := by
  simp only [← Lin.Map.preimage_ofMatrix, map_preimage, onMap_ofMatrix]

end Hom

namespace Points

variable (k L) in
class Siteless [Sited L] : Prop where
  on (a : k) : On ∅ (scalar L a)

section
variable [Sited L] [Siteless k L]

instance (S : Set Site) : (On S : Class L).HasScalars k := ⟨fun a => On.mono (Siteless.on a) S.empty_subset⟩
instance (Y : L.Sub ι) : (Apart Y).HasScalars k := ⟨fun a => ⟨∅, Siteless.on a, by simp⟩⟩
instance (g : Equiv.Perm Site) : (perm g : Emb L L).KeepsScalars k := Hom.keepsScalars _ fun a => On.fixed (Siteless.on a) (by simp)

end

variable {L : Lin} [World L] [Module k L.M] [Scalars k L]

instance : Siteless k L := ⟨fun a => let ⟨_, h, _, o⟩ := Scalars.graph (L := L) a; isGraph_smul_iff.1 h ▸ o⟩
instance : (Neutral : Class L).HasScalars k := ⟨fun a => let ⟨_, h, n, _⟩ := Scalars.graph (L := L) a; isGraph_smul_iff.1 h ▸ n⟩
instance : (Bdl : Class L).HasScalars k := ⟨fun a => (Neutral.scalar a).1⟩

end Points
end GaussianFoundations
