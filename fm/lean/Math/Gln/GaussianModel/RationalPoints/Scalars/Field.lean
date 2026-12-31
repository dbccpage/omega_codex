import Gln.GaussianModel.RationalPoints.Scalars.InheritedScalars

noncomputable section
namespace GaussianFoundations
open Lin.Sub Lin.Map Points
variable {k K : Type} [Field k] [Field K] {ι κ : Type} [Finite ι] [Finite κ] {L L' : Lin}

theorem Lin.Map.commute_of_indep [Tensor L] {f g : L.Map Unit Unit} (h : Indep f.graph g.graph) : Commute f g := Lin.Map.ext fun x =>
  (mem_graph.1 (f.isGraph.mem_of_indep h (x := Sum.elim x (g x)) (rel_graph.2 rfl))).symm

def PHom.onSubring {P : Class L} (φ : PHom P L') (ι : Type) [Finite ι] : P.subring ι →+* L'.Map ι ι :=
  ⟨⟨⟨fun f => φ.onMap f, φ.onMap_one⟩, fun f g => φ.onMap_comp f.2 g.2⟩, φ.onMap_zero, fun f g => φ.onMap_add f.2 g.2⟩

section
variable [Module k L.M] [Linear k L] [Module k L'.M] [Linear k L']

namespace Lin.Map

@[simp] theorem map_ksmul (f : L.Map ι κ) (a : k) (x) : f (a • x) = a • f x := mem_graph.1 (f.graph.smul_mem a (x := Sum.elim x (f x)) (rel_graph.2 rfl))

instance instSMul_gaussianModel : SMul k (L.Map ι κ) := ⟨fun a f => ((ofMatrix (a • Mat.toK k 1)).comp f).copy (fun x => a • f x) (by simp)⟩

@[simp] theorem smul_apply (a : k) (f : L.Map ι κ) (x) : (a • f) x = a • f x := rfl

instance instModule_gaussianModel : Module k (L.Map ι κ) := DFunLike.coe_injective.module k ⟨⟨(⇑), rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl
instance instAlgebra_gaussianModel : Algebra k (L.Map ι ι) := .ofModule (fun _ _ _ => rfl) fun _ f _ => ext fun _ => f.map_ksmul ..

@[simp] theorem algebraMap_apply (a : k) (x) : algebraMap k (L.Map ι ι) a x = a • x := rfl
theorem smul_eq_comp (a : k) (f : L.Map ι κ) : a • f = (ofMatrix (a • Mat.toK k 1)).comp f := by ext; simp

end Lin.Map

theorem Class.HasMap.smul {P : Class L} [P.HasScalars k] {f : L.Map ι κ} (h : P.HasMap f) (a : k) : P.HasMap (a • f) :=
  smul_eq_comp a f ▸ (P.hasMap_ofMatrix _).comp h

@[simp] theorem Hom.onMap_smul (φ : Hom L L') [φ.KeepsScalars k] (a : k) (f : L.Map ι κ) : φ.onMap (a • f) = a • φ.onMap f := by
  simp only [smul_eq_comp, onMap_comp, onMap_ofMatrix]

variable (k ι) in
def Hom.onAlg (φ : Hom L L') [φ.KeepsScalars k] : L.Map ι ι →ₐ[k] L'.Map ι ι := .mk' (φ.onEnd ι) φ.onMap_smul

@[simp] theorem Hom.onAlg_apply (φ : Hom L L') [φ.KeepsScalars k] (f : L.Map ι ι) : φ.onAlg k ι f = φ.onMap f := rfl

end

namespace Points

def ScalarField (L : Lin) [World L] : Type := (Neutral ⊓ On ∅ : Class L).subring Unit

namespace ScalarField
variable [World L]

private theorem isField : IsField ((Neutral ⊓ On ∅ : Class L).subring Unit) where
  exists_pair_ne := ⟨0, 1, fun h => by simpa using congrArg (rk ·.1.range) h⟩
  mul_comm f g := Subtype.ext (commute_of_indep ⟨∅, f.2.2, by simp⟩)
  mul_inv_cancel {f} n := by
    have e := Indep.rk_inf (R := f.1.range) (Q := f.1.range) ⟨∅, Class.HasMap.image (P := On ∅) f.2.2 (by simp), by simp⟩
    have z : rk f.1.range ≠ 0 := fun z => n (Subtype.ext (Lin.Map.ext fun x => (rk_eq_zero.1 z).le (mem_image.2 ⟨x, trivial, rfl⟩)))
    rw [inf_idem, left_eq_mul₀ z] at e
    have s := f.1.surjective_iff.2 (rk_eq_card.1 (by simpa))
    have b : Function.Bijective f.1 := ⟨(f.1.injective_iff_surjective rfl).2 s, s⟩
    exact ⟨⟨_, Class.HasMap.inv (P := Neutral ⊓ On ∅) f.2 b⟩, Subtype.ext (f.1.comp_inv b)⟩

instance instField : Field (ScalarField L) := isField.toField

def toMap : ScalarField L →+* L.Map Unit Unit := Subring.subtype _

instance : Module (ScalarField L) L.M := moduleOf toMap
instance : Scalars (ScalarField L) L := ⟨fun a => ⟨_, (toMap a).isGraph, a.2⟩⟩

theorem toMap_apply (a : ScalarField L) (x) : toMap a x = a • x := rfl
theorem graph_toMap (a : ScalarField L) : (toMap a).graph = scalar L a := isGraph_smul_iff.1 (toMap a).isGraph
@[ext] theorem ext {a b : ScalarField L} (h : ∀ x : L.M, a • x = b • x) : a = b := Subtype.ext (Lin.Map.ext fun x => funext fun _ => h (x ()))

def lift {R : Type} [Ring R] (ρ : R →+* L.Map Unit Unit) (n : ∀ a, Neutral (ρ a).graph) (o : ∀ a, On ∅ (ρ a).graph) : R →+* ScalarField L :=
  ρ.codRestrict ((Neutral ⊓ On ∅ : Class L).subring Unit) fun a => ⟨n a, o a⟩

@[simp] theorem toMap_lift {R : Type} [Ring R] (ρ : R →+* L.Map Unit Unit) (n o a) : toMap (lift ρ n o a) = ρ a := rfl
theorem exists_toMap {f : L.Map Unit Unit} (n : Neutral f.graph) (o : On ∅ f.graph) : ∃ a, toMap a = f := ⟨⟨f, n, o⟩, rfl⟩

variable (k L) in
def of [Module k L.M] [Scalars k L] : k →+* ScalarField L := lift (scalarHom k L) Neutral.hasMap_ofScalar (On ∅).hasMap_ofScalar

@[simp] theorem of_smul [Module k L.M] [Scalars k L] (a : k) (x : L.M) : of k L a • x = a • x := rfl

end ScalarField

theorem exists_ne_zero (L : Lin) [Ranked L] : ∃ x : L.M, x ≠ 0 := by
  by_contra! h
  simpa using congrArg rk (le_bot_iff.1 fun x _ => funext fun _ => h _ : (⊤ : L.Sub Unit) = ⊥)

theorem scalar_injective [Ranked L] [Module k L.M] [Linear k L] : Function.Injective (scalar (k := k) L) := fun a b e =>
  let ⟨x, n⟩ := exists_ne_zero L
  smul_left_injective k n (mem_scalar.1 (e.le (x := Sum.elim (fun _ => x) fun _ => a • x) (mem_scalar.2 rfl)))

variable [Module k L.M] [Module K L.M] (j : k → K) (e : ∀ (a : k) (x : L.M), j a • x = a • x)
include e

theorem Linear.restrict [Linear K L] : Linear k L :=
  ⟨fun a => by simpa only [e] using Linear.graph (L := L) (j a), fun a X _ h => by simpa only [Pi.smul_def, e] using X.smul_mem (j a) h⟩
theorem Scalars.restrict [World L] [Scalars K L] : Scalars k L := ⟨fun a => by simpa only [e] using Scalars.graph (L := L) (j a)⟩

omit [Finite ι] [Finite κ] in
theorem act_restrict (f : Matrix κ ι k) (x : ι → L.M) : act (f.map j) x = act f x := by ext; simp [act, e]

variable [Linear k L] [Linear K L]

theorem scalar_restrict (a : k) : scalar L (j a) = scalar L a := by ext; simp [e]
theorem scalarMap_matrix_map (f : Matrix κ ι k) (X : L.Sub ι) : X.scalarMap₂ (f.map j) = X.scalarMap₂ f := by ext; simp [act_restrict j e]
theorem kcomap_restrict (f : Matrix κ ι k) (X : L.Sub κ) : X.scalarComap (f.map j) = X.scalarComap f := by ext; simp [act_restrict j e]
theorem hasScalars_restrict (P : Class L) [P.HasScalars K] : P.HasScalars k := ⟨fun a => scalar_restrict j e a ▸ P.scalar (j a)⟩

end Points
end GaussianFoundations
