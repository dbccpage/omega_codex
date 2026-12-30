import Gln.Reciprocity.FontaineMazur.Character.Trace.Representation
import Gln.ForMathlib.RepresentationTheory.Reductivity.Theorems

noncomputable section

open Science.ChevalleyTensorSemisimple Module Filter FontaineMazurTheory.Character

namespace FontaineMazurTheory.Traces.Purity

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] {π : Representation k G V}

def IsCentral (Z : invariantDerivations π) : Prop := ∀ g, conj g Z = Z

def eigen (Z : invariantDerivations π) (e : k) : Submodule k (G → k) :=
  (End.eigenspace Z.1.toLinearMap e).map (coeffAlgebra π).val.toLinearMap

variable {Z : invariantDerivations π} {e e' : k} {f f' : G → k}

theorem mem_eigen : f ∈ eigen Z e ↔ ∃ a : coeffAlgebra π, Z.1 a = e • a ∧ a.1 = f := by
  simp only [eigen, Submodule.mem_map, End.mem_eigenspace_iff]; rfl

instance (Z : invariantDerivations π) : SetLike.GradedMonoid (eigen Z) where
  one_mem := mem_eigen.2 ⟨1, by simp, rfl⟩
  mul_mem e e' f f' h h' := by
    obtain ⟨a, ha, rfl⟩ := mem_eigen.1 h
    obtain ⟨b, hb, rfl⟩ := mem_eigen.1 h'
    exact mem_eigen.2 ⟨a * b, by simp [ha, hb, add_smul, mul_comm, add_comm], rfl⟩

theorem translate_mem_eigen (h : f ∈ eigen Z e) (g : G) : (fun x => f (g * x)) ∈ eigen Z e := by
  obtain ⟨a, ha, rfl⟩ := mem_eigen.1 h
  exact mem_eigen.2 ⟨Science.ChevalleyTensorSemisimple.translate π g 1 a, by rw [Z.2, ha, map_smul], by ext; simp⟩

theorem exists_operator (Z : invariantDerivations π) :
    ∃ T : End k (G → k), ∀ e, ∀ f ∈ eigen Z e, T f = e • f := by
  obtain ⟨T, hT⟩ := LinearMap.exists_extend (p := (coeffAlgebra π).toSubmodule)
    ((coeffAlgebra π).val.toLinearMap ∘ₗ Z.1.toLinearMap)
  refine ⟨T, fun e f h => ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_eigen.1 h
  exact (LinearMap.congr_fun hT a).trans (congrArg Subtype.val ha)

theorem conj_apply (g : G) (D : invariantDerivations π) (a : coeffAlgebra π) (x : G) :
    ((conj g D).1 a).1 x = (D.1 (Science.ChevalleyTensorSemisimple.translate π 1 g a)).1 (x * g⁻¹) := by
  conv_rhs => rw [← one_mul x]
  rfl

variable (π) in
def adjoint : Representation k G (invariantDerivations π) where
  toFun g := ⟨⟨conj g⁻¹, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := by
    ext D a x
    refine (conj_apply _ D a x).trans ?_
    rw [show Science.ChevalleyTensorSemisimple.translate π 1 1⁻¹ a = a by ext; simp]
    simp
  map_mul' g h := by
    ext D a x
    change ((conj _ D).1 a).1 x = ((conj _ (conj _ D)).1 a).1 x
    simp only [conj_apply, inv_inv, mul_assoc]
    refine congrArg (fun b => (D.1 b).1 _) ?_
    ext; simp [mul_assoc]

variable [FiniteDimensional k V]

theorem hasCoeffsIn_adjoint : HasCoeffsIn (adjoint π) (coeffAlgebra π) := by
  intro ξ D
  have mem {T : Type} [AddCommGroup T] [Module k T] [FiniteDimensional k T] {ρ : Representation k G T}
      (h : HasCoeffsIn ρ (coeffAlgebra π)) (η : Dual k (End k T)) :
      (fun g => η (differential h (adjoint π g D))) ∈ coeffAlgebra π := by
    convert hasCoeffsIn_linHom h η (differential h D) using 3 with g
    ext t
    change differential h (conj g⁻¹ D) t = _
    simp [differential_conj h g⁻¹ D t]
  obtain ⟨η, rfl⟩ := LinearMap.dualMap_surjective_of_injective
    (f := (differentialHom (hasCoeffsIn_self π)).toLinearMap.prod
      (differentialHom (hasCoeffsIn_dual_self π)).toLinearMap)
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun D h =>
      invariantDerivation_eq_zero D congr($(h).1) congr($(h).2))) ξ
  convert add_mem (mem (hasCoeffsIn_self π) (η ∘ₗ .inl ..)) (mem (hasCoeffsIn_dual_self π) (η ∘ₗ .inr ..))
  simp [← map_add]

variable [IsAlgClosed k]

theorem exists_isCentral [CharZero k] (semisimple : π.IsSemisimpleRepresentation) {ψ : G →* k}
    (mem : ⇑ψ ∈ coeffAlgebra π) (infinite : (Set.range ψ).Infinite) :
    ∃ Z : invariantDerivations π, IsCentral Z ∧ ⇑ψ ∉ eigen Z 0 := by
  have := finiteType_coeffAlgebra (π := π)
  have := finiteDimensional_invariantDerivations (π := π)
  let a : coeffAlgebra π := ⟨ψ, mem⟩
  have moved (g h) : Science.ChevalleyTensorSemisimple.translate π g h a = (ψ g * ψ h) • a := by
    ext; simp [a, mul_right_comm]
  have value (D : invariantDerivations π) (g) : (D.1 a).1 g = ψ g * (D.1 a).1 1 := by
    simpa [moved] using congr(($(D.2 g a)).1 1).symm
  obtain ⟨Z, ne, fixed⟩ := exists_invariant semisimple hasCoeffsIn_adjoint
    ⟨⟨fun D => (D.1 a).1 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    (fun g D => (conj_apply _ D a 1).trans (by simp [moved, value D g, ← mul_assoc, (Group.isUnit g).map ψ |>.ne_zero]))
    fun zero => infinite <| finite_range_of_derivations (evalAt π) a fun x δ hδ => by
      obtain ⟨D, hD⟩ := exists_invariantDerivation x δ hδ
      rw [← hD, value]
      exact mul_eq_zero_of_right _ (LinearMap.congr_fun zero D)
  refine ⟨Z, fun g => by simpa [adjoint] using fixed g⁻¹, fun h => ne ?_⟩
  obtain ⟨b, hb, eq⟩ := mem_eigen.1 h
  obtain rfl : b = a := Subtype.ext eq
  simp [hb]

variable (k G) in
structure Reductive where
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  [finite : FiniteDimensional k V]
  rep : Representation k G V
  semisimple : rep.IsSemisimpleRepresentation

attribute [instance] Reductive.addCommGroup Reductive.module Reductive.finite

instance : Preorder (Reductive k G) := .lift fun π => coeffAlgebra π.rep

instance : Nonempty (Reductive k G) :=
  ⟨k, 1, semisimple_iff.2 fun W _ => W.exists_isCompl.imp fun _ h => ⟨fun _ _ => id, h⟩⟩

instance : IsDirectedOrder (Reductive k G) := by
  refine ⟨fun π ρ => ⟨⟨_, _, Semisimple.prod π.semisimple ρ.semisimple⟩, Algebra.adjoin_mono ?_,
    Algebra.adjoin_mono ?_⟩⟩
  · exact fun _ ⟨ξ, v, h⟩ => ⟨ξ ∘ₗ .fst .., (v, 0), h⟩
  · exact fun _ ⟨ξ, v, h⟩ => ⟨ξ ∘ₗ .snd .., (0, v), h⟩

theorem eventually_entry_mem {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {σ : G →* Matrix n n k}
    (full : Submodule.span k (Set.range σ) = ⊤) : ∀ᶠ π : Reductive k G in atTop,
      ∀ Z : invariantDerivations π.rep, IsCentral Z → ∃ e, ∀ i j, (fun g => σ g i j) ∈ eigen Z e := by
  have simple : Linear.IsSimple (ofMatrix σ) :=
    Linear.isSimple_of_span (Linear.span_range_comp full Matrix.toLinAlgEquiv')
  have := simple.isIrreducible
  filter_upwards [eventually_ge_atTop ⟨_, ofMatrix σ, inferInstance⟩] with π le Z central
  have h : HasCoeffsIn (ofMatrix σ) (coeffAlgebra π.rep) := fun ξ v => le (hasCoeffsIn_self _ ξ v)
  obtain ⟨e, he⟩ := (differential h Z).exists_eigenvalue
  have top := (simple ((differential h Z).eigenspace e) fun g v hv => by
    rw [End.mem_eigenspace_iff] at hv ⊢
    rw [differential_conj, central, hv, map_smul]).resolve_left he
  refine ⟨e, fun i j => mem_eigen.2 ⟨coefficient h (Pi.single j 1) (.proj i), ?_, by ext; simp⟩⟩
  rw [apply_coefficient, End.mem_eigenspace_iff.1 (top.ge trivial), map_smul]; rfl

end FontaineMazurTheory.Traces.Purity
