import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.Coherent

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory TensorProduct Function
variable {k : Type} [CommRing k] {X : Variety k} {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] {a : X.A}

theorem pow_smul_bijective (h : Bijective fun m : M => a • m) (n : ℕ) : Bijective fun m : M => a ^ n • m :=
  smul_iterate (α := M) a n ▸ h.iterate n

variable (N) in
theorem smul_bijective_left (h : Bijective fun m : M => a • m) : Bijective fun m : M ⊗[X.A] N => a • m := by
  convert ((LinearEquiv.ofBijective (a • .id : M →ₗ[X.A] M) h).rTensor N).bijective with x
  change _ = (a • .id : M →ₗ[X.A] M).rTensor N x
  simp

variable (N) in
theorem smul_bijective_right (h : Bijective fun m : M => a • m) : Bijective fun m : N ⊗[X.A] M => a • m := by
  convert ((LinearEquiv.ofBijective (a • .id : M →ₗ[X.A] M) h).lTensor N).bijective with x
  change _ = (a • .id : M →ₗ[X.A] M).lTensor N x
  simp

variable (M a) in
theorem smul_bijective_away : Bijective fun m : LocalizedModule (.powers a) M => a • m :=
  (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (.powers a) M) ⟨a, Submonoid.mem_powers a⟩)

theorem exists_pow_smul_eq_zero (ha : a ∈ X.irr.radical) {m : M} (h : m ∈ X.torsion M) : ∃ n : ℕ, a ^ n • m = 0 := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨n, hn⟩ := h _ hr
  exact ⟨r * n, by rwa [pow_mul]⟩

theorem eq_zero_of_chart (ha : a ∈ X.irr.radical) (b : Bijective fun m : M => a • m) {m : M} (h : m ∈ X.torsion M) : m = 0 := by
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero ha h
  exact (pow_smul_bijective b n).1 (by simpa)

namespace Cech
variable {n : ℕ} (s : Fin n → X.Form)

abbrev C : X.Mod := .pi fun j => X.O.away (s j)

def unit : C s := fun j => X.O.toAway (s j) 1

theorem unit_mem : unit s ∈ (C s).deg 0 := fun j _ => (X.O.toAway (s j)).map_mem X.one_mem

@[simps] def η (P : X.Mod) : P ⟶ (C s).tensor P := ⟨TensorProduct.mk X.A _ P (unit s), fun h => Mod.tmul_mem _ _ (unit_mem s) h (zero_add _)⟩

def T : ℕ → X.Mod
  | 0 => X.O
  | i + 1 => (C s).tensor (T i)

def d : ∀ i, T s i ⟶ (C s).tensor (T s i)
  | 0 => η s _
  | i + 1 => η s ((C s).tensor (T s i)) - Mod.tensorMap (𝟙 _) (d i)

section
variable {C : Type} [AddCommGroup C] [Module X.A C] (u : C)

def next (e : N →ₗ[X.A] C ⊗[X.A] N) : C ⊗[X.A] N →ₗ[X.A] C ⊗[X.A] (C ⊗[X.A] N) := TensorProduct.mk X.A _ _ u - e.lTensor C

theorem next_next {e : N →ₗ[X.A] C ⊗[X.A] N} (h : ∀ x, next u e (e x) = 0) (x : C ⊗[X.A] N) : next u (next u e) (next u e x) = 0 := by
  have : (next u e).lTensor C (e.lTensor C x) = 0 := by
    rw [← LinearMap.lTensor_comp_apply, show next u e ∘ₗ e = 0 from LinearMap.ext h]; simp
  change u ⊗ₜ next u e x - (next u e).lTensor C (u ⊗ₜ x - e.lTensor C x) = 0
  simp [this]

theorem exact_next {e : N →ₗ[X.A] C ⊗[X.A] N} (h : ∀ x, next u e (e x) = 0)
    (inj : ∀ x : ((C ⊗[X.A] N) ⧸ e.range) ⊗[X.A] M, u ⊗ₜ[X.A] x = 0 → x = 0) : Function.Exact (e.rTensor M) ((next u e).rTensor M) := by
  refine LinearMap.exact_of_comp_of_mem_range (by rw [← LinearMap.rTensor_comp, show next u e ∘ₗ e = 0 from LinearMap.ext h]; simp) fun x hx => ?_
  refine (rTensor_exact M e.exact_map_mkQ_range e.range.mkQ_surjective x).1 (inj _ ?_)
  have E (y) : e.range.mkQ.lTensor C (next u e y) = u ⊗ₜ e.range.mkQ y := by
    simp [next, ← LinearMap.lTensor_comp_apply, LinearMap.range_mkQ_comp]
  have (x : (C ⊗[X.A] N) ⊗[X.A] M) :
      u ⊗ₜ e.range.mkQ.rTensor M x = TensorProduct.assoc _ _ _ _ ((e.range.mkQ.lTensor C).rTensor M ((next u e).rTensor M x)) := by
    induction x <;> simp_all [tmul_add]
  simp [this, hx]
end

theorem d_d : ∀ i x, next (unit s) (d s i).hom (d s i x) = 0
  | 0, x => sub_self (unit s ⊗ₜ[X.A] (unit s ⊗ₜ[X.A] x))
  | i + 1, x => next_next _ (d_d i) x

theorem flat : ∀ i, Module.Flat X.A (T s i)
  | 0 => .self
  | i + 1 =>
    have := flat i
    have : ∀ j, Module.Flat X.A (X.O.away (s j)) := fun _ => .of_linearEquiv (LocalizedModule.equivTensorProduct _ X.A |>.restrictScalars X.A)
    have : Module.Flat X.A (C s) := .of_linearEquiv (DirectSum.linearEquivFunOnFintype X.A _ fun j => X.O.away (s j)).symm
    inferInstanceAs (Module.Flat X.A (C s ⊗[X.A] T s i))

def charts (P : X.Mod) : (C s).tensor P ≅ .pi fun j => (X.O.away (s j)).tensor P :=
  Mod.isoOfBijective (Mod.piLift fun j => Mod.tensorMap (Mod.piProj (fun j => X.O.away (s j)) j) (𝟙 P)) <| by
    convert (TensorProduct.piLeft X.A P fun j => X.O.away (s j)).bijective
    funext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => ext j; simp [TensorProduct.piLeft]

variable (hs : Ideal.span (.range fun j => (s j).val) = X.irr)
include hs

theorem mem_torsion {m : M} (h : unit s ⊗ₜ[X.A] m = 0) : m ∈ X.torsion M := by
  rw [mem_torsion_iff_radical, ← hs, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨⟨_, r, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (.powers (s j).val)
    (AlgebraTensorModule.rTensor X.A M (LocalizedModule.mkLinearMap (.powers (s j).val) X.A))
    (m := 1 ⊗ₜ m)).1 ((congrArg ((LinearMap.proj j).rTensor M) h).trans (map_zero _))
  exact ⟨r, (TensorProduct.lid X.A M).symm.injective (by simpa [Submonoid.smul_def] using e)⟩

theorem exact (ha : a ∈ X.irr.radical) (b : Bijective fun m : M => a • m) (i : ℕ) :
    Function.Exact ((d s i).hom.rTensor M) ((d s (i + 1)).hom.rTensor M) :=
  exact_next (unit s) (d_d s i) fun _ h => eq_zero_of_chart ha (smul_bijective_right _ b) (mem_torsion s hs h)

theorem injective (ha : a ∈ X.irr.radical) (b : Bijective fun m : M => a • m) :
    Injective (TensorProduct.mk X.A (C s ⊗[X.A] X.A) M (unit s ⊗ₜ 1)) :=
  (injective_iff_map_eq_zero _).2 fun m h => eq_zero_of_chart ha b <| mem_torsion s hs <| by
    simpa using congrArg ((TensorProduct.rid X.A (C s)).toLinearMap.rTensor M) h

theorem exact_zero (ha : a ∈ X.irr.radical) (b : Bijective fun m : M => a • m) :
    Function.Exact (TensorProduct.mk X.A (C s ⊗[X.A] X.A) M (unit s ⊗ₜ 1)) ((d s 1).hom.rTensor M) :=
  fun x => (exact s hs ha b 0 x).trans (TensorProduct.lid X.A M).symm.surjective.exists

end Cech
end RamanujanBound.Variety
