import Gln.GaussianModel.Varieties.MarkedSpace.Basic
import Gln.GaussianModel.Varieties.Jets.FreeComplex
import Gln.GaussianModel.Ramanujan.Field.ScalarExtension

noncomputable section
namespace GaussianVarieties.Heart
open GaussianCohomology GaussianFoundations.Laurent TensorProduct Marked Jets Finset

section
variable (R : Type) [Ring R] [Algebra Qbar R] (r : ℕ)

abbrev Toric := R ⊗[Qbar] MvPolynomial (Fin (r + 1)) Qbar

variable {R} in
theorem mul_mem_baseChange {B : Type} [Ring B] [Algebra Qbar B] {P Q T : Submodule Qbar B} (h : ∀ a ∈ P, ∀ b ∈ Q, a * b ∈ T) {v w}
    (p : v ∈ P.baseChange R) (q : w ∈ Q.baseChange R) : v * w ∈ T.baseChange R := by
  obtain ⟨v, rfl⟩ := p
  obtain ⟨w, rfl⟩ := q
  induction v with
  | add _ _ a b => simpa [add_mul] using add_mem a b
  | tmul a f => induction w with
    | add _ _ a b => simpa [mul_add] using add_mem a b
    | tmul b g => simpa using Submodule.tmul_mem_baseChange_of_mem _ (h _ f.2 _ g.2)

@[simps axis] def toric : Scale (Toric R r) (Fin (r + 1)) where
  deg a := ((MvPolynomial.weightedHomogeneousSubmodule Qbar (fun _ => 1) a).baseChange R).toAddSubgroup
  one_mem := Submodule.tmul_mem_baseChange_of_mem _ (MvPolynomial.isWeightedHomogeneous_one ..)
  mul_mem := mul_mem_baseChange fun _ a _ b => MvPolynomial.IsWeightedHomogeneous.mul a b
  axis j := 1 ⊗ₜ .X j
  axis_mem _ := Submodule.tmul_mem_baseChange_of_mem _ (MvPolynomial.isWeightedHomogeneous_X ..)
  central _ f := f.inductionOn (fun _ _ => .tmul (.one_left _) (.all ..)) fun _ _ => .add_right

structure Bundle where
  tw : ℕ → ℤ
  cx : Cx (toric R r) tw
  split : ∃ c, ∀ n, cx.Split c n
  finite : ∃ p, tw (p + 2) = tw (p + 1)

structure Probes where
  (src tgt mid : Bundle R r)

structure Turn where
  μ : Idx
  t : MvPolynomial (Fin (r + 1)) Qbar →ₐ[Qbar] Matrix μ μ Qbar
  height : μ → ℕ
  lt (j a b) : (t (.X j) - 1) a b ≠ 0 → height a < height b

structure Stage extends Turn r where
  e : R →ₐ[Qbar] R
end

variable {R α ν : Type} [OpField R] [Algebra Qbar R] {S : Blocks} (z : Stage R S.width) (n : ℕ) (K : Bundle R S.width)

def odd (e : R →ₐ[Qbar] R) : R →ₐ[Qbar] R := e.comp ⟨odds, RamanujanBound.copyAlong_algebraMap⟩
def even (e : R →ₐ[Qbar] R) : R →ₐ[Qbar] R := e.comp ⟨evens, RamanujanBound.copyAlong_algebraMap⟩

theorem commute_odd (e : R →ₐ[Qbar] R) (a b) : Commute (odd e a) (even e b) := (commute_halves a b).map e

open scoped IsMulCommutative in
theorem exists_poly (k : Type) [CommRing k] {B σ : Type} [Ring B] [Algebra k B] (x : σ → B) (h : ∀ i j, Commute (x i) (x j)) :
    ∃ f : MvPolynomial σ k →ₐ[k] B, ∀ i, f (.X i) = x i := by
  have := Algebra.isMulCommutative_adjoin k (s := .range x) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact h i j)
  exact ⟨(Algebra.adjoin k (.range x)).val.comp (MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), by simp⟩

theorem exists_toric {R B : Type} [Ring R] [Algebra Qbar R] [Ring B] [Algebra Qbar B] {r} (c : R →ₐ[Qbar] B) (x : Fin (r + 1) → B) (h : ∀ i j, Commute (x i) (x j))
    (k : ∀ a j, Commute (c a) (x j)) : ∃ φ : Toric R r →ₐ[Qbar] B, (∀ a, φ (a ⊗ₜ 1) = c a) ∧ ∀ j, φ (1 ⊗ₜ .X j) = x j := by
  obtain ⟨f, e⟩ := exists_poly Qbar x h
  refine ⟨Algebra.TensorProduct.lift c f fun a p => ?_, by simp [e]⟩
  induction p using MvPolynomial.induction_on with
  | C b => simpa using Algebra.commute_algebraMap_right ..
  | add _ _ p q => simpa using p.add_right q
  | mul_X _ j p => simpa [e] using p.mul_right (k a j)

namespace Stage

abbrev ρ : R →ₐ[Qbar] R := odd z.e
abbrev κ : R →ₐ[Qbar] R := even z.e

theorem exists_pull : ∃ φ : Toric R S.width →ₐ[Qbar] Matrix z.μ z.μ (R ⊗[Qbar] S.Ring), (∀ c, φ (c ⊗ₜ 1) = .diagonal fun _ => z.κ c ⊗ₜ 1) ∧
    ∀ j, φ (1 ⊗ₜ .X j) = (z.t (.X j)).map fun c => 1 ⊗ₜ (c • S.reduce (S.axes Qbar (S.units n) j)) := by
  have e (t : Matrix z.μ z.μ Qbar) (a : S.Ring) : (t.map fun c => 1 ⊗ₜ (c • a) : Matrix _ _ (R ⊗[Qbar] S.Ring)) =
      Algebra.TensorProduct.includeRight.mapMatrix (a • (Algebra.ofId Qbar S.Ring).mapMatrix t) := 
    Matrix.ext fun _ _ => congrArg (1 ⊗ₜ ·) ((Algebra.smul_def ..).trans (mul_comm ..))
  refine exists_toric (R := R) (B := Matrix z.μ z.μ (R ⊗[Qbar] S.Ring)) ((Matrix.scalarAlgHom _ _).comp (Algebra.TensorProduct.includeLeft.comp z.κ)) _ (fun _ _ => ?_)
    fun _ _ => Matrix.ext (by simp [-tmul_smul])
  rw [e, e]; exact .map (((((Commute.all ..).map z.t).map _).smul_left _).smul_right _) _

theorem _root_.GaussianVarieties.Heart.toric_induction {R : Type} [Ring R] [Algebra Qbar R] {r} {C : Toric R r → Prop} (const : ∀ c, C (c ⊗ₜ 1)) (add : ∀ f g, C f → C g → C (f + g))
    (mul : ∀ f j, C f → C (f * (toric R r).axis j)) (f) : C f :=
  f.inductionOn (fun c p => p.induction_on (motive := (C <| c ⊗ₜ ·)) (fun a => by simpa [smul_tmul, MvPolynomial.C_eq_smul_one] using const (a • c))
    (fun _ _ => by rw [tmul_add]; apply add) fun _ j h => by simpa using mul _ j h) add

def pull := (z.exists_pull n).choose

theorem pull_const (c) : z.pull n (c ⊗ₜ 1) = .diagonal fun _ => z.κ c ⊗ₜ 1 := (z.exists_pull n).choose_spec.1 c

theorem pull_axis (j) : z.pull n (1 ⊗ₜ .X j) = (z.t (.X j)).map fun c => 1 ⊗ₜ (c • S.reduce (S.axes Qbar (S.units n) j)) := (z.exists_pull n).choose_spec.2 j

theorem pull_mem (p a b) : z.pull n p a b ∈ (Algebra.TensorProduct.map z.κ (.id Qbar S.Ring)).range := by
  induction p using toric_induction generalizing b with
  | const c => rw [pull_const, Matrix.diagonal_apply]; split; exacts [⟨c ⊗ₜ 1, rfl⟩, zero_mem _]
  | add _ _ p q => rw [map_add]; exact add_mem (p b) (q b)
  | mul _ j p => rw [map_mul, toric_axis, pull_axis]; exact sum_mem fun _ _ => mul_mem (p _) ⟨1 ⊗ₜ _, congrArg (· ⊗ₜ _) (map_one z.κ)⟩

theorem commute_pull (p a b c f) : Commute (z.pull n p a b) (z.ρ c ⊗ₜ f) := by
  obtain ⟨g, e⟩ := z.pull_mem n p a b
  rw [← e]
  exact g.inductionOn (fun _ _ => .tmul (commute_odd ..).symm (.all ..)) fun _ _ => by rw [map_add]; exact .add_left

def vol : ℝ := Fintype.card z.μ * S.vol (S.units n)
end Stage

namespace Bundle

abbrev Space := K.cx.V 1 × z.μ → R ⊗[Qbar] S.Ring

def sections (a : ℤ) : Submodule R (K.Space z) :=
  ((S.lineSpace R (S.units n) fun i => (K.tw 1 + a) * S.units n i).pi _).top ⊓
    (Matrix.comp _ _ _ _ _ ((K.cx.d 0).map (z.pull n))).vecMulLinear.ker.restrictScalars R

def on (a : ℤ) : Marked R R S.Spot (K.Space z) :=
  ((((S.marked R (S.units n)).reindex Blocks.Spot.mark).along z.ρ.toRingHom).pi _).restrict (K.sections z n a) fun c v m =>
    ⟨fun i t => Blocks.mul_mem_baseChange _ (m.1 i t), funext fun j => (sum_congr rfl fun _ _ => (z.commute_pull ..).symm.right_comm _).trans
      ((sum_mul ..).symm.trans (mul_eq_zero_of_left (congrFun m.2 j) _))⟩
end Bundle

section
variable {M : Type} [AddCommGroup M] [Module R M] [Module (R ⊗[Qbar] S.Ring)ᵐᵒᵖ M] [SMulCommClass R (R ⊗[Qbar] S.Ring)ᵐᵒᵖ M]

abbrev times (f : R ⊗[Qbar] S.Ring) : Module.End R M := ⟨⟨(MulOpposite.op f • ·), smul_add _⟩, fun _ _ => (smul_comm ..).symm⟩

def killed {β γ : Type} [Fintype β] (m : Matrix β γ (R ⊗[Qbar] S.Ring)) (A : Submodule R M) : Submodule R (β → M) :=
  .pi .univ (fun _ => A) ⊓ ⨅ c, (∑ b, times (m b c) ∘ₗ LinearMap.proj (φ := fun _ => M) b).ker

variable (S) in
def defect (U V : ℤ → Submodule R M) (a : ℤ) : ℝ :=
  ∑ T : Finset (Fin (S.width + 1)), exc (U (a + #T)) (V (a + #T)) -
    2 * exc ((Submodule.pi .univ fun T => U (a + #T)).map (kos fun j => times (1 ⊗ₜ S.reduce (S.axes Qbar (S.units n) j)))) (.pi .univ fun T => V (a + #T))
end

end GaussianVarieties.Heart
