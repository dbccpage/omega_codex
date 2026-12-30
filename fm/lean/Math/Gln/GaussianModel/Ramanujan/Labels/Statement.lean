import Gln.GaussianModel.Ramanujan.Labels.RankRings
import Gln.GaussianModel.Ramanujan.Field.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Operators
import Gln.GaussianModel.Foundations.Classes.GraphMaps

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations MeasureTheory TensorProduct Pointwise
open GaussianFoundations.Laurent (Op)

variable {p : ℕ} (L : Lin) (ι : Type) [Finite ι]

def endRank [Ranked L] : RankFn (L.Map ι ι) where
  toFun x := rk x.range
  zero := by simp
  add_le _ _ := Lin.Map.rk_image_add_le ..
  mul_le_left x y := rk_mono (by rw [Lin.Map.mul_eq_comp, Lin.Map.range, Lin.Map.image_comp]; exact x.image_mono le_top)
  mul_le_right x y := by rw [Lin.Map.mul_eq_comp, Lin.Map.range, Lin.Map.image_comp]; exact x.rk_image_le _

@[simp] theorem endRank_apply [Ranked L] (x) : endRank L ι x = rk x.range := rfl

def opEquiv : Op L ≃+* L.Map Unit Unit where
  toFun x := ⟨fun v u => x (v u), x.graph, by simp [funext_iff, Unique.forall_iff]⟩
  invFun f := ⟨AddMonoidHom.mk' (fun v => f (fun _ => v) ()) fun a b => congrFun (map_add f (fun _ => a) fun _ => b) (), f.graph,
    fun v w => by rw [Lin.Map.rel_graph]; rfl⟩
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem rk_opEquiv [Ranked L] (x : Op L) : rk (opEquiv L x).range = ‖x‖ := congrArg rk <| by
  ext v; rw [Op.range, Lin.Sub.mem_map_snd]; simp [funext_iff, Unique.forall_iff]; rfl

def opRank [Ranked L] : RankFn (Op L) := (endRank L Unit).comap (opEquiv L)

@[simp] theorem opRank_apply [Ranked L] (x : Op L) : opRank L x = ‖x‖ := rk_opEquiv L x

theorem opRank_one [Ranked L] : opRank L 1 = 1 := by simp [opRank]

abbrev zmodAlgebra {A : Type} [Ring A] (h : (p : A) = 0) : Algebra (ZMod p) A := ZMod.algebra' A (ringChar A) (ringChar.dvd h)

theorem cast_char [h : HasChar L p] : (p : L.Map ι ι) = 0 := by
  rw [← nsmul_one]; ext v i; rw [Lin.Map.nsmul_apply]; exact h.nsmul_eq_zero _

instance [HasChar L p] : Algebra (ZMod p) (Op L) := zmodAlgebra ((opEquiv L).injective (by simp [cast_char]))

variable [Fact p.Prime]

structure StateLabel (F : Fld p) (k : Type) [Field k] [Algebra (ZMod p) k] (Γ : Type) {Ω : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ] where
  R : Type
  [ring : Ring R]
  [algebra : Algebra (ZMod p) R]
  regular (x : R) : ∃ y, x * y * x = x
  op : R →+* Op F.L
  op_injective : Function.Injective op
  ρ : Γ →* R
  e : Set Ω → R
  e_univ : e .univ = 1
  e_inter {A B} : MeasurableSet A → MeasurableSet B → e (A ∩ B) = e A * e B
  e_union {A B} : MeasurableSet A → MeasurableSet B → Disjoint A B → e (A ∪ B) = e A + e B
  e_smul (γ : Γ) {A} : MeasurableSet A → e (γ • A) * ρ γ = ρ γ * e A
  norm_e {A} : MeasurableSet A → ‖op (e A)‖ = μ.real A
  exists_row {J ι : Type} [Countable J] [Fintype ι] (φ : J → ι → k ⊗[ZMod p] R) : (∀ j, ∃ ψ : ι → k ⊗[ZMod p] R, ∑ i, ψ i * φ j i = 1) →
    ∃ g : ι → R, ∀ j, IsUnit (∑ i, 1 ⊗ₜ g i * φ j i)
  I : Type
  𝒰 : Ultrafilter I
  α : ℕ → R →ₗ[ZMod p] Random μ (𝒰 : Filter I) fun _ => opRank F.L
  isUnit_α {n : ℕ} (φ ψ : Fin n → k ⊗[ZMod p] R) : ∑ i, ψ i * φ i = 1 → IsUnit (∑ i : Fin n, (α i).baseChange k (φ i))
  α_e (i x) {A} : MeasurableSet A → α i (x * e A) = .colour A * α i x
  c : Γ → Random μ (𝒰 : Filter I) fun _ => opRank F.L
  α_ρ (i x) (γ : Γ) : α i (x * ρ γ) = Random.pull γ (α i x) * c γ

attribute [instance] StateLabel.ring StateLabel.algebra

end RamanujanBound.Labels
