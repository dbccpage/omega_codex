import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function TensorProduct
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'}

namespace Map
variable (f : Map Y X) (s : Surjective f.ring) (M : Type) [AddCommGroup M] [Module X.A M]
include s

theorem toPull_surjective : Surjective (f.toPull M) :=
  Pull.induction f (fun m => ⟨m, rfl⟩) (fun _ _ ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by simp [a, b]⟩) (s.forall.2 fun a _ ⟨m, e⟩ => ⟨a • m, by simp [e]⟩)

theorem ker_toPull : (f.toPull M).ker = RingHom.ker f.ring • ⊤ := by
  refine le_antisymm (fun m h => ?_) (Submodule.smul_le.2 fun a (h : f.ring a = 0) m _ => by simp [h])
  let _ := f.ring.toAlgebra
  let e := (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId X.A Y.A) s).symm
  have := congrArg (fun x => quotTensorEquivQuotSMul M _ (e.toLinearMap.rTensor M x)) (show (1 : Y.A) ⊗ₜ[X.A] m = 0 from h)
  simp only [map_zero, LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply, map_one, quotTensorEquivQuotSMul_mk_one_tmul] at this
  exact (Submodule.Quotient.mk_eq_zero _).1 this

theorem counit_bijective (b : Bijective f.deg) (N : Y.Mod) : Bijective (f.counit N).hom := by
  have e : (f.counit N).hom ∘ f.toPull _ = f.fromPush N := funext (f.descLin_toPull _)
  exact ⟨.of_comp_right (e ▸ f.fromPush_injective N b.1) (f.toPull_surjective s _), .of_comp (g := f.toPull _) (e ▸ f.fromPush_surjective N b.2)⟩

end Map

namespace Mod
variable (M : X.Mod) (I : Ideal X.A) [X.Homog I]

theorem toPull_cut_eq_zero {m : M} : (X.cutMap I).toPull M m = 0 ↔ m ∈ I • (⊤ : Submodule X.A M) := by
  rw [← LinearMap.mem_ker, (X.cutMap I).ker_toPull Ideal.Quotient.mk_surjective, show RingHom.ker (X.cutMap I).ring = I from Ideal.mk_ker]

def pushPullCut : M.modIdeal I ≅ (X.cutMap I).push ((X.cutMap I).pull M) :=
  let f := X.cutMap I
  have i := f.fromPush_injective (f.pull M) injective_id
  have e : I • ⊤ = (f.unit M).hom.ker := Submodule.ext fun m => by rw [← toPull_cut_eq_zero, LinearMap.mem_ker, ← map_eq_zero_iff _ i, f.fromPush_pushLift]
  isoOfBijective (desc (f.unit M) _ e.le) ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ e), fun x =>
    let ⟨m, h⟩ := f.toPull_surjective Ideal.Quotient.mk_surjective M (f.fromPush _ x); ⟨Submodule.Quotient.mk m, i ((f.fromPush_pushLift ..).trans h)⟩⟩

@[simp] theorem toQuot_pushPullCut : M.toQuot _ ≫ (M.pushPullCut I).hom = (X.cutMap I).unit M := rfl

def pullPushCut (N : (X.cut I).Mod) : (X.cutMap I).pull ((X.cutMap I).push N) ≅ N :=
  isoOfBijective _ ((X.cutMap I).counit_bijective Ideal.Quotient.mk_surjective bijective_id N)

end Mod
end RamanujanBound.Variety
