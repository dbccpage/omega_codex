import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.State
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.LengthRules
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.Defs

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.NefGradedModule
open CategoryTheory
universe u
variable {M : Weights} {R : Type u} [Ring R] {P Q N : NefGradedModule M R}

@[simps] protected def Hom.ker (u : P ⟶ Q) : P.Sub := ⟨fun a => LinearMap.ker (u.app a), fun h m => by simp_all [u.comm h]⟩

@[simps] protected def Hom.range (u : P ⟶ Q) : Q.Sub := ⟨fun a => LinearMap.range (u.app a), fun h ⟨x, e⟩ => ⟨_, e ▸ u.comm h x⟩⟩

@[simps] protected def Sub.mkQ (A : P.Sub) : P ⟶ A.quot := ⟨fun a => (A.obj a).mkQ, fun h x => (A.quot_act h x).symm⟩

structure IsShortExact [Length R] (u : P ⟶ Q) (v : Q ⟶ N) : Prop where
  comp (a x) : v.app a (u.app a x) = 0
  injective (a) : len (LinearMap.ker (u.app a)) = 0
  exact (a) : lenMod (LinearMap.ker (v.app a)) (LinearMap.range (u.app a)) = 0
  surjective (a) : lenMod ⊤ (LinearMap.range (v.app a)) = 0

theorem IsShortExact.of [Length R] {u : P ⟶ Q} {v : Q ⟶ N} (i : ∀ a, Function.Injective (u.app a)) (x : ∀ a, Function.Exact (u.app a) (v.app a))
    (s : ∀ a, Function.Surjective (v.app a)) : IsShortExact u v :=
  ⟨fun a => (x a).apply_apply_eq_zero, fun a => by simp [LinearMap.ker_eq_bot.2 (i a)], fun a => lenMod_of_le (x a).linearMap_ker_eq.le,
    fun a => lenMod_of_le fun x _ => s a x⟩

end SteinbergRankThree.Bundles.Curves.NefGradedModule
