import Gln.GaussianModel.Ramanujan.Pairing.SheafProduct

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Pairing

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {k : Type} [CommRing k] {X : Variety k} [Algebra X.A B]

structure Base.ColourSections (β : 𝔸.Base X) (J : Ideal X.A) (𝔅 : Type) where
  Rep (c : 𝔅) (s : X.Form) (a : B) : Prop
  mem {c s a} : Rep c s a → a ∈ 𝒜 (β.deg s.deg)
  exists_rep (c) (y : X.Point) : ∃ s a, s.val ∉ y.ideal ∧ Rep c s a
  agree {c s t a b} : Rep c s a → Rep c t b → 𝔸.Vanishes J (t.val • a - s.val • b)

def _root_.RamanujanBound.Pairing.Kills (J : Ideal X.A) (M : GrMod 𝒜 (ModuleCat.{0} R)) : Prop := ∀ a ∈ J, ∀ t : Tot M, a • t = 0

variable (𝔸) in
def Irrelevant {T : Type} [AddCommGroup T] [Module B T] (t : T) : Prop := ∀ i, ∃ n : ℕ, 𝔸.x i ^ n • t = 0

end RamanujanBound.Axes
