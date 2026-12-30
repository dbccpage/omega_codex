import Gln.GaussianModel.Foundations.Statement.Germs
import Gln.GaussianModel.Foundations.Statement.Tripods

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Lines
variable {L : Lin} [World L] [Sheaves L] [Places L] {Ω : Lin} [Tensor Ω] [Complete Ω] {β ι κ : Type} [Finite β] [Finite ι] [Finite κ]

def truncate (A : Flags Ω) (F : Finset A.space.I) : Rough Ω F :=
  ⟨A.space.bot.on F, A.unit, fun t => (A.deg t).1.on F, fun a => (A.x a).1.on F, fun a => (A.m a).1.on F⟩

structure SmoothCurve.IsTangent (c : SmoothCurve L) (x : c.Valued Ω) (A : Flags Ω) : Prop where
  isLine : A.IsLine
  close : ∀ ε > 0, ∀ᶠ F in atTop, ∀ᶠ s in c.stages, (c.tripod s x).Close ε (truncate A F)

namespace Rough
variable (V : Rough Ω β)

inductive Built (k : Class Ω) (t : ℝ) : ∀ (ι : Type) [Finite ι], Ω.Sub (ι × β) → Prop
  | step {Y a} : Y ∈ [V.A a, V.x a, V.m a] → Built k t Unit ((Y ⊓ V.A t).right Unit)
  | const {ι : Type} [Finite ι] {C : Ω.Sub ι} : k C → Built k t ι (C.tens (V.A t) ⊔ V.zero.right ι)
  | inf {ι : Type} [Finite ι] {X Y} : Built k t ι X → Built k t ι Y → Built k t ι (X ⊓ Y)
  | map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : Built k t ι X → Built k t κ (X.map (f.left β) ⊔ V.zero.right κ)
  | comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : Built k t κ X → Built k t ι (X.comap (f.left β) ⊓ (V.A t).right ι)

def IsShadow (t : ℝ) (S : Set Site) (Y : Ω.Sub ((ι × κ) × β)) (E : Flag (Ω.Sub ι)) : Prop :=
  let meet (Z : Ω.Sub ι) := exc (Y ⊓ (Z.left κ).tens (V.A t)) (V.zero.right _) / (Nat.card κ * exc (V.A t) V.zero)
  E.In (On S ·) ∧ E.LawSupportedIn (Icc 0 1) ∧ (∀ Z, On S Z → meet Z ≤ ∫ a in (0 : ℝ)..1, rk (E a ⊓ Z)) ∧
    ∀ b, meet (E b) = ∫ a in (0 : ℝ)..1, rk (E a ⊓ E b)

def IsInvariant (k : Class Ω) (t : ℝ) (E : Flag (Ω.Sub ι)) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (R S : Set Site) (Y : Ω.Sub ((ι × κ) × β)),
    R.Countable ∧ S.Countable ∧ Disjoint S R ∧ V.In (On R) ∧ V.Built (k ⊓ On Rᶜ) t _ Y ∧ V.IsShadow t S Y E

end Rough

def invariants (k : SubField Ω) (A : Flags Ω) : SubField Ω :=
  sInf {M | k ≤ M ∧ ∀ t > 0, ∀ F, exc ((truncate A F).A t) (truncate A F).zero = A.unit * t →
    ∀ (ι : Type) [Finite ι] (E : Flag (Ω.Sub ι)), (truncate A F).IsInvariant k.toClass t E → E.In (M ·)}

structure SmoothCurve.IsModuli (c : SmoothCurve L) (M : SubField L) : Prop where
  le : M ≤ c.field
  eq {Ω : Lin} [Tensor Ω] [Complete Ω] {σ : PartialFieldEmb c.field Ω} {A : Flags Ω} : c.IsTangent (c.embed σ) A →
    (σ.restrict le).range = invariants (σ.restrict (F := c.consts) fun _ _ _ => c.alg_of_const).range A

end GaussianFoundations.Moduli
