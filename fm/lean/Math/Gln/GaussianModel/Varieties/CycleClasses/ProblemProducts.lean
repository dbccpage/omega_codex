import Gln.GaussianModel.Varieties.Defs
import Gln.GaussianModel.Cohomology.Classes.Product.Sites

noncomputable section

namespace GaussianVarieties
open GaussianCohomology GaussianFoundations.Laurent

variable {S T : Blocks} {F α β : Type}

variable (T) in
def Blocks.Mark.inl (m : S.Mark) : (S.prod T).Mark
  | .inl i => m i
  | .inr i => Blocks.Mark.zero (S := T) i

variable (S) in
def Blocks.Mark.inr (m : T.Mark) : (S.prod T).Mark
  | .inl i => Blocks.Mark.zero (S := S) i
  | .inr i => m i

open Classical in
def Problem.outer [Zero F] (W : Problem S F α) (W' : Problem T F β) : Problem (S.prod T) F (α × β) :=
  Set.image2 (fun c b => (c.1.inl T, fun p => if p.2 = b then c.2 p.1 else 0)) W .univ ∪
    Set.image2 (fun c a => (c.1.inr S, fun p => if p.1 = a then c.2 p.2 else 0)) W' .univ

def Problem.box [OpField F] [Algebra Qbar F] (W : Problem S F α) (W' : Problem T F β) : Problem (S.prod T) F (α × β) :=
  (W.map (Pairing.sites Qbar F).left).outer (W'.map (Pairing.sites Qbar F).right)

def Problem.LiesOn [OpField F] (W : Problem S F α) (A : Set GaussianFoundations.Site) : Prop := ∀ c ∈ W, ∀ a, Lies A (c.2 a)

structure Blocks.Iso (S T : Blocks) where
  equiv : S.ι ≃ T.ι
  factor (i) : T.factor (equiv i) = S.factor i
  moving (i) : T.moving (equiv i) = S.moving i

namespace Blocks.Iso
variable (σ : S.Iso T)

def var (v : S.Var) : T.Var := ⟨σ.equiv v.1, v.2.cast (by rw [σ.factor])⟩

def mark (m : T.Mark) : S.Mark := fun i => σ.factor i ▸ m (σ.equiv i)

structure IsMap {X Y : RamanujanBound.Variety Qbar} [e : Embedded X S] [e' : Embedded Y T] (f : X.Map Y) : Prop where
  ring (v) : f.ring (e'.reduce (.X (σ.var v))) = e.reduce (.X v)
  deg (g) : f.deg (e'.degree g) = e.degree (g ∘ σ.equiv)

end Blocks.Iso

def Problem.reindex (σ : S.Iso T) (W : Problem T F α) : Problem S F α := Prod.map σ.mark id '' W

end GaussianVarieties
