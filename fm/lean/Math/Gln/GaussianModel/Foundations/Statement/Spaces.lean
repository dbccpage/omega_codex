import Gln.GaussianModel.Foundations.Lines.InfiniteDirectSums

noncomputable section
namespace GaussianFoundations.Lines
open Galois
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {I J : Type}

def halves : Site ⊕ Site ≃ Site := (Cardinal.eq.1 (by simp)).some

def Ind.tens (X : Ind Ω I) (Y : Ind Ω J) : Ind Ω (I × J) :=
  (X.map (exists_shift Ω (halves.injective.comp Sum.inl_injective)).choose).cross
    (Y.map (exists_shift Ω (halves.injective.comp Sum.inr_injective)).choose)

@[gcongr] theorem Ind.tens_mono {X X' : Ind Ω I} {Y Y' : Ind Ω J} (h : X ≤ X') (h' : Y ≤ Y') : X.tens Y ≤ X'.tens Y' := by
  unfold tens; gcongr

variable (Ω) in
structure Space where
  I : Type
  (bot top : Ind Ω I)
  le : bot ≤ top

namespace Space
variable (E F : Space Ω)

@[implicit_reducible] def Sub : Type := Set.Icc E.bot E.top

instance : CompleteLattice E.Sub := have := Fact.mk E.le; inferInstanceAs (CompleteLattice (Set.Icc E.bot E.top))

def induce (X : Ind Ω E.I) : E.Sub := ⟨E.bot ⊔ X ⊓ E.top, le_sup_left, sup_le E.le inf_le_right⟩

@[implicit_reducible] def map (j : SitedFieldEmbedding Ω Ω') : Space Ω' := ⟨E.I, E.bot.map j.toEmb, E.top.map j.toEmb, by grw [E.le]⟩

@[implicit_reducible] def tens : Space Ω :=
  ⟨E.I × F.I, E.bot.tens F.top ⊔ E.top.tens F.bot, E.top.tens F.top, by grw [E.le, F.le, sup_idem]⟩

@[implicit_reducible] def sum : Space Ω :=
  ⟨E.I ⊕ F.I, E.bot.push .inl ⊔ F.bot.push .inr, E.top.push .inl ⊔ F.top.push .inr, by grw [E.le, F.le]⟩

variable {E F}

namespace Sub

def rank (X : E.Sub) : ENNReal := X.1.excess E.bot
def corank (X : E.Sub) : ENNReal := E.top.excess X.1
def map (X : E.Sub) (j : SitedFieldEmbedding Ω Ω') : (E.map j).Sub := induce _ (X.1.map j.toEmb)
def tens (X : E.Sub) (Y : F.Sub) : (E.tens F).Sub := induce _ (X.1.tens Y.1)
def inl (X : E.Sub) : (E.sum F).Sub := induce _ (X.1.push .inl)
def inr (Y : F.Sub) : (E.sum F).Sub := induce _ (Y.1.push .inr)

def IsSpace (X : E.Sub) : Prop := ∃ F : Finset E.I, X = E.induce (.of Subtype.val (X.1.on F))

end Sub

variable (E F) in
structure Iso where
  graph : (E.sum F).Sub
  left : IsCompl graph (.inl ⊤)
  right : IsCompl graph (.inr ⊤)

def Iso.Takes (g : Iso E F) (X : E.Sub) (Y : F.Sub) : Prop := g.graph ⊔ X.inl = g.graph ⊔ Y.inr

def Iso.TensTakes {E' F' : Space Ω} (g : Iso E F) (g' : Iso E' F') (X : (E.tens E').Sub) (Y : (F.tens F').Sub) : Prop :=
  let K := g.graph.tens ⊤ ⊔ Sub.tens ⊤ g'.graph
  K ⊔ induce _ (X.1.push (Prod.map .inl .inl)) = K ⊔ induce _ (Y.1.push (Prod.map .inr .inr))

def IsSpectator (S : Space Ω) : Prop := Finite S.I ∧ S.bot ≠ S.top

end Space
end GaussianFoundations.Lines
