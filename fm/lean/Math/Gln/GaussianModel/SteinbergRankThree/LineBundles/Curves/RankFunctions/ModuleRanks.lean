import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RankFunctions.Rank
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.LengthRules
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.State

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Limits LinearMap
universe u v
variable {R : Type u} [Ring R] [Length R]

section
variable {P P' Q Q' : ModuleCat.{u} R} {b : BinaryBicone P P'} {c : BinaryBicone Q Q'}

omit [Length R] in
theorem IsSum.apply (s : IsSum b) (x : b.pt) : b.inl (b.fst x) + b.inr (b.snd x) = x := congr($s x)

theorem IsSum.short (s : IsSum b) [Short R P] [Short R P'] : Short R b.pt :=
  .of_surjective (b.inl.hom.coprod b.inr.hom) fun x => ⟨(_, _), s.apply x⟩

theorem IsSum.len_range (s : IsSum b) (t : IsSum c) {u : b.pt ⟶ c.pt} (z : b.inl ≫ u ≫ c.snd = 0) {f g h} (p : b.inl ≫ u ≫ c.fst = f)
    (q : b.inr ≫ u ≫ c.fst = g) (r : b.inr ≫ u ≫ c.snd = h) :
    len (range u.hom) = len (range f.hom) + len (range h.hom) + lenMod ((ker h.hom).map g.hom) (range f.hom) := by
  subst p q r
  have z (x) : c.snd (u (b.inl x)) = 0 := congr($z x)
  have e (x) : c.snd (u (b.inr (b.snd x))) = c.snd (u x) := by simpa [z] using congr(c.snd (u $(s.apply x)))
  have i : range u.hom ⊓ ker c.snd.hom ⊓ ker c.fst.hom = ⊥ := eq_bot_iff.2 fun x m => by
    simpa [show c.snd x = 0 from m.1.2, show c.fst x = 0 from m.2] using (t.apply x).symm
  rw [add_right_comm, len_add_lenMod, sup_comm, ← len_ker_add_map c.snd.hom, ← len_ker_add_map c.fst.hom, i, len_bot, zero_add]
  congr 2 <;> apply le_antisymm
  · rintro _ ⟨_, ⟨⟨x, rfl⟩, m⟩, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨b.fst x, rfl⟩, _, ⟨b.snd x, (e x).trans m, rfl⟩, by simpa using congr(c.fst (u $(s.apply x)))⟩
  · exact sup_le (fun _ ⟨x, k⟩ => ⟨_, ⟨⟨_, rfl⟩, z x⟩, k⟩) fun _ ⟨x, m, k⟩ => ⟨_, ⟨⟨b.inr x, rfl⟩, m⟩, k⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, e x⟩
  · exact fun _ ⟨x, k⟩ => ⟨_, ⟨b.inr x, rfl⟩, k⟩

end

variable (R) in
def Rank.modules : Rank fun V : ModuleCat.{u} R => Short R V where
  rk u := rlen (range u.hom)
  rk_zero := by simp
  comp_le_left _ _ _ u v := by rw [ModuleCat.hom_comp, range_comp]; exact length_map_le₂ ..
  comp_le_right _ _ _ u v := realLength_mono (range_comp_le_range ..)
  triangular _ _ _ _ s t u z := by
    have := t.short
    rw [rlen, rlen, ← ENNReal.toReal_add (len_ne_top _) (len_ne_top _)]
    exact ENNReal.toReal_mono (len_ne_top _) (le_self_add.trans (s.len_range t z rfl rfl rfl).ge)
  add_le _ _ u v := (realLength_mono (range_add_le ..)).trans (length_sup_le₂ ..)

namespace Realise
open NefGradedModule
variable {M : Weights} {A : Type v} [Ring A] {P Q P' Q' : NefGradedModule M A} (a : P ⟶ Q) (b : P' ⟶ Q) (u : P' ⟶ Q')

theorem corner_eq : corner a b u = (P.fst P' ≫ a + P.snd P' ≫ b) ≫ Q.inl Q' + P.snd P' ≫ u ≫ Q.inr Q' := by ext <;> simp

theorem len_corner (Φ : NefGradedModule M A ⥤ ModuleCat.{u} R) [Φ.Additive] : len (range (Φ.map (corner a b u)).hom) =
    len (range (Φ.map a).hom) + len (range (Φ.map u).hom) + lenMod ((ker (Φ.map u).hom).map (Φ.map b).hom) (range (Φ.map a).hom) := by
  have k {X Y} {f : X ⟶ _} {g : _ ⟶ Y} {h} (e : f ≫ corner a b u ≫ g = h) : Φ.map f ≫ Φ.map (corner a b u) ≫ Φ.map g = Φ.map h := by simp [← e]
  apply ((isSum P P').map Φ).len_range ((isSum Q Q').map Φ) ((k _).trans (Φ.map_zero ..)) (k _) (k _) (k _) <;> ext <;> simp

variable (A) in
abbrev piece (a : M.nef) : NefGradedModule M A ⥤ ModuleCat.{v} A where
  obj P := .of A (P.obj a)
  map u := ModuleCat.ofHom (u.app a)

instance (a : M.nef) : (piece A a).Additive where

end Realise

@[irreducible] def State.start (M : Weights) (R : Type u) [Ring R] [Length R] : State M R 1 where
  toRank := (Rank.modules R).comap (Realise.piece R 0) fun p => ⟨p.finite 0⟩
  kills {K d s} h := by
    have := Realise.len_corner (d 1) ((K 1).scalar (M.pow_mem h.mem 1)) (d 0) (Realise.piece R 0)
    simp only [ModuleCat.hom_ofHom, NefGradedModule.scalar_app] at this
    conv_rhs at this => rw [pow_one, h.kills 0 0, add_zero]
    exact (congrArg ENNReal.toReal this).trans_le ENNReal.toReal_add_le
  size_le := ⟨1, {0}, fun P _ => by change rlen (range (.id : P.obj 0 →ₗ[R] _)) ≤ _; simp [rlen, NefGradedModule.length]⟩

theorem State.start_rk {M : Weights} {P Q : NefGradedModule M R} (u : P ⟶ Q) : (State.start M R).rk u = (len (range (u.app 0))).toReal := by unfold start; rfl

end SteinbergRankThree.Bundles.Curves
