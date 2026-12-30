import Gln.GaussianModel.Foundations.Lines.Closure.Specialisation

noncomputable section
namespace GaussianFoundations.NewPoints
open Galois Lin.Sub Filter Topology Function
open Lines (Ind Space Flags IsFlag)
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {E G : Space Ω} {ι κ : Type} [Finite ι] [Finite κ]
  {X Y C : E.Sub} {V : G.Sub} {f : ι ↪ E.I} {g : κ ↪ G.I}

def incl {I : Type} (F : Finset I) : F ↪ I := .subtype _

def into {I : Type} {F F' : Finset I} (h : F ⊆ F') : Mat F F' := .push fun i => ⟨i, h i.2⟩

def part (X : E.Sub) (f : ι ↪ E.I) : Ω.Sub ι := X.1.part f
@[inherit_doc part] def part₂ (Y : (E.tens G).Sub) (f : ι ↪ E.I) (g : κ ↪ G.I) : Ω.Sub (ι × κ) := part Y (f.prodMap g)

@[gcongr] theorem part_mono (h : X ≤ Y) (f : ι ↪ E.I) : part X f ≤ part Y f := Ind.part_mono h f
@[gcongr] theorem part₂_mono {X Y : (E.tens G).Sub} (h : X ≤ Y) (f : ι ↪ E.I) (g : κ ↪ G.I) : part₂ X f g ≤ part₂ Y f g := part_mono h _
theorem part_inf (X Y : E.Sub) (f : ι ↪ E.I) : part (X ⊓ Y) f = part X f ⊓ part Y f := Ind.part_inf ..

theorem part_into (X : E.Sub) {F F' : Finset E.I} (h : F ⊆ F') : part X (incl F) = (part X (incl F')).comap (into h) :=
  Ind.part_comp X.1 (incl F') fun i : F => ⟨i, h i.2⟩

theorem part_map (j : SitedFieldEmbedding Ω Ω') (X : E.Sub) (f : ι ↪ E.I) : part (X.map j) f = j (part X f) :=
  (congrArg (Ind.part · f) (X.val_map j)).trans (Ind.part_map ..)

theorem part₂_map (j : SitedFieldEmbedding Ω Ω') (Y : (E.tens G).Sub) (f : ι ↪ E.I) (g : κ ↪ G.I) : part₂ (Space.Sub.map₂ j Y) f g = j (part₂ Y f g) :=
  (congrArg (Ind.part · (Prod.map f g)) (Y.val_map₂ j)).trans (Ind.part_map ..)

theorem part_tens (X : E.Sub) (V : G.Sub) (f : ι ↪ E.I) (g : κ ↪ G.I) : (X.1.tens V.1).part (Prod.map f g) = (fst (part X f)).tens (snd (part V g)) :=
  Ind.part_tens _ _ f.injective g.injective

theorem part₂_le (Y : (E.tens G).Sub) (f : ι ↪ E.I) (g : κ ↪ G.I) : part₂ Y f g ≤ (fst (part ⊤ f)).tens (snd (part ⊤ g)) :=
  (part₂_mono le_top f g).trans (part_tens ⊤ ⊤ f g).le

theorem le_part₂ (X : E.Sub) (V : G.Sub) (f : ι ↪ E.I) (g : κ ↪ G.I) : (fst (part X f)).tens (snd (part V g)) ≤ part₂ (X.tens V) f g :=
  (part_tens X V f g).ge.trans (Ind.part_mono (le_sup_right.trans (X.val_tens V).ge) _)

abbrev box (X : E.Sub) (V : G.Sub) : (E.tens G).Sub := X.tens ⊤ ⊔ .tens ⊤ V

omit [Complete Ω] [Tensor Ω] in
theorem either_inf {A T : Ω.Sub ι} {B T' : Ω.Sub κ} (a : A ≤ T) (b : B ≤ T') : either A B ⊓ T.tens T' = A.tens T' ⊔ T.tens B := by
  rw [either, tens, ← inf_assoc, sup_inf_assoc_of_le _ (left_mono a), sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans (right_mono b)), sup_comm,
    inf_comm (B.right ι)]; rfl

theorem part₂_box (X : E.Sub) (V : G.Sub) (f : ι ↪ E.I) (g : κ ↪ G.I) :
    part₂ (box X V) f g = either (fst (part X f)) (snd (part V g)) ⊓ (fst (part ⊤ f)).tens (snd (part ⊤ g)) := by
  have : (box X V).1 = (X.1.tens G.top ⊔ E.top.tens V.1 : Ind Ω (E.I × G.I)) :=
    (congrArg₂ (· ⊔ ·) (X.val_tens ⊤) (Space.Sub.val_tens ⊤ V)).trans ((sup_sup_distrib_left ..).symm.trans
      (sup_eq_right.2 (sup_le_sup (Ind.tens_mono X.2.1 le_rfl) (Ind.tens_mono le_rfl V.2.1))))
  rw [either_inf (fst.mono (part_mono le_top f)) (snd.mono (part_mono le_top g)), ← part_tens, ← part_tens]
  exact (congrArg (Ind.part · (Prod.map f g)) this).trans (Ind.part_tens_sup_tens X.2.2 V.2.2 f.injective g.injective)

def Covers (X : E.Sub) (f : ι ↪ E.I) : Prop := X.1 ≤ E.bot ⊔ .of f ⊤

theorem eventually_covers (h : X.IsSpace) : ∀ᶠ F in atTop, Covers X (incl F) :=
  let ⟨F, h⟩ := Space.Sub.isSpace_iff.1 h
  (eventually_ge_atTop F).mono fun _ l => h.trans (sup_le_sup_left (by simpa [Ind.on] using! (⊤ : Ind Ω E.I).monotone_of l) _)

theorem covers_map (j : SitedFieldEmbedding Ω Ω') : Covers (X.map j) f ↔ Covers X f := by
  have := Ind.map_le_map j.toEmb (X := X.1) (Y := E.bot ⊔ .of f ⊤)
  rw [Ind.map_sup, Ind.map_of, Lax.map_top, ← X.val_map j] at this; exact this

namespace Covers
variable (h : Covers X f)
include h

theorem mono (l : Y ≤ X) : Covers Y f := le_trans (α := Ind Ω E.I) l h

theorem eq : X.1 = Ind.of f (part X f) ⊔ E.bot := by
  rw [part, Ind.of_part, inf_sup_assoc_of_le _ X.2.1, sup_comm, inf_eq_left.2 h]

theorem part_sup (Y : E.Sub) : part (X ⊔ Y) f = part X f ⊔ part Y f := by
  rw [part, Space.Sub.val_sup, h.eq, sup_assoc, sup_eq_right.2 Y.2.1, Ind.part_of_sup]; rfl

theorem excess_eq (Y : E.Sub) : X.excess Y = .ofReal (exc (part X f) (part Y f)) :=
  Ind.excess_eq_ofReal_excess_part (h.eq.trans_le (sup_le le_sup_right (Y.2.1.trans le_sup_left)))

theorem le_iff : X ≤ Y ↔ part X f ≤ part Y f := ⟨(part_mono · f), fun l => h.eq.trans_le (sup_le (Ind.of_le_iff.2 l) Y.2.1)⟩

theorem tens (k : Covers V g) : Covers (X.tens V) (f.prodMap g) := by
  refine (X.val_tens V).trans_le (sup_le le_sup_left (?_ : X.1.tens V.1 ≤ E.bot.tens G.top ⊔ E.top.tens G.bot ⊔ .of (Prod.map f g) ⊤))
  rw [h.eq, Ind.sup_tens]; nth_rw 1 [k.eq]; rw [Ind.tens_sup]
  refine sup_le (sup_le (le_sup_of_le_right ?_) (le_sup_of_le_left (le_sup_of_le_right (Ind.tens_mono (Ind.of_le_iff.2 (part_mono le_top f)) le_rfl))))
    (le_sup_of_le_left (le_sup_of_le_left (Ind.tens_mono le_rfl V.2.2)))
  rw [Ind.tens, Ind.map_of, Ind.map_of, Ind.of_cross_of f.injective g.injective]; exact Ind.of_mono _ le_top

theorem splits (c : IsCompl X Y) : Splits (part ⊥ f) (part X f) (part ⊤ f) (part Y f) :=
  ⟨by rw [← part_inf, c.symm.inf_eq_bot], by rw [sup_comm, ← h.part_sup, c.sup_eq_top]⟩

theorem excess_box (k : Covers V g) {Y : (E.tens G).Sub} (l : Y ≤ X.tens V) (a b) :
    Y.excess (box a b) = .ofReal (exc (part₂ Y f g) (either (fst (part a f)) (snd (part b g)))) := by
  refine (((h.tens k).mono l).excess_eq _).trans (congrArg _ (?_ : exc (part₂ Y f g) (part₂ (box a b) f g) = _))
  rw [part₂_box, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_right_comm, inf_eq_left.2 (part₂_le Y f g)]

theorem excess_map (k : Covers V g) {Y : (E.tens G).Sub} (l : Y ≤ X.tens V) (j : SitedFieldEmbedding Ω Ω') (a b) :
    (Space.Sub.map₂ j Y).excess (box a b) = .ofReal (exc (j (part₂ Y f g)) (either (fst (part a f)) (snd (part b g)))) := by
  rw [← part₂_map]
  exact ((covers_map j).2 h).excess_box ((covers_map j).2 k) (by rwa [← Space.Sub.map₂_tens, Space.Sub.map₂_le_map₂]) a b

end Covers

theorem exists_isCompl (h : C.IsSpace) (Z : ∀ F : Finset E.I, Ω.Sub F)
    (s : ∀ F, Covers C (incl F) → Splits (part ⊥ (incl F)) (part C (incl F)) (part ⊤ (incl F)) (Z F))
    (mono : ∀ F F' (l : F ⊆ F'), Covers C (incl F) → Covers C (incl F') → Z F ≤ (Z F').comap (into l)) :
    ∃ X, IsCompl C X ∧ ∀ F, Covers C (incl F) → part X (incl F) = Z F := by
  let z := ⨆ F : {F // Covers C (incl F)}, Ind.of (incl F.1) (Z F)
  have big (F : Finset E.I) := ((eventually_covers h).and (eventually_ge_atTop F)).exists
  have le (F) (c : Covers C (incl F)) : Z F ≤ z.part (incl F) := Ind.of_le_iff.1 (le_iSup_of_le ⟨F, c⟩ le_rfl)
  have test {X Y : Ind Ω E.I} (k : ∀ F, Covers C (incl F) → X.part (incl F) ≤ Y.part (incl F)) : X ≤ Y :=
    X.iSup_of.ge.trans (iSup_le fun F => let ⟨F', c, l⟩ := big F; (X.monotone_of l).trans (Ind.of_le_iff.2 (k F' c)))
  let X : E.Sub := ⟨z, test fun F c => ((s F c).inf.ge.trans inf_le_left).trans (le F c),
    iSup_le fun F => Ind.of_le_iff.2 (le_sup_left.trans (s F F.2).sup.le)⟩
  have d : Disjoint C X := by
    classical
    refine disjoint_iff_inf_le.2 ((Ind.inf_iSup (fun F F' => ?_) C.1).trans_le (iSup_le fun F => ?_))
    · obtain ⟨H, c, l⟩ := big (F.1 ∪ F'.1)
      have (F : {F // Covers C (incl F)}) (l : F.1 ⊆ H) : Ind.of (incl F.1) (Z F) ≤ .of (incl H) (Z H) :=
        (Ind.of_comp (incl H) (fun i : F.1 => ⟨i, l i.2⟩) _).trans_le (Ind.of_mono _ (map_le_iff.2 (mono _ _ l F.2 c)))
      exact ⟨⟨H, c⟩, this F (Finset.union_subset_left l), this F' (Finset.union_subset_right l)⟩
    · rw [inf_comm, ← Ind.of_inf_part]; exact Ind.of_le_iff.2 (s F F.2).inf.le
  refine ⟨X, ⟨d, codisjoint_iff_le_sup.2 (test fun F c => (s F c).sup.ge.trans
    (sup_le ((le F c).trans (part_mono (le_sup_right : X ≤ C ⊔ X) _)) (part_mono le_sup_left _)))⟩, fun F c =>
    (eq_of_le_of_inf_le_of_le_sup (z := part C (incl F)) (y := part X (incl F)) (le F c) ?_ ((part_mono le_top _).trans (s F c).sup.ge)).symm⟩
  rw [← part_inf, d.symm.eq_bot, ← (s F c).inf]; exact inf_le_left

theorem le_of_parts (h : ∀ᶠ F in atTop, part X (incl F) ≤ part Y (incl F)) : X ≤ Y := Ind.le_iff.2 fun F =>
  let ⟨_, k, l⟩ := (h.and (eventually_ge_atTop F)).exists
  ((part_into X l).trans_le (comap_mono _ k)).trans (part_into Y l).ge

theorem le_of_parts₂ {X Y : (E.tens E).Sub} (h : ∀ᶠ F in atTop, part₂ X (incl F) (incl F) ≤ part₂ Y (incl F) (incl F)) : X ≤ Y :=
  (Ind.le_iff_prod (I := E.I) (J := E.I)).2 fun F F' =>
    let ⟨H, k, l, l'⟩ := (h.and ((eventually_ge_atTop F).and (eventually_ge_atTop F'))).exists
    have e (X : Ind Ω (E.I × E.I)) := X.part_comp (Prod.map (incl H) (incl H)) fun p : F × F' => (⟨p.1, l p.1.2⟩, ⟨p.2, l' p.2.2⟩)
    ((e X.1).trans_le (comap_mono _ k)).trans (e Y.1).ge

end GaussianFoundations.NewPoints
