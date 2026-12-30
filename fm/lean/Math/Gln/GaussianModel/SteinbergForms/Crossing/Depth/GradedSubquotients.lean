import Gln.GaussianModel.SteinbergForms.Crossing.Depth.LengthCategory
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.GenericNumber
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.FunctionalProperties

noncomputable section
namespace SteinbergForms.Lifting
open GaussianFoundations CategoryTheory Limits RamanujanBound Degrees Filter Topology
open Subquot (Obj Measured Maps ofMap)

variable {L L' : Lin} {α β : Type} [Fintype α] [Fintype β]

theorem rel_sum [Measured L] {E F : Obj L} {ι : Type*} (s : Finset ι) {f : ι → (E ⟶ F)} {x} {y : ι → _} (m : x ∈ E.top) (h : ∀ i, (f i).graph.Rel x (y i)) :
    (∑ i ∈ s, f i).graph.Rel x (∑ i ∈ s, y i) := by
  induction s using Finset.cons_induction with
  | empty => exact Subquot.zero_rel m
  | cons i s _ ih => simpa only [Finset.sum_cons] using Subquot.add_rel (h i) ih

theorem rank_matrix_ofMap [Measured L] {E : α → Obj L} {F : β → Obj L} {f : ∀ i j, L.Map (E i).shape.I (F j).shape.I} (h : ∀ i j, Maps (E i) (F j) (f i j)) :
    rank (biproduct.matrix fun i j => ofMap _ _ (f i j)) = Measured.gap ((blockMap f).image (.sigma fun i => (E i).top)) (.sigma fun j => (F j).bot) := by
  let S {α : Type} [Fintype α] (E : α → Obj L) : Obj L := ⟨⟨Σ i, (E i).shape.I⟩, .sigma fun i => (E i).bot, .sigma fun i => (E i).top,
    fun _ m => Lin.Sub.mem_sigma.2 fun i => (E i).le (Lin.Sub.mem_sigma.1 m i), Measured.fin_sigma fun i => (E i).fin⟩
  have k {α : Type} [Fintype α] (E : α → Obj L) : ∃ p : ∀ i, S E ⟶ E i, Mono (biproduct.lift p) ∧ Epi (biproduct.lift p) ∧
      ∀ i, ∀ x ∈ (S E).top, (p i).graph.Rel x fun k => x ⟨i, k⟩ := by
    classical
    choose p hp using fun i => Maps.exists_arrow (E := S E) (F := E i) (φ := (Lin.Map.ofMat (.pull (Sigma.mk i))).copy (fun x k => x ⟨i, k⟩) (by intros; ext; simp))
      ⟨fun _ m => Lin.Sub.mem_sigma.1 m i, fun _ m => Lin.Sub.mem_sigma.1 m i⟩
    let ι (i) : L.Map (E i).shape.I (Σ i, (E i).shape.I) := .ofMat (.extend fun k => ⟨i, k⟩)
    have e (i x j) : (fun k => ι i x ⟨j, k⟩) = Pi.single (M := fun i => (E i).shape.I → L.M) i x j := by
      obtain rfl | n := eq_or_ne i j <;> ext
      exacts [by simp [ι, (sigma_mk_injective (β := fun i => (E i).shape.I)).extend_apply], by simp [ι, n]]
    have mem {X : ∀ i, L.Sub (E i).shape.I} (i x) (m : x ∈ X i) : ι i x ∈ Lin.Sub.sigma X := Lin.Sub.mem_sigma.2 fun j => by
      rw [e]; obtain rfl | n := eq_or_ne i j <;> simp [*]
    choose q hq using fun i => Maps.exists_arrow (E := E i) (F := S E) (φ := ι i) ⟨mem (X := fun i => (E i).top) i, mem (X := fun i => (E i).bot) i⟩
    change ∀ i, S E ⟶ E i at p
    change ∀ i, E i ⟶ S E at q
    refine ⟨p, Preadditive.mono_of_cancel_zero _ fun u z => Subquot.eq_zero_iff.2 fun x m => Lin.Sub.mem_sigma.2 fun i =>
      (Subquot.ker_iff (hp i x (Subquot.range_le u m))).1 (Subquot.comp_eq_zero.1 (by simpa using z =≫ biproduct.π _ i) m),
      epi_of_epi_fac (f := biproduct.desc q) (h := 𝟙 _) (biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_), hp⟩
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    refine Subquot.Arrow.ext fun x m => ⟨_, Subquot.comp_rel (hq i x m) (hp j _ (mem i x m)), ?_⟩
    show Lin.Sub.Rel _ x fun k => ι i x ⟨j, k⟩
    rw [e]; obtain rfl | n := eq_or_ne i j
    exacts [by simpa using! Subquot.Arrow.id_rel m, by simpa [n] using Subquot.zero_rel m]
  obtain ⟨p, -, _, hp⟩ := k E
  obtain ⟨q, _, -, hq⟩ := k F
  have e (x j) : (fun k => blockMap f x ⟨j, k⟩) = ∑ i, f i j fun l => x ⟨i, l⟩ := by ext; simp
  have maps : Maps (S E) (S F) (blockMap f) :=
    ⟨fun x m => Lin.Sub.mem_sigma.2 fun j => e x j ▸ sum_mem fun i _ => (h i j).1 _ (Lin.Sub.mem_sigma.1 m i),
      fun x m => Lin.Sub.mem_sigma.2 fun j => e x j ▸ sum_mem fun i _ => (h i j).2 _ (Lin.Sub.mem_sigma.1 m i)⟩
  refine Eq.trans ?_ maps.rank
  rw [← rank_epi_comp (biproduct.lift p), ← rank_comp_mono (ofMap (S E) (S F) _) (biproduct.lift q)]
  refine congrArg _ (biproduct.hom_ext _ _ fun j => ?_)
  simp only [Category.assoc, biproduct.matrix_π, biproduct.lift_desc, biproduct.lift_π]
  exact Subquot.Arrow.ext fun x m => ⟨_, rel_sum _ m fun i => Subquot.comp_rel (hp i x m) ((h i j).rel (Lin.Sub.mem_sigma.1 m i)),
    e x j ▸ Subquot.comp_rel (maps.rel m) (hq j _ (maps.1 x m))⟩

theorem onMap_blockMap {σ : α → Type} {τ : β → Type} [∀ i, Finite (σ i)] [∀ j, Finite (τ j)] (φ : GaussianFoundations.Hom L L') (f : ∀ i j, L.Map (σ i) (τ j)) :
    φ.onMap (blockMap f) = blockMap fun i j => φ.onMap (f i j) := by simp [blockMap]

variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {σ τ υ : J → Type} [∀ a, Finite (σ a)] [∀ a, Finite (τ a)] [∀ a, Finite (υ a)]

variable (A L σ) in
structure Rep where
  act (a b) : B → L.Map (σ a) (σ b)
  act_add {a b s t} : s ∈ A.hom a b → t ∈ A.hom a b → act a b (s + t) = act a b s + act a b t
  act_mul {a b c s t} : s ∈ A.hom b c → t ∈ A.hom a b → act a c (s * t) = (act b c s).comp (act a b t)

namespace Rep
variable (R : Rep L A σ) {R' : Rep L A τ} {R'' : Rep L A υ} {X Y Z : ∀ a, L.Sub (σ a)} {X' : ∀ a, L.Sub (τ a)} {φ : ∀ a, L.Map (σ a) (τ a)}

@[reducible] def map (φ : GaussianFoundations.Hom L L') : Rep L' A σ := ⟨fun a b s => φ.onMap (R.act a b s), fun h k => by simp [R.act_add h k], fun h k => by simp [R.act_mul h k]⟩

structure Stable (X : ∀ a, L.Sub (σ a)) : Prop where
  mem {a b s x} : s ∈ A.hom a b → x ∈ X a → R.act a b s x ∈ X b
  one {a x} : x ∈ X a → R.act a a 1 x = x

def Commutes (R' : Rep L A τ) (φ : ∀ a, L.Map (σ a) (τ a)) (X : ∀ a, L.Sub (σ a)) : Prop :=
  ∀ ⦃a b s x⦄, s ∈ A.hom a b → x ∈ X a → φ b (R.act a b s x) = R'.act a b s (φ a x)

variable {R}

theorem stable_iff : R.Stable X ↔ (∀ a b, ∀ s ∈ A.hom a b, (R.act a b s).image (X a) ≤ X b) ∧ ∀ a, X a ≤ (R.act a a 1 - 1).ker := by
  simp only [Lin.Map.image_le_iff]
  simp only [SetLike.le_def, Lin.Map.mem_preimage, Lin.Sub.mem_bot, Lin.Map.sub_apply, sub_eq_zero]
  exact ⟨fun h => ⟨fun _ _ _ m _ => h.mem m, fun _ _ => h.one⟩, fun h => ⟨fun m l => h.1 _ _ _ m l, fun l => h.2 _ l⟩⟩

theorem commutes_iff : R.Commutes R' φ X ↔ ∀ a b, ∀ s ∈ A.hom a b, X a ≤ ((φ b).comp (R.act a b s) - (R'.act a b s).comp (φ a)).ker := by
  simp only [SetLike.le_def, Lin.Map.mem_preimage, Lin.Sub.mem_bot, Lin.Map.sub_apply, sub_eq_zero]
  exact ⟨fun h _ _ _ m _ l => h m l, fun h _ _ _ _ m l => h _ _ _ m l⟩

theorem Commutes.mono (h : R.Commutes R' φ X) (l : Y ≤ X) : R.Commutes R' φ Y := fun _ _ _ _ m k => h m (l _ k)
theorem commutes_one : R.Commutes R (fun _ => 1) X := fun _ _ _ _ _ _ => rfl

theorem Commutes.map (h : R.Commutes R' φ X) (f : GaussianFoundations.Hom L L') : (R.map f).Commutes (R'.map f) (fun a => f.onMap (φ a)) fun a => f (X a) :=
  commutes_iff.2 fun a b s m => by simpa using f.mono (commutes_iff.1 h a b s m)

namespace Stable

theorem image_le (h : R.Stable X) {a b s} (m : s ∈ A.hom a b) : (R.act a b s).image (X a) ≤ X b := (stable_iff.1 h).1 _ _ _ m

theorem map (h : R.Stable X) (f : GaussianFoundations.Hom L L') : (R.map f).Stable fun a => f (X a) :=
  stable_iff.2 ⟨fun a b s m => by simpa using f.mono (h.image_le m), fun a => by simpa using f.mono ((stable_iff.1 h).2 a)⟩

theorem bot : R.Stable ⊥ := ⟨by simp +contextual, by simp +contextual⟩

theorem inf (h : R.Stable X) (k : R.Stable Y) : R.Stable (X ⊓ Y) :=
  ⟨fun m l => Lin.Sub.mem_inf.2 ((Lin.Sub.mem_inf.1 l).imp (h.mem m) (k.mem m)), fun l => h.one (Lin.Sub.mem_inf.1 l).1⟩

theorem sup (h : R.Stable X) (k : R.Stable Y) : R.Stable (X ⊔ Y) := stable_iff.2
  ⟨fun _ _ _ m => (Lin.Map.image_sup ..).trans_le (sup_le_sup (h.image_le m) (k.image_le m)), fun a => sup_le ((stable_iff.1 h).2 a) ((stable_iff.1 k).2 a)⟩

theorem image (h : R.Stable X) (c : R.Commutes R' φ X) : R'.Stable fun a => (φ a).image (X a) := by
  refine ⟨fun m k => ?_, fun k => ?_⟩ <;> obtain ⟨x, l, rfl⟩ := Lin.Map.mem_image.1 k
  exacts [Lin.Map.mem_image.2 ⟨_, h.mem m l, c m l⟩, by rw [← c (A.one_mem _) l, h.one l]]

theorem preimage (h : R.Stable X) (c : R.Commutes R' φ X) (k : R'.Stable X') : R.Stable fun a => X a ⊓ (φ a).preimage (X' a) := by
  refine ⟨fun m l => ?_, fun l => h.one (Lin.Sub.mem_inf.1 l).1⟩
  rw [Lin.Sub.mem_inf, Lin.Map.mem_preimage] at l ⊢
  exact ⟨h.mem m l.1, c m l.1 ▸ k.mem m l.2⟩

end Stable

variable [Measured L] (R)

def ranks (X Y : ∀ a, L.Sub (σ a)) (m : A.Block) : ℝ :=
  Measured.gap ((blockMap fun i j => R.act (m.src i) (m.tgt j) (m.entry i j)).image (.sigma fun i => X (m.src i))) (.sigma fun j => Y (m.tgt j))

@[ext] structure Pair where
  (top bot : ∀ a, L.Sub (σ a))
  upper : R.Stable top
  lower : R.Stable bot
  le : bot ≤ top
  fin (a) : Measured.fin (top a) (bot a)

namespace Pair
variable {R} (P : R.Pair) {Q : R'.Pair} {S : R''.Pair}

abbrev piece (a : J) : Obj L := ⟨⟨σ a⟩, P.bot a, P.top a, P.le a, P.fin a⟩

theorem maps {a b s} (m : s ∈ A.hom a b) : Maps (P.piece a) (P.piece b) (R.act a b s) := ⟨fun _ => P.upper.mem m, fun _ => P.lower.mem m⟩

def mod : A.Mod (Obj L) where
  obj := P.piece
  act a b s := ofMap (P.piece a) (P.piece b) (R.act a b s)
  act_one a := Subquot.Arrow.ext fun _ l => ⟨_, (P.maps (A.one_mem a)).rel l, (P.upper.one l).symm ▸ Subquot.Arrow.id_rel l⟩
  act_add h k := Subquot.Arrow.ext fun _ l => ⟨_, (P.maps (add_mem h k)).rel l, R.act_add h k ▸ Subquot.add_rel ((P.maps h).rel l) ((P.maps k).rel l)⟩
  act_mul h k := Subquot.Arrow.ext fun _ l =>
    ⟨_, (P.maps (A.mul_mem h k)).rel l, R.act_mul h k ▸ Subquot.comp_rel ((P.maps k).rel l) ((P.maps h).rel (P.upper.mem k l))⟩

@[simp] theorem len_mod (a) : len (P.mod.obj a) = Measured.gap (P.top a) (P.bot a) := rfl

theorem ranks_mod : P.mod.ranks = R.ranks P.top P.bot := funext fun m => rank_matrix_ofMap fun i j => P.maps (m.mem i j)

theorem act_eq_zero {a b s} (m : s ∈ A.hom a b) : P.mod.act a b s = 0 ↔ (R.act a b s).image (P.top a) ≤ P.bot b :=
  Subquot.eq_zero_iff.trans (by erw [(P.maps m).range_eq]; exact sup_le_iff.trans (and_iff_left le_rfl))

structure Sends (Q : R'.Pair) (φ : ∀ a, L.Map (σ a) (τ a)) : Prop where
  top (a) : (φ a).image (P.top a) ≤ Q.top a
  bot (a) : (φ a).image (P.bot a) ≤ Q.bot a
  comm {a b s x} : s ∈ A.hom a b → x ∈ P.top a → R'.act a b s (φ a x) - φ b (R.act a b s x) ∈ Q.bot b

variable {P}

theorem _root_.SteinbergForms.Lifting.Rep.Commutes.sends (c : R.Commutes R' φ P.top) (t : ∀ a, (φ a).image (P.top a) ≤ Q.top a) (b : ∀ a, (φ a).image (P.bot a) ≤ Q.bot a) :
    P.Sends Q φ := ⟨t, b, fun m l => by simp [c m l]⟩

theorem sends_one {Q : R.Pair} (t : P.top ≤ Q.top) (b : P.bot ≤ Q.bot) : P.Sends Q fun _ => 1 :=
  commutes_one.sends (fun a => by simpa using t a) fun a => by simpa using b a

namespace Sends
variable (h : P.Sends Q φ) {ψ : ∀ a, L.Map (τ a) (υ a)}
include h

theorem maps (a) : Maps (P.piece a) (Q.piece a) (φ a) := ⟨fun x m => h.top a (Lin.Map.mem_image.2 ⟨x, m, rfl⟩), fun x m => h.bot a (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)⟩

def hom : P.mod ⟶ Q.mod where
  app a := ofMap (P.piece a) (Q.piece a) (φ a)
  comm {a b _} m := Subquot.Arrow.ext fun x l => ⟨_, Subquot.comp_rel ((P.maps m).rel l) ((h.maps b).rel (P.upper.mem m l)),
    (Subquot.Arrow.congr _ (Subquot.comp_rel ((h.maps a).rel l) ((Q.maps m).rel ((h.maps a).1 x l)))).2 (h.comm m l)⟩

@[simp] theorem rank_hom (a) : rank (h.hom.app a) = Measured.gap ((φ a).image (P.top a)) (Q.bot a) := (h.maps a).rank

theorem hom_comp (k : Q.Sends S ψ) (z : ∀ a, (ψ a).image ((φ a).image (P.top a)) ≤ S.bot a) : h.hom ≫ k.hom = 0 :=
  Mod.hom_ext fun a => Subquot.comp_eq_zero.2 <| (h.maps a).range_eq.trans_le <| le_of_le_of_eq
    (le_inf (sup_le (h.top a) (Q.le a)) (sup_le (Lin.Map.image_le_iff.1 (z a)) (Lin.Map.image_le_iff.1 (k.bot a)))) (k.maps a).ker_eq.symm

theorem isShort (k : Q.Sends S ψ) (into : ∀ a, P.top a ⊓ (φ a).preimage (Q.bot a) ≤ P.bot a)
    (exact : ∀ a, (φ a).image (P.top a) ⊔ Q.bot a = Q.top a ⊓ (ψ a).preimage (S.bot a)) (onto : ∀ a, S.top a ≤ (ψ a).image (Q.top a) ⊔ S.bot a) :
    Mod.IsShort h.hom k.hom := fun a => Subquot.shortExact ((h.maps a).ker_eq.trans_le (into a))
  ((h.maps a).range_eq.trans ((exact a).trans (k.maps a).ker_eq.symm)) ((onto a).trans (k.maps a).range_eq.ge)

theorem isIso (into : ∀ a, P.top a ⊓ (φ a).preimage (Q.bot a) ≤ P.bot a) (onto : ∀ a, Q.top a ≤ (φ a).image (P.top a) ⊔ Q.bot a) : IsIso h.hom :=
  Mod.isIso_of_app _ fun a => @isIso_of_mono_of_epi _ _ _ _ _ _ (Subquot.mono_iff.2 ((h.maps a).ker_eq.trans_le (into a)))
    (Subquot.epi_iff.2 ((onto a).trans (h.maps a).range_eq.ge))

end Sends

theorem ext_of {P Q S : R.Pair} (a : P.top ⊓ Q.bot = P.bot) (b : P.top ⊔ Q.bot = Q.top ⊓ S.bot) (c : Q.top ⊔ S.bot = S.top) : P.mod.Ext Q.mod S.mod :=
  ⟨_, _, (sends_one (le_sup_left.trans (b.trans_le inf_le_left)) (a.ge.trans inf_le_right)).isShort
    (sends_one (le_sup_left.trans c.le) (le_sup_right.trans (b.trans_le inf_le_right))) (fun i => by simpa using a.le i) (fun i => by simpa using congrFun b i)
    fun i => by simpa using c.ge i⟩

end Pair
end Rep
end SteinbergForms.Lifting
