import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.Foundations.Classes.Transport

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
variable {Ω Ω' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {E' E X Y C : Ω.Sub ι} {F' F : Ω.Sub κ} {R : Ω.Sub (ι ⊕ κ)}

theorem mem_comap_inl {x} : x ∈ R.comap .inl ↔ R.Rel x 0 := by simp [Lin.Sub.Rel]
theorem mem_comap_inr {y} : y ∈ R.comap .inr ↔ R.Rel 0 y := by simp [Lin.Sub.Rel]

structure GraphIso (R : Ω.Sub (ι ⊕ κ)) (E' E : Ω.Sub ι) (F' F : Ω.Sub κ) : Prop where
  source : R.map .fst = E
  kernel : R.comap .inl = E'
  target : R.map .snd = F
  slack : R.comap .inr = F'

namespace GraphIso
variable (h : GraphIso R E' E F' F)
include h

theorem mem_source {x} : x ∈ E ↔ ∃ y, R.Rel x y := by rw [← h.source, mem_map_fst]
theorem mem_target {y} : y ∈ F ↔ ∃ x, R.Rel x y := by rw [← h.target, mem_map_snd]
theorem mem_kernel {x} : x ∈ E' ↔ R.Rel x 0 := by rw [← h.kernel, mem_comap_inl]
theorem mem_slack {y} : y ∈ F' ↔ R.Rel 0 y := by rw [← h.slack, mem_comap_inr]

theorem le : E' ≤ E := fun _ m => h.mem_source.2 ⟨_, h.mem_kernel.1 m⟩

theorem symm : GraphIso R.relSymm F' F E' E := by
  constructor <;> ext <;>
    simp only [mem_map_fst, mem_map_snd, mem_comap_inl, mem_comap_inr, rel_relSymm, h.mem_source, h.mem_target, h.mem_kernel, h.mem_slack]

theorem hom (φ : Hom Ω Ω') : GraphIso (φ R) (φ E') (φ E) (φ F') (φ F) := by obtain ⟨rfl, rfl, rfl, rfl⟩ := h; constructor <;> simp

theorem relImage_le : R.relImage X ≤ F := fun _ m => h.mem_target.2 ((mem_relImage.1 m).imp fun _ => And.right)
theorem le_relImage : F' ≤ R.relImage X := fun _ m => mem_relImage.2 ⟨0, zero_mem _, h.mem_slack.1 m⟩

theorem relPreimage_relImage (X) : R.relPreimage (R.relImage X) = X ⊓ E ⊔ E' := by
  ext x; simp only [mem_relPreimage, mem_relImage, Lin.Sub.mem_sup, Lin.Sub.mem_inf, h.mem_source, h.mem_kernel]
  constructor
  · rintro ⟨y, ⟨a, m, r⟩, s⟩; exact ⟨a, ⟨m, y, r⟩, x - a, by simpa using s.sub r, by simp⟩
  · rintro ⟨a, ⟨m, y, r⟩, b, s, rfl⟩; exact ⟨y, ⟨a, m, r⟩, by simpa using r.add s⟩

theorem relImage_relPreimage (Y) : R.relImage (R.relPreimage Y) = Y ⊓ F ⊔ F' := by simpa using h.symm.relPreimage_relImage Y

theorem relImage_source : R.relImage E = F := by rw [← h.source, ← relPreimage_top, h.relImage_relPreimage]; simp [h.symm.le]
theorem relImage_kernel : R.relImage E' = F' := by rw [← h.kernel, ← relPreimage_bot, h.relImage_relPreimage]; simp

theorem relImage_inf (l : E' ≤ X) (Y) : R.relImage (X ⊓ Y) = R.relImage X ⊓ R.relImage Y := by
  ext y; simp only [mem_relImage, Lin.Sub.mem_inf]
  exact ⟨fun ⟨x, m, r⟩ => ⟨⟨x, m.1, r⟩, x, m.2, r⟩, fun ⟨⟨a, m, r⟩, b, n, s⟩ =>
    ⟨b, ⟨sub_add_cancel b a ▸ add_mem (l (h.mem_kernel.2 (sub_self y ▸ s.sub r))) m, n⟩, s⟩⟩

theorem relImage_sup (l : X ≤ E) (Y) : R.relImage (X ⊔ Y) = R.relImage X ⊔ R.relImage Y := by
  refine le_antisymm (fun y m => ?_) (sup_le (relImage_mono le_rfl le_sup_left) (relImage_mono le_rfl le_sup_right))
  simp only [mem_relImage, Lin.Sub.mem_sup] at m ⊢
  obtain ⟨_, ⟨a, m, b, n, rfl⟩, r⟩ := m
  obtain ⟨z, s⟩ := h.mem_source.1 (l m)
  exact ⟨z, ⟨a, m, s⟩, y - z, ⟨b, n, by simpa using r.sub s⟩, by simp⟩

variable [Ranked Ω]

theorem rk_relImage (X) : rk (R.relImage X) = exc (X ⊓ E) E' + rk F' := by
  rw [GaussianFoundations.rk_relImage, h.source, h.kernel, h.slack, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 h.le]

theorem rk_sub : rk E - rk E' = rk F - rk F' := by
  have := h.rk_relImage E; rw [h.relImage_source, inf_idem, excess_of_ge₂ h.le] at this; linarith

theorem excess_relImage (l : X ≤ E) (l' : E' ≤ Y) : exc (R.relImage X) (R.relImage Y) = exc X Y := by
  have := h.le
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm, ← h.relImage_inf l', h.rk_relImage, h.rk_relImage]
  simp only [excess_eq_rank_sub_rank_inf₂, inf_eq_left.2 l, show Y ⊓ X ⊓ E = X ⊓ Y by order, show X ⊓ Y ⊓ E' = X ⊓ E' by order]; ring

theorem dist_relImage (x : X ∈ Set.Icc E' E) (y : Y ∈ Set.Icc E' E) : dist (R.relImage X) (R.relImage Y) = dist X Y := by
  rw [dist_eq_excess_add_excess, h.excess_relImage x.2 y.1, h.excess_relImage y.2 x.1, dist_eq_excess_add_excess]

end GraphIso

theorem isCompl_hom (i : IsCompl X C) (φ : Hom Ω Ω') : IsCompl (φ X) (φ C) :=
  .of_eq (by simpa using congr(φ $i.inf_eq_bot)) (by simpa using congr(φ $i.sup_eq_top))

theorem rk_add_of_isCompl [Ranked Ω] (i : IsCompl X C) : rk X + rk C = Nat.card ι := by
  rw [← rk_sup_add_inf, i.sup_eq_top, i.inf_eq_bot]; simp

section
variable (i : IsCompl X C)

private theorem rel_proj {x y} : (X.comap .snd ⊓ C.comap (.fst - .snd)).Rel x y ↔ y ∈ X ∧ x - y ∈ C := by simp [Lin.Sub.Rel]

noncomputable def projAlong : Ω.Map ι ι := .ofGraph (X.comap .snd ⊓ C.comap (.fst - .snd))
  (top_unique fun x t => by
    obtain ⟨a, m, b, n, rfl⟩ := Lin.Sub.mem_sup.1 (i.sup_eq_top.ge t)
    exact mem_map_fst.2 ⟨a, rel_proj.2 ⟨m, by simpa⟩⟩)
  (by rw [← i.inf_eq_bot]; ext; rw [mem_comap_inr, rel_proj]; simp)

theorem projAlong_eq_iff {x y} : projAlong i x = y ↔ y ∈ X ∧ x - y ∈ C := by rw [← Lin.Map.rel_graph, projAlong, Lin.Map.graph_ofGraph, rel_proj]
@[simp] theorem projAlong_mem (x) : projAlong i x ∈ X := ((projAlong_eq_iff i).1 rfl).1
@[simp] theorem sub_projAlong_mem (x) : x - projAlong i x ∈ C := ((projAlong_eq_iff i).1 rfl).2
@[simp] theorem projAlong_eq_self {x} : projAlong i x = x ↔ x ∈ X := by simp [projAlong_eq_iff]
@[simp] theorem projAlong_eq_zero {x} : projAlong i x = 0 ↔ x ∈ C := by simp [projAlong_eq_iff]
@[simp] theorem ker_projAlong : (projAlong i).ker = C := by ext; simp

theorem image_projAlong (Y) : (projAlong i).image Y = (Y ⊔ C) ⊓ X := by
  ext y; simp only [Lin.Map.mem_image, projAlong_eq_iff, Lin.Sub.mem_inf, Lin.Sub.mem_sup]
  exact ⟨fun ⟨x, m, a, b⟩ => ⟨⟨x, m, _, neg_mem b, by simp⟩, a⟩, fun ⟨⟨x, m, z, b, e⟩, a⟩ => ⟨x, m, a, by simpa [← e]⟩⟩

theorem hasMap_projAlong {P : Class Ω} (x : P X) (c : P C) : P.HasMap (projAlong i) := by
  rw [Class.HasMap, projAlong, Lin.Map.graph_ofGraph]; in_class

end

end Maass

namespace GaussianFoundations.Galois.SubField.Rich
open Maass Lin.Sub
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {k : SubField Ω} {E' E X Y : Ω.Sub ι} {F' F : Ω.Sub κ}
  {R : Ω.Sub (ι ⊕ κ)} (h : k.Rich)
include h

theorem exists_graphIso_of_rk_sub_eq (e' : old k E') (e : old k E) (f' : old k F') (f : old k F) (l : E' ≤ E) (l' : F' ≤ F)
    (r : rk E - rk E' = rk F - rk F') : ∃ C, k C ∧ GraphIso (E'.prod F' ⊔ C ⊓ E.prod F) E' E F' F := by
  obtain ⟨C, c, i⟩ := h.exists_common_compl (Y := fun b => bif b then E.prod F' else E'.prod F)
    (by simpa using ⟨(old k).prod e' f, (old k).prod e f'⟩) (by simp; constructor <;> linarith)
  have H {A} (i : IsCompl A C) (lo : E'.prod F' ≤ A) (hi : A ≤ E.prod F) :
      (E'.prod F' ⊔ C ⊓ E.prod F) ⊓ A = E'.prod F' ∧ A ⊔ (E'.prod F' ⊔ C ⊓ E.prod F) = E.prod F := by
    rw [sup_inf_assoc_of_le _ lo, inf_right_comm, i.symm.inf_eq_bot, ← sup_assoc, sup_eq_left.2 lo, ← sup_inf_assoc_of_le _ hi, i.sup_eq_top]; simp
  obtain ⟨a₁, a₂⟩ := H (i true) (prod_mono l le_rfl) (prod_mono le_rfl l')
  obtain ⟨b₁, b₂⟩ := H (i false) (prod_mono le_rfl l') (prod_mono l le_rfl)
  have lo : E'.prod F' ≤ E'.prod F' ⊔ C ⊓ E.prod F := le_sup_left
  have hi : E'.prod F' ⊔ C ⊓ E.prod F ≤ E.prod F := sup_le (prod_mono l l') inf_le_right
  refine ⟨C, c, ?_⟩
  generalize E'.prod F' ⊔ C ⊓ E.prod F = R at *
  constructor
  · have a := congr(map .fst $b₂); have b := map_mono .fst lo; simp only [cond, Lin.Sub.map_sup, map_fst_prod] at a b; order
  · have a := congr(comap .inl $a₁); have b := comap_mono .inl hi; simp only [cond, comap_inf, comap_inl_prod] at a b; order
  · have a := congr(map .snd $a₂); have b := map_mono .snd lo; simp only [cond, Lin.Sub.map_sup, map_snd_prod] at a b; order
  · have a := congr(comap .inr $b₁); have b := comap_mono .inr hi; simp only [cond, comap_inf, comap_inr_prod] at a b; order

theorem exists_graphIso (e' : k E') (e : k E) (f' : k F') (f : k F) (l : E' ≤ E) (l' : F' ≤ F) (r : rk E - rk E' = rk F - rk F') :
    ∃ R, k R ∧ GraphIso R E' E F' F :=
  let ⟨_, c, i⟩ := h.exists_graphIso_of_rk_sub_eq (le_baseConstantPart e') (le_baseConstantPart e) (le_baseConstantPart f') (le_baseConstantPart f) l l' r
  ⟨_, by in_class, i⟩

theorem exists_map (e : k E) (f : k F) (r : rk E + rk F = Nat.card ι) : ∃ f : Ω.Map ι κ, k.HasMap f ∧ f.ker = E ∧ f.range = F := by
  obtain ⟨R, m, i⟩ := h.exists_graphIso e k.top k.bot f le_top bot_le (by simp; linarith)
  refine ⟨.ofGraph R i.source i.slack, by simpa [Class.HasMap], ?_, ?_⟩
  · rw [Lin.Map.ker, Lin.Map.preimage, Lin.Map.graph_ofGraph, relPreimage_bot, i.kernel]
  · rw [Lin.Map.range, Lin.Map.image, Lin.Map.graph_ofGraph, relImage_top, i.target]

theorem exists_general_map {Y : α → Ω.Sub ι} (y : ∀ a, old k (Y a)) (f : k F) :
    ∃ f : Ω.Map ι κ, k.HasMap f ∧ f.range ≤ F ∧ ∀ a, rk (f.image (Y a)) = min (rk (Y a)) (rk F) := by
  obtain ⟨G, g, -, l, r⟩ := h.exists_between (t := min (rk F) (Nat.card ι)) k.bot f bot_le (by simp) (by simp)
  obtain ⟨C, c, -, s, H⟩ := h.exists_general (t := Nat.card ι - rk G) y k.top (by simp [r]) (by simp)
  obtain ⟨f, m, a, b⟩ := h.exists_map c g (by linarith)
  refine ⟨f, m, b ▸ l, fun i => ?_⟩
  rw [f.rk_image, a, excess_swap₂, H, excess_of_ge₂ le_top, rk_top]
  have := rk_le_card (Y i); grind

theorem exists_extension (r : k R) (u : R.comap .inr = ⊥) : ∃ f : Ω.Map ι κ, k.HasMap f ∧ R ≤ f.graph ∧ f.range = R.map .snd := by
  obtain ⟨C, c, i⟩ := h.exists_isCompl (le_baseConstantPart (k.map (f := .fst) r))
  refine ⟨.ofGraph (R ⊔ C.prod ⊥) (by simp [Lin.Sub.map_sup, i.sup_eq_top]) (bot_unique fun y m => u ▸ ?_), ?_, by simp, ?_⟩
  · obtain ⟨a, m, b, n, e⟩ := Lin.Sub.mem_sup.1 (mem_comap.1 m)
    obtain rfl := eq_sub_of_add_eq e
    have z := i.inf_eq_bot.le (Lin.Sub.mem_inf.2 ⟨mem_map.2 ⟨_, neg_mem m, by simp⟩, (mem_prod.1 n).1⟩)
    have : b = 0 := by ext (i | i); exacts [congrFun z i, congrFun (mem_prod.1 n).2 i]
    simpa [this] using m
  · rw [Class.HasMap, Lin.Map.graph_ofGraph]; in_class
  · rw [Lin.Map.range, Lin.Map.image, Lin.Map.graph_ofGraph, relImage_top]; simp [Lin.Sub.map_sup]

theorem exists_auto (x : k X) (y : k Y) (r : rk X = rk Y) :
    ∃ θ : Ω.Map ι ι, k.HasMap θ ∧ Function.Bijective θ ∧ θ.image X = Y ∧ X ⊓ Y ≤ (θ - 1).ker ∧ rk (θ - 1).range ≤ exc X Y := by
  obtain ⟨C, c, H⟩ := h.exists_common_compl (Y := fun b => bif b then X else Y) (by simpa using ⟨le_baseConstantPart y, le_baseConstantPart x⟩) (by simp [r])
  have i : IsCompl X C := H true
  have j : IsCompl Y C := H false
  let θ := 1 + (projAlong j - projAlong i)
  have onC {v} (m : v ∈ C) : θ v = v := by simp [θ, (projAlong_eq_zero _).2 m]
  have im : θ.image X = Y := by
    have : θ.image X = (projAlong j).image X := by
      ext; simp only [Lin.Map.mem_image]; exact exists_congr fun v => and_congr_right fun m => by simp [θ, (projAlong_eq_self i).2 m]
    simp [this, image_projAlong, i.sup_eq_top]
  have s : Function.Surjective θ := θ.surjective_iff.2 <| top_unique <|
    j.sup_eq_top.ge.trans (sup_le (im.ge.trans (θ.image_mono le_top)) fun v m => Lin.Map.mem_image.2 ⟨v, trivial, onC m⟩)
  have l : X ⊓ Y ≤ (θ - 1).ker := fun v m => by simp [θ, (projAlong_eq_self i).2 m.1, (projAlong_eq_self j).2 m.2]
  refine ⟨θ, .add .one ((hasMap_projAlong j y c).sub (hasMap_projAlong i x c)), ⟨(θ.injective_iff_surjective rfl).2 s, s⟩, im, l, ?_⟩
  have := rk_mono (sup_le l (b := C) fun v m => by simp [onC m])
  have z : rk (X ⊓ Y ⊓ C) = 0 := by simp [inf_assoc, j.inf_eq_bot]
  linarith [(θ - 1).rk_ker_add_range, rk_sup_add_inf (X ⊓ Y) C, rk_add_of_isCompl i, excess_eq_rank_sub_rank_inf₂ X Y]

theorem exists_bijective_near {R : Ω.Sub (ι ⊕ ι)} (r : k R) : ∃ θ : Ω.Map ι ι, k.HasMap θ ∧ Function.Bijective θ ∧
    dist θ.graph R ≤ 2 * (rk (R.comap .inl) + rk (R.comap .inr)) + (Nat.card ι - rk R) := by
  obtain ⟨C, c, i, d⟩ := h.exists_common_compl_near (Y := fun b => bif b then .prod ⊤ ⊥ else .prod ⊥ ⊤) (t := Nat.card ι)
    (by simpa using ⟨(old k).prod (old k).bot (old k).top, (old k).prod (old k).top (old k).bot⟩) (by simp) r
  let θ : Ω.Map ι ι := .ofGraph C (by simpa [Lin.Sub.map_sup, ← prod_top] using congr(map .fst $((i false).sup_eq_top)))
    (by simpa [comap_inf, ← prod_bot] using congr(comap .inr $((i false).inf_eq_bot)))
  have inj : Function.Injective θ := θ.injective_iff.2 <| by
    rw [Lin.Map.ker, Lin.Map.preimage, Lin.Map.graph_ofGraph, relPreimage_bot]
    simpa [comap_inf, ← prod_bot] using congr(comap .inl $((i true).inf_eq_bot))
  refine ⟨θ, by simpa [θ, Class.HasMap], ⟨inj, (θ.injective_iff_surjective rfl).1 inj⟩, ?_⟩
  have a := rk_map_snd_add (.prod ⊤ ⊥ ⊓ R); have b := rk_map_fst_add (.prod ⊥ ⊤ ⊓ R)
  have a' := rk_mono (map_mono .snd (inf_le_left (a := .prod ⊤ ⊥) (b := R)))
  have b' := rk_mono (map_mono .fst (inf_le_left (a := .prod ⊥ ⊤) (b := R)))
  simp only [comap_inf, comap_inl_prod, comap_inr_prod, top_inf_eq, map_fst_prod, map_snd_prod, rk_bot, Fintype.sum_bool, cond,
    Nat.card_sum, Nat.cast_add] at a b a' b' d
  rw [Lin.Map.graph_ofGraph]; linarith

end GaussianFoundations.Galois.SubField.Rich
