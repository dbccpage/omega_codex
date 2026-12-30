import Gln.GaussianModel.Foundations.Lines.Space.Products
import Gln.GaussianModel.Foundations.Statement.Spaces
import Gln.GaussianModel.Foundations.Galois.LinearAlgebra

noncomputable section
namespace GaussianFoundations.Lines
open Galois Filter Topology ENNReal Function
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {I J I' J' ι κ : Type} [Finite ι] [Finite κ] {S T : Set Site} {X X' : Ind Ω I} {Y Y' : Ind Ω J}

variable (Ω) in
def shiftEmb (s : Site ↪ Site) : Emb Ω Ω := (exists_shift Ω s.injective).choose
theorem isShift (s : Site ↪ Site) : IsShift s (shiftEmb Ω s) := (exists_shift Ω s.injective).choose_spec
def leftHalf : Site ↪ Site := ⟨halves ∘ .inl, halves.injective.comp Sum.inl_injective⟩
def rightHalf : Site ↪ Site := ⟨halves ∘ .inr, halves.injective.comp Sum.inr_injective⟩

theorem isCompl_halves : IsCompl (Set.range leftHalf) (Set.range rightHalf) := by
  change IsCompl (Set.range (halves ∘ _)) (Set.range (halves ∘ _))
  simpa only [Set.range_comp, Equiv.image_eq_preimage_symm] using Set.isCompl_range_inl_range_inr.preimage halves.symm

namespace Ind

protected def SupportedOnSites₂ (X : Ind Ω I) (S : Set Site) : Prop := ∀ F, On S (X.on F)

theorem SupportedOnSites₂.part (h : X.SupportedOnSites₂ S) (f : ι → I) : On S (X.part f) := by
  obtain ⟨F, g, rfl⟩ := (eventually_factor f).exists; rw [part_comp]; exact (On S).comap (h F)

theorem SupportedOnSites₂.mono (h : X.SupportedOnSites₂ S) (l : S ⊆ T) : X.SupportedOnSites₂ T := fun F => GaussianFoundations.On.mono (h F) l
theorem SupportedOnSites₂.inter (h : X.SupportedOnSites₂ S) (h' : X.SupportedOnSites₂ T) : X.SupportedOnSites₂ (S ∩ T) := fun F => GaussianFoundations.On.inter (h F) (h' F)
@[simp] theorem on_univ (X : Ind Ω I) : X.SupportedOnSites₂ .univ := fun _ => GaussianFoundations.on_univ _
theorem SupportedOnSites₂.pull (h : X.SupportedOnSites₂ S) (g : J → I) : (X.pull g).SupportedOnSites₂ S := fun F => by simpa using h.part _

variable [Complete Ω'] in
@[simp] theorem on_map (j : SitedFieldEmbedding Ω Ω') : (X.map j.toEmb).SupportedOnSites₂ S ↔ X.SupportedOnSites₂ S := by simp [Ind.SupportedOnSites₂]

variable [Complete Ω] [Complete Ω']

@[simp] theorem on_top : (⊤ : Ind Ω I).SupportedOnSites₂ S := fun F => by simp
@[simp] theorem on_bot : (⊥ : Ind Ω I).SupportedOnSites₂ S := fun F => by simp [part_bot]

theorem on_of {A : Ω.Sub ι} (h : On S A) (f : ι → I) : (of f A).SupportedOnSites₂ S := fun F => by
  obtain ⟨G, ⟨a, rfl⟩, b, e⟩ := ((eventually_factor f).and (eventually_factor (Subtype.val : F → I))).exists
  rw [Ind.on, ← e, of_comp, part_comp, part_of Subtype.val_injective]; in_class

theorem SupportedOnSites₂.inf (h : X.SupportedOnSites₂ S) (h' : X'.SupportedOnSites₂ S) : (X ⊓ X').SupportedOnSites₂ S := fun F => by simpa using (On S).inf (h F) (h' F)

theorem SupportedOnSites₂.sup (h : X.SupportedOnSites₂ S) (h' : X'.SupportedOnSites₂ S) : (X ⊔ X').SupportedOnSites₂ S :=
  fun _ => GaussianFoundations.On.of_tendsto (tendsto_part_sup X X' _) (.of_forall fun G => (on_of ((On S).sup (h G) (h' G)) _).part _)

theorem SupportedOnSites₂.iInf {σ : Sort*} {X : σ → Ind Ω I} (h : ∀ a, (X a).SupportedOnSites₂ S) : (⨅ a, X a).SupportedOnSites₂ S := fun F => by
  rw [← iInf_plift_down, Ind.on, part_iInf]
  exact GaussianFoundations.On.of_tendsto (Flag.tendsto_finset_inf_glb _) (.of_forall fun s => (On S).finsetInf fun a _ => h _ F)

theorem SupportedOnSites₂.finsetSup {σ : Type*} {X : σ → Ind Ω I} (h : ∀ a, (X a).SupportedOnSites₂ S) (s : Finset σ) : (s.sup X).SupportedOnSites₂ S :=
  Finset.sup_induction (p := (Ind.SupportedOnSites₂ · S)) on_bot (fun _ a _ b => a.sup b) fun a _ => h a

theorem SupportedOnSites₂.iSup {σ : Sort*} {X : σ → Ind Ω I} (h : ∀ a, (X a).SupportedOnSites₂ S) : (⨆ a, X a).SupportedOnSites₂ S :=
  fun F => GaussianFoundations.On.of_tendsto (tendsto_part_iSup X _) (.of_forall fun s => SupportedOnSites₂.finsetSup (fun _ => h _) s F)

theorem SupportedOnSites₂.push (h : X.SupportedOnSites₂ S) (g : I → J) : (X.push g).SupportedOnSites₂ S := .iSup fun F => on_of (h F) _
theorem SupportedOnSites₂.cross (h : X.SupportedOnSites₂ S) (h' : Y.SupportedOnSites₂ S) : (X.cross Y).SupportedOnSites₂ S := .iSup fun F => .iSup fun G => on_of ((On S).tens (h F) (h' G)) _

theorem sup_cross (h : X.SupportedOnSites₂ S) (h' : X'.SupportedOnSites₂ S) (k : Y.SupportedOnSites₂ T) (d : Disjoint S T) : (X ⊔ X').cross Y = X.cross Y ⊔ X'.cross Y := by
  refine le_antisymm ?_ (sup_le (cross_mono le_sup_left le_rfl) (cross_mono le_sup_right le_rfl))
  rw [← iSup_of_sup X X', iSup_cross_of_monotone (monotone_of_sup X X')]; refine iSup_le fun F => ?_
  rw [cross_eq_iSup]; refine iSup_le fun G => ?_
  rw [of_cross_of Subtype.val_injective Subtype.val_injective, GaussianFoundations.sup_tens (On.indep (h F) (k G) d) (On.indep (h' F) (k G) d), of_sup]
  gcongr <;> exact le_iSup₂_of_le F G le_rfl

theorem iSup_cross {σ : Sort*} {X : σ → Ind Ω I} (h : ∀ a, (X a).SupportedOnSites₂ S) (k : Y.SupportedOnSites₂ T) (d : Disjoint S T) :
    (⨆ a, X a).cross Y = ⨆ a, (X a).cross Y := by
  classical
  refine le_antisymm ?_ (iSup_le fun a => cross_mono (le_iSup X a) le_rfl)
  rw [← iSup_plift_down X, iSup_eq_iSup_finset]; simp only [← Finset.sup_eq_iSup]
  rw [iSup_cross_of_monotone fun _ _ => Finset.sup_mono]; refine iSup_le fun s => ?_
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ l => rw [Finset.sup_insert, sup_cross (h _) (.finsetSup (fun _ => h _) s) k d]; exact sup_le (le_iSup_of_le _ le_rfl) l

theorem iSup_cross_top {σ : Sort*} (X : σ → Ind Ω I) : (⨆ a, X a).cross (⊤ : Ind Ω J) = ⨆ a, (X a).cross ⊤ :=
  iSup_cross (fun _ => on_univ _) on_top (Set.disjoint_empty _)

theorem cross_iSup {σ : Sort*} {Y : σ → Ind Ω J} (h : X.SupportedOnSites₂ S) (k : ∀ a, (Y a).SupportedOnSites₂ T) (d : Disjoint S T) :
    X.cross (⨆ a, Y a) = ⨆ a, X.cross (Y a) := by
  simp only [← pull_swap_cross _ X, iSup_cross k h d.symm]; exact (reindex (Ω := Ω) (.prodComm I J)).map_iSup _

theorem of_cross_of_indep {A : Ω.Sub ι} {B : Ω.Sub κ} (h : Indep A B) (f : ι → I) (g : κ → J) :
    (of f A).cross (of g B) = of (Prod.map f g) (A.tens B) := by
  have := Fintype.ofFinite ι
  obtain ⟨F, a, rfl⟩ := (eventually_factor f).exists
  obtain ⟨G, b, rfl⟩ := (eventually_factor g).exists
  rw [of_comp, of_comp, of_cross_of Subtype.val_injective Subtype.val_injective, GaussianFoundations.map_tens (by indep), GaussianFoundations.tens_map h]
  have e (x : ι × κ → Ω.M) : place (box (F, G)) (((Mat.push a).left G).app (((Mat.push b).right ι).app x)) =
      place (Prod.map (Subtype.val ∘ a) (Subtype.val ∘ b)) x := by
    trans place (Prod.map (Subtype.val ∘ a) Subtype.val) (((Mat.push b).right ι).app x)
    · simp only [box, place_prod, Mat.left_app, ← place_push]
    · simp only [place_prod', Mat.right_app, ← place_push]
  refine eq_of_forall_ge_iff fun Z => ?_
  simp only [of_le_iff, Lin.Sub.map_le_iff]
  exact forall₂_congr fun x _ => Eq.to_iff (congrArg (· ∈ Z) (e x))

theorem push_cross (h : X.SupportedOnSites₂ S) (k : Y.SupportedOnSites₂ T) (d : Disjoint S T) (f : I → I') (g : J → J') :
    (X.cross Y).push (Prod.map f g) = (X.push f).cross (Y.push g) := by
  rw [push.eq_1 f, iSup_cross (fun F => on_of (h F) _) (k.push g) d, cross, push_iSup]; refine iSup_congr fun F => ?_
  rw [push.eq_1 g, cross_iSup (on_of (h F) _) (fun G => on_of (k G) _) d, push_iSup]; refine iSup_congr fun G => ?_
  rw [push_of, of_cross_of_indep (On.indep (h F) (k G) d)]; rfl

theorem excess_cross (h : X.SupportedOnSites₂ S) (h' : X'.SupportedOnSites₂ S) (k : Y.SupportedOnSites₂ T) (k' : Y'.SupportedOnSites₂ T) (d : Disjoint S T) :
    (X.cross Y).excess (X'.cross ⊤ ⊔ cross ⊤ Y') = X.excess X' * Y.excess Y' := by
  rw [← iSup_box (X.cross Y), excess_iSup (monotone_box _).directed_le, iSup_prod, excess.eq_1 X, excess.eq_1 Y, ENNReal.iSup_mul]
  refine iSup_congr fun F => ?_; rw [ENNReal.mul_iSup]; refine iSup_congr fun G => ?_
  have t := tendsto_part ((X'.cross ⊤).monotone_box.sup (cross ⊤ Y').monotone_box) (box (F, G))
  simp only [Pi.sup_apply, iSup_sup_eq, iSup_box] at t
  have c : Continuous fun A => ENNReal.ofReal (exc ((X.cross Y).part (box (F, G))) A) := continuous_ofReal.comp (by fun_prop)
  rw [excess_of]; refine tendsto_nhds_unique ((c.tendsto _).comp t) (tendsto_const_nhds.congr' ?_)
  rw [← prod_atTop_atTop_eq]
  filter_upwards [(eventually_factor (Subtype.val : F → I)).prod_mk (eventually_factor (Subtype.val : G → J))] with p ⟨⟨a, u⟩, b, v⟩
  have i {I} {F : Finset I} : Injective (Subtype.val : F → I) := Subtype.val_injective
  have u' := of_comp Subtype.val a (X.on F); have v' := of_comp Subtype.val b (Y.on G); rw [u] at u'; rw [v] at v'
  rw [comp_apply, ← excess_of, ← excess_of, ← excess_of, part_cross i i, ← of_cross_of i i, u', v', of_cross_of i i, ← of_sup, excess_of, excess_of,
    excess_of, part_of (box_injective p), ← ofReal_mul (exc_nonneg _ _),
    ← Galois.excess_tensor₂ ((On S).map (h F)) (h' p.1) ((On _).map (On.compl (k G) d)) (On.compl (k' p.2) d)]
  simp [Lin.Sub.tens]

theorem part_cross_sup_cross (h : X.SupportedOnSites₂ S) (k : Y.SupportedOnSites₂ T) (d : Disjoint S T) {f : ι → I} {g : κ → J} (hf : f.Injective) (hg : g.Injective) :
    (X.cross ⊤ ⊔ cross ⊤ Y).part (Prod.map f g) = (X.cross ⊤).part (Prod.map f g) ⊔ (cross ⊤ Y).part (Prod.map f g) := by
  refine (GaussianFoundations.eq_of_le_of_rk_le (sup_le (part_mono le_sup_left _) (part_mono le_sup_right _)) ?_).symm
  have e := excess_cross (on_of (On S).top f) h (on_of (On T).top g) k d
  rw [of_cross_of hf hg, excess_of, excess_of, excess_of, ← ofReal_mul (exc_nonneg _ _),
    ← Galois.excess_tensor₂ (On S).top (h.part f) (On _).top (On.compl (k.part g) d), ofReal_eq_ofReal_iff (by simp) (by simp)] at e
  refine Eq.le ?_; simpa [hf, hg, Lin.Sub.tens, excess_eq_rank_sub_rank_inf₂] using e

abbrev shift (s : Site ↪ Site) (X : Ind Ω I) : Ind Ω I := X.map (shiftEmb Ω s)

@[simp] theorem shift_refl (X : Ind Ω I) : X.shift (.refl _) = X :=
  ext_on fun F => by simpa using (isShift (.refl _)).eq (g := 1) (X.on_univ F) fun _ _ => rfl

theorem shift_shift (s t : Site ↪ Site) (X : Ind Ω I) : (X.shift s).shift t = X.shift (s.trans t) :=
  ext_on fun F => by simpa using ((isShift t).comp (isShift s)).congr (isShift (s.trans t)) (X.on_univ F) fun _ _ => rfl

theorem map_shift (j : SitedFieldEmbedding Ω Ω') (s) (X : Ind Ω I) : (X.shift s).map j.toEmb = (X.map j.toEmb).shift s := ext_on fun F => by
  obtain ⟨S, c, o⟩ := exists_on (X.on F)
  obtain ⟨g, e⟩ := Site.exists_extend c s.injective.injOn
  simp only [part_map]; rw [(isShift s).eq o e, (isShift s).eq (j.on o) e, j.map_perm]

theorem SupportedOnSites₂.shift (h : X.SupportedOnSites₂ S) (s : Site ↪ Site) : (X.shift s).SupportedOnSites₂ (s '' S) := fun F => by
  obtain ⟨T, l, c, o⟩ := On.exists_countable (h F)
  obtain ⟨g, e⟩ := Site.exists_extend c s.injective.injOn
  simp only [part_map]; rw [(isShift s).eq o e]
  exact GaussianFoundations.On.mono (On.image o g) ((Set.image_congr e).trans_le (Set.image_mono l))

theorem on_shift (s : Site ↪ Site) (X : Ind Ω I) : (X.shift s).SupportedOnSites₂ (.range s) := by simpa using X.on_univ.shift s

theorem SupportedOnSites₂.shift_congr (h : X.SupportedOnSites₂ S) {s t : Site ↪ Site} (e : ∀ a ∈ S, s a = t a) : X.shift s = X.shift t :=
  ext_on fun F => by simpa using (isShift s).congr (isShift t) (h F) e

theorem SupportedOnSites₂.exists_shift {s : Site ↪ Site} (h : X.SupportedOnSites₂ (.range s)) : ∃ Y : Ind Ω I, Y.shift s = X := by
  choose Y e using fun F => (isShift s).exists_eq (h F)
  exact ⟨⨆ F, of Subtype.val (Y F), by simp [e, iSup_of]⟩

theorem tens_eq (X : Ind Ω I) (Y : Ind Ω J) : X.tens Y = (X.shift leftHalf).cross (Y.shift rightHalf) := rfl

theorem part_tens (X : Ind Ω I) (Y : Ind Ω J) {f : ι → I} {g : κ → J} (hf : f.Injective) (hg : g.Injective) :
    (X.tens Y).part (Prod.map f g) = (shiftEmb Ω leftHalf (X.part f)).tens (shiftEmb Ω rightHalf (Y.part g)) := by simp [tens_eq, hf, hg]

theorem tens_inf_tens (X X' : Ind Ω I) (Y Y' : Ind Ω J) : X.tens Y ⊓ X'.tens Y' = (X ⊓ X').tens (Y ⊓ Y') := by simp [tens_eq, cross_inf_cross]
@[simp] theorem top_tens_top : (⊤ : Ind Ω I).tens (⊤ : Ind Ω J) = ⊤ := by simp [tens_eq]
@[simp] theorem bot_tens (Y : Ind Ω J) : (⊥ : Ind Ω I).tens Y = ⊥ := by simp [tens_eq]
@[simp] theorem tens_bot (X : Ind Ω I) : X.tens (⊥ : Ind Ω J) = ⊥ := by simp [tens_eq]

theorem corner {α : Type*} [Lattice α] [IsModularLattice α] {a b a' b' : α} (l : a ≤ a') (l' : b ≤ b') : a ⊓ b' ⊔ a' ⊓ b = (a ⊔ b) ⊓ (a' ⊓ b') := by
  rw [← inf_assoc, sup_inf_assoc_of_le _ l, sup_comm a, sup_inf_assoc_of_le _ (inf_le_left.trans l'), sup_comm, inf_comm b]

theorem tens_sup_tens (l : X ≤ X') (l' : Y ≤ Y') : X.tens Y' ⊔ X'.tens Y = (X.tens ⊤ ⊔ tens ⊤ Y) ⊓ X'.tens Y' := by
  simpa [tens_inf_tens] using corner (tens_mono l (le_refl ⊤)) (tens_mono (le_refl ⊤) l')

theorem part_tens_sup_tens (l : X ≤ X') (l' : Y ≤ Y') {f : ι → I} {g : κ → J} (hf : f.Injective) (hg : g.Injective) :
    (X.tens Y' ⊔ X'.tens Y).part (Prod.map f g) = (X.tens Y').part (Prod.map f g) ⊔ (X'.tens Y).part (Prod.map f g) := by
  have := corner (part_mono (tens_mono l (le_refl ⊤)) (Prod.map f g)) (part_mono (tens_mono (le_refl ⊤) l') (Prod.map f g))
  simp only [← part_inf, tens_inf_tens, inf_top_eq, top_inf_eq] at this
  rw [this, tens_sup_tens l l', part_inf]; congr 1
  simpa only [tens_eq, map_top] using part_cross_sup_cross (X.on_shift _) (Y.on_shift _) isCompl_halves.1 hf hg

theorem iSup_tens {σ : Sort*} (X : σ → Ind Ω I) (Y : Ind Ω J) : (⨆ a, X a).tens Y = ⨆ a, (X a).tens Y := by
  simp only [tens_eq, map_iSup]; exact iSup_cross (fun _ => on_shift _ _) (on_shift _ _) isCompl_halves.1

theorem tens_iSup {σ : Sort*} (X : Ind Ω I) (Y : σ → Ind Ω J) : X.tens (⨆ a, Y a) = ⨆ a, X.tens (Y a) := by
  simp only [tens_eq, map_iSup]; exact cross_iSup (on_shift _ _) (fun _ => on_shift _ _) isCompl_halves.1

theorem sup_tens (X X' : Ind Ω I) (Y : Ind Ω J) : (X ⊔ X').tens Y = X.tens Y ⊔ X'.tens Y := by
  simpa [iSup_bool_eq] using iSup_tens (cond · X X') Y
theorem tens_sup (X : Ind Ω I) (Y Y' : Ind Ω J) : X.tens (Y ⊔ Y') = X.tens Y ⊔ X.tens Y' := by
  simpa [iSup_bool_eq] using tens_iSup X (cond · Y Y')

theorem push_tens (X : Ind Ω I) (Y : Ind Ω J) (f : I → I') (g : J → J') : (X.tens Y).push (Prod.map f g) = (X.push f).tens (Y.push g) := by
  simp only [tens_eq, map_push]; exact push_cross (on_shift _ _) (on_shift _ _) isCompl_halves.1 f g

theorem excess_tens (X X' : Ind Ω I) (Y Y' : Ind Ω J) : (X.tens Y).excess (X'.tens ⊤ ⊔ tens ⊤ Y') = X.excess X' * Y.excess Y' := by
  simpa [tens_eq] using excess_cross (X.on_shift _) (X'.on_shift _) (Y.on_shift _) (Y'.on_shift _) isCompl_halves.1

@[simp] theorem map_tens (j : SitedFieldEmbedding Ω Ω') (X : Ind Ω I) (Y : Ind Ω J) : (X.tens Y).map j.toEmb = (X.map j.toEmb).tens (Y.map j.toEmb) := by
  simp only [tens_eq, map_cross, map_shift]

end Ind
end GaussianFoundations.Lines
