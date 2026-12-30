import Gln.GaussianModel.Foundations.Lines.Space.TensorProduct

noncomputable section
namespace GaussianFoundations.Lines.Space
open Galois ENNReal Function
variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {E F : Space Ω} (j : SitedFieldEmbedding Ω Ω')

namespace Sub
variable {X X' : E.Sub} {Y Y' : F.Sub}

omit [Tensor Ω] [Complete Ω] in
@[ext] theorem ext (h : X.1 = X'.1) : X = X' := Subtype.ext h
theorem le_iff : X ≤ X' ↔ X.1 ≤ X'.1 := .rfl
@[simp] theorem val_top : (⊤ : E.Sub).1 = E.top := rfl
@[simp] theorem val_bot : (⊥ : E.Sub).1 = E.bot := rfl
@[simp] theorem val_inf (X X' : E.Sub) : (X ⊓ X').1 = X.1 ⊓ X'.1 := rfl
@[simp] theorem val_sup (X X' : E.Sub) : (X ⊔ X').1 = X.1 ⊔ X'.1 := rfl

theorem val_iSup {σ : Sort*} (X : σ → E.Sub) : (⨆ a, X a).1 = E.bot ⊔ ⨆ a, (X a).1 :=
  have l a := le_iff.1 (le_iSup X a)
  let Z : E.Sub := ⟨E.bot ⊔ ⨆ a, (X a).1, le_sup_left, sup_le E.le (iSup_le fun a => (X a).2.2)⟩
  have u : ⨆ a, X a ≤ Z := iSup_le fun a => le_iff.2 (le_sup_of_le_right (le_iSup (fun a => (X a).1) a))
  le_antisymm (le_iff.1 u) (sup_le (⨆ a, X a).2.1 (iSup_le l))

theorem val_iInf {σ : Sort*} (X : σ → E.Sub) : (⨅ a, X a).1 = E.top ⊓ ⨅ a, (X a).1 :=
  have l a := le_iff.1 (iInf_le X a)
  let Z : E.Sub := ⟨E.top ⊓ ⨅ a, (X a).1, le_inf E.le (le_iInf fun a => (X a).2.1), inf_le_left⟩
  have u : Z ≤ ⨅ a, X a := le_iInf fun a => le_iff.2 (inf_le_of_right_le (iInf_le (fun a => (X a).1) a))
  le_antisymm (le_inf (⨅ a, X a).2.2 (le_iInf l)) (le_iff.1 u)

theorem val_induce {Z} (h : Z ≤ E.top) : (E.induce Z).1 = E.bot ⊔ Z := congrArg (E.bot ⊔ ·) (inf_eq_left.2 h)
@[simp] theorem induce_val (X : E.Sub) : E.induce X.1 = X := ext ((val_induce X.2.2).trans (sup_eq_right.2 X.2.1))
theorem induce_le_iff {Z} : E.induce Z ≤ X ↔ Z ⊓ E.top ≤ X.1 := (sup_le_iff (c := X.1)).trans (and_iff_right X.2.1)
@[gcongr] theorem induce_mono {Z Z'} (h : Z ≤ Z') : E.induce Z ≤ E.induce Z' := sup_le_sup_left (inf_le_inf_right E.top h) E.bot

instance instIsModularLattice : IsModularLattice E.Sub := ⟨fun {X} Y {Z} h => IsModularLattice.sup_inf_le_assoc_of_le (x := X.1) Y.1 (z := Z.1) h⟩

theorem inf_iSup {σ : Type*} {Y : σ → E.Sub} (d : Directed (· ≤ ·) Y) (X : E.Sub) : X ⊓ ⨆ a, Y a = ⨆ a, X ⊓ Y a := by
  obtain _ | ⟨⟨a⟩⟩ := isEmpty_or_nonempty σ; · simp [iSup_of_empty]
  have e (Y : σ → E.Sub) := (val_iSup Y).trans (sup_eq_right.2 (le_iSup_of_le a (Y a).2.1))
  ext1; simp only [val_inf, e]; exact Ind.inf_iSup d _

theorem nontrivial_iff : Nontrivial E.Sub ↔ E.bot ≠ E.top :=
  ⟨fun _ e => bot_ne_top (α := E.Sub) (ext e), fun n => ⟨⊥, ⊤, fun e => n (congrArg Subtype.val e)⟩⟩

def excess (X Y : E.Sub) : ℝ≥0∞ := X.1.excess Y.1
theorem rank_eq (X : E.Sub) : X.rank = X.excess ⊥ := rfl
theorem corank_eq (X : E.Sub) : X.corank = excess ⊤ X := rfl

theorem isExcess : IsExcess (excess (E := E)) where
  eq_zero := Ind.excess_eq_zero
  sup_left _ _ := Ind.isExcess.sup_left ..
  inf_right _ _ := Ind.isExcess.inf_right ..
  add := Ind.isExcess.add
  sSup {s} Y d := by
    rw [sSup_eq_iSup', excess, val_iSup, sup_comm, Ind.isExcess.sup_eq, sup_eq_right.2 Y.2.1, Ind.isExcess.of_le Y.2.1, add_zero, iSup_subtype']
    exact Ind.excess_iSup d.directed_val _
  sInf {s} X d := by
    rw [sInf_eq_iInf', excess, val_iInf, ← Ind.isExcess.inf_right, ← inf_assoc, inf_eq_left.2 X.2.2, Ind.isExcess.inf_right, iSup_subtype']
    exact Ind.isExcess.iInf d.directed_val _

@[gcongr] theorem excess_mono {Y Y' : E.Sub} (h : X ≤ X') (h' : Y' ≤ Y) : X.excess Y ≤ X'.excess Y' := isExcess.mono h h'
@[gcongr] theorem rank_mono (h : X ≤ X') : X.rank ≤ X'.rank := by rw [rank_eq, rank_eq]; exact excess_mono h le_rfl
@[simp] theorem rank_eq_zero : X.rank = 0 ↔ X = ⊥ := (isExcess.eq_zero (Y := ⊥)).trans le_bot_iff
@[simp] theorem rank_bot : (⊥ : E.Sub).rank = 0 := rank_eq_zero.2 rfl

theorem val_tens (X : E.Sub) (Y : F.Sub) : (X.tens Y).1 = (E.bot.tens F.top ⊔ E.top.tens F.bot ⊔ X.1.tens Y.1 : Ind Ω (E.I × F.I)) := by
  rw [tens, val_induce (E := E.tens F) (Ind.tens_mono X.2.2 Y.2.2)]; simp only [Space.tens]

theorem tens_le_iff {Z} : X.tens Y ≤ Z ↔ X.1.tens Y.1 ≤ Z.1 := by rw [le_iff, val_tens, sup_le_iff]; exact and_iff_right Z.2.1

theorem val_tens_top (X : E.Sub) : (X.tens (⊤ : F.Sub)).1 = (X.1.tens F.top ⊔ E.top.tens F.bot : Ind Ω (E.I × F.I)) := by
  rw [val_tens, val_top, sup_right_comm, sup_eq_right.2 (Ind.tens_mono X.2.1 le_rfl)]

theorem val_top_tens (Y : F.Sub) : ((⊤ : E.Sub).tens Y).1 = (E.bot.tens F.top ⊔ E.top.tens Y.1 : Ind Ω (E.I × F.I)) := by
  rw [val_tens, val_top, sup_assoc, sup_eq_right.2 (Ind.tens_mono le_rfl Y.2.1)]

@[gcongr] theorem tens_mono (h : X ≤ X') (h' : Y ≤ Y') : X.tens Y ≤ X'.tens Y' := induce_mono (Ind.tens_mono h h')

private theorem distrib {α : Type*} [Lattice α] [IsModularLattice α] {a b c : α} (h : (a ⊔ b) ⊓ c ≤ a ⊓ c ⊔ b) : (a ⊔ c) ⊓ (b ⊔ c) ≤ a ⊓ b ⊔ c := by
  have : a ⊓ (b ⊔ c) ≤ (a ⊓ c ⊔ b) ⊓ a := le_inf (by
    grw [inf_comm, inf_le_inf_left (b ⊔ c) (le_sup_left : a ≤ a ⊔ b), sup_inf_assoc_of_le _ le_sup_right, inf_comm c, h]; simp) inf_le_left
  rw [sup_inf_assoc_of_le _ inf_le_left, inf_comm b] at this
  rw [sup_comm a, sup_inf_assoc_of_le _ le_sup_right]; order

theorem tens_inf_tens (X X' : E.Sub) (Y Y' : F.Sub) : X.tens Y ⊓ X'.tens Y' = (X ⊓ X').tens (Y ⊓ Y') := by
  have a (X : E.Sub) (Y : F.Sub) : X.tens Y = X.tens ⊤ ⊓ tens ⊤ Y := by
    ext1
    rw [val_inf, val_tens_top, val_top_tens, val_tens, sup_comm (X.1.tens _), sup_inf_assoc_of_le _ (le_sup_of_le_right (Ind.tens_mono le_rfl Y.2.1)),
      inf_comm, sup_inf_assoc_of_le _ (Ind.tens_mono X.2.1 le_rfl), Ind.tens_inf_tens, inf_eq_right.2 X.2.2, inf_eq_left.2 Y.2.2]; ac_rfl
  have l : X.tens (⊤ : F.Sub) ⊓ X'.tens ⊤ ≤ (X ⊓ X').tens ⊤ := by
    simp only [le_iff, val_inf, val_tens_top]
    refine (distrib ?_).trans (by rw [Ind.tens_inf_tens, inf_idem])
    rw [← Ind.sup_tens, Ind.tens_inf_tens, Ind.tens_inf_tens, inf_eq_left.2 X.2.2]; grw [inf_le_left (b := E.top), Ind.sup_tens]; gcongr; simp
  have r : (⊤ : E.Sub).tens Y ⊓ tens ⊤ Y' ≤ tens ⊤ (Y ⊓ Y') := by
    simp only [le_iff, val_inf, val_top_tens, sup_comm (E.bot.tens F.top)]
    refine (distrib ?_).trans (by rw [Ind.tens_inf_tens, inf_idem])
    rw [← Ind.tens_sup, Ind.tens_inf_tens, Ind.tens_inf_tens, inf_eq_left.2 Y.2.2]; grw [inf_le_left (b := F.top), Ind.tens_sup]; gcongr; simp
  refine le_antisymm ?_ (le_inf (tens_mono inf_le_left inf_le_left) (tens_mono inf_le_right inf_le_right))
  rw [a X, a X' Y', a (X ⊓ X'), inf_inf_inf_comm]; exact inf_le_inf l r

@[simp] theorem top_tens_top : (⊤ : E.Sub).tens (⊤ : F.Sub) = ⊤ := induce_val ⊤
@[simp] theorem bot_tens (Y : F.Sub) : (⊥ : E.Sub).tens Y = ⊥ := bot_unique (tens_le_iff.2 (le_sup_of_le_left (Ind.tens_mono le_rfl Y.2.2)))
@[simp] theorem tens_bot (X : E.Sub) : X.tens (⊥ : F.Sub) = ⊥ := bot_unique (tens_le_iff.2 (le_sup_of_le_right (Ind.tens_mono X.2.2 le_rfl)))

theorem iSup_tens {σ : Sort*} (X : σ → E.Sub) (Y : F.Sub) : (⨆ a, X a).tens Y = ⨆ a, (X a).tens Y := eq_of_forall_ge_iff fun Z => by
  simp only [iSup_le_iff, tens_le_iff, val_iSup, Ind.sup_tens, Ind.iSup_tens, sup_le_iff]
  exact and_iff_right ((tens_le_iff (X := ⊥)).1 (by simp))

theorem tens_iSup {σ : Sort*} (X : E.Sub) (Y : σ → F.Sub) : X.tens (⨆ a, Y a) = ⨆ a, X.tens (Y a) := eq_of_forall_ge_iff fun Z => by
  simp only [iSup_le_iff, tens_le_iff, val_iSup, Ind.tens_sup, Ind.tens_iSup, sup_le_iff]
  exact and_iff_right ((tens_le_iff (Y := ⊥)).1 (by simp))

theorem sup_tens (X X' : E.Sub) (Y : F.Sub) : (X ⊔ X').tens Y = X.tens Y ⊔ X'.tens Y := by simpa [iSup_bool_eq] using iSup_tens (cond · X X') Y
theorem tens_sup (X : E.Sub) (Y Y' : F.Sub) : X.tens (Y ⊔ Y') = X.tens Y ⊔ X.tens Y' := by simpa [iSup_bool_eq] using tens_iSup X (cond · Y Y')

theorem excess_tens (X X' : E.Sub) (Y Y' : F.Sub) : (X.tens Y).excess (X'.tens ⊤ ⊔ tens ⊤ Y') = X.excess X' * Y.excess Y' := by
  have e : (X'.tens ⊤ ⊔ tens ⊤ Y').1 = (X'.1.tens ⊤ ⊔ Ind.tens ⊤ Y'.1) ⊓ E.top.tens F.top := by
    rw [val_sup, val_tens_top, val_top_tens, sup_sup_sup_comm, ← Ind.sup_tens, ← Ind.tens_sup, sup_eq_left.2 X'.2.1, sup_eq_right.2 Y'.2.1,
      Ind.tens_sup_tens X'.2.2 Y'.2.2]
  have s (Z : (E.tens F).Sub) : (X.tens Y).excess Z = (X.1.tens Y.1).excess Z.1 := by
    rw [excess, ← Ind.isExcess.sup_left, val_tens, sup_right_comm, sup_eq_right.2 (show E.bot.tens F.top ⊔ E.top.tens F.bot ≤ Z.1 from Z.2.1), sup_comm, Ind.isExcess.sup_left]
  rw [s, e, ← Ind.isExcess.inf_right, inf_left_comm, inf_eq_left.2 (Ind.tens_mono X.2.2 Y.2.2), inf_comm, Ind.isExcess.inf_right, Ind.excess_tens]; rfl

@[simp] theorem rank_tens (X : E.Sub) (Y : F.Sub) : (X.tens Y).rank = X.rank * Y.rank := by simpa [rank_eq] using excess_tens X ⊥ Y ⊥

instance [Nontrivial E.Sub] [Nontrivial F.Sub] : Nontrivial (E.tens F).Sub := ⟨tens ⊤ ⊤, ⊥, by rw [Ne, ← rank_eq_zero, rank_tens]; simp⟩

theorem isSpace_iff : X.IsSpace ↔ ∃ G : Finset E.I, X.1 ≤ E.bot ⊔ .of Subtype.val (⊤ : Ω.Sub G) := exists_congr fun G => by
  rw [Sub.ext_iff, val_induce ((Ind.of_part_le _ _).trans X.2.2), Ind.of_part, inf_comm, ← sup_inf_assoc_of_le _ X.2.1, right_eq_inf]

theorem isSpace_of_le {ι : Type} [Finite ι] {f : ι → E.I} {A} (h : X.1 ≤ E.bot ⊔ .of f A) : X.IsSpace := by
  obtain ⟨G, g, rfl⟩ := (Ind.eventually_factor f).exists
  exact isSpace_iff.2 ⟨G, by grw [h, Ind.of_comp, le_top (a := A.map _)]⟩

theorem isSpace_of_finite [Finite E.I] (X : E.Sub) : X.IsSpace := isSpace_of_le (f := id) (A := ⊤) (by simp [Ind.of_top surjective_id])
theorem IsSpace.mono (h : X'.IsSpace) (l : X ≤ X') : X.IsSpace := (isSpace_iff.1 h).elim fun _ k => isSpace_of_le (le_trans l k)

theorem IsSpace.sup (h : X.IsSpace) (h' : X'.IsSpace) : (X ⊔ X').IsSpace := by
  obtain ⟨⟨G, l⟩, G', l'⟩ := And.intro (isSpace_iff.1 h) (isSpace_iff.1 h')
  obtain ⟨H, a, b⟩ := (⊤ : Ind Ω E.I).monotone_of.directed_le G G'
  simp only [Ind.part_top] at a b
  exact isSpace_iff.2 ⟨H, by grw [val_sup, l, l', a, b, sup_idem]⟩

theorem IsSpace.tens (h : X.IsSpace) (h' : Y.IsSpace) : (X.tens Y).IsSpace := by
  obtain ⟨⟨G, e⟩, G', e'⟩ := And.intro h h'
  have l := (Ind.of_part_le (Subtype.val : G → _) _).trans X.2.2
  rw [Sub.ext_iff, val_induce l] at e; rw [Sub.ext_iff, val_induce ((Ind.of_part_le _ _).trans Y.2.2)] at e'
  refine isSpace_of_le (f := Ind.box (G, G')) (A := (shiftEmb Ω leftHalf (X.1.on G)).tens (shiftEmb Ω rightHalf (Y.1.on G'))) ?_
  rw [val_tens]; refine sup_le le_sup_left ?_
  nth_rw 1 [e]; rw [Ind.sup_tens]; refine sup_le (le_sup_of_le_left (le_sup_of_le_left (Ind.tens_mono le_rfl Y.2.2))) ?_
  nth_rw 1 [e']; rw [Ind.tens_sup]
  exact sup_le_sup (le_sup_of_le_right (Ind.tens_mono l le_rfl)) (by simp [Ind.tens_eq, Ind.of_cross_of])

theorem IsSpace.rank_ne_top (h : X.IsSpace) : X.rank ≠ ∞ := by
  obtain ⟨G, l⟩ := isSpace_iff.1 h
  exact ne_top_of_le_ne_top (by simp [sup_comm E.bot, Ind.isExcess.sup_left, Ind.excess_of]) (Ind.excess_mono l (le_refl E.bot))

theorem val_inl (X : E.Sub) : (X.inl : (E.sum F).Sub).1 = (X.1.push .inl ⊔ F.bot.push .inr : Ind Ω (E.I ⊕ F.I)) :=
  (val_induce (E := E.sum F) (le_sup_of_le_left (Ind.push_mono _ X.2.2))).trans <|
    (sup_right_comm ..).trans (congrArg (· ⊔ _) (sup_eq_right.2 (Ind.push_mono _ X.2.1)))

theorem val_inr (Y : F.Sub) : (Y.inr : (E.sum F).Sub).1 = (E.bot.push .inl ⊔ Y.1.push .inr : Ind Ω (E.I ⊕ F.I)) :=
  (val_induce (E := E.sum F) (le_sup_of_le_right (Ind.push_mono _ Y.2.2))).trans <|
    (sup_assoc ..).trans (congrArg (_ ⊔ ·) (sup_eq_right.2 (Ind.push_mono _ Y.2.1)))

section
variable {I J K : Type} {f : I → K} {g : J → K}

theorem _root_.GaussianFoundations.Lines.Ind.pull_push_sup_push (i : f.Injective) (c : IsCompl (Set.range f) (Set.range g)) (X : Ind Ω I) (Y : Ind Ω J) :
    (X.push f ⊔ Y.push g).pull f = X := by
  have := ((Ind.isCompl_push (Ω := Ω) c).1.mono_right (Ind.push_mono g (le_top (a := Y)))).le_bot
  rw [← Ind.push_inf_pull, Ind.push_le_iff, Ind.pull_bot i, top_inf_eq] at this
  rw [Ind.pull_push_sup, bot_unique this, sup_bot_eq]

private theorem excess_aux (i : f.Injective) (c : IsCompl (Set.range f) (Set.range g)) (X X' : Ind Ω I) (Y : Ind Ω J) :
    (X.push f ⊔ Y.push g).excess (X'.push f ⊔ Y.push g) = X.excess X' := by
  rw [Ind.isExcess.sup_eq, Ind.isExcess.of_le le_sup_right, add_zero, sup_eq_right.2 le_sup_right, Ind.excess_push, Ind.pull_push_sup_push i c]

private theorem exists_aux {B T : Ind Ω I} {Y Z : Ind Ω K} (h : B ≤ T) (l : B.push f ⊔ Y ≤ Z) (u : Z ≤ T.push f ⊔ Y) :
    ∃ X : Set.Icc B T, X.1.push f ⊔ Y = Z :=
  ⟨⟨T ⊓ Z.pull f, le_inf h (Ind.push_le_iff.1 (le_sup_left.trans l)), inf_le_left⟩, by
    rw [Ind.push_inf_pull, inf_comm, inf_sup_assoc_of_le _ (le_sup_right.trans l), inf_eq_left.2 u]⟩
end

@[simp] theorem excess_inl (X X' : E.Sub) : (X.inl : (E.sum F).Sub).excess X'.inl = X.excess X' := by
  simp only [excess, val_inl]; exact excess_aux Sum.inl_injective Set.isCompl_range_inl_range_inr ..

@[simp] theorem excess_inr (Y Y' : F.Sub) : (Y.inr : (E.sum F).Sub).excess Y'.inr = Y.excess Y' := by
  simp only [excess, val_inr, sup_comm (E.bot.push _)]; exact excess_aux Sum.inr_injective Set.isCompl_range_inl_range_inr.symm ..

@[simp] theorem inl_le_inl : (X.inl : (E.sum F).Sub) ≤ X'.inl ↔ X ≤ X' := by simp only [← isExcess.eq_zero, excess_inl]
@[simp] theorem inr_le_inr : (Y.inr : (E.sum F).Sub) ≤ Y'.inr ↔ Y ≤ Y' := by simp only [← isExcess.eq_zero, excess_inr]

theorem inl_le_iff {Z : (E.sum F).Sub} : X.inl ≤ Z ↔ X.1.push .inl ≤ Z.1 := by
  rw [le_iff, val_inl, sup_le_iff]; exact and_iff_left (le_sup_right.trans Z.2.1)

theorem inr_le_iff {Z : (E.sum F).Sub} : Y.inr ≤ Z ↔ Y.1.push .inr ≤ Z.1 := by
  rw [le_iff, val_inr, sup_le_iff]; exact and_iff_right (le_sup_left.trans Z.2.1)

theorem inl_iSup {σ : Sort*} (X : σ → E.Sub) : ((⨆ a, X a).inl : (E.sum F).Sub) = ⨆ a, (X a).inl := eq_of_forall_ge_iff fun Z => by
  simp only [iSup_le_iff, inl_le_iff, val_iSup, Ind.push_sup, Ind.push_iSup, sup_le_iff]; exact and_iff_right (le_sup_left.trans Z.2.1)

theorem inr_iSup {σ : Sort*} (Y : σ → F.Sub) : ((⨆ a, Y a).inr : (E.sum F).Sub) = ⨆ a, (Y a).inr := eq_of_forall_ge_iff fun Z => by
  simp only [iSup_le_iff, inr_le_iff, val_iSup, Ind.push_sup, Ind.push_iSup, sup_le_iff]; exact and_iff_right (le_sup_right.trans Z.2.1)

theorem exists_inl {Z : (E.sum F).Sub} (h : Z ≤ inl ⊤) : ∃ X, inl X = Z :=
  (exists_aux E.le Z.2.1 ((le_iff.1 h).trans (val_inl _).le)).imp fun X e => ext ((val_inl X).trans e)

theorem exists_inr {Z : (E.sum F).Sub} (h : Z ≤ inr ⊤) : ∃ Y, inr Y = Z :=
  (exists_aux F.le ((sup_comm ..).trans_le Z.2.1) ((le_iff.1 h).trans ((val_inr _).trans (sup_comm ..)).le)).imp
    fun Y e => ext ((val_inr Y).trans ((sup_comm ..).trans e))

theorem isCompl_inl_inr : IsCompl (inl ⊤ : (E.sum F).Sub) (inr ⊤) := by
  refine .of_le ?_ (le_iff.2 ?_)
  · obtain ⟨X, e⟩ := exists_inl (inf_le_left (b := inr (⊤ : F.Sub)) (a := inl (⊤ : E.Sub)))
    have := inl_le_iff.1 (e.trans_le inf_le_right)
    rw [Ind.push_le_iff, val_inr, Ind.pull_push_sup_push Sum.inl_injective Set.isCompl_range_inl_range_inr] at this
    exact e ▸ inl_le_iff.2 (le_sup_of_le_left (Ind.push_mono _ this))
  · rw [val_sup, val_inl, val_inr]; exact sup_le_sup le_sup_left le_sup_right

theorem val_map (X : E.Sub) : (X.map j).1 = (X.1.map j.toEmb : Ind Ω' E.I) :=
  (val_induce (E := E.map j) (Ind.map_mono _ X.2.2)).trans (sup_eq_right.2 (Ind.map_mono _ X.2.1))

@[simp] theorem map_le_map : X.map j ≤ X'.map j ↔ X ≤ X' := by simp only [le_iff, val_map]; exact Ind.map_le_map _
@[simp] theorem map_inj : X.map j = X'.map j ↔ X = X' := by simp only [le_antisymm_iff, map_le_map]
@[simp] theorem map_top : (⊤ : E.Sub).map j = ⊤ := ext (val_map j ⊤)
@[simp] theorem map_bot : (⊥ : E.Sub).map j = ⊥ := ext (val_map j ⊥)
@[simp] theorem map_inf (X X' : E.Sub) : (X ⊓ X').map j = X.map j ⊓ X'.map j := ext (by simp [val_map])
@[simp] theorem map_sup (X X' : E.Sub) : (X ⊔ X').map j = X.map j ⊔ X'.map j := ext (by simp [val_map])
@[simp] theorem map_iInf {σ : Sort*} (X : σ → E.Sub) : (⨅ a, X a).map j = ⨅ a, (X a).map j := ext (by simp [val_map, val_iInf]; rfl)
@[simp] theorem map_iSup {σ : Sort*} (X : σ → E.Sub) : (⨆ a, X a).map j = ⨆ a, (X a).map j := ext (by simp [val_map, val_iSup]; rfl)
@[simp] theorem excess_map (X X' : E.Sub) : (X.map j).excess (X'.map j) = X.excess X' := by simp only [excess, val_map]; exact Ind.excess_map ..
@[simp] theorem rank_map (X : E.Sub) : (X.map j).rank = X.rank := by simpa only [map_bot] using! excess_map j X ⊥
@[simp] theorem corank_map (X : E.Sub) : (X.map j).corank = X.corank := by simpa only [map_top] using! excess_map j ⊤ X

@[simp] theorem isSpace_map : (X.map j).IsSpace ↔ X.IsSpace := by
  simp only [isSpace_iff, val_map]; exact exists_congr fun G => by rw [← Ind.map_le_map j.toEmb (X := X.1)]; simp [-Ind.map_le_map]; rfl

instance [Nontrivial E.Sub] : Nontrivial (E.map j).Sub := ⟨map ⊥ j, map ⊤ j, (map_inj j).not.2 bot_ne_top⟩

theorem _root_.GaussianFoundations.Lines.Space.map_tens (E F : Space Ω) (j : SitedFieldEmbedding Ω Ω') : (E.tens F).map j = (E.map j).tens (F.map j) := by
  simp [Space.tens, Space.map]

private theorem val_aux (Z : (E.tens F).Sub) : (((E.map j).tens (F.map j)).induce (Z.1.map j.toEmb)).1 = (Z.1.map j.toEmb : Ind Ω' (E.I × F.I)) :=
  have l : ((E.map j).tens (F.map j)).bot = (E.tens F).bot.map j.toEmb := by simp [Space.tens, Space.map]
  have u : (E.tens F).top.map j.toEmb = ((E.map j).tens (F.map j)).top := Ind.map_tens j E.top F.top
  (val_induce (E := (E.map j).tens (F.map j)) ((Ind.map_mono j.toEmb Z.2.2).trans_eq u)).trans (sup_eq_right.2 (l.trans_le (Ind.map_mono j.toEmb Z.2.1)))

def map₂ : CompleteLatticeHom (E.tens F).Sub ((E.map j).tens (F.map j)).Sub where
  toFun Z := induce _ (Z.1.map j.toEmb)
  map_sInf' s := by
    ext1; rw [sInf_image', sInf_eq_iInf', val_aux]; simp only [val_iInf, val_aux, Ind.map_inf, Ind.map_iInf]
    exact congrArg (· ⊓ _) (Ind.map_tens ..)
  map_sSup' s := by
    ext1; rw [sSup_image', sSup_eq_iSup', val_aux]; simp only [val_iSup, val_aux, Ind.map_sup, Ind.map_iSup]
    exact congrArg (· ⊔ _) (by simp [Space.tens, Space.map])

theorem val_map₂ (Z : (E.tens F).Sub) : (map₂ j Z).1 = (Z.1.map j.toEmb : Ind Ω' (E.I × F.I)) := val_aux j Z

@[simp] theorem map₂_tens (X : E.Sub) (Y : F.Sub) : map₂ j (X.tens Y) = (X.map j).tens (Y.map j) := by
  ext1; rw [val_map₂, val_tens, val_tens, val_map, val_map, Ind.map_sup, Ind.map_sup, Ind.map_tens, Ind.map_tens, Ind.map_tens]; rfl

@[simp] theorem excess_map₂ (Z Z' : (E.tens F).Sub) : (map₂ j Z).excess (map₂ j Z') = Z.excess Z' := by
  simp only [excess, val_map₂]; exact Ind.excess_map ..

@[simp] theorem map₂_le_map₂ {Z Z' : (E.tens F).Sub} : map₂ j Z ≤ map₂ j Z' ↔ Z ≤ Z' := by simp only [← isExcess.eq_zero, excess_map₂]
end Sub

@[simp] theorem map_id (E : Space Ω) : E.map (.id Ω) = E := by simp [map, SitedFieldEmbedding.id]
theorem map_map (E : Space Ω) (j : SitedFieldEmbedding Ω Ω') (j' : SitedFieldEmbedding Ω' Ω'') : (E.map j).map j' = E.map (j'.comp j) := by simp [map, Ind.map_map, SitedFieldEmbedding.comp]
theorem map_sum (E F : Space Ω) (j : SitedFieldEmbedding Ω Ω') : (E.sum F).map j = (E.map j).sum (F.map j) := by simp [sum, map]
theorem IsSpectator.nontrivial (h : E.IsSpectator) : Nontrivial E.Sub := Sub.nontrivial_iff.2 h.2
theorem IsSpectator.map (h : E.IsSpectator) (j : SitedFieldEmbedding Ω Ω') : (E.map j).IsSpectator := ⟨h.1, (Ind.map_inj _).not.2 h.2⟩

theorem IsSpectator.tens (h : E.IsSpectator) (h' : F.IsSpectator) : (E.tens F).IsSpectator :=
  have := h.nontrivial; have := h'.nontrivial; ⟨@Finite.instProd _ _ h.1 h'.1, Sub.nontrivial_iff.1 inferInstance⟩

end GaussianFoundations.Lines.Space
